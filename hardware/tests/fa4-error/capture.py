"""fa4-error capture: real Q, K, V activations for run.cpp's file:<dir> family. Read the record's README first.

usage: python capture.py <model dir> <text file> <out root> [--tokens 32768] [--layers 0,1,15,31] [--heads 0,9,18,27]

A Mistral/Llama-architecture checkpoint in Hugging Face's safetensors layout (Mistral-7B-Instruct-v0.3 here) run by this
script's own forward pass: no transformers, tokenizers or safetensors code. Headers and tensors are read directly
(8-byte header length, JSON header, raw little-endian data); the forward pass is RMSNorm, attention with rotate-half
RoPE (HF's convention for HF-layout q/k weights) and grouped KV heads, causal, scale 1/sqrt(head_dim), and the SiLU
MLP, all in float32 with TF32 off. Tokens: BOS, then the text's longest-match pieces of tokenizer.json's vocabulary
(spaces as '▁', a leading one prepended as Metaspace does), bytes as <0xXX> where no piece matches: valid tokens
of the text, not necessarily the BPE segmentation. Captured per (layer, head): the attention's Q (post-RoPE) of q head
`head` and K (post-RoPE) and V of its KV head, rounded to .f16 (round to nearest even), written in Contract.tensor's
layout with heads = the chosen q heads and batches = the chosen layers, for each prefix length P of the token
sequence (the model is causal, so a prefix's activations equal the full run's first P rows): <out>/mistral-L<P>/, and
<out>/mistral-q1000-L<N>/ with Q of the last 1,000 positions.
"""
import argparse
import hashlib
import json
import struct
import sys
from pathlib import Path

import numpy as np
import torch


def tensors(model_dir: Path):
    """name -> (file, dtype, shape, begin, end) over every shard."""
    index = {}
    for f in sorted(model_dir.glob("*.safetensors")):
        with open(f, "rb") as fh:
            n = struct.unpack("<Q", fh.read(8))[0]
            header = json.loads(fh.read(n))
        for name, d in header.items():
            if name == "__metadata__":
                continue
            b, e = d["data_offsets"]
            index[name] = (f, d["dtype"], d["shape"], 8 + n + b, 8 + n + e)
    return index


def load(index, name, device):
    f, dtype, shape, b, e = index[name]
    if dtype != "BF16":
        raise SystemExit(f"{name}: dtype {dtype}, expected BF16")
    raw = np.memmap(f, dtype=np.uint16, mode="r", offset=b, shape=((e - b) // 2,))
    t = torch.from_numpy(np.array(raw)).view(torch.bfloat16).reshape(shape)
    return t.to(device=device, dtype=torch.float32)


def tokenize(model_dir: Path, text: str, count: int):
    tok = json.loads((model_dir / "tokenizer.json").read_text())
    vocab = tok["model"]["vocab"]
    longest = max(len(p) for p in vocab)
    s = "▁" + text.replace(" ", "▁")
    ids, i = [tok["model"]["vocab"].get("<s>", 1)], 0
    while i < len(s) and len(ids) < count:
        for n in range(min(longest, len(s) - i), 0, -1):
            if s[i : i + n] in vocab:
                ids.append(vocab[s[i : i + n]])
                i += n
                break
        else:
            for byte in s[i].encode("utf-8"):
                ids.append(vocab[f"<0x{byte:02X}>"])
            i += 1
    if len(ids) < count:
        raise SystemExit(f"text gives only {len(ids)} tokens")
    return ids[:count]


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("model", type=Path)
    ap.add_argument("text", type=Path)
    ap.add_argument("out", type=Path)
    ap.add_argument("--tokens", type=int, default=32768)
    ap.add_argument("--layers", default="0,1,15,31")
    ap.add_argument("--heads", default="0,9,18,27")
    ap.add_argument("--prefixes", default="1024,4096,32768")
    ap.add_argument("--loss", action="store_true", help="run every layer and print the mean next-token loss; write nothing")
    a = ap.parse_args()
    layers = [int(x) for x in a.layers.split(",")]
    heads = [int(x) for x in a.heads.split(",")]
    cfg = json.loads((a.model / "config.json").read_text())
    D, H, KVH = cfg["hidden_size"], cfg["num_attention_heads"], cfg["num_key_value_heads"]
    hd = cfg.get("head_dim") or D // H
    assert hd == 128, hd
    eps, theta = cfg["rms_norm_eps"], cfg["rope_theta"]
    if cfg.get("rope_scaling"):
        raise SystemExit("rope_scaling not implemented")
    torch.backends.cuda.matmul.allow_tf32 = False
    torch.backends.cudnn.allow_tf32 = False
    dev = torch.device("cuda")

    text = a.text.read_text(errors="replace")
    ids = tokenize(a.model, text, a.tokens)
    L = len(ids)
    index = tensors(a.model)
    x = load(index, "model.embed_tokens.weight", dev)[torch.tensor(ids, device=dev)]

    def rms(v, w):
        return v * torch.rsqrt(v.pow(2).mean(-1, keepdim=True) + eps) * w

    pos = torch.arange(L, device=dev, dtype=torch.float64)
    inv = 1.0 / (theta ** (torch.arange(0, hd, 2, device=dev, dtype=torch.float64) / hd))
    ang = torch.cat([pos[:, None] * inv[None, :]] * 2, dim=-1)
    cos, sin = ang.cos().float()[:, None, :], ang.sin().float()[:, None, :]

    def rope(t):  # t: (L, heads, hd)
        t1, t2 = t[..., : hd // 2], t[..., hd // 2 :]
        return t * cos + torch.cat([-t2, t1], dim=-1) * sin

    caps = {}
    for li in range(cfg["num_hidden_layers"] if a.loss else max(layers) + 1):
        p = f"model.layers.{li}."
        h = rms(x, load(index, p + "input_layernorm.weight", dev))
        q = rope((h @ load(index, p + "self_attn.q_proj.weight", dev).T).view(L, H, hd))
        k = rope((h @ load(index, p + "self_attn.k_proj.weight", dev).T).view(L, KVH, hd))
        v = (h @ load(index, p + "self_attn.v_proj.weight", dev).T).view(L, KVH, hd)
        if li in layers:
            caps[li] = [(q[:, hh].half().cpu(), k[:, hh // (H // KVH)].half().cpu(), v[:, hh // (H // KVH)].half().cpu())
                        for hh in heads]
        out = torch.empty(L, H, hd, device=dev)
        kx, vx = k.repeat_interleave(H // KVH, dim=1), v.repeat_interleave(H // KVH, dim=1)  # (L, H, hd)
        chunk = 2048
        for c0 in range(0, L, chunk):
            c1 = min(L, c0 + chunk)
            s = torch.einsum("qhd,khd->hqk", q[c0:c1], kx[:c1]) / hd ** 0.5
            mask = torch.arange(c1, device=dev)[None, :] > torch.arange(c0, c1, device=dev)[:, None]
            s.masked_fill_(mask[None], float("-inf"))
            out[c0:c1] = torch.einsum("hqk,khd->qhd", torch.softmax(s, dim=-1), vx[:c1])
        x = x + out.reshape(L, D) @ load(index, p + "self_attn.o_proj.weight", dev).T
        h2 = rms(x, load(index, p + "post_attention_layernorm.weight", dev))
        g = h2 @ load(index, p + "mlp.gate_proj.weight", dev).T
        u = h2 @ load(index, p + "mlp.up_proj.weight", dev).T
        x = x + (torch.nn.functional.silu(g) * u) @ load(index, p + "mlp.down_proj.weight", dev).T
        print(f"layer {li} done", file=sys.stderr, flush=True)

    if a.loss:  # the forward pass's check: a wrong one predicts the text no better than chance, ln(vocab)
        xf = rms(x, load(index, "model.norm.weight", dev))
        head = load(index, "lm_head.weight", dev)
        tgt = torch.tensor(ids[1:], device=dev)
        nll = sum(torch.nn.functional.cross_entropy(xf[c:c + 2048][: L - 1 - c] @ head.T, tgt[c:c + 2048], reduction="sum").item()
                  for c in range(0, L - 1, 2048))
        print(json.dumps({"tokens": L, "mean_next_token_nll": nll / (L - 1), "chance": float(np.log(head.shape[0]))}), flush=True)
        return

    def write(name, qrange, krows):
        d = a.out / name
        d.mkdir(parents=True, exist_ok=True)
        stats = {}
        for t, idx, rows in (("q", 0, qrange), ("k", 1, range(krows)), ("v", 2, range(krows))):
            arr = np.stack([np.stack([caps[li][hi][idx][rows.start:rows.stop].numpy() for hi in range(len(heads))])
                            for li in layers])  # (layers=batches, heads, rows, hd): Contract.tensor's order
            if not np.isfinite(arr).all():
                raise SystemExit(f"{name}/{t}: nonfinite .f16")
            arr.view(np.uint16).tofile(d / f"{t}.u16")
            stats[t + "_max_abs"] = float(np.abs(arr.astype(np.float32)).max())
        meta = {"model": str(a.model), "text": str(a.text), "text_sha256": hashlib.sha256(text.encode()).hexdigest(),
                "tokens": L, "token_ids_sha256": hashlib.sha256(np.array(ids, dtype=np.int32).tobytes()).hexdigest(),
                "layers_as_batches": layers, "q_heads_as_heads": heads, "kv_head_of": [hh // (H // KVH) for hh in heads],
                "sq": qrange.stop - qrange.start, "sk": krows, "q_rows": [qrange.start, qrange.stop], **stats}
        (d / "capture.json").write_text(json.dumps(meta, indent=1))
        print(json.dumps(meta), flush=True)

    for P in [int(x) for x in a.prefixes.split(",")]:
        write(f"mistral-L{P}", range(0, P), P)
    write(f"mistral-q1000-L{L}", range(L - 1000, L), L)


if __name__ == "__main__":
    main()
