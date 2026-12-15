.visible .entry ENTRY(PARAM_PAIR, .param .u64 .ptr .global .align 8 out)
.reqntid 32
{
    LOCAL_PAIR
    .reg .pred leader;
    .reg .b32 tid, rank, peer, tag, word, typed, generic_word, shared_raw;
    .reg .b64 record, offset, raw, generic_addr, back, extra, own_generic;

    mov.u32 tid, %tid.x;
    mov.u32 rank, %cluster_ctarank;
    setp.eq.u32 leader, tid, 0;
    @!leader bra shared_ready;
    shl.b32 tag, rank, 8;
    add.u32 word, tag, 0x1101;
    st.shared::cta.b32 [shared_alpha], word;
    add.u32 word, tag, 0x1102;
    st.shared::cta.b32 [shared_beta], word;
    add.u32 word, tag, 0x1103;
    st.shared::cta.b32 [shared_tail], word;
shared_ready:
    barrier.cluster.arrive.aligned;
    barrier.cluster.wait.aligned;
    @!leader bra reads_done;

    ld.param.u64 record, [out];
    cvta.to.global.u64 record, record;
    mul.wide.u32 offset, rank, 440;
    add.u64 record, record, offset;
    mov.u64 extra, 0;

    MEASURE_SHARED(shared_alpha)
    mov.u64 own_generic, generic_addr;
    MEASURE_SHARED(shared_beta)
    MEASURE_SHARED(shared_tail)

    xor.b32 peer, rank, 1;
    mapa.shared::cluster.u32 shared_raw, shared_alpha, peer;
    cvt.u64.u32 raw, shared_raw;
    TO_GENERIC(shared::cluster, raw)
    FROM_GENERIC(shared::cluster)
    mapa.u64 extra, own_generic, peer;
    ld.shared::cluster.b32 generic_word, [raw];
    RECORD
    mov.u64 extra, 0;

    mov.u32 word, 0x2101;
    st.local.b32 [local_alpha], word;
    mov.u32 word, 0x2102;
    st.local.b32 [local_beta], word;
    MEASURE(local, local_alpha)
    MEASURE(local, local_beta)

    MEASURE_PARAM(param_alpha)
    MEASURE_PARAM(param_beta)
    mov.u64 extra, 0;

    MEASURE(global, global_alpha)
    MEASURE(global, global_beta)
    MEASURE(const, constant_word)

reads_done:
    barrier.cluster.arrive.aligned;
    barrier.cluster.wait.aligned;
    ret;
}
