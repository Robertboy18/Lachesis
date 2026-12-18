import Proofs.FA4.Protocol.Records
import Proofs.Kit.Flow.Port

/-! # Mbarrier and CTA barrier instructions at their evaluated operands -/

namespace Lachesis.FA4

open Lachesis.Front Lachesis.Flow

/-- A sync instruction and its record. The only register it may change is its result register, if any. -/
def SignalStep (e : Env Reg Loc) (s : State) (c : Nat) (i : Instr Reg) (ds : List Reg) (a : Act) : Prop :=
  Can e s i ∧ ∀ r s', Took e s i r s' → s'.fault = false →
    s'.pc = s.pc+1 ∧ (∀ d ∉ ds, s'.regs d = s.regs d) ∧ (∀ d ∈ ds, (s'.regs d).isSome) ∧
    Records c (some a) r

theorem signals {ℓ : KLaunch} {d : KDecoded} (hd : decodeKernelText text = .ok d) (hc : Contract ℓ d)
    (c t : Nat) (s : State) :
    let e := ℓ.env d c t
    (∀ a b, s.val e a = some (1024+b) → b % 8 = 0 → b < 240 →
      (∀ n k, s.val e n = some k → 0 < k → k < 2^20 → SignalStep e s c (.mbInit a n) [] (.init b k)) ∧
      (∀ z n tx u, s.val e n = some 1 → s.val e tx = some u → u < 2^32 →
        SignalStep e s c (.arrive (.strong (.relaxed,.release) .cta) (.sp .shared) z a n tx) [z] (.arrive b 1 u)) ∧
      (∀ z q hint p, s.val e q = some p → p < 2 → (hint.mapM (s.val e)).isSome →
        SignalStep e s c (.waitLoop .acquire .cta z a .parity q [] z false hint) [z] (.wait b p)) ∧
      SignalStep e s c (.commit a none) [] (.commit b)) ∧
    (∀ b n id k w, s.val e b = some id → id < 16 → s.val e n = some k → k < 2^32 →
      k % 32 = 0 → (k = 0 → w = true) → e.peers = 32 →
        SignalStep e s c (.bar b n (if w then .sync else .arrive)) [] (.bar id k w)) := by
  intro e
  constructor
  · intro a b ha hal hb
    have hshared : e.bytes (.sp .shared) 8 8 (1024+b) = some (mbFp c b) :=
      shared_bytes hd hc (.inl rfl) c t (by omega) (by omega) (by decide) hal
    have hcluster : e.bytes .cluster 8 8 (1024+b) = some (mbFp c b) :=
      shared_bytes hd hc (.inr rfl) c t (by omega) (by omega) (by decide) hal
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro n k hn hk hk'
      let count : MbCount := ⟨k, hk, hk'⟩
      have hcount : mbCount (k % 2^32) = some count := by
        rw [Nat.mod_eq_of_lt (show k < 2^32 by omega)]
        simp [-Nat.reducePow, mbCount, count, hk, hk']
      have hstep : Instr.step e s (.mbInit a n) () =
          some (⟨[[.acc ⟨mbFp c b, .fresh count⟩]], []⟩, s.adv) := by
        simp [-Nat.reducePow, Instr.step, Option.bind_eq_bind, Option.pure_def, ha, hn, hshared, hcount]
      refine ⟨⟨(), _, _, hstep⟩, ?_⟩
      rintro r s' ⟨⟨⟩, hs⟩ _
      rw [hstep] at hs
      rcases Option.some.inj hs with ⟨rfl, rfl⟩
      exact ⟨rfl, fun _ _ => rfl, by simp, ⟨count, rfl, rfl⟩⟩
    · intro z n tx u hn htx hu
      have hstep (v : Val) (x : Nat) :
          Instr.step e s (.arrive (.strong (.relaxed,.release) .cta) (.sp .shared) z a n tx) (v,x) =
            some (⟨[[.acc ⟨mbFp c b, .rmw (.strong (.relaxed,.release) .cta) (.mb 1 u) (some .ret) v⟩]], []⟩,
              (s.set z (Phase.state v x)).adv) := by
        simp only [Instr.step, Option.bind_eq_bind, Option.pure_def, Option.bind_some, ha, hn, htx,
          hshared, Nat.mod_eq_of_lt hu]
        rfl
      refine ⟨⟨(.num 0, 0), _, _, hstep (.num 0) 0⟩, ?_⟩
      rintro r s' ⟨⟨v, x⟩, hs⟩ _
      rw [hstep] at hs
      rcases Option.some.inj hs with ⟨rfl, rfl⟩
      exact ⟨rfl, fun _ hm => ite_eq_right (by simpa using hm), by simp [TState.adv, TState.set], ⟨v, rfl⟩⟩
    · intro z q hint p hq hp hhint
      obtain ⟨delay, hdelay⟩ := Option.isSome_iff_exists.mp hhint
      have hparity : Phase.parity.odd p = (p == 1) := by
        rw [Phase.odd, Nat.mod_eq_of_lt hp]
      have hstep (v w : Val) :
          Instr.step e s (.waitLoop .acquire .cta z a .parity q [] z false hint) (v,w) =
            some (⟨[[.acc ⟨mbFp c b, .read (.strong .relaxed .cta) (.test (.parity (p == 1))) v⟩],
              [.acc ⟨mbFp c b, .read (.strong .acquire .cta) (.wait (.parity (p == 1))) w⟩]], []⟩,
              (s.set z 1).adv) := by
        simp only [Instr.step, Option.bind_eq_bind, Option.pure_def, Option.bind_some,
          ha, hshared, hdelay, hq, hparity]
        simp [iter, Exits, runBody, Guard.eval, TState.val, TState.set]
      refine ⟨⟨(.num 0, .num 0), _, _, hstep (.num 0) (.num 0)⟩, ?_⟩
      rintro r s' ⟨⟨v, w⟩, hs⟩ _
      rw [hstep] at hs
      rcases Option.some.inj hs with ⟨rfl, rfl⟩
      exact ⟨rfl, fun _ hm => ite_eq_right (by simpa using hm), by simp [TState.adv, TState.set], ⟨v, w, rfl⟩⟩
    · have hstep (v : Val) : Instr.step e s (.commit a none) [v] =
          some (⟨[[.issue .commit]], [[.signal (mbFp c b) (.mb 1 0) v]]⟩, s.adv) := by
        simp [Instr.step, Option.bind_eq_bind, Option.pure_def, ha, Env.dests_none, hcluster]
      refine ⟨⟨[.num 0], _, _, hstep (.num 0)⟩, ?_⟩
      rintro r s' ⟨ws, hs⟩ _
      have hl : ws.length = 1 := by
        simp only [Instr.step, Option.bind_eq_bind, Option.pure_def, ha, Option.bind_some, Option.mapM_none,
          Env.dests_none, List.length_cons, List.length_nil, Nat.zero_add] at hs
        obtain ⟨_, hg, _⟩ := Option.bind_eq_some_iff.mp hs
        exact (Option.guard_eq_some' _).mp hg
      obtain ⟨v, rfl⟩ := List.length_eq_one_iff.mp hl
      rw [hstep] at hs
      rcases Option.some.inj hs with ⟨rfl, rfl⟩
      exact ⟨rfl, fun _ _ => rfl, by simp, ⟨v, rfl⟩⟩
  · intro b n id k w hb hid hn hk hal hw hpeers
    let bid : BarId := ⟨id, hid⟩
    have hbid : s.barId e b = some bid := by
      simp [-Nat.reducePow, TState.barId, Option.bind_eq_bind, hb,
        Nat.mod_eq_of_lt (show id < 2^32 by omega), bid, hid]
    have hcta : e.ctaSize = 512 := by
      change 32 * ((ℓ.nthreads + 31) / 32) = 512
      rw [hc.threads hd]
    have hcount : e.barCount k w = some (if k = 0 then 512 else k) := by
      by_cases he : k = 0 <;> simp [Env.barCount, he, hw, hcta, hal]
    have hweight : weight e = 1 := by simp [weight, hpeers]
    have hstep (mt : Meet) (u v : Val) : Instr.step e s (.bar b n (if w then .sync else .arrive)) (mt,u,v) =
        meetStep e s (.bar b n (if w then .sync else .arrive)) id false mt
          (barEvs (.bar c bid) (k, none) 0 (if k = 0 then 512 else k) 1 w u v) (some s) (ArgOk id mt.1) := by
      cases w <;> simp [-Nat.reducePow, Instr.step, Option.bind_eq_bind, hbid, hn, Nat.mod_eq_of_lt hk, hcount, hweight,
        bid] <;> rfl
    constructor
    · let mt : Meet := (fun _ => none, .num 0, .num 0)
      have hs : (Instr.step e s (.bar b n (if w then .sync else .arrive)) (mt, .num 0, .num 0)).isSome := by
        rw [hstep]
        simp [meetStep, Instr.mask, TState.val, full, MeetOk, ArgOk, Offers.all, mt,
          Option.bind_eq_bind, Option.pure_def]
      obtain ⟨⟨r, s'⟩, hs⟩ := Option.isSome_iff_exists.mp hs
      exact ⟨(mt, .num 0, .num 0), r, s', hs⟩
    · rintro r s' ⟨⟨mt, u, v⟩, hs⟩ hf
      rw [hstep] at hs
      rcases meetStep_cases hs with ⟨-, rfl, rfl⟩ | ⟨-, -, rfl⟩
      · have hm : e.meet s.meets = .meet c (t / 32) s.meets := rfl
        unfold syncEvs
        refine ⟨rfl, fun _ _ => rfl, by simp, bid, _, _, u, v, rfl, rfl, ?_, ?_⟩ <;>
          simp [OtherEv, OtherAccess, OffWord, meetEv, hm]
      · cases hf

end Lachesis.FA4
