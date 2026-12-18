import Model.Event
import Mathlib.Logic.Relation

/-!
# The memory model

An execution (`Exec`) is a single structure: the events of one run, with reads-from, coherence and the Fence-SC order
as fields. Program order, synchronization, causality and time are definitions over it, and identities are types
(`Ids`), as in TensorLean's `PTXGraph`. Definitions read what an access does through one lookup (`acc?`), whoever
performs it; a few, such as `IsNc` and `IsSignal`, match the event itself.

**Causality** is PTX's causality order over base causality (`BaseCause`): the transitive closure of program order,
synchronization and pipelined pairs. Program order leaves out the pairs PTX leaves unordered for `tcgen05`
(`CausalPo`). `tcgen05` needs no synchronization of its own: its fences carry its operations to and from ordinary
synchronization, and a `tcgen05.commit`'s arrive-on is a release. Proxy preservation (`ProxyPreserved`) is PTX's
first two clauses, and a path that crosses from one proxy to another needs a proxy fence on it (`Cross`).

**Memory is bytes.** PTX's unit of storage is the byte (S:6815), and a memory instruction acts on every byte of its
location, the range from its address to its data type's size (S:6819–6830). So a location (`Ids.Loc`) is one byte,
and an access's footprint (`Exec.fp`) is the bytes it covers, least significant first (D-LE). Reads-from is per byte
(S:7389–7390). Single-copy atomicity (`SingleCopy`, S:7419–7427) keeps a read atomic with a write from mixing that
write's bytes with older ones. Coherence (`co`, S:7373–7377) orders overlapping writes; D-TOT makes it total on them.
Objects such as mbarriers are locations too, so reads-from and coherence order their steps.

**Judgments.** An execution is `Admitted` when it is well formed, answers each blocking access and satisfies PTX's
axioms and `Time`, which forbids cycles of waiting (`Before`). It is `Faulty` when something it does goes wrong
(`Wrong`: a race, a read of leftover contents, an undefined access, among others) or an obligation at its end is unmet
(a remote access outside its CTA's lifetime, Tensor Memory left allocated). `HangAt` states where an execution can
stop for good with a thread not ended.

Departure from PTX (premise, looser): D-LE. Bytes are little-endian: a value's `i`th byte holds its bits `8i … 8i+7`
(`Val.part`) and lies at the access's address plus `i` (`Env.bytes`). So a read of part of a wider write returns the
bits of that significance. PTX: S:6815–6830 (bytes, addresses and locations, with no byte order). Basis: the GPUs are
little-endian (T1155).
-/

namespace Lachesis

set_option linter.unusedSectionVars false

/-- The event with its references to events renamed. -/
def Event.mapE {I : Ids} {E E' : Type} (f : E → E') : Event I E → Event I E'
  | .init l v => .init l v
  | .own t r k e => .own t r k e
  | .unit i a => .unit (f i) ⟨a.fp, a.op.mapR f⟩

/-! ## The execution -/

/-- An execution: its events, each thread's run as an order on its records, reads-from per byte, coherence, the
Fence-SC order, and the launch: each thread's CTA, each CTA's cluster, each location's space and home CTA, and what
each `try_cancel` response says. -/
structure Exec (I : Ids) (E : Type) where
  ev : E → Event I E
  /-- A thread's run: `ro r r'` when record `r` comes before record `r'`. -/
  ro : I.Rec → I.Rec → Prop
  /-- `rf w l r`: `r` returns byte `l` from `w` (S:7389–7390). -/
  rf : E → I.Loc → E → Prop
  /-- `co a b`: write `a` precedes overlapping write `b` in coherence order (S:7373–7377). -/
  co : E → E → Prop
  /-- `sc a b`: `fence.sc` `a` precedes `fence.sc` `b` in the Fence-SC order, "determined at runtime" (S:7261–7262). -/
  sc : E → E → Prop
  /-- Each thread's CTA and each CTA's cluster. -/
  cta : I.Th → I.Cta
  clu : I.Cta → I.Clu
  space : I.Loc → Space
  /-- The CTA whose shared memory holds a location. -/
  home : I.Loc → I.Cta
  /-- What a `try_cancel`'s response says (`Prog.answer`): `none`, no response of this launch; `some none`, the request
  failed; `some (some c)`, it cancelled cluster `c`. -/
  answer : Nat → Option (Option I.Clu)

namespace Exec

variable {I : Ids} {E : Type} (G : Exec I E)

/-! ## Events

Objects are locations. An mbarrier is its bytes (`Env.mbar`); a CTA barrier's word, a cluster barrier round's word, a
warp collective's instance and a Tensor Memory cell are one location each. The front end's loads, stores and atomics
name variables' bytes, never one of these words. An object's state is not a number: its bytes carry no byte value, and
a read of any of them returns the state (`Returns`). Only `Returns` and `Invalid` ask whether a written value is an
object's state (`Val.obj`). A rendezvous, a barrier's or a warp collective's, is a word its participants' arrivals
count and its returns wait on. Arrivals are read-modify-writes in coherence order (`Atomicity`), a return is a blocking
read that answers true (`WaitsSatisfied`), and a hang is a wait whose condition fails on the last count (`HangAt`).
There is no separate rendezvous relation.

A Tensor Memory access (`tcgen05.ld`, `st`, `cp`, `mma`) is its thread's unit work: a `ld` or `st` is one access per
register's cell, a `cp` or `mma` one access per operand over its cells. Each CTA's Tensor Memory allocator is one
location (`Env.alloc`) whose state is an object's (`TmemState`: each allocation's units and the bound on the next).
`tcgen05.alloc` makes a blocking read-modify-write of each allocator in the operation. They wait together for room
at one base and take units the thread step chooses among the common free size-aligned ranges (D-TA). `dealloc` and `relinquish_alloc_permit` are read-modify-writes too. The
allocator's state is no data and its operations are weak, so they order no memory; in program order they are ordinary
events (`tcgen05`, D-TW). A grant and a free are also accesses of the cells they cover (`Step.tcStep`, `Env.span`): a
cell no allocation holds is an object's state (`Val.unheld`), a grant leaves leftover contents, and a free leaves the
cells unheld. So the general rules decide the allocator's consequences: a Tensor Memory access of an unheld cell is
`Invalid`, a read of a fresh grant is `ReadsLeftover`, a grant or free that no order separates from a data access of
its cells is a `Race`, an allocator operation PTX leaves undefined is `Invalid` (`Upd.eval`), and memory held at the end
is a `Leak`. Grants and frees of one footprint are atomic with each other (`AtomicWith`).
-/

/-- The access an event performs, a thread's or an asynchronous unit's; its bytes are `fp`. -/
def acc? (e : E) : Option (Σ p, Op E p) := match G.ev e with
  | .own _ _ _ (.acc a) => some ⟨.thread, a.op.mapR Empty.elim⟩
  | .unit _ a => some ⟨.unit, a.op⟩
  | _ => none

/-- The footprint: an access's bytes, least significant first; a meeting's instance; an initial value's location. -/
def fp (e : E) : List I.Loc := match G.ev e with
  | .init l _ => [l]
  | .own _ _ _ x => x.fp
  | .unit _ a => a.fp

/-- `e`'s footprint holds location `l`. -/
def In (e : E) (l : I.Loc) : Prop := l ∈ G.fp e
/-- Two events overlap: their footprints share a location (S:6836–6837). -/
def Overlap (a b : E) : Prop := ∃ l, G.In a l ∧ G.In b l
/-- Two events overlap completely: their footprints hold the same locations (S:6837–6838). -/
def SameFp (a b : E) : Prop := ∀ l, G.In a l ↔ G.In b l

def Reads (e : E) : Prop := (G.acc? e).any (·.2.reads)

/-- A write: an initial value (S:6873–6876) or an access that writes. -/
def Writes (e : E) : Prop := match G.ev e with
  | .init .. => True
  | _ => (G.acc? e).any (·.2.writes)

def IsMemOp (e : E) : Prop := G.Reads e ∨ G.Writes e
def IsInit (e : E) : Prop := ∃ l v, G.ev e = .init l v
def IsThread (e : E) : Prop := ∃ t r k x, G.ev e = .own t r k x

/-- An `ld.global.nc` read. PTX says "The memory consistency model does not apply" to it (S:6801–6803). It reads
from writes as every read does (`WF`), and `CohCause` skips it; `ScPerLoc`, `Time` and program order treat it as any
read. -/
def IsNc (e : E) : Prop := ∃ t r k fp v, G.ev e = .own t r k (.acc ⟨fp, .nc v⟩)

/-- The issue that started the unit performing `e`. -/
def issueOf (e : E) : Option E := match G.ev e with
  | .unit i _ => some i
  | _ => none

/-- What issuing event `i` started. -/
def asyncOp (i : E) : Option AsyncOp := match G.ev i with
  | .own _ _ _ (.issue c) => some c
  | _ => none

/-- The thread on whose behalf `e` acts: its own, or its unit's issuer's. -/
def thOf (e : E) : Option I.Th := match G.ev e with
  | .own t .. => some t
  | .unit i _ => match G.ev i with
    | .own t .. => some t
    | _ => none
  | .init .. => none

/-- The CTA where an event is performed. A unit's access to shared memory is performed in the CTA whose shared memory
holds its bytes (`home` of its first shared byte). Any other event is performed in its thread's CTA; a unit's access
to global or Tensor Memory, in its issuer's. An initial value is performed in its location's home. Reading the first
shared byte suffices by a premise of the front end: an access's shared bytes lie in one CTA's shared memory, since each
byte is placed in the CTA its address names (`Vars.locateIn`), and one access could reach two CTAs only if a CTA's
variables filled its whole 2^24-byte part of the window (`ctaSharedWindow`).

A unit's access has no executing thread. A completion's signal "is triggered by the system on the mbarrier object"
(S:45132–45134; the complete-tx likewise, S:21326–21328), and a copy's bytes land in the memory its destination names.
Yet the scope rule names "the thread executing the other operation" (S:7103–7104), and proxy preservation an access
"performed ... by the same thread block" (S:7350–7351). Where the text is this thin, the model reads such an access
liberally, as performed in the CTA whose shared memory it reaches. So a wait on an mbarrier, always its own CTA's
(S:29863–29875), covers the signal at any scope. Once the phase completes, "all threads participating in that mbarrier
object can access the result of the asynchronous operations" (S:20688–20691), the waiting CTA's own asynchronous reads
of the bytes included (`ProxyPreserved`). Global memory has no CTA, so an access there stays its issuer's.

A signal carries its unit's own accesses or the work it reports (`CarriedBy`), never its issuer's earlier instructions
(S:7240–7244), which reach no signal in base causality. The CTA a unit acts for, which lifetimes read, is
`originCta`. A unit's read, write or copy is never strong (`strong`); a bulk reduction's strong read-modify-writes are
global, so they stay their issuer's, as does a `red.async`'s `.release` one, while its `.relaxed.cluster` one, at
cluster scope, has the same cluster wherever it is performed. Of a unit's shared-memory events, only its signal's
place matters to moral strength.

On the B300 the records agree with this reading. A peer's bulk copy read after the receiver's `.acquire.cta` or default
wait loop was never stale, where a read after the issue alone was stale in nearly every tile (T1475). Paired MMAs and
`tcgen05.ld`s after a default wait on a peer's multicast copy or commit saw no stale cell (T649, T947), and a
`tcgen05.commit.cta_group::1` routed to a peer CTA's barrier was seen by an `.acquire.cta` wait there (T1479, D-CR).

Departure from PTX (looser): D-PLACE. A peer CTA's bulk copy into this CTA's shared memory counts as performed by this
CTA, as does a paired MMA's read of this CTA's bytes issued in its peer. Proxy preservation's same-block clause
(S:7350–7351) then orders the copy after this CTA's own asynchronous read of the same bytes, or the paired read, that
base causality orders before it (`ProxyPreserved`). PTX states this order for a read after a
write (S:20688–20691), not for a write after a read: if "the same thread block" means the issuing CTA, the two
accesses race (S:7116–7119). Global and Tensor Memory accesses stay with the issuing CTA. PTX: S:7350–7351. Basis:
hardware. On the B300 and the H200, a peer's bulk copy that overwrote bytes this CTA's bulk store had read, after
`cp.async.bulk.wait_group.read 0` and a cluster-scope release the peer acquired, with no proxy fence between, never
reached the stored data (0 of 24,576 and 0 of 23,040 trials, T5015). With `.read 1`, which waits for no group there,
it reached the stored data in every trial. On the B300, after a paired MMA's multicast commit was waited for, a
multicast bulk refill by a CTA outside the pair (T1032) and the odd CTA's own bulk refill (T676) never reached the
operand the MMAs read, where refills started at the MMAs' issue did. Tests:
`litmus/async/bulk-store-read-0-handback-dsmem-overwrite-not-in-copy`,
`litmus/async/bulk-store-read-1-handback-dsmem-overwrite-reaches`. -/
def ctaOf (e : E) : I.Cta := match G.ev e, G.thOf e with
  | .unit _ a, some t => ((a.fp.find? (G.space · = .shared)).map G.home).getD (G.cta t)
  | _, some t => G.cta t
  | .init l _, none => G.home l
  | _, none => default

def cluOf (e : E) : I.Clu := G.clu (G.ctaOf e)

/-- The value an event read (`num 0` where it reads nothing). -/
def rv (e : E) : Val := ((G.acc? e).bind (·.2.rv?)).getD (.num 0)

/-- The scope of a strong operation or of a fence of the release and acquire patterns; `none` for every other event.
An access's scope is its strength's, and a completion's signal has cluster scope (S:21326–21328, S:29490–29491, D-CR).
`fence.mbarrier_init` is a release fence at cluster scope (S:26988). -/
def scope? (e : E) : Option Scope := match G.ev e with
  | .own _ _ _ (.fence (.thread _ s)) => some s
  | .own _ _ _ (.fence .mbarInit) => some .cluster
  | _ => (G.acc? e).bind (·.2.scope?)

/-- The scope of a strong operation or a fence (`scope?`). A weak event gets `.cta`, which no rule reads. -/
def scope (e : E) : Scope := (G.scope? e).getD .cta

/-- A strong operation or a fence of the release and acquire patterns (`scope?`). -/
def strong (e : E) : Bool := (G.scope? e).isSome

/-- An event with release semantics, which can head a release pattern (S:7147–7170): a release access; a release,
acquire-release or `fence.sc` memory fence (S:6937); `fence.mbarrier_init`; or a completion's signal, either a
`complete_tx`, which releases at cluster scope (S:21326–21328), or an arrive-on (D-CR).

Departure from PTX (looser): D-CR. The arrive-on a completion signals is a release at cluster scope (`scope`). So an
acquiring wait that reads it synchronizes with it, and through the completion (`CarriedBy`, only as a path's first
step) it carries the work the unit tracks. It does not carry the issuer's earlier instructions (S:7240–7244): those
reach the waiter only through a release pattern before the issue, a release fence followed by the signal, and never
through a `cp.async.mbarrier.arrive`'s signal (`RelPattern`, S:7162–7165). PTX gives a `tcgen05.commit`'s arrive-on
only its scope (S:45145–45148) and a `cp.async.mbarrier.arrive`'s neither (S:29751–29756), where an `mbarrier.arrive`
releases by default (S:29488–29491). PTX: S:45145–45148, S:29751–29756. Basis: hardware, provisional: one B300, with
ptxas 12.9 and 13.3. A reader that acquired the commit's barrier directly, through a release-acquire relay, or through
a commit routed to a peer CTA's barrier, at cluster scope or with an `.acquire.cta` wait there, never read the tracked
MMA's write stale (T1463, T1479). The commit arrives at or after the MMA's completion, so these zeros may reflect delay
rather than order. The records also show what the arrive-on does not carry: an empty routed commit did not publish its
issuer's earlier stores (T1463), and with `tcgen05.fence::after_thread_sync` before the commit it neither published
the issuer's weak or `.relaxed.gpu` stores nor ordered its `.relaxed.gpu` loads before the waiter's later store
(T1548), as a release composed with the fence's order (S:41264–41265) would (`BaseCause`). For
`cp.async.mbarrier.arrive`, an acquiring wait's true answer is PTX's own order on the copies the CTA's participating
threads requested before it (S:29963–29965), so the departure there is the cluster scope alone. Open: the records test
commits only.

Departure from PTX (choice, looser): D-SC. `fence.sc`, and `membar`, which the front end reads as it (`Front.membar`),
is both a release and an acquire fence of the patterns, here and in `acq`. The patterns name "a release or
acquire-release memory fence" (S:7157–7160) and "an acquire memory fence" (S:7184–7186), and Table 20 lists `fence.sc`
beside `fence.acq_rel` (S:6937), but PTX never says whether `fence.sc`, the stronger fence (S:27036–27044,
S:7651–7660), is one. PTX: S:7157–7160, S:7184–7186, S:6937. Basis: the PTX Writers Guide to Interoperability, which
PTX names (S:1605–1607), gives the atomics ABI
(docs.nvidia.com/cuda/ptx-writers-guide-to-interoperability/atomic-abi.html). It maps C++'s `seq_cst` fence, itself a
release and an acquire fence, to `fence.sc`, and a `seq_cst` store to `fence.sc; st.relaxed`, and calls the mapping
proven correct. That needs `fence.sc` to head both patterns. No hardware record tests either half. Tests:
`litmus/fences/lone-fence-sc-gpu-release-pattern-mp-clean` (the release half: the model forbids the stale load, which
the narrow reading admits) and `litmus/fences/lone-fence-sc-with-release-store-races` (the acquire half: the model
finds no fault, where on the narrow reading the two weak accesses race). -/
def rel (e : E) : Bool := match G.ev e with
  | .own _ _ _ (.fence (.thread o _)) => o != .acquire
  | .own _ _ _ (.fence .mbarInit) => true
  | _ => (G.acc? e).any (·.2.rel)

/-- An event with acquire semantics, which can end an acquire pattern (S:7174–7202): an acquire access, or an
acquire, acquire-release or `fence.sc` memory fence (S:6937; `fence.sc` by D-SC, at `rel`). -/
def acq (e : E) : Bool := match G.ev e with
  | .own _ _ _ (.fence (.thread o _)) => o != .release
  | _ => (G.acc? e).any (·.2.acq)

/-- An mbarrier query (`Op.query`) that does not acquire: a `.relaxed` one, or one no retry loop consumes, which
D-Q1 makes relaxed. It orders nothing: it heads no acquire pattern (D-RQ, at `HeadsAcquire`) and carries no
observation (D-COBS, at `Cause`). -/
def relaxedQuery (e : E) : Bool := (G.acc? e).any (·.2.query) && !G.acq e

/-- A fence of the release and acquire patterns (S:7147–7198): a thread fence or `fence.mbarrier_init`. -/
def IsMemFence (e : E) : Prop := ∃ t r k, G.ev e = .own t r k (.fence .mbarInit) ∨ ∃ o s, G.ev e = .own t r k (.fence (.thread o s))

/-- A `fence.sc`, which the Fence-SC order relates (S:7261–7262). -/
def ScFence (e : E) : Prop := ∃ t r k s, G.ev e = .own t r k (.fence (.thread .sc s))

/-- A step of an object's one history (`Op.obj`). -/
def obj (e : E) : Bool := (G.acc? e).any (·.2.obj)

/-- A blocking access (`Op.blocks`). -/
def blocks (e : E) : Bool := (G.acc? e).any (·.2.blocks)

/-- The operand a unit's read feeds (`Op.operand?`). -/
def operand? (e : E) : Option AsyncOperand := (G.acc? e).bind (·.2.operand?)

/-- `u` is the work of the unit issue `i` started, and `i` issued `c`. -/
def Issued (u i : E) (c : AsyncOp) : Prop := G.issueOf u = some i ∧ G.asyncOp i = some c

/-- A unit's body access: what it does to memory, not to an object (a read feeding an operand, a write, a copy, a bulk
reduction's update of an element). -/
def IsBodyAccess (e : E) : Prop := ∃ i a, G.ev e = .unit i a ∧ a.op.obj = false

/-- A unit's completion signal: its update of an object. -/
def IsSignal (e : E) : Prop := ∃ i a, G.ev e = .unit i a ∧ a.op.obj

/-- Two events of one unit: the work of one issue at one destination, so a multicast has one unit per destination.
Where each event is performed is `ctaOf`'s: a copy's source read at its issuer, its write and signal where they land. -/
def SameUnit (a b : E) : Prop := ∃ i, G.issueOf a = some i ∧ G.issueOf b = some i

/-- An event's proxy. A body access of an asynchronous-proxy operation is in the asynchronous proxy unless it
touches Tensor Memory; every other event is generic (S:7056–7066). An mbarrier signal reaches its object through the
generic proxy (S:45135). PTX names the asynchronous proxy for a `tcgen05.mma`'s and a `tcgen05.cp`'s shared-memory
accesses (S:41415–41416), not for their Tensor Memory accesses, and memory operations use the generic method "unless
otherwise specified" (S:7055–7057). So a Tensor Memory access shares one proxy with the allocator's grants and frees,
which are accesses of the cells too (`Step.tcStep`). -/
def proxy (e : E) : Proxy := match G.ev e with
  | .unit i a =>
    if !a.op.obj && ((G.asyncOp i).map AsyncOp.asyncProxy).getD false && a.fp.all (G.space · != .tmem) then .async else .generic
  | _ => .generic

/-- The value a write writes: its number, a fresh object, its update of what it read, or what its source read. Where
the update is undefined, it is what the write read, and the access is `Invalid`. -/
def wv (w : E) : Val := match G.ev w, G.acc? w with
  | .init _ v, _ => v
  | _, some ⟨_, .write _ n⟩ => .num n
  | _, some ⟨_, .fresh c⟩ => .mbar (MbState.fresh c.1)
  | _, some ⟨_, .rmw _ u _ v⟩ => (u.eval v).getD v
  | _, some ⟨_, .copy s⟩ => G.rv s
  | _, _ => .num 0

/-- `v` is a value that a read of footprint `fp` can return when it reads each location `l` from a write `w` with
`src w l` (S:7389–7390).
* If it reads an object's state, it returns one such state. The state has no bytes, and only the object's operations
  are defined on it (S:28749–28750), so any other access that reads it is undefined (`Invalid`).
* Otherwise it returns a number below 2 to the footprint's total width. A location holds `Space.bits` bits: a byte 8,
  memory being a sequence of bytes (S:6815–6817); a Tensor Memory cell 32 (S:38618–38619), since a Tensor Memory
  address names a 32-bit cell, not bytes (S:38617–38640). Each slice (`Val.part`) it reads from a number is that
  number's slice, placed at the location's own significance in the read. So an MMA's operand may read a copy's bytes at
  another significance, or one byte twice (`Env.mmaReads`).

Slice `i` lies at bit `w·i` for the slice width `w`. This agrees with the total width because every footprint the
front end and the steps build has one slice width: all bytes or all Tensor Memory cells, an MMA reading each operand
separately (`Env.mmaReads`). Leftover contents are some number (S:4177–4179; T651 saw an unwritten shared load return
a leftover word) and give no slice, so a location read from them may hold any slice. A read of them returns a number,
never an object's state, and is a fault (`ReadsLeftover`). -/
def Returns (src : E → I.Loc → Prop) (fp : List I.Loc) (v : Val) : Prop :=
  ((∃ w l, src w l ∧ (G.wv w).obj) → ∃ w l, src w l ∧ (G.wv w).obj ∧ v = G.wv w) ∧
  ((∀ w l, src w l → (G.wv w).obj = false) →
    (∃ n, v = .num n ∧ n < 2 ^ (fp.map fun l => (G.space l).bits).sum) ∧
    (∀ w l i j x, src w l → fp[i]? = some l → (G.fp w)[j]? = some l →
      (G.wv w).part (G.space l).bits j = some x → v.part (G.space l).bits i = some x))

/-- Program order (S:7219–7223): a thread's events in the order of their records, within one record by stage. -/
def po (a b : E) : Prop :=
  ∃ t r r' k k' x y, G.ev a = .own t r k x ∧ G.ev b = .own t r' k' y ∧ (G.ro r r' ∨ (r = r' ∧ k < k'))

/-! ## Scope, moral strength, observation -/

/-- "a scope that includes the thread executing the other operation" (S:7101–7103), at the places where the events
are performed (`ctaOf`). -/
def ScopeIncludes (s : Scope) (a b : E) : Prop := match s with
  | .cta => G.ctaOf a = G.ctaOf b
  | .cluster => G.cluOf a = G.cluOf b
  | .gpu => True

def SameThread (a b : E) : Prop := ∃ t r k x r' k' y, G.ev a = .own t r k x ∧ G.ev b = .own t r' k' y

/-- Morally strong (S:7099–7108). Moral strength needs complete overlap (S:7108), so two accesses that overlap
partially are never morally strong, and a data race between them is PTX's mixed-size data race (S:7124–7129), a
`Race` like any other. -/
def MorallyStrong (a b : E) : Prop :=
  (G.SameThread a b ∨ (G.strong a ∧ G.strong b ∧ G.ScopeIncludes (G.scope a) a b ∧ G.ScopeIncludes (G.scope b) b a)) ∧
    G.proxy a = G.proxy b ∧ (G.IsMemOp a → G.IsMemOp b → G.SameFp a b)

/-- Atomic with each other: morally strong, or two steps of one object's word (`Upd.obj`, `Cond.obj`), whether a
barrier's, a warp collective instance's, a CTA's Tensor Memory allocator's or an mbarrier's. PTX gives a rendezvous
word no scope: its arrivals are steps of the barrier's or the collective's single state (S:26702–26722,
S:26909–26937). Nor does it give the allocator one: its instructions take and free the CTA's columns with no `.sem` or
scope (S:41444–41455). For an mbarrier's word this is a departure.

Departure from PTX (looser): D-C1. An mbarrier word's steps are atomic with each other whatever their scopes and
places. So arrivals of mixed scopes, local or remote, on one mbarrier never race (`Race`), none is lost
(`Atomicity`), no read of the word is torn (`SingleCopy`), and a wait reads the count they leave. The steps form one
history, which an acquiring wait observes back to each step morally strong with it (`Obs`: PTX's phase rule,
S:29956–29969, and D-OBJ). `mbarrier.inval`, which ends the object, is not a step (`Upd.obj`);
`cp.async.mbarrier.arrive`'s transaction (`Upd.mbInc`) is. PTX: S:7116–7119, S:7429–7436 (a race and atomicity rest
on moral strength); S:29496–29499 (an arrive's scope). Basis: hardware. On the B300 and the H200, `.cta`- and
`.cluster`-scoped arrivals, release and relaxed, remote, local and own-window, racing with `expect_tx` and
`complete_tx` on one word never left a phase stuck, early or drifted, while control runs caught every skipped or
duplicated update (T745). Multicast `complete_tx` and `red.async` arrivals on the B300 and the H200 (T810),
`tcgen05.commit` arrivals on the B300 (T810, T826), and `cp.async.mbarrier.arrive`'s transaction racing other warps'
and peer CTAs' arrivals on the B300 (T1507) lost no count. No record races an `mbarrier.inval`. Tests:
`litmus/mbarrier/cp-async-weak-tx-vs-peer-arrive-races`, `litmus/mbarrier/inval-after-remote-cta-arrive-races`,
`litmus/mbarrier/inval-after-cp-async-weak-tx-relaxed-races`. -/
def AtomicWith (a b : E) : Prop := G.MorallyStrong a b ∨ (G.obj a ∧ G.obj b ∧ G.SameFp a b)

/-- One hop of observation order (S:7247–7257): `r` reads `w`, the two morally strong. The relay `Z` of a longer chain
is any event that reads and writes, an object's step (an mbarrier or barrier arrival) included: a reading of PTX's
"atomic operation" (S:7256). -/
def Hop (w r : E) : Prop := (∃ l, G.rf w l r) ∧ G.MorallyStrong w r

/-- Observation order: a chain of hops (S:7247–7257), or, on one object's word, an earlier step of the word's history
that is morally strong with `r`. The history is the word's reads-from through its steps, whatever their scopes and
places (`AtomicWith`, D-C1), so a word initialized again starts a new history (`mbarrier.init` reads nothing).

This is the mbarrier's own rule. An acquiring wait that observes a phase complete sees every memory access requested
before a releasing arrival "during the completed phase by the participating threads of the CTA", and the work of every
`cp.async` and `cp.async.bulk` the phase tracked (S:29956–29969; "all threads participating in that mbarrier object can
access the result of the asynchronous operations", S:20688–20691), whatever the scopes of the arrivals between. The
participating threads are read liberally: every arriving thread, a remote one through `.shared::cluster` included, as
the phase counts it. The arrival's scope and the wait's still bound the rule, since they name the threads that
"directly observe" the arrival's effect or that the wait "can directly synchronize" (S:29496–29497, S:29949–29950):
the two must be morally strong. A CTA barrier's word is one history too, its arrivals releasing and its waits
acquiring at CTA scope (`Step.barEvs`, D-BAR). Off an object's word, an `AtomicWith` step is a `Hop`, so there the
second disjunct adds nothing.

Departure from PTX (choice, looser): D-OBJ. The history does not stop at a phase's end, where PTX's phase rule names
only the completed phase. A release arrival of an earlier phase reaches a wait through arrivals whose scope misses it;
so does a later phase's, when the wait reads past the phase it observes. PTX: S:29956–29961. Basis: hardware, on the
B300. A wait in phase 1 after a release arrival in phase 0 never read stale data (0 of 3,200,000 trials, where a
relaxed control was stale in every trial, T083). A wait on phase 1 that a phase-0 release reached only through a
relaxed phase-1 arrival whose scope misses the releaser never read stale data either (0 of 74 million trials, T1460),
but ptxas drains the releaser's stores before its arrive, so these zeros show compiled order, not hardware's. Open:
no record tests a later phase's release reaching a wait on an earlier one. Tests:
`litmus/mbarrier/mbarrier-phase1-acquire-after-phase0-release`,
`litmus/mbarrier/cross-phase-relaxed-relay-scope-miss-dsmem`. -/
def Obs (w r : E) : Prop :=
  Relation.TransGen G.Hop w r ∨
    Relation.TransGen (fun a b => (∃ l, G.rf a l b) ∧ G.AtomicWith a b) w r ∧ G.MorallyStrong w r

/-! ## Completion -/

def IsCommitGroup (bulk : Bool) (c : E) : Prop := ∃ t r k, G.ev c = .own t r k (.commitGroup bulk)

def NewerGroups (bulk : Bool) (c b : E) : Nat → Prop
  | 0 => True
  | k + 1 => ∃ c', G.po c c' ∧ G.po c' b ∧ G.IsCommitGroup bulk c' ∧ NewerGroups bulk c' b k

def GroupComplete (bulk : Bool) (j b : E) (k : Nat) : Prop :=
  ∃ c, G.po j c ∧ G.po c b ∧ G.IsCommitGroup bulk c ∧ (∀ c', G.po j c' → G.po c' c → ¬G.IsCommitGroup bulk c') ∧
    G.NewerGroups bulk c b k

/-- Event `b`, another instruction's completion, reports access `a`, which `j` issued as `c` (S:23070–23099,
S:42137–42141, S:45128–45135, S:7233–7239). A group wait reports the accesses of the groups it completes, its `.read`
form only the reads that feed an operand; a `tcgen05.wait::ld` or `::st` reports its thread's earlier `tcgen05.ld`s
or `tcgen05.st`s; a commit's or `cp.async.mbarrier.arrive`'s unit reports what it tracks, by its signal (`IsSignal`):
an arrive-on, or the complete-tx that the form without `.noinc` makes (D-CPTX, `Instr.cpArrive`). -/
def TrackedByArm (a j : E) (c : AsyncOp) (b : E) : Prop := match G.ev b with
  | .own _ _ _ (.asyncWait (.group bulk k)) =>
    G.po j b ∧ (if bulk then c = .bulkGroup else c = .cpAsync) ∧ G.GroupComplete bulk j b k
  | .own _ _ _ (.asyncWait (.groupRead k)) => G.po j b ∧ c = .bulkGroup ∧ G.GroupComplete true j b k ∧ (G.operand? a).isSome
  | .own _ _ _ (.asyncWait .tcLd) => G.po j b ∧ c = .tcLd
  | .own _ _ _ (.asyncWait .tcSt) => G.po j b ∧ c = .tcSt
  | .unit i s => s.op.obj ∧ G.po j i ∧
      ((G.asyncOp i = some .commit ∧ c.committed) ∨ (G.asyncOp i = some .cpArrive ∧ c = .cpAsync))
  | _ => False

def TrackedBy (a b : E) : Prop := G.IsBodyAccess a ∧ ∃ j c, G.Issued a j c ∧ G.TrackedByArm a j c b

/-- Event `s` completes access `a`: the signal of `a`'s own unit, or another instruction's completion that reports
it (`TrackedBy`) (S:7237–7244, S:21326–21328). An observed completion makes no access final: a fill's writes and a
later refill are ordered for coherence and races only by causality (`Cause`), as any two writes are. -/
def CompletedBy (a s : E) : Prop := G.IsBodyAccess a ∧ ((G.SameUnit a s ∧ G.IsSignal s) ∨ G.TrackedBy a s)

/-- PTX's pipelined pairs (S:41163–41197). Each pair is an earlier instruction's Tensor Memory operand and a later
one's, keyed by each unit's issue and access (`some o` for a read of operand `o`, `none` for a write), with the premise
PTX states of the two instructions, read off their issues (`AsyncOp.mma`, `AsyncOp.tcCp`). A kernel's `.cta_group` is
one (S:41557; `Env.pair`, `Front.kernelGroup`), so "same N" always holds. The pairs:
* an MMA's A and metadata reads (`AsyncOperand.tmem`: an A in Tensor Memory, a block-scaled MMA's scale factors)
  before a later MMA's D write or a copy's write (S:41171, S:41173), with no premise;
* an MMA's C read (`AsyncOperand.acc`) before a later MMA's D write, and an MMA's D write before a later MMA's D write
  or C read, with the same accumulator address and shape (S:41177–41181);
* a copy's write before a later MMA's A and metadata reads where the copy's address is one of theirs (S:41183,
  "same N and address"; `AsyncOp.mma`; `.4x256b`, S:41185, is not decoded);
* `tcgen05.st` before `tcgen05.ld` or `st`, and `ld` before `st` (S:41191–41195), with no premise.

An MMA's or copy's shared-memory reads (`AsyncOperand.src`) are in no pair (S:41411–41413). `pipes` has no shift
(`Front/Table.lean`'s `tcgen05.shift` entry refuses it by name, `Front.tc` the other tcgen05 subfeatures). -/
def pipes : AsyncOp × Option AsyncOperand → AsyncOp × Option AsyncOperand → Bool
  | (.mma .., some .tmem), (.mma .., none) | (.mma .., some .tmem), (.tcCp _, none)
  | (.tcSt, none), (.tcLd, some .tmem) | (.tcSt, none), (.tcSt, none) | (.tcLd, some .tmem), (.tcSt, none) => true
  | (.mma d s _, some .acc), (.mma d' s' _, none) | (.mma d s _, none), (.mma d' s' _, some .acc)
  | (.mma d s _, none), (.mma d' s' _, none) => d == d' && s == s'
  | (.tcCp d, none), (.mma _ _ as, some .tmem) => as.contains d
  | _, _ => false

/-- PTX's pipelined pairs, within one thread (D-C4): the pair orders the two operations' accesses of their Tensor
Memory operands (`pipes`) "in the same order as the instructions that issued them" (S:41166–41168). The pairs compose,
so the order reaches accesses of cells the two do not share: a copy precedes a later accumulating MMA's C read through
an MMA that reads the copy as A and one that writes that accumulator (S:41183, S:41171, S:41179).

Departure from PTX (choice, stricter): D-C4. A pair is pipelined only within one thread, its issues in program order
(`po`), where PTX pairs instructions "from the same warp" (S:41165–41168) and "The asynchronous tcgen05 instructions
that are ordered across threads in the same warp also form a tcgen05 pipeline" (S:41258–41259). PTX: S:41165–41168,
S:41258–41259. Cost: PTX's canonical pattern 3, pipelined instructions of different threads in one warp
(S:41323–41342), is not ordered. Basis: simplicity. PTX's reading would add an issue order between a warp's threads,
which the model draws nowhere else. -/
def Pipe (x y : E) : Prop :=
  G.IsBodyAccess x ∧ G.IsBodyAccess y ∧ ∃ i j a b, G.Issued x i a ∧ G.Issued y j b ∧ G.po i j ∧
    pipes (a, G.operand? x) (b, G.operand? y)

/-! ## Synchronization -/

/-- `x` heads a release pattern on write `w` (S:7147–7170). A release fence before an asynchronous operation's issue
heads one on the operation's strong write (S:7162–7165), but not on a `cp.async.mbarrier.arrive`'s signal, in either
spelling. PTX orders that arrive-on after the thread's prior `cp.async` operations, "but not to those of any other
instruction issued by the thread" (S:7237–7240, S:29751–29756). So the signal publishes only the copies it completes
(`CompletedBy`, S:29963–29965; D-CR). -/
def RelPattern (x w : E) : Prop :=
  G.Writes w ∧ G.rel x ∧
  (x = w ∨ G.strong w ∧
    (G.po x w ∧ (G.IsMemFence x ∨ G.Writes x ∧ G.SameFp x w) ∨
      G.IsMemFence x ∧ ∃ i, G.issueOf w = some i ∧ G.asyncOp i ≠ some .cpArrive ∧ G.po x i))

/-- A read that can head an acquire pattern (S:7172–7202, S:29940–29947): a read operation (`Op.readOp`) that
answers true, other than a `relaxedQuery` (D-RQ).

Departure from PTX (choice, stricter): D-RQ. A relaxed mbarrier query heads no acquire pattern, even before `tcgen05`
operations. PTX's canonical `tcgen05` patterns order work after a relaxed `try_wait` loop and an after-fence
(S:41305–41392), and its own example of an observed completion observes it with a relaxed `try_wait` (S:7188–7194).
PTX: S:41305–41392, S:7188–7194. Basis: simplicity, one acquire rule for every read a pattern rests on; hardware does
not require it. On the B300, relaxed `try_wait` and `test_wait` loops followed by the after-fence and `tcgen05`
operations never let those operations read stale data (T563, T488); only a single relaxed query outside any loop
failed to order them (T488, T481e), which D-Q1 covers. -/
def HeadsAcquire (r : E) : Prop := ∃ a ∈ G.acc? r, a.2.readOp ∧ a.2.answers ∧ ¬G.relaxedQuery r

/-- `y` ends an acquire pattern on read `r` (S:7174–7202).

Departure from PTX (choice, stricter): D-ACQ. PTX's acquire pattern through an observed completion of an asynchronous
operation's strong read, followed by an acquire fence (S:7188–7194), is not stated. A unit's read is no read operation
(`Op.readOp`): its value feeds an operand. Its only strong reads are reductions' (`cp.reduce.async.bulk`'s element
updates, `red.async`'s), which head no acquire pattern (S:7199–7202), so an arm stating the pattern could never fire.
PTX: S:7188–7194. Basis: no program the front end takes reaches the pattern, as the strong bulk copies
(`cp.async.bulk.relaxed.scope`) are refused (`Front/Async.lean`). -/
def AcqPattern (r y : E) : Prop :=
  G.HeadsAcquire r ∧ G.acq y ∧
  (r = y ∨ G.strong r ∧ G.po r y ∧ (G.IsMemFence y ∨ G.HeadsAcquire y ∧ G.SameFp y r))

/-- Synchronization (S:7265–7280): a `fence.sc` before another in the Fence-SC order (S:7270–7271), or a release
pattern whose write precedes a read of an acquire pattern in observation order (S:7278–7280). -/
def Sync (x y : E) : Prop :=
  (G.sc x y ∨ ∃ w r, G.RelPattern x w ∧ G.Obs w r ∧ G.AcqPattern r y) ∧ G.MorallyStrong x y ∧ x ≠ y

/-! ## What waits for what (time)

Execution precedence is the model's own (D-TIME, at `Time`). These definitions state what PTX's waiting instructions
wait for. Each part cites PTX's text, or the hardware records of an order PTX does not grant, or says it rests on
neither. `Time` requires that nothing waits for itself. -/

/-- An event that waited: one that blocks (`blocks`), or a thread's event that reports a completion, which it waits
for: a group wait (S:21031–21034, S:23078–23081) or a `tcgen05.wait` (S:42137–42141). The blocking events are:
* a wait loop's answering query: "Suspended thread resumes execution when the specified phase completes"
  (S:29886–29889);
* a rendezvous' wait, a barrier's (S:26712–26716, S:26910–26915) or a warp collective's (S:17324–17326,
  S:26852–26853; `Step.syncEvs`);
* an allocation's read-modify-write of its allocator, which "blocks if the requested amount of Tensor Memory is not
  available" (S:41445–41451);
* a paired allocator instruction's read of the peer's allocator (S:40995–41007, `Step.Env.peerWait`). -/
def IsWait (a : E) : Prop := G.blocks a ∨ (G.IsThread a ∧ ∃ x, G.TrackedBy x a)

/-- A thread's exit. -/
def IsExit (e : E) : Prop := ∃ t r k, G.ev e = .own t r k .exit

/-- An effect: a write, an object step, an issue or the thread's exit. A waited event that does not acquire holds
its thread's later effects (`Enables`'s first arm). No PTX text names the class. It is what a quiet wait loop holds:
the later object steps and asynchronous issues, with later writes, and the exit, which ends the thread (S:26586) and
with it the CTA's lifetime when it is the CTA's last (`InLifetime`). A later read that does not block starts no step
of `Before`, so holding it too would change only what `BaseOrBefore`'s readers see. -/
def Effect (b : E) : Prop := G.Writes b ∨ G.obj b ∨ (∃ u, G.issueOf u = some b) ∨ G.IsExit b

/-- A write that reads nothing. A weak one is what a wait loop that does not acquire leaves unheld (`Enables`'s first
arm): ptxas issues a plain global store after a `.relaxed` wait loop with a runtime trip count before the loop's exit
test (T1201). The model leaves such writes unheld in every space. -/
def WriteOnly (b : E) : Prop := G.Writes b ∧ ¬G.Reads b

/-- What waits for what, one step of execution precedence, the model's own (D-TIME, at `Time`):
1. A waited thread event holds its thread's later events. An acquiring one holds all of them: a barrier's wait, as
   "no new memory access is requested by this thread before the barrier completes" (S:26712–26716), and an acquiring
   wait loop (S:7196–7197, read for time), as compiled: in the code ptxas emits for the B300, the A100 and the
   H200, acquire loads and acquire or acq_rel read-modify-writes complete before the next instruction (T144, T279).
   Any other holds its later effects (`Effect`), except that after a read it does not hold a weak plain write
   (`WriteOnly`). For a group wait, a `tcgen05.wait` or a blocked `tcgen05.alloc` this is a reading of PTX's "wait"
   and "blocks" (`IsWait`); for a wait loop that does not acquire it is D-QL.
2. An issue precedes its operation's events, which the instruction performs (S:7226–7228).
3. An access other than a read-modify-write precedes its completion (`CompletedBy`; S:7237–7244, S:21326–21328,
   S:23083–23093; D-RC).

A rendezvous adds nothing here: its return is a blocking read of its word (`Step.syncEvs`), which returns after the
arrivals it counts (`WaitRf`, `Atomicity`).

Departure from PTX (choice, looser): D-QL. A quiet wait, a spin or retry loop's exit on its predicate when its query
does not acquire, holds the lasting effects after it. What this forbids is an order machines have not refuted, but it
also decides progress (`HangAt` reads `Enables`), which an order from hardware does not cover. PTX: S:29944–29947 (a
`.relaxed` query orders nothing). Basis: compiled code keeps such effects behind the loop for every ptxas, effect and
loop spelling, on the B300 and the H200, except a plain global store (T1201, `WriteOnly`); `tcgen05` successors were
checked on the B300 only (`hardware/index/query-loops-tcgen05.md`). This is compiled order, and hardware's own order
is untested, so the basis is provisional.

Departure from PTX (choice, stricter): D-RC. A completion does not wait in time for a read-modify-write it reports, a
bulk reduction's element, where `cp.async.bulk.wait_group` waits for "Writing to their respective destination
locations". PTX: S:23083–23093. Basis: on the B300, a peer's store, relayed with relaxed accesses after the issuer's
`wait_group 0`, took effect before the reduction (T1086). Tests:
`litmus/proxies/global-bulk-reduction-wait-relaxed-relay-peer-store-lands-first`. -/
def Enables (a b : E) : Prop :=
  (G.IsWait a ∧ G.po a b ∧ (G.acq a ∨ (G.Effect b ∧ (¬G.Reads a ∨ ¬G.WriteOnly b ∨ G.strong b)))) ∨
  G.issueOf b = some a ∨ (G.CompletedBy a b ∧ ¬(G.Reads a ∧ G.Writes a))

/-- An object step or a blocking read returns after the write it read. A blocking read waits for the value it
returns (the lines cited at `IsWait`; an mbarrier's updates in a phase precede a true wait that observes its
completion), and an object's steps form one history (`obj`). No PTX sentence states that a read returns after the
write it reads (D-TIME, at `Time`). An initial value is no event in time. -/
def WaitRf (a b : E) : Prop := (G.obj b ∨ G.blocks b) ∧ G.Reads b ∧ (∃ l, G.rf a l b) ∧ ¬G.IsInit a

/-- Execution precedence: the transitive closure of the steps above, the model's own (D-TIME, at `Time`), with D-QL
in `Enables`'s first arm. -/
def Before : E → E → Prop := Relation.TransGen fun a b => G.Enables a b ∨ G.WaitRf a b

/-! ## Causality (S:7325–7366) -/

/-- An event of a `tcgen05` instruction (S:41108–41146): the issue of `tcgen05.mma`, `.cp`, `.ld`, `.st` or `.commit`,
a `tcgen05` completion wait, or one of the two fences. Every other event is ordinary, a bulk copy's issue included. So
are the allocator's read-modify-writes, though PTX counts the allocator's instructions as synchronous `tcgen05` ones
(D-TW, at `tcStep`). -/
def tcgen05 (e : E) : Bool := match G.ev e with
  | .own _ _ _ (.issue c) => c.tcgen05
  | .own _ _ _ (.asyncWait .tcLd) | .own _ _ _ (.asyncWait .tcSt) | .own _ _ _ (.fence .tcBefore) | .own _ _ _ (.fence .tcAfter) =>
    true
  | _ => false

/-- The event starts an asynchronous `tcgen05` operation: it is the issue of `tcgen05.mma`, `.cp`, `.ld` or `.st`. PTX
counts every other `tcgen05` instruction, `.commit` included, as synchronous (S:41126–41146). -/
def startsTcgen05 (e : E) : Bool := match G.ev e with
  | .own _ _ _ (.issue c) => c.tcgen05 && c != .commit
  | _ => false

/-- `tcgen05.fence::before_thread_sync`. -/
def tcBeforeFence (e : E) : Bool := G.ev e matches .own _ _ _ (.fence .tcBefore)

/-- `tcgen05.fence::after_thread_sync`. -/
def tcAfterFence (e : E) : Bool := G.ev e matches .own _ _ _ (.fence .tcAfter)

/-- **Program order that causality counts**: a thread's event `u` before its event `v`, unless
* `u` starts an asynchronous `tcgen05` operation, which is ordered with none of its thread's later ones
  (S:41115–41116): the operation is observed only through its completion (`CompletedBy`) or a pipeline (`Pipe`); or
* the order crosses between a `tcgen05` instruction and an ordinary one other than through the fence for its
  direction: out of `tcgen05` only from the before-fence, into it only to the after-fence (S:41255–41265; D-ORD).

So ordinary instructions are ordered among themselves (S:7219–7223), and a synchronous `tcgen05` instruction, either
fence among them (S:41142), with the thread's `tcgen05` instructions (S:41120–41121). The two fences are where
`tcgen05` operations meet "execution ordering instructions" (S:41255–41258).

The before-fence orders what it takes in "before all subsequent tcgen05 and the execution ordering operations"
(S:41261–41262). So a completion wait carries the operations it reports to a later ordinary instruction, a thread
synchronization among them, only through the before-fence, as PTX's pattern has the producer "explicitly wait for the
instructions' completion before synchronizing" and fence between (S:41343–41361). PTX's sentence names the
asynchronous operations before the before-fence; the model reads it for what reaches the fence, an operation through
its completion (S:41345–41346; T831, `litmus/tcgen05/before-fence-leaves-mma-operand-reads-pending`, `allowed`).

The after-fence orders the asynchronous `tcgen05` operations after it after every prior `tcgen05` and
execution-ordering operation (S:41264–41265). What it so takes in is "prior to" a later before-fence (S:41261–41262),
as PTX's composed example relays a completed MMA through a middle thread's after-fence and before-fence ("completion
is guaranteed", S:41376–41395). It passes nothing on to a later ordinary instruction
(`litmus/tcgen05/fence-wrong-direction-producer-after-sync-2lane-bad`, `bad`).

The before-fence "implicitly performed by tcgen05.commit" (S:41314–41315) is read as its arrive-on's, which the
example puts in the place of "tcgen05.fence::before_thread_sync; mbarrier::arrive" (S:41318–41320). The arrive-on
releases what the commit tracks (`CompletedBy`, D-CR), and the commit, like the thread's other synchronous `tcgen05`
instructions, passes nothing on to its later ordinary instructions (`Tests/Passes.lean`, `ldRows`).

Departure from PTX (choice, stricter): D-ORD. Program order crosses between a thread's `tcgen05` and ordinary
instructions only through the fence for its direction. Inward, an ordinary instruction passes nothing on to a later
asynchronous `tcgen05` operation except through the after-fence, where PTX orders a thread's generic writes, then
`fence.proxy.async`, before its own MMA's or `tcgen05.cp`'s shared-memory read (S:41415–41421). Nor does it pass
anything on to a later synchronous one (a commit, a completion wait, the before-fence), where base causality's program
order would (S:7331); otherwise an ordinary write, a commit, then an MMA would pass around the after-fence. Outward, a
synchronous `tcgen05` instruction other than the before-fence, a completion wait above all, passes nothing on to a
later ordinary instruction, where program order carries what a completion reports (S:7331, S:7237–7244). With D-TW
this also leaves a thread's own completed `tcgen05.st` or `tcgen05.ld` unordered with its own `tcgen05.dealloc`
without the before-fence, which PTX orders (S:41118–41121; at `Step.tcStep`). PTX: S:41415–41421, S:7331,
S:41115–41116 (the asynchronous operations S:7228–7230 orders after their thread's prior instructions include no
`tcgen05` one), S:41255–41265. Basis: simplicity; no hardware record calls for it. A rule on the two instructions'
kinds cannot keep a thread's own fenced writes and leave out what an acquiring wait received from other threads, such
as an observed commit's MMA, an acquiring wait, then the waiter's MMA with no after-fence, an order PTX does not give
(S:41264–41265). So the rule passes neither. PTX's literal rule is the same size but grants that order, and a rule
keeping a thread's own fenced writes while refusing it needs at least one more clause. The outward half mirrors the
inward one, one fence per direction. An MMA or `tcgen05.cp` thus needs the after-fence to be ordered after its thread's
ordinary instructions: all 276 such sites in the kernels examined have it, though the upstream code lacks it at many of
them. The outward half is stricter than every record: a completed `tcgen05.ld` handed back with no before-fence was
never overtaken (0 of 4.8e10 trials, T1508). Its `bad` test reads PTX's pattern, whose example fences between the wait
and the synchronization (S:41343–41361), though S:41261–41262 names only asynchronous operations before the fence and
S:7331 gives the wait program order. Tests:
`litmus/tcgen05/fence-wrong-direction-producer-after-sync-2lane-bad` (`bad`); `unseen`:
`litmus/tcgen05/ld-wait-ld-release-acquire-cta-flag-no-before-fence-st`,
`litmus/tcgen05/ld-wait-ld-relaxed-shared-flag-no-before-fence-st`,
`litmus/tcgen05/ld-wait-ld-bar-sync-dealloc-no-tcgen05-fence`. -/
def CausalPo (u v : E) : Prop :=
  G.po u v ∧ ¬G.startsTcgen05 u ∧ (G.tcgen05 u = G.tcgen05 v ∨ G.tcBeforeFence u ∨ G.tcAfterFence v)

def IssueEdge (i a : E) : Prop := G.IsBodyAccess a ∧ G.issueOf a = some i

def IsMbarInitFence (f : E) : Prop := ∃ t r k, G.ev f = .own t r k (.fence .mbarInit)

/-- A step of base causality (S:7325–7341): program order as causality counts it, synchronization (an
`mbarrier.init`'s fence apart, `MbarInitSync`), a pipelined pair, or an issue before its unit's release write.

That last step is PTX's release pattern "a release asynchronous operation that performs a strong write on M"
(S:7167–7170), which, as every release pattern does, "makes prior operations from the current thread visible"
(S:7143–7145): the operation is "ordered after prior instructions in the same thread" (S:7229–7230), so the path
from the issuer's earlier instructions runs through the issue to the write that heads the pattern (`RelPattern`, its
`x = w` case) and on through `Sync`. Only such a write continues a path: a relaxed or weak unit access, or a signal
(no body access, `IssueEdge`), is reached only as a path's last step (`BaseCause`), as an asynchronous operation's
completion carries none of its issuer's instructions (S:7240–7244). -/
def BaseEdge (u v : E) : Prop :=
  G.CausalPo u v ∨ (G.Sync u v ∧ ¬G.IsMbarInitFence u) ∨ G.Pipe u v ∨ (G.IssueEdge u v ∧ G.rel v)

def BasePath : E → E → Prop := Relation.TransGen G.BaseEdge

/-- An `mbarrier.init`. -/
def IsMbarInit (x : E) : Prop := ∃ t r k fp c, G.ev x = .own t r k (.acc ⟨fp, .fresh c⟩)

/-- `fence.mbarrier_init`'s synchronizing effect (S:27046–27050): an `mbarrier.init` is carried to what a later
`fence.mbarrier_init` of its thread synchronizes with. As PTX's text gives it, this is only a path's first step
(`CarriedBy`). On the B300 the order holds as compiled; T1421's runs without the fence never failed either, so
hardware's own order is untested. -/
def MbarInitSync (x y : E) : Prop := G.IsMbarInit x ∧ ∃ f, G.po x f ∧ G.IsMbarInitFence f ∧ G.Sync f y

/-- What carries `x` on, so that a causality path from `x` may continue past it: a completion of `x` (`CompletedBy`,
S:7237–7244, S:21326–21328) or, for an `mbarrier.init`, what the `fence.mbarrier_init` after it synchronizes with
(`MbarInitSync`, S:27046–27050). -/
def CarriedBy (x s : E) : Prop := G.CompletedBy x s ∨ G.MbarInitSync x s

/-- `x` reaches `y` in base causality order (S:7325–7341): a base path runs from `x`, or from what carries it on, to
`y` or to the issue of the asynchronous operation `y` belongs to, which is "ordered after prior instructions in the
same thread" (S:7229–7230). The two ends are not steps a path runs through, except a release asynchronous operation's
write, which heads its own release pattern (`BaseEdge`, S:7167–7170). An asynchronous operation is ordered after
its issue's predecessors and observed through its completion, but it "does not transitively establish ordering with
respect to prior instructions from the issuing thread" (S:7240–7244). A `tcgen05` operation after
`tcgen05.fence::after_thread_sync` is ordered after what reaches the fence (S:41264–41265, `CausalPo`) the same way,
its issue a last step. Otherwise its commit's arrive-on (D-CR, at `rel`) would carry the issuer's stores and loads
before the fence, which the B300 leaves unordered (T1548;
`litmus/tcgen05/commit-to-peer-after-fence-does-not-carry-issuer-store`, `…-load`). The relation is reflexive, each
part being optional; `ProxyPreserved` requires distinct events. -/
def BaseCause (x y : E) : Prop :=
  ∃ s i, Relation.ReflGen G.CarriedBy x s ∧ Relation.ReflGen G.IssueEdge i y ∧ Relation.ReflGen G.BasePath s i

/-- `f` is a proxy fence covering `x` (S:27078–27106): each byte `x` accesses lies in the state space the fence
names, as the fence's thread sees it. "The memory ordering is limited only to operations performed on objects in the
state space specified. If no state space is specified, then the memory ordering applies on all state spaces"
(S:27100–27102). A thread's shared memory is its cluster's, "accessible to the threads of all the CTAs within a
cluster", and its `.shared::cta` window is its own CTA's (S:3279–3288). So no window of the fence's holds a shared byte
whose home CTA is in another cluster. -/
def ProxyCovers (f x : E) : Prop :=
  ∃ t r k sp, G.ev f = .own t r k (.fence (.proxy sp)) ∧ ∀ l, G.In x l →
    (G.space l = .shared → G.clu (G.home l) = G.cluOf f) ∧ match sp with
    | .generic => True
    | .sp s => G.space l = s ∧ (s = .shared → G.home l = G.ctaOf f)
    | .cluster => G.space l = .shared

def IsBulk (x : E) : Prop := ∃ i, G.issueOf x = some i ∧ (G.asyncOp i).any AsyncOp.bulk

/-- A proxy fence at `f` for the crossing from `x` to `y`, which are in different proxies: an explicit proxy fence
covering `x`'s bytes (`ProxyCovers`), or, when `x` is a bulk copy's or bulk reduction's own access, its completion `f`
(a `try_cancel` response's too: D-CLCF at `Instr.tryCancel`). A bulk completion "is followed by an implicit
generic-async proxy fence. So the result of the asynchronous operation is made visible to the generic proxy as soon as
its completion is observed" (S:20841–20843). Only the copy's own accesses cross there, as they are the result the
sentence names: a fence at the completion covering every access would order an unrelated generic write before a later
bulk read of it. A peer's generic access after a signal sent by the completion's observer is ordered too; that reading
is open, though never seen broken (T1161;
`litmus/proxies/global-bulk-reduction-wait-release-cluster-relay-no-proxy-fence`, `unseen`). A `.read` completion
(`cp.async.bulk.wait_group.read`) is `f` for the source reads it reports.

Departure from PTX (looser): D-RDF. A `.read` completion is the crossing for the source reads it reports
(`CompletedBy`), never for the writes. So a generic access that a path orders after it, such as an overwrite of the
source, needs no `fence.proxy.async`. PTX's `.read` waits only until the group's operations have completed "the reading
from their source locations" (S:23095–23100), and the implicit fence follows "the completion of a cp{.reduce}.async.bulk
operation" (S:20841–20843), whose writes may still be pending at a `.read` wait. PTX: S:20841–20843, S:23095–23100.
Basis: hardware, provisional (B300 only). In the order of CUTLASS's example 70's epilogue, the issuer's `.read` wait, a
named barrier, then a sibling warp's overwrite of the source with no proxy fence, the overwrite never reached the copy
(0 of 1,212,416 trials per build), where a spin as long as the wait let it in 6.0–7.6% of trials (T1489). The issuing
thread's own overwrite never reached the copy either, though there the zeros may reflect delay (T358). Where the
records say, ptxas compiles `.read` to the full wait's `DEPBAR` (T403, T575, T611), so no record separates a read
completion from a write completion. Open: the reading is a choice, and kernels commonly omit the fence: 35 of the 43
`.read` waits in the kernels examined, CUTLASS's example 70's among them, have no `fence.proxy.async` in the four lines
after them. Tests:
`litmus/async/bulk-store-wait-group-read-unfenced-overwrite-races` (a thread's `st.shared` over its bulk store's source
after `.read 0`, with no proxy fence: the model finds no fault and forbids the copy holding the overwrite, where the
literal text makes the two race), `litmus/async/bulk-store-wait-read-0-later-store-not-read`,
`litmus/async/bulk-store-wait-read-1-named-barrier-sibling-overwrite-not-in-copy`. -/
def Cross (f x y : E) : Prop := G.proxy x ≠ G.proxy y ∧ (G.ProxyCovers f x ∨ (G.IsBulk x ∧ G.CompletedBy x f))

/-- A crossing between proxies on a base causality path from `x` to `y`: a crossing (`Cross`) that `x` reaches and
that reaches `y`, as a proxy fence's effect composes "with other forms of synchronization" (S:27094–27096). PTX's third
proxy-preservation clause asks for "an alias proxy fence along the base causality path" between aliases
(S:7353–7354), which never arise: no two addresses alias (D-LAY, at `Front/Decode.lean`'s `Vars.of`). PTX's clauses
order no other pair of accesses in different proxies, so this is a reading of the proxy fences' own text, which orders
memory accesses between proxies (S:27078–27106), of a bulk copy's implicit fence (S:20841–20843), and of a `.read`
completion's for the reads it reports (D-RDF, at `Cross`). -/
def Fenced (x y : E) : Prop := ∃ f, G.Cross f x y ∧ G.BaseCause x f ∧ G.BaseCause f y

/-- Proxy-preserved base causality order (S:7343–7354), an order, so `x ≠ y`. Two events in one proxy are ordered by
`BaseCause` when the proxy is generic or both are performed in one CTA (`ctaOf`). A peer's bulk copy into this CTA's
shared memory and this CTA's own bulk store of those bytes are both performed in this CTA, a reading, with D-PLACE
for the write after the read. Otherwise the pair needs `Fenced`, whose path is itself a base causality path.

Departure from PTX (choice, looser): D160. There is no address condition. PTX's first two clauses ask that `x` and `y`
be "performed to the same address" (S:7348, S:7350), a memory location's starting address (S:6819–6827). Every
definition that reads this one (`Cause`, for `CohCause` and `Race`) asks only about accesses sharing a byte, so two
base-ordered accesses that overlap at different starting addresses are ordered. PTX: S:7343–7354, S:6819–6827. Basis:
simplicity: one footprint relation, `Overlap`, serves every rule, where the literal reading would make a thread's own
overlapping accesses a mixed-size race. On the B300 such a pair was never seen reordered within one thread (T1542),
though the test's control could detect a reordering only for a store and then a load that hit in L1. Tests:
`litmus/memory/read-overlap-distinct-starts` (a thread's 4-byte store at `x+4`, then its 8-byte load at `x` reading the
initial value: `unseen`; the model forbids it, where the literal reading admits it). -/
def ProxyPreserved (x y : E) : Prop :=
  x ≠ y ∧ ((G.BaseCause x y ∧ G.proxy x = G.proxy y ∧ (G.proxy x = .generic ∨ G.ctaOf x = G.ctaOf y)) ∨ G.Fenced x y)

/-- An `mbarrier.init` before a signal on its word (D-INIT).

Departure from PTX (looser): D-INIT. An `mbarrier.init` that reaches the issue of an asynchronous operation, or an
access the operation's signal completes, precedes that signal on the same object; PTX orders the signal only after the
operation's own accesses. The second case is how an `init` reaches a `tcgen05.commit`'s signal without reaching its
issue, which program order reaches from an ordinary instruction only through an after-fence (`CausalPo`, D-ORD): a
prologue's `init`, barrier, after-fence and MMA before the commit that arrives on the barrier. The order reaches the
signal only, never onward: it is an arm of `Cause`, not a step of `BaseCause`. PTX: S:7237–7244. Basis: hardware,
provisional: compiled order on one B300, hardware's own order untested. A bulk copy right after `init` was credited
to the new object in every trial (18,432 copies, T1407, T1418). After a barrier from the initializing thread, other
warps' and cluster peers' operations never met the bytes from before the `init` (0 of 969,932,800 trials in 244
programs, T1421). In every build the copy or commit waits for the `init` (`hardware/index/mbarrier-lifetime.md`). -/
def MbarInitSignal (x s : E) : Prop :=
  G.IsMbarInit x ∧ G.IsSignal s ∧ G.SameFp x s ∧
    ((∃ i, G.issueOf s = some i ∧ G.BaseCause x i) ∨ ∃ a, G.CompletedBy a s ∧ G.BaseCause x a)

/-- Causality order (S:7356–7366), with D-INIT and D-COBS.

Departure from PTX (choice, stricter): D-COBS. The observation arm passes through no `relaxedQuery`: a `.relaxed` wait
loop, or a query no retry loop consumes (relaxed by D-Q1), observes an arrival but orders nothing after it. Every other
observer carries the order as in PTX's arm, loads, reductions and arrivals included. PTX: S:7362–7366 (the arm: "For
some operation Z, X precedes Z in observation order, and Z precedes Y in proxy-preserved base causality order", Z any
read ending observation order, S:7252–7254). Basis: PTX's text for the query. The default `.acquire` query is the
object's acquire operation (S:7176–7178, S:29940–29942), and "The .relaxed qualifier does not provide any memory
ordering semantics and visibility guarantees" (S:29944–29947), which the model reads as no order through a relaxed
query of either kind; a query outside a retry loop is relaxed (D-Q1). No hardware record tests the arm itself. On the
B300 and the H200, a peer's arrive landed on a re-initialized object in 1–13% of trials when the `mbarrier.inval` and
re-`init` followed a query that had observed nothing (T622), and a relaxed `try_wait` answered true while the thread's
next, independent store reached the peer before the arrive it reported (T1039), an order to another address that the
arm never gives. Tests: `litmus/open-faults/mbarrier-inval-after-oneshot-test-wait-races` and
`litmus/mbarrier/relaxed-wait-hides-inval-reuse-race-bad` (`bad`), against
`litmus/mbarrier/acquire-wait-orders-inval-reuse-clean` (clean); a reduction's observation still carries
(`litmus/memory/red-observation-orders-later-store`, `Tests/Pat.lean`'s `reduction_observation`). -/
def Cause (x y : E) : Prop :=
  G.ProxyPreserved x y ∨ (∃ z, G.Obs x z ∧ ¬G.relaxedQuery z ∧ G.ProxyPreserved z y) ∨
    G.MbarInitSignal x y

/-- What precedes `y` for a CTA's lifetime (`InLifetime`), an mbarrier phase's window (`UnwaitedPhase`) and a
`try_cancel` issued before a failed response is observed (`RetryCancel`): reaching it (`BaseCause`) or preceding it in
time (`Before`). PTX states none of the three as an order. The disjunction is not closed under composition: `o`
reaching `z` and `z` before `y` give no `BaseOrBefore o y`. That is stricter where `BaseOrBefore` is negated, as in all
three readers, which so find more faults. The relation is reflexive, as `BaseCause` is; its readers ask only about
distinct events (`InLifetime`'s `o` is in the home CTA and the remote `y` is not; `UnwaitedPhase`'s query is a read
and its update a read-modify-write or a signal; `RetryCancel`'s observation is a read and its other request an
issue). -/
def BaseOrBefore (x y : E) : Prop := G.BaseCause x y ∨ G.Before x y

/-! ## Admitted executions -/

/-- Well formed:
* each byte a read accesses comes from one write covering it (S:7389–7390; every byte has an initial write,
  S:6873–6876), and the read returns those bytes (`Returns`);
* coherence is an order on overlapping writes (S:7373–7377), each byte's initial write first. It is transitive where a
  chain's ends overlap (`co_trans`), a reading: PTX's order is "transitive" yet relates only overlapping writes, so a
  narrow write, a wide write over it and a narrow write to its other half, ordered so, leave the first and last
  unrelated;
* the Fence-SC order relates only `fence.sc`s (`sc_wf`), every two morally strong ones one way or the other
  (`sc_total`, S:7261–7262, S:27041–27044). PTX's order is "an acyclic partial order" (S:7261). On the pairs `Sync`
  reads, two distinct morally strong fences, it is acyclic by `BaseAcyclic`. Its other pairs, a fence with itself or
  two fences not morally strong, are left free, a reading: no definition reads them.

Departure from PTX (choice, looser): D-TOT. Coherence relates every two overlapping writes (`co_total`), where PTX
leaves two writes in a data race unrelated (S:7375–7377). Through it, `CohCause` states PTX's Coherence axiom
(S:7406–7407). It removes executions PTX admits, so it could hide an outcome or a fault. PTX: S:7373–7377. Basis: an
execution it removes has two overlapping writes neither ordered by causality nor atomic with each other, which is a
data race, and every ordering of the two keeps that race. Open: no run is known all of whose racy executions it
removes. A copy's or an MMA's D is one write over its cells (`Step.Instr.step`), so coherence orders two racing ones
whole: an outcome with one last in some of their common cells and the other last in the rest is not admitted. PTX's
vector rule makes a vector access scalar ones "executed in an unspecified order" (S:6855–6860), and the B300 showed
such an outcome in one trial (T944: another warp's MMA after a spin left a copy's value last in part of the cells).
The program races either way, so its race verdict is unchanged. -/
structure WF : Prop where
  rf_wf : ∀ w l r, G.rf w l r → G.Writes w ∧ G.Reads r ∧ G.In w l ∧ G.In r l
  rf_total : ∀ r l, G.Reads r → ¬G.IsInit r → G.In r l → ∃ w, G.rf w l r
  rf_unique : ∀ w w' l r, G.rf w l r → G.rf w' l r → w = w'
  rv_wf : ∀ r, G.Reads r → ¬G.IsInit r → G.Returns (fun w l => G.rf w l r) (G.fp r) (G.rv r)
  co_wf : ∀ a b, G.co a b → G.Writes a ∧ G.Writes b ∧ G.Overlap a b
  co_irrefl : ∀ a, ¬G.co a a
  co_trans : ∀ a b c, G.co a b → G.co b c → G.Overlap a c → G.co a c
  co_total : ∀ a b, G.Writes a → G.Writes b → G.Overlap a b → a ≠ b → G.co a b ∨ G.co b a
  co_init : ∀ a b, G.IsInit a → G.Writes a → G.Writes b → G.Overlap a b → a ≠ b → G.co a b
  sc_wf : ∀ a b, G.sc a b → G.ScFence a ∧ G.ScFence b
  sc_total : ∀ a b, G.ScFence a → G.ScFence b → G.MorallyStrong a b → a ≠ b → G.sc a b ∨ G.sc b a

/-- Dependency, for No Thin Air: a copy depends on the read it copies, an MMA's write on its unit's reads, and a read
on the write it reads. An MMA computes D = A·B + D from the values it read (S:44111–44118), so it cannot read what it
writes (S:7474–7477). Of the other units, `cp.async`'s zero fill is a constant. A `cp.reduce.async.bulk`'s unit
computes each element's update from the source bytes it read (`Step`, `.cpReduce`); that dependency is left out,
which admits more executions, never fewer. -/
def Dep (a b : E) : Prop :=
  (∃ i fp, G.ev b = .unit i ⟨fp, .copy a⟩) ∨
    (G.Reads a ∧ ∃ i d s t fp w n, G.Issued a i (.mma d s t) ∧ G.ev b = .unit i ⟨fp, .write w n⟩) ∨ ∃ l, G.rf a l b

/-- No Thin Air (S:7472–7477), over copies, an MMA's result and reads-from only (`Dep`).

Departure from PTX (choice, stricter): D-NTA. No value is self-satisfying through copies, MMAs and reads-from, but a
thread's data, address and control dependencies are no edge: a store whose value, address or execution depends on a
load may precede it. So the model admits values that PTX's own load-buffering example with dependencies forbids,
where PTX allows only `x == 0 AND y == 0` (S:7479–7504; `litmus/memory/manual-lb-data-deps`, forbidden, admitted).
Cost: no claim holds only because No Thin Air excludes a speculated run. A program PTX keeps race-free that way is
judged racy (`litmus/memory/lb-weak-load-one-shot-nonzero-branch-gate`), and an outcome only No Thin Air forbids is
admitted (`litmus/memory/lb-relaxed-gpu-one-shot-nonzero-branch-gate`). PTX: S:7472–7531. Basis: no rule of the model
relies on static analysis of values or dependencies, which would guess at what ptxas keeps. ptxas drops guards and
dependencies PTX's text would count: it deletes a spin made dead by forwarding and issues the later store
unconditionally (T578, T297), and it merges two loads of one word, deleting the guard on their agreement (T604;
`hardware/index/dependencies.md`). Stores ptxas keeps behind the load were never seen to load-buffer (T016, T117,
T879), so the cost is completeness only. -/
def NoThinAir : Prop := ∀ w, G.Writes w → ¬G.IsInit w → ¬Relation.TransGen G.Dep w w

/-- Every blocking access reads a value on which it answers true; for a rendezvous' wait, its word counts every
participant (`Cond.reached`, `Step.syncEvs`). -/
def WaitsSatisfied : Prop := ∀ r, ∀ a ∈ G.acc? r, a.2.blocks → a.2.answers

/-- Communication order (S:7384–7398): a write before an overlapping read that returns a byte of it; a write before
an overlapping write after it in coherence; a read before an overlapping write that follows, in coherence, the source
of a byte both access. Like PTX's axioms, it reads coherence at the bytes both access (Causality's "for any byte
accessed by both R and W", S:7576–7577). -/
def Com (a b : E) : Prop :=
  (∃ l, G.rf a l b) ∨ (G.Writes a ∧ G.Writes b ∧ G.co a b) ∨
    (∃ w l, G.rf w l a ∧ G.In b l ∧ G.Writes b ∧ a ≠ b ∧ G.co w b)

/-- Coherence and Causality as one condition (S:7404–7408, S:7569–7579): "Relations in communication order cannot
contradict causality order" (S:7571–7572), except where an `ld.global.nc` read takes part (`IsNc`, S:6801–6803).
`Com`'s reads-from arm gives Causality's first sentence: a read returns no overlapping write causally after it. Its
from-read arm gives the second: no write coherence-before an overlapping write causally before the read. Its coherence
arm gives Coherence, "If a write W precedes an overlapping write W' in causality order, then W must precede W' in
coherence order", which says no more, since coherence relates every two overlapping writes (D-TOT, `WF.co_total`). -/
def CohCause : Prop := ∀ a b, ¬G.IsNc a → ¬G.IsNc b → G.Com a b → ¬G.Cause b a

/-- Base causality is an order: transitive (`BasePath`, S:7325) and acyclic. No event but an initial one base-reaches
itself, so a cycle of `BaseEdge` steps (program order as `CausalPo` keeps it, synchronization, pipelines) is
forbidden. The order is stated on base causality's own steps (`BasePath`), not on `BaseCause`. An issue reaching its
operation's access (`IssueEdge`) and an access's exit through a completion (`CompletedBy`) or `MbarInitSync` are not
steps of this order: asynchronous operations "are not part of the program order" (S:7229–7230), and a bulk copy's
complete-tx "does not transitively establish ordering with respect to prior instructions from the issuing thread"
(S:7243–7245). A `tcgen05` operation's order after the after-fence is a path's end too (at `BaseCause`, T1548).

A cycle that base causality does not close but a chain of `BaseCause` paths does, through issues and completions, is
left to `Time` where a wait puts it in execution precedence, and admitted where none does. Examples are `Rows.relay2`'s
two bulk copies with a non-blocking acquire load, and an acquire load, the after-fence and a commit another thread
awaits (`litmus/tcgen05/commit-after-fence-acquire-load-cycle`): the load does not block, so `Time` does not forbid
them (`Rows.orderRows`). With `Sync`'s Fence-SC disjunct, this is also PTX's whole Fence-SC axiom, "Fence-SC order
cannot contradict causality order" (S:7412–7414): between two fences causality is base causality, as nothing carries
a fence on (`CarriedBy`) and no issue reaches one (`IssueEdge`), so `BaseCause` adds nothing there. -/
def BaseAcyclic : Prop := ∀ x, ¬G.IsInit x → ¬G.BasePath x x

/-- Time: execution precedence (`Before`) has no cycle, since a cycle of waits is a stall (`HangAt`), not a run; and
no event but an initial one precedes in time a write it reads from.

Departure from PTX (choice, both): D-TIME. Execution precedence (`Enables`, `WaitRf`, `Before`) and this axiom are the
model's own. PTX defines no such relation and no axiom over one; its "execution ordering" instructions (S:41254–41265)
order `tcgen05` operations, which causality states through `CausalPo`. PTX states what each waiting instruction waits
for (barriers S:26700–26716, `mbarrier.try_wait` S:29882–29891, completions S:7236–7244), when some accesses are
performed (an overlapping read-modify-write wholly before another, S:7133–7137; none after an acquiring wait before
the participants' releasing arrive, S:29971–29974), and that a peer CTA's shared memory outlives an access to it
(S:1666–1669). It does not state that waiting is acyclic or that a value is returned after it is written. Which event
waits for which, and what a later event may not overtake, are the model's choice; a plain store that a relaxed wait
does not hold may overtake it (T1201). They are read through `BaseOrBefore`, whose doc names its readers, and by
`HangAt`. The choice is looser where execution precedence orders a pair `BaseOrBefore` asks about, or `Time` removes
an execution, and stricter where `HangAt` finds a stall. PTX: S:1666–1669, S:7133–7137, S:7236–7244, S:26700–26716,
S:29882–29891, S:29971–29974, S:41254–41265. Basis: what the machines run (T1201; T734's lifetime runs, at
`InLifetime`). -/
def Time : Prop := (∀ x, ¬G.Before x x) ∧ ∀ w l r, G.rf w l r → ¬G.IsInit r → ¬G.Before r w

/-- Atomicity of read-modify-writes (S:7429–7436), "for the set of bytes accessed by both" (S:7431–7433), between
operations atomic with each other (`AtomicWith`). Its first conjunct, that a read-modify-write follows the write it
reads in coherence, is no part of PTX's axiom. For a morally strong pair it follows from `ScPerLoc`, and for an
object's steps, which need not be morally strong, it is D-C1's grant. For any other pair, such as a weak write that a
cross-CTA atomic reads, causality ordering the pair gives it in one order and forbids the other (`CohCause`), and
otherwise the two race (`Race`); so it removes only executions in which they race. Open corner: PTX makes overlapping
atomic operations whose scopes include each other atomic "irrespective of whether the two operations A1 and A2 overlap
partially or completely" (S:7131–7137), but the model states it for complete overlap only. Two partially overlapping
atomics may both read what preceded them (`litmus/memory/mixed-size-atomic-lost-update`, forbidden, admitted); the
program is a mixed-size race (`Race`), so it is judged bad. -/
def Atomicity : Prop :=
  ∀ w l r, G.rf w l r → G.Reads r → G.Writes r → G.co w r ∧
    ∀ w', G.Writes w' → G.In w' l → w' ≠ w → w' ≠ r → G.AtomicWith w' r → ¬(G.co w w' ∧ G.co w' r)

/-- Single-copy atomicity (S:7419–7427), between operations atomic with each other (`AtomicWith`, D-C1): a read that
returns a byte from a write returns none of that write's bytes from a write before it in coherence, "for the set of
bytes accessed by both" (S:7421–7423). -/
def SingleCopy : Prop :=
  ∀ r w w' l l', G.AtomicWith r w → G.rf w l r → G.rf w' l' r → G.In w l' → ¬G.co w' w

/-- Sequential consistency per location (S:7538–7542): among operations at one byte, pairwise morally strong, program
order and communication order (`Com`) form no cycle. -/
def ScPerLoc : Prop :=
  ∀ (l : I.Loc) (S : E → Prop), (∀ a, S a → G.IsMemOp a ∧ ¬G.IsInit a ∧ G.In a l) →
    (∀ a b, S a → S b → a ≠ b → G.MorallyStrong a b) →
    ∀ x, ¬Relation.TransGen (fun a b => S a ∧ S b ∧ (G.po a b ∨ G.Com a b)) x x

/-- An execution the model admits: well formed, each blocking access answered, satisfying PTX's axioms (S:7401–7662)
and `Time` (D-TIME). -/
structure Admitted : Prop where
  wf : G.WF
  noThinAir : G.NoThinAir
  waitsSatisfied : G.WaitsSatisfied
  cohCause : G.CohCause
  baseAcyclic : G.BaseAcyclic
  time : G.Time
  atomicity : G.Atomicity
  singleCopy : G.SingleCopy
  scPerLoc : G.ScPerLoc

/-! ## Faults -/

/-- The CTA on whose behalf `y` acts: its own, or for a unit's event its issue's. -/
def originCta (y : E) : I.Cta := match G.ev y with
  | .unit i _ => G.ctaOf i
  | _ => G.ctaOf y

/-- `y` acts on behalf of one CTA on a shared byte or Tensor Memory cell that another CTA holds: through
`.shared::cluster` (S:1664–1669), or as a paired `tcgen05` operation on the peer's (S:40984–40990: "the peer CTA should
be active and should not have exited"). The paired cases are a paired allocation's grant, an MMA's or copy's unit in
the peer's cells, and the pick-up of a paired allocation's base in the even CTA's shared memory (`Instr.step`'s
`.alloc`). -/
def Remote (y : E) (l : I.Loc) : Prop :=
  G.IsMemOp y ∧ ¬G.IsInit y ∧ G.In y l ∧ (G.space l = .shared ∨ G.space l = .tmem) ∧ G.originCta y ≠ G.home l

/-- `y` lies within CTA `c`'s lifetime: "the shared memory of the peer CTA exists before communicating with it via
shared memory and the peer CTA hasn't exited before completing the shared memory operation" (S:1666–1669). Some thread
event of `c` precedes `y`, and `y` precedes an exit of `c`'s, each by causality or by execution precedence
(`BaseOrBefore`): the CTA ends with its last thread, not with a warp that exits early. The rule is about time, so
execution precedence is enough. A destination whose acquiring wait reads a store's value before its exit outlives the
store. On hardware, a CTA that polled one word of each 16-byte store sent to it until that word showed the last value
sent, then exited, gave 32 clean launches at every delay, while waiting for only some of the stores faulted (T734). -/
def InLifetime (c : I.Cta) (y : E) : Prop :=
  (∃ o, G.IsThread o ∧ G.ctaOf o = c ∧ G.BaseOrBefore o y) ∧ ∃ e, G.IsExit e ∧ G.ctaOf e = c ∧ G.BaseOrBefore y e

/-- `y` is a `try_cancel`'s work at `l`, its response's write or its signal, performed in the CTA whose shared memory
it reaches (`Instr.tryCancel`). "The behavior of instruction with .multicast::cluster::all qualifier is undefined if any
CTA in the cluster is exited" (S:30367–30368), and each CTA of the cluster receives the response. So each unit needs
the lifetime of the CTA it lands in, the issuer's own included. This is read per copy: a CTA that exits after its own
copy has landed leaves the others' defined.

Departure from PTX (choice, stricter): D-CLCX. A plain `try_cancel`'s unit needs its CTA's lifetime too, where PTX
names the multicast form alone (S:30367–30368), since a unit does not record the form. PTX: S:30367–30368. Basis:
simplicity. CUTLASS's example 70, its SM100 stream-K and FP8 amax GEMMs and FlashAttention 4's causal kernel meet it:
in each, every CTA is its own cluster, and the issuing warp waits for every response with an acquiring wait in a retry
loop before any path to its exit. A fault forbids no outcome a machine showed. -/
def CancelIn (y : E) (l : I.Loc) : Prop := G.In y l ∧ ∃ i r, G.Issued y i (.tryCancel r)

/-- An access outside the lifetime it needs: a remote one's home CTA's (S:1666–1669), a `try_cancel`'s CTA's
(S:30367–30368). -/
def OutsideLifetime : Prop := ∃ y l, (G.Remote y l ∨ G.CancelIn y l) ∧ ¬G.InLifetime (G.home l) y

/-- A read of leftover contents, from a write of them: what nothing initialized in `.shared` or `.local` memory
(S:2915, S:4177–4179), what `mbarrier.inval` left (S:29201–29204), or what a Tensor Memory allocation granted
(S:41445–41451).

Departure from PTX (choice, stricter): D-LO. Reading leftover contents faults. PTX's initial write gives a byte no
initializer covers "an unknown but constant value" (S:6873–6876), an invalidated object's word is memory for "any other
purpose" (S:29206), and PTX states no value for a new allocation's columns (S:41445–41451, S:38652–38656). And two
reads of one leftover byte may return different numbers (`Returns` gives leftover contents no byte value), where PTX's
initial value is constant. PTX: S:6873–6876, S:29201–29206, S:41445–41451. Basis: simplicity: the step takes no value
for leftover contents, as D82 takes none for a register. For Tensor Memory no value is the machine's: on the B300 a
reallocated cell kept its value while the other tenant was idle (T1152, T1154) and lost it while the tenant was busy
(T1195). Cost: a program reading leftover contents is judged bad even when it discards the value. Tests:
`litmus/tcgen05/dealloc-realloc-same-columns-lost-one-lane`, `litmus/admission/unwritten-shared-read-returns-leftover`,
`litmus/admission/initial-byte-constant` (the constant: forbidden; the model judges the program `bad [leftover]` and
admits the outcome). -/
def ReadsLeftover (i : E) : Prop :=
  G.Reads i ∧ ¬G.IsInit i ∧ G.obj i = false ∧ ∃ w l, G.rf w l i ∧ G.wv w = .leftover

/-- A data race at location `l` (S:7116–7119). -/
def RaceAt (l : I.Loc) : Prop :=
  ∃ a b, a ≠ b ∧ G.IsMemOp a ∧ G.IsMemOp b ∧ ¬G.IsInit a ∧ ¬G.IsInit b ∧ G.In a l ∧ G.In b l ∧ (G.Writes a ∨ G.Writes b) ∧
    ¬G.SameUnit a b ∧ ¬G.AtomicWith a b ∧ ¬G.Cause a b ∧ ¬G.Cause b a

/-- A data race at some location. A mixed-size one (S:7124–7129) is a `Race` like any other, judged on admitted
executions.

Departure from PTX (choice, looser): D159. The axioms apply to every execution (`Admitted`), a program with a
mixed-size data race included, where PTX says "The axioms in the memory consistency model do not apply if a PTX program
contains one or more mixed-size data-races" (S:7127–7128). Such a program is judged bad by its race in an admitted
execution, whatever the axioms say beyond it, as C++ judges races on consistent executions; executions the axioms
exclude are not searched for races. PTX: S:7124–7129. Basis: simplicity, one judgment for every program. Tests:
`litmus/memory/mp-u64-data-u16-racer-flag-relaxed` (T224's 16-bit writer and wider reader). -/
def Race : Prop := ∃ l, G.RaceAt l

/-- A read-modify-write's update. -/
def upd? (e : E) : Option Upd := match G.acc? e with
  | some ⟨_, .rmw _ u _ _⟩ => some u
  | _ => none

/-- An mbarrier update after which the phase may complete (D58).

Departure from PTX (stricter): D58. The phase window (`UnwaitedPhase`) binds every update after which the phase may
complete: a thread's mbarrier update (`Upd.mb`, `Upd.mbInc`) and every completion's signal, an `expect_tx` and a
`complete_tx` as well as an arrive-on. So a copy landing in the next phase before a wait has shown the previous phase
complete faults, as does an `expect_tx` there. PTX: S:28897–28899 names the arrive-on only; S:28904–28905 names
arrivals and transaction-count updates together as what advances a phase. Basis: hardware. Two 4112-byte copies
against an `expect_tx` of 4112 were credited in pieces, skipped zero and left phase 0 open past 10^8 cycles in 78.9% of
B300 trials and 89.8% of H200 trials (T1329). -/
def mbUpdate (e : E) : Prop := (∃ arr tx, G.upd? e = some (.mb arr tx)) ∨ G.upd? e = some .mbInc

/-- An mbarrier update outside the phase window (S:28895–28897, S:29910–29914; D58): it reads a phase after the
first, and no query answering true on that phase precedes it (`BaseOrBefore`). The window is one object's: the query
reads the object the update reads, with no write that reads nothing (a re-`init`) between them in coherence. -/
def UnwaitedPhase : Prop :=
  ∃ a, G.mbUpdate a ∧ (G.rv a).phase ≥ 1 ∧ ¬∃ w, (∃ x ∈ G.acc? w, x.2.query ∧ x.2.answers) ∧ G.SameFp w a ∧
    ¬G.IsInit w ∧ (G.rv w).phase = (G.rv a).phase ∧ G.BaseOrBefore w a ∧
    ¬∃ s l f, G.rf s l w ∧ G.WriteOnly f ∧ G.co s f ∧ G.co f a

/-- An access outside its definition, the one validity rule (S:28747–28750, S:28813–28846, S:17859–17861,
S:18363–18365, S:27282–27284, S:27710–27712): an event undefined on what it read (`Op.defined`); a write that reads
nothing, such as a store or an `mbarrier.init`, immediately after an object's state in coherence; or an access with a
scope (`strong`: `.relaxed`, `.acquire`, `.release`, `atom`, `red`) on a `.local` byte. A kernel parameter is
read-only (S:2921–2924, S:3112–3115) by the decode: no instruction writes the `.param` window, and no address outside
it names a parameter's byte (D-PWIN, `Front/Decode.lean`'s `Vars.locateIn`). Open corner: `Front.strengthOf` decodes
`.volatile` as `.relaxed.gpu` (S:6983–6985), which the event cannot tell from `.relaxed`, so a `.volatile` access on
`.local`, which PTX permits (S:17865–17868, S:18369–18372), also faults here (`SURFACE.md`, Open corners). None of the
kernels examined uses `.volatile` on `.local`. -/
def Invalid : Prop :=
  (∃ e, ∃ a ∈ G.acc? e, a.2.defined = false) ∨
  (∃ w w', G.co w w' ∧ (∀ x, G.co w x → ¬G.co x w') ∧ (G.wv w).obj ∧ G.WriteOnly w') ∨
  ∃ e l, G.strong e ∧ G.In e l ∧ G.space l = .local

/-- `ld.global.nc` of data the kernel writes (S:6801–6803, S:18107).

Departure from PTX (choice, stricter): D-NC. A program in which an `ld.global.nc` reads a byte that some write of the
kernel writes is faulty (`Wrong`). PTX: S:6801–6803, S:18104–18107 (texture accesses, `ld.global.nc` among them, are
outside the memory model, and the load may "optionally" use a "non-coherent read-only cache"; PTX calls no such
program faulty). Basis: the load may read that cache (S:18107), whose values the model does not state (`CohCause`
skips the load), and judging the program faulty certifies none of its runs. -/
def NcWritten : Prop := ∃ i w, G.IsNc i ∧ G.Writes w ∧ ¬G.IsInit w ∧ G.Overlap w i

/-- An object held at the end (`Val.owed`): an object's coherence-last state is one PTX does not let a kernel end in,
either an allocator still holding Tensor Memory (S:41464–41465) or a warpgroup's `setmaxnreg` round that some of its
threads never joined (S:46456–46457). -/
def Leak : Prop := ∃ w, G.Writes w ∧ (G.wv w).owed ∧ ∀ w', ¬G.co w w'

/-- **Issuing `try_cancel` after observing a failed one** (S:30378–30379: "If the executing CTA has already observed
the completion of a `clusterlaunchcontrol.try_cancel` instruction as failed, then the behavior of issuing a subsequent
`clusterlaunchcontrol.try_cancel` instruction is undefined"). A `try_cancel` issue `i₁` failed
(`G.answer r₁ = some none`), and a thread's read `rd` read its unit's plain response write `w`. The write is
`WriteOnly`, not the mbarrier signal, whose arrival carries no verdict (S:30373–30376). The read is a thread's
(`IsThread`), so `ctaOf rd` is the reading thread's CTA, not a shared byte's home or a copy's issuer, and a unit's copy
of the response that no thread reads is no observation. Meanwhile another `try_cancel` step `(t₂, q₂) ≠ (t₁, q₁)` in
that CTA issued `i₂` without preceding `rd` (`¬G.BaseOrBefore i₂ rd`). Steps, not issues, are compared, as one
multicast step emits one issue per destination CTA of the cluster (S:30353–30357). An issue ordered before the
observation, still in flight when `rd` reads, does not fault; one after `rd` or unordered with it does. -/
def RetryCancel : Prop :=
  ∃ i₁ w l rd i₂, G.issueOf w = some i₁ ∧ G.WriteOnly w ∧ G.rf w l rd ∧ G.IsThread rd ∧
    G.ctaOf rd = G.ctaOf i₂ ∧ ¬G.BaseOrBefore i₂ rd ∧
    ∃ t₁ q₁ k₁ r₁ t₂ q₂ k₂ r₂, G.ev i₁ = .own t₁ q₁ k₁ (.issue (.tryCancel r₁)) ∧ G.answer r₁ = some none ∧
      G.ev i₂ = .own t₂ q₂ k₂ (.issue (.tryCancel r₂)) ∧ (t₁, q₁) ≠ (t₂, q₂)

/-- **Something went wrong**: a race, a read of leftover contents, an update outside its phase window, an access
outside its definition, an `ld.global.nc` of written data, or a `try_cancel` issued in a CTA without preceding an
observation there of a failed `try_cancel` response (`RetryCancel`, S:30378–30379). These are faults that an execution
of runs stopped anywhere shows just as a complete run's does (`Prog.Safe`). -/
def Wrong : Prop :=
  G.Race ∨ (∃ i, G.ReadsLeftover i) ∨ G.UnwaitedPhase ∨ G.Invalid ∨ G.NcWritten ∨ G.RetryCancel

/-- **A fault**: something went wrong (`Wrong`), or an obligation PTX places on the end is unmet: a remote access or
a `try_cancel`'s response not within its CTA's lifetime (`OutsideLifetime`, S:1666–1669, S:30367–30368), or an object
still held (`Leak`: Tensor Memory, S:41464–41465; a warpgroup's `setmaxnreg` round, S:46456–46457). A run stopped
before its end shows these two whatever it does next (no exit yet, no `dealloc` yet, a warp not yet at its
`setmaxnreg`), so they are judged on complete runs only (`Prog.Safe`). -/
def Faulty : Prop :=
  G.Wrong ∨ G.OutsideLifetime ∨ G.Leak

/-! ## Progress -/

/-- `H` is an execution of the events `D` of `G` alone: its events, values read included, its runs and its layout are
`G`'s. The values a done read returned are the ones its thread's run went on with, so a run stops only in a state it can
reach. -/
def RestrictsTo (D : E → Prop) (H : Exec I {e // D e}) : Prop :=
  (∀ x, (H.ev x).mapE Subtype.val = G.ev x.1) ∧ H.ro = G.ro ∧ H.cta = G.cta ∧ H.clu = G.clu ∧
    H.space = G.space ∧ H.home = G.home ∧ H.answer = G.answer

/-- With the events `D` done, thread event `b` is where its thread waits: a blocking event not done, every event
before it in program order done. -/
def WaitsAt (D : E → Prop) (b : E) : Prop := G.IsThread b ∧ ¬D b ∧ G.blocks b ∧ ∀ a, G.po a b → D a

/-- The thread and record identify a grant. The wait gives its requested size (`Instr.step`, S:41000–41007,
S:41445–41451). The cell update has no room test. -/
def grant? (e : E) : Option ((I.Th × I.Rec) × Nat) := match G.ev e with
  | .own t r _ (.acc ⟨_, .rmw _ (.alloc ..) (some (.wait (.room k))) _⟩) => some ((t, r), k)
  | _ => none

/-- What keeps a waiting event from returning (D-FAIR below). An enabler is missing, or the coherence-last
values fail the wait. A grant waits for one base that fits every allocator (S:41445–41451, S:41000–41007).
Each allocator must have a source. A value of the wrong sort fails the test. Testing the base the stopped step
guessed would miss a different base that has become free. -/
def Blocked (D : E → Prop) (H : Exec I {e // D e}) (b : E) : Prop :=
  (∃ a, G.Enables a b ∧ ¬D a) ∨
  let src := fun e w l => G.In e l ∧ H.Writes w ∧ H.In w l ∧ ∀ w', H.Writes w' → H.In w' l → ¬H.co w w'
  (G.grant? b).elim
    ((∃ w l, H.Writes w ∧ H.In w l ∧ G.In b l) ∧
      ∃ v, H.Returns (src b) (G.fp b) v ∧ ((G.acc? b).map fun a => (a.2.withVal v).answers) = some false)
    fun g => ∃ xs : List (E × Val), (∀ e, e ∈ xs.map Prod.fst ↔ (G.grant? e).map Prod.fst = some g.1) ∧
      (∀ x ∈ xs, (∃ w l, src x.1 w l) ∧ H.Returns (src x.1) (G.fp x.1) x.2) ∧
      Val.commonRoom (xs.map Prod.snd) g.2 = false

/-- A stall at the done events `D`: the execution can stop there for good with some thread not ended. That each
thread whose events are all done has ended is read off the runs (`Prog.Hangs`). The conditions:
* `D` holds every initial value and every issued unit's events, as an asynchronous operation completes; the read a
  done copy copies is done by `RestrictsTo`'s typing.
* `D` is closed under what waits for what (time). That is never all of program order, so a plain store that a relaxed
  wait does not hold may be done before the wait returns, as ptxas issues it (T1201).
* Every thread event not done lies at or after an event its thread waits at, and some thread event is not done.
* A grant's allocator updates are all done together. A paired grant takes a single range in both CTAs
  (S:41000–41007, S:41445–41451, T761, T765). The two CTAs have distinct allocator words (`Prog.Launch`,
  S:41076–41095). No cut can count one CTA's new allocation against the other.
* An execution of the events `D` alone is admitted, with its coherence orders rather than a sequentially consistent
  memory. In it, every waiting event waits for an event not done, or its condition fails on a value it returns from the
  coherence-last writes of the bytes it reads (`Blocked`). A location nothing writes holds no value to fail on.

For a program satisfying `Prog.Launch`, fairness rules out leaving an enabled step idle forever. If waits
alone keep all unfinished threads from advancing, each wait must lack an enabler or fail on the last values
above. This says nothing about whether a step is defined or whether its other guards can be met.
Only the program's events, runs, values read and layout bear on a stall, independently of `G`'s reads-from
or coherence. A rendezvous whose participant never arrives because it exited or waits elsewhere hangs here.
Its wait's count fails on its word's last count (D-EX, `Step.syncEvs`). The checker searches for such states.

Departure from PTX (premise, looser): D-FAIR. The launch fits the GPU: every CTA it starts (one whose cluster no
`try_cancel` cancels, S:30336–30337) is resident at once, so every thread runs until it ends or waits, an enabled step
eventually running; and a waiting read eventually reads its location's coherence-last write. PTX runs a CTA's threads
concurrently (S:1764–1765), and a cluster's CTAs (S:1666), restarts a completed barrier's waiters "without delay"
(S:26709) and resumes a `try_wait` when its phase completes (S:29886–29887). But it distributes a grid's CTAs to SMs
"with available execution capacity" (S:1762–1766), so CTAs outside one cluster are resident together only when the
launch fits, and it promises eventual visibility only from one proxy to another (S:7075–7094), not within one. PTX:
S:1666, S:1762–1766, S:7075–7094, S:29882–29891. Basis: the litmus launches are small (one thread per CTA or a few
warps, at most eight CTAs), and every CTA is resident on the machines; a claim that every run ends needs eventual
visibility, which PTX's text does not give within one proxy. A run that never waits and never ends, such as a loop
the front end does not recognize whose branch back is always taken (S:26343–26353), reaches no such state: `HangAt`
does not state a livelock. -/
def HangAt (D : E → Prop) : Prop :=
  (∀ e, G.IsInit e → D e) ∧ (∀ a e, D e → G.Enables a e → D a) ∧
    (∀ u e, D e → G.issueOf u = some e → D u) ∧
    (∀ e, G.IsThread e → ¬D e → ∃ b, G.WaitsAt D b ∧ (b = e ∨ G.po b e)) ∧ (∃ e, G.IsThread e ∧ ¬D e) ∧
    (∀ a e, D e → (G.grant? e).isSome → (G.grant? a).map Prod.fst = (G.grant? e).map Prod.fst → D a) ∧
    ∃ H : Exec I {e // D e}, G.RestrictsTo D H ∧ H.Admitted ∧ ∀ b, G.WaitsAt D b → G.Blocked D H b

end Exec
end Lachesis
