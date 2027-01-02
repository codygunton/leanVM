module

import ProverAsm.Runtime.RunData
public import ProverX64V3Clmul.Ntt.Deep.IpPool
public import ProverX64V3Clmul.Ntt.HandOver.Alone
public import ProverAsm.Contract.Commit.SinkDrain
public import ProverAsm.Runtime.X64.LoneClaim
import ProverAsm.Heavy

/-!
# `DeepPass::in_place`'s closure on one thread

With one thread, or with fewer than two tasks, `transform` calls the closure itself, on all tasks. The closure's
segments
are those of its claims on the pool (`ip_own`); no other claim runs, so each boundary is the start of the next segment,
and each call of the sink is one whole call (`SinkSpec`).

- `aloneParts`: the sink's part for a claim that runs alone. Its representation is the ghost state only.
- `IpRun`: what the run needs. `Alone`: what holds at each boundary, before block `i`.
- `Turns`: the steps of the run, for any set of stops and any fact that each step carries on. `Turns.run`: the run.
- `ip_alone`: the run from the closure's entry to its return, or to a stop.
-/

namespace ProverX64V3Clmul.Ntt.Deep

open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters
open ProverAsm.Runtime hiding Buf
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit ProverAsm.Contract.Commit.TransformJobs
open ProverX64V3Clmul.Runtime ProverX64V3Clmul.Runtime.SegQuiet ProverX64V3Clmul.Runtime.SegAlloc
open ProverX64V3Clmul.Ntt.HandOver (HoSinkRep SinkGhost sinkGhost sink_ghost sink_ready sinkSpecR_of_sinkSpec)

set_option Elab.async false

@[expose] public section

/-- **The sink's part for a claim that runs alone**: the places and the blocks are `P`'s, there is no split call, and
the representation says only that the ghost state holds and where the heap's blocks come from. -/
def aloneParts [Kraken.Labels] {Loc : Type} (D : Disp) (P : SinkParts Loc) : SinkParts Unit where
  S := P.S
  sink := P.sink
  j := P.j
  J := P.J
  Ro := P.Ro
  H := P.H
  first := P.first
  k := P.k
  blk := P.blk
  L _ := []
  W _ := False
  bsteps _ _ := []
  Op _ := False
  Rep M γ _ := GhostOk D.rt D.T γ M ∧ ∀ b ∈ P.H M, b ∈ P.H D.mem ∨ ∀ q, InRange b.1 b.2 q → P.j.Fresh q
  Bl _ _ _ := True
  Rd _ _ _ _ _ _ := False
  Wr _ _ _ _ _ _ := False
  Priv _ _ _ _ _ _ := False
  segs _ _ := [[]]
  At _ _ _ _ _ _ _ _ := False

/-- **What the run needs**: the site, the places of the sink's bytes, the laws of the sink's model, its contract, and
the C library's. The claim `c` is entered at `m0` and has the tasks from 0. -/
structure IpRun [Host] {Loc : Type} (Stp : MachineState → Prop) (D : Disp) (x : IpArgs) (k ka kf kr N0 : Nat) (P : SinkParts Loc)
    (Bad : BitVec 64 → Prop) (c : Claim) (m0 : MachineData) : Prop where
  site : IpAt D x k ka kf kr N0 P Bad
  place : JobPlace D P
  reads : HeapReads P.J P.H
  comp : P.j.Composes P.J P.H
  steps : P.j.Steps
  sink : ProverAsm.Commit.X64.Keep.Sink.SinkSpecTo Stp D.rt P.S P.sink P.j P.J P.H
  lib : LoneLib D.rt (D.tbs c.worker)
  stop : ∀ st, D.stop st → Stp st
  co : ClaimOf D.T D.job.tasks c
  start : c.start = 0
  first : D.first = 0
  rsp : rspOf m0 = D.stk c.worker

/-- **What the sink asks at a call** (`SinkSpecR`'s precondition), with the runtime at `σ`. -/
def SinkCalled [Kraken.Labels] (rt : Runtime) (S : Nat) (sink : Sink) (j : SinkJob) (J : BitVec 64 → Prop)
    (H : DataMem → List (BitVec 64 × Nat)) (σ : RtState) (k first : Nat) (xs : List K) (m : MachineData) : Prop :=
  RtPre rt S σ m ∧ reg m .rdi = sink.data ∧ (reg m .rsi).toNat = first ∧
    (reg m .rcx).toNat = xs.length ∧ KsAt m.dmem (reg m .rdx) xs ∧ j.Inv m.dmem ∧ j.Pre first xs m.dmem ∧
    ¬ j.Done m.dmem first ∧ j.Fits k first xs.length m.dmem ∧ m.df = false ∧ (rspOf m).toNat % 16 = 8 ∧
    (∀ p, scratchRet m S p → ¬ J p) ∧ (∀ p, J p → ¬ σ.own p ∧ GotApart p 1) ∧
    (∀ b ∈ H m.dmem, b ∈ σ.live) ∧
    OffStack m S (reg m .rdx) (8 * xs.length) ∧ (∀ i < 8 * xs.length, ¬ σ.own (off (reg m .rdx) i)) ∧
    GotApart (reg m .rdx) (8 * xs.length) ∧ (∀ i < 8 * xs.length, ¬ J (off (reg m .rdx) i)) ∧
    RowsOffHeap H m xs ∧ (∀ p, RtMem σ 0 noLines m.dmem p → j.Fresh p) ∧ HeapOffStack S H m

/-- **What the sink leaves at its return** (`SinkSpecR`'s postcondition), with the runtime from `σ` to `σ'`. -/
def SinkBack [Kraken.Labels] (rt : Runtime) (S : Nat) (j : SinkJob) (J : BitVec 64 → Prop)
    (H : DataMem → List (BitVec 64 × Nat)) (σ σ' : RtState) (first : Nat) (xs : List K) (m m' : MachineData) : Prop :=
  (SinkRel j (RtFrame S σ σ' 0 noLines noLines m) m'.dmem (j.eff first xs m.dmem) ∧
      HandOver.SinkPost rt H σ σ' m.dmem m'.dmem ∧
      SameOutside m.dmem m'.dmem (fun p => J p ∨ HeapAt H m.dmem p ∨ HeapAt H m'.dmem p ∨
        RtFrame S σ σ' 0 noLines noLines m p)) ∧
    SavedOff (RtMem σ 0 noLines m.dmem) m m' ∧ m'.df = false ∧ HoleKept m m'

/-- The first rows of the first `i` blocks. -/
def firsts {Loc : Type} (P : SinkParts Loc) (i : Nat) : List Nat := (List.range i).map fun t => P.first + t * 2 ^ P.k

/-- The bytes that the claim's code, the sink's stack and the runtime may change. -/
def AloneFree (D : Disp) (c : Claim) (m0 : MachineData) (q : BitVec 64) : Prop :=
  scratchRet m0 D.S q ∨ InRange (cellOf D c) scratchCellBytes q ∨ LocalJob.S0 D q

/-- The model's state, which a claim alone does not use. -/
abbrev aloneS (D : Disp) : DataMem × (Claim → Unit) := (D.mem, fun _ => ())

/-- **What holds at each boundary before block `i`**, with the ghost state `γ` and the memory `M`:

- `rep`: the pool's facts. `old`, `known`: the job's heap keeps its blocks, and has each new block that no worker holds.
- `new`: a block of the heap that was not there at the entry was not live, or it was the worker's line.
- `same`: memory changed only at the job's bytes and in `AloneFree`.
- `inv`, `ready`: the sink can take the blocks from `i` on.
- `rel`: memory is the sink's effect on the first `i` blocks, from the memory `B`, but for bytes that are not the job's.
  `B` is the entry's memory, or an earlier one with the same bytes of the job. -/
structure Alone [Host] {Loc : Type} (D : Disp) (x : IpArgs) (k ka kf : Nat) (P : SinkParts Loc) (B : DataMem)
    (c : Claim) (m0 : MachineData) (i : Nat) (γ : Ghost) (M : DataMem) : Prop where
  rep : poolRep D (aloneParts D P) (ipTramp D x k ka kf (aloneParts D P)) (fun _ => True) M γ (aloneS D)
  old : ∀ b ∈ P.H D.mem, b ∈ P.H M
  new : ∀ b ∈ P.H M, b ∈ P.H D.mem ∨ b ∉ D.σ.live ∨ ∃ w < D.T, b ∈ lineTok (D.lines w)
  known : ∀ b, HeldBlock D.T γ b → HeldBlock D.T (entGhost D) b ∨ b ∈ P.H M
  inv : P.j.Inv M
  ready : ∀ t, i ≤ t → t < c.stop → BlockReady P.j P.first P.k P.blk t M
  same : SameOutside D.mem M fun q => JobByte P.J P.H D.mem q ∨ AloneFree D c m0 q
  rel : SinkRel P.j (fun q => ¬ JobByte P.J P.H M q ∧ (AloneFree D c m0 q ∨ D.mem.get? q ≠ B.get? q)) M
    (runBlocks P.j P.blk (firsts P i) B)

/-- **The steps of the run**, each to a state of `Z` or to the next position, where `F i e` holds of the ghost state:

- `own`: the own segment `e` of block `i`, or the closure's last one.
- `call`: the sink's call for block `i`, from the position after the own segments (5) to the next block's first. -/
structure Turns [Host] {Loc : Type} (D : Disp) (x : IpArgs) (k ka kf : Nat) (P : SinkParts Loc)
    (Bad : BitVec 64 → Prop) (B : DataMem) (c : Claim) (m0 : MachineData) (Z : MachineState → Prop)
    (F : Nat → Nat → Ghost → MachineState → Prop) : Prop where
  own : ∀ i e γ st, (i < c.stop ∧ e < 5) ∨ (i = c.stop ∧ e < 1) → IpBd k ka kf D x i c m0 e (γ.tok c.worker) st →
    Alone D x k ka kf P B c m0 i γ st.data.dmem → F i e γ st → Eventually (step1 Host.exe) (fun s => Z s ∨
      ∃ fr, OwnNext D (aloneParts D P) (ipTramp D x k ka kf (aloneParts D P)) Bad c m0 i e γ st (aloneS D) fr none s ∧
        ∀ γ', GhostOk D.rt D.T γ' s.data.dmem → F i (e + 1) γ' s) st
  call : ∀ i γ m1, Alone D x k ka kf P B c m0 i γ m1.dmem →
    EntOk (ipTramp D x k ka kf (aloneParts D P)) c m0 i γ m1 → IpFrm k D x c m0 i m1 (γ.tok c.worker) m1.dmem →
    SinkCallAt D.rt P.S P.sink P.J P.H γ.rt (P.first + i * 2 ^ P.k) (P.blk (P.first + i * 2 ^ P.k)) m1 →
    F i 5 γ ⟨m1, P.sink.entry⟩ → Eventually (step1 Host.exe) (fun st' => Z st' ∨
      ∃ γ', IpBd k ka kf D x (i + 1) c m0 0 (γ'.tok c.worker) st' ∧
        Alone D x k ka kf P B c m0 (i + 1) γ' st'.data.dmem ∧ F (i + 1) 0 γ' st') ⟨m1, P.sink.entry⟩

end

public section

section
variable [Host] {Stp : MachineState → Prop} {Loc : Type} {D : Disp} {x : IpArgs} {k ka kf kr N0 : Nat}
  {P : SinkParts Loc} {Bad : BitVec 64 → Prop}
  {c : Claim} {m0 m1 : MachineData} {i e : Nat} {γ γ' : Ghost} {M M' B : DataMem} {st st' : MachineState}

theorem IpAt.alone (o : IpAt D x k ka kf kr N0 P Bad) : IpAt D x k ka kf kr N0 (aloneParts D P) Bad := by
  cases o
  constructor <;> assumption

theorem JobPlace.alone (J : JobPlace D P) : JobPlace D (aloneParts D P) := ⟨J.off, J.fix, J.held, J.old, J.src⟩

theorem alone_rep (h : HeapReads P.J P.H) : HoSinkRep D (aloneParts D P) :=
  ⟨fun _ _ _ h => h.1, h, fun _ _ _ h => h.2⟩

/-- The pool's premises for the claim. The model's steps play no part. -/
theorem IpRun.ok (h : IpRun Stp D x k ka kf kr N0 P Bad c m0) :
    TrampOk D (aloneParts D P) (ipTramp D x k ka kf (aloneParts D P)) (fun _ => True) Bad (fun _ => []) (fun _ => ())
      Eq (SinkEnd D (aloneParts D P) (fun _ => []) (fun _ => ()) Eq) :=
  ipTrampOk (JobPlace.alone h.place) h.site.alone (alone_rep h.reads) (fun _ _ => Nat.one_pos)
    fun _ _ hb => absurd hb List.not_mem_nil

/-- A block's first row is a multiple of the block's rows. -/
theorem IpRun.dvd (h : IpRun Stp D x k ka kf kr N0 P Bad c m0) (t : Nat) : 2 ^ P.k ∣ P.first + t * 2 ^ P.k := by
  refine Nat.dvd_add ?_ (Nat.dvd_mul_left _ _)
  rw [h.site.first, h.site.logRows]
  exact h.site.shape.first

omit [Host] in
theorem firsts_succ (i : Nat) : firsts P (i + 1) = firsts P i ++ [P.first + i * 2 ^ P.k] := by
  unfold firsts
  rw [List.range_succ, List.map_append]
  rfl

/-- A byte of the heap is one of the heap at the entry, or one that the runtime could hand out there. -/
theorem Alone.byte (A : Alone D x k ka kf P B c m0 i γ M) {q : BitVec 64} (hq : JobByte P.J P.H M q) :
    JobByte P.J P.H D.mem q ∨ LocalJob.S0 D q := by
  have g : IpGlob D x (aloneParts D P) M γ := A.rep.2.2.2
  rcases hq with hq | ⟨b, hb, hin⟩
  · exact .inl (.inl hq)
  · rcases A.new b hb with h | h | ⟨w, hw, h⟩
    · exact .inl (.inr ⟨b, h, hin⟩)
    · exact .inr (g.pool.since.born b (A.rep.2.1 b hb).1 h q hin)
    · exact .inr (.inr (.inr ⟨w, hw, b, h, hin⟩))

/-- **After an own segment.** -/
theorem Alone.own (h : IpRun Stp D x k ka kf kr N0 P Bad c m0) (A : Alone D x k ka kf P B c m0 i γ st.data.dmem)
    (hO : IpBd k ka kf D x i c m0 e (γ.tok c.worker) st) (hg : GhostStep c.worker γ γ' st.data.dmem M')
    (hh : ∀ b, HeldBlock D.T γ' b → HeldBlock D.T γ b) (hG : GhostOk D.rt D.T γ' M')
    (g : IpGlob D x (aloneParts D P) M' γ')
    (hs : SameOutside st.data.dmem M' fun q => Wr0 D c m0 γ q ∨ γ.rt.own q ∨ (st.data.dmem.get? q).isNone ∨
      InWords (γ.tok c.worker) q) : Alone D x k ka kf P B c m0 i γ' M' := by
  have t := h.ok
  have g0 : IpGlob D x (aloneParts D P) st.data.dmem γ := A.rep.2.2.2
  have hw := h.co.2.2
  -- the segment writes no byte of the job
  have off : ∀ q, JobByte P.J P.H st.data.dmem q → ¬ (Wr0 D c m0 γ q ∨ γ.rt.own q ∨ (st.data.dmem.get? q).isNone ∨
      InWords (γ.tok c.worker) q) := fun q hq => by
    obtain ⟨-, a1, a2, -, -, a5⟩ := t.job _ _ _ q A.rep hq
    rintro (h1 | h1 | h1 | h1)
    · exact t.ownJob c m0 i e γ st _ q h.co A.rep hO (.inr h1) hq
    · exact a2 h1
    · exact not_none a1 h1
    · exact a5 _ hw h1
  have hj : ∀ q, JobByte P.J P.H st.data.dmem q → M'.get? q = st.data.dmem.get? q := fun q hq => hs q (off q hq)
  have free : ∀ q, (Wr0 D c m0 γ q ∨ γ.rt.own q ∨ (st.data.dmem.get? q).isNone ∨ InWords (γ.tok c.worker) q) →
      AloneFree D c m0 q := by
    rintro q (hx | hx | hx | hx)
    · rcases wr_own hx with hx | hx | hx
      · exact .inl hx
      · exact .inr (.inl hx)
      · exact .inr (.inr (g0.pool.tok _ hw q hx))
    · exact .inr (.inr (g0.pool.since.own q hx))
    · exact .inr (.inr (g0.pool.back hx))
    · exact .inr (.inr (g0.pool.tok _ hw q hx))
  obtain ⟨eH, eJ⟩ := jobByte_same h.reads hj
  have ag : AgreeJH P.J P.H st.data.dmem M' := fun q hq => (hj q hq).symm
  refine ⟨⟨⟨hG, fun b hb => A.rep.1.2 b (by rw [← eH]; exact hb)⟩, fun b hb => ?_, trivial, g⟩,
    fun b hb => by rw [eH]; exact A.old b hb, fun b hb => A.new b (by rw [← eH]; exact hb),
    fun b hb => by rw [eH]; exact A.known b (hh b hb), h.comp.inv _ _ ag A.inv, fun t h1 h2 => ?_,
    fun q hq => (hs q fun hx => hq (.inr (free q hx))).trans (A.same q hq), ?_⟩
  · exact (A.rep.2.1 b (by
      show b ∈ P.H st.data.dmem
      rw [← eH]
      exact hb)).step hg hw
  · obtain ⟨b1, b2, b3⟩ := A.ready t h1 h2
    exact ⟨h.comp.pre _ _ ag _ _ b1, h.comp.notDone _ _ ag _ b2, h.comp.fits _ _ ag _ _ _ b3⟩
  · obtain ⟨d, hd, hdm⟩ := A.rel
    exact ⟨d, hd, fun q hq => (hs q fun hx => hq ⟨fun hx' => off q ((eJ q).mp hx') hx, .inl (free q hx)⟩).trans
      (hdm q fun hx => hq ⟨fun hx' => hx.1 ((eJ q).mp hx'), hx.2⟩)⟩

/-- **The sink can take block `i`**, at the call. -/
theorem Alone.called (h : IpRun Stp D x k ka kf kr N0 P Bad c m0) (A : Alone D x k ka kf P B c m0 i γ m1.dmem)
    (hi : i < c.stop)
    (hC : SinkCallAt D.rt P.S P.sink P.J P.H γ.rt (P.first + i * 2 ^ P.k) (P.blk (P.first + i * 2 ^ P.k)) m1) :
    SinkCalled D.rt P.S P.sink P.j P.J P.H γ.rt P.k (P.first + i * 2 ^ P.k) (P.blk (P.first + i * 2 ^ P.k)) m1 := by
  obtain ⟨p1, p2, p3⟩ := A.ready i (Nat.le_refl _) hi
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16⟩ := hC
  exact ⟨c1, c2, c3, c4, c5, A.inv, p1, p2, p3, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15,
    (h.ok.fresh _ _ _ A.rep).1, c16⟩

/-- **After the sink's call for block `i`**, with the runtime at `σ`. -/
theorem Alone.back (h : IpRun Stp D x k ka kf kr N0 P Bad c m0) (A : Alone D x k ka kf P B c m0 i γ m1.dmem)
    (hE : EntOk (ipTramp D x k ka kf (aloneParts D P)) c m0 i γ m1)
    (hF : IpFrm k D x c m0 i m1 (γ.tok c.worker) m1.dmem) {σ : RtState} (hpc : st'.pc = retOf m1)
    (hrsp : rspOf st'.data = rspOf m1 + 8#64)
    (hr : SinkBack D.rt P.S P.j P.J P.H γ.rt σ (P.first + i * 2 ^ P.k) (P.blk (P.first + i * 2 ^ P.k)) m1 st'.data) :
    IpBd k ka kf D x (i + 1) c m0 0 ((sinkGhost γ σ).tok c.worker) st' ∧
      Alone D x k ka kf P B c m0 (i + 1) (sinkGhost γ σ) st'.data.dmem := by
  have t := h.ok
  have g0 : IpGlob D x (aloneParts D P) m1.dmem γ := A.rep.2.2.2
  have hw := h.co.2.2
  have hi : i < c.stop := hF.hi
  obtain ⟨p1, p2, p3⟩ := A.ready i (Nat.le_refl _) hi
  have hfr := (t.fresh _ _ _ A.rep).1
  obtain ⟨⟨hrel, hpost, hsame⟩, hsv, hdf, hhole⟩ := hr
  have hjob : ∀ q, JobByte P.J P.H m1.dmem q → ¬ D.Local q ∧ (m1.dmem.get? q).isSome ∧ ¬ γ.rt.own q := fun q hq => by
    obtain ⟨a0, a1, a2, -⟩ := t.job _ _ _ q A.rep hq
    exact ⟨a0, a1, a2⟩
  have hstk : ∀ q, scratchRet m1 P.S q → scratchRet m0 D.S q := fun q hq =>
    callee_stk hF.pre.stack.1 hF.pre.stack.2.1 (hF.rsp.trans (fr_zero m0)) h.site.roomSink hq
  have hloc : ∀ q, scratchRet m1 P.S q → D.Local q := fun q hq =>
    LocalJob.scratch_local hF.pre.stk h.co (hstk q hq)
  have hsk : ∀ q, scratchRet m1 P.S q → ((m1.dmem.get? q).isSome ∧ ¬ γ.rt.own q) ∧ ¬ JobByte P.J P.H m1.dmem q :=
    fun q hq => by
      obtain ⟨a1, a2, -⟩ := g0.pool.plain (h.site.entryOk.loc_src (hloc q hq)) (h.site.entryOk.loc _ (hloc q hq)).2
      exact ⟨⟨a1, a2⟩, fun hj => (hjob q hj).1 (hloc q hq)⟩
  have Z : SinkGhost D.rt D.T c.worker P.S P.J P.H γ σ m1 st'.data.dmem :=
    sink_ghost A.rep.1.1 A.rep.2.1 (fun q hq => (hjob q hq).2) hsk hpost hsv.2 hsame
  -- the pool's facts, and the claim's own
  have hrep : (aloneParts D P).Rep st'.data.dmem (sinkGhost γ σ) (aloneS D) := ⟨Z.ghost, fun b hb => by
    rcases Z.heap b hb with hb | hb
    · exact A.rep.1.2 b hb
    · exact .inr fun q hq => hfr q ((hb.2 q hq).imp id .inl)⟩
  obtain ⟨g1, f1, -⟩ := t.frame c m0 i m1 γ (sinkGhost γ σ) m1.dmem st'.data.dmem (aloneS D) (aloneS D) h.co h.rsp
    A.rep hE hF hrep Z.held Z.step rfl (fun _ hq => hq.1) hhole Z.same fun _ _ => rfl
  have hR : poolRep D (aloneParts D P) (ipTramp D x k ka kf (aloneParts D P)) (fun _ => True) st'.data.dmem
      (sinkGhost γ σ) (aloneS D) := ⟨hrep, Z.held, trivial, g1⟩
  have hoff : ∀ q, RtFrame P.S γ.rt σ 0 noLines noLines m1 q → ¬ P.J q ∧ ¬ HeapAt P.H st'.data.dmem q := fun q hq =>
    ⟨fun hj => Z.off q hq (.inl hj), fun hj => Z.off q hq (.inr hj)⟩
  obtain ⟨r1, r2⟩ := sink_ready h.comp h.reads h.steps (h.dvd i) A.inv p1 p2 p3 hoff hrel
  refine ⟨t.back c m0 i m1 (sinkGhost γ σ) st' (aloneS D) h.co h.rsp hF.lo hi hR hE f1 hpc hrsp
      ⟨hsv.1, fun q hq hm => hsv.2 q (fun hx => ?_) hm⟩ hdf,
    ⟨hR, fun b hb => hpost.heapMono b (A.old b hb), fun b hb => ?_, fun b hb => ?_, r1, fun u h1 h2 => ?_,
      fun q hq => (Z.same q fun hx => hq ?_).trans (A.same q hq), ?_⟩⟩
  · obtain ⟨a1, a2, -⟩ := t.rows _ γ (aloneS D) c m0 i m1 q A.rep h.co hF hE
      (Classical.byContradiction fun hn => hq ⟨hfr q hx, hn⟩)
    rcases HandOver.rtMem_none hx with hx | hx
    · exact a2 hx
    · exact not_none a1 hx
  · rcases Z.heap b hb with hb | hb
    · exact A.new b hb
    · by_cases hl : b ∈ D.σ.live
      · exact .inr (.inr ((g0.pool.since.live b hl).resolve_left hb.1))
      · exact .inr (.inl hl)
  · rcases Z.known b hb with hb | hb
    · exact (A.known b hb).imp id (hpost.heapMono b)
    · exact .inr hb
  · refine r2 _ _ (h.dvd u) (fun he => ?_) (A.ready u (Nat.le_of_succ_le h1) h2)
    have := Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos P.k) (Nat.add_left_cancel he)
    omega
  · rcases hx with hx | hx | hx | hx
    · exact (A.byte hx).imp id fun hx => .inr (.inr hx)
    · exact .inr (.inl (hstk q hx))
    · exact .inr (.inr (.inr (g0.pool.since.own q hx)))
    · exact .inr (.inr (.inr (g0.pool.back hx)))
  · rw [firsts_succ, runBlocks_snoc]
    obtain ⟨d, hd, hdm⟩ := h.comp.step _ _ _ _ _ _ _ p1 (fun q (hq : ¬ JobByte P.J P.H m1.dmem q ∧ _) =>
      ⟨fun hj => hq.1 (.inl hj), fun hj => hq.1 (.inr hj)⟩) hoff A.rel hrel
    refine ⟨d, hd, fun q hq => hdm q fun hx => hq ?_⟩
    rcases hx with ⟨⟨hx, hx'⟩, hn⟩ | hx
    · refine ⟨?_, hx'⟩
      rintro (hj | ⟨b, hb, hin⟩)
      · exact hx (.inl hj)
      · by_cases hb' : b ∈ P.H m1.dmem
        · exact hx (.inr ⟨b, hb', hin⟩)
        · exact hn ⟨b, hb, hb', hin⟩
    · refine ⟨Z.off q hx, ?_⟩
      rcases hx with hx | ⟨hx, -⟩
      · exact .inl (.inl (hstk q (Nat.lt_of_lt_of_le hx (Nat.le_add_right _ _))))
      · refine .inl (.inr (.inr ?_))
        rcases HandOver.rtMem_none hx with hx | hx
        · exact g0.pool.since.own q hx
        · exact g0.pool.back hx

section
variable {Z : MachineState → Prop} {F : Nat → Nat → Ghost → MachineState → Prop}

/-- **The own segments from `e` on, and the sink's call**, for block `i`. -/
theorem Turns.block (h : IpRun Stp D x k ka kf kr N0 P Bad c m0) (H : Turns D x k ka kf P Bad B c m0 Z F)
    (hi : i < c.stop) : ∀ (n e : Nat) (γ : Ghost) (st : MachineState), e + n = 4 →
    IpBd k ka kf D x i c m0 e (γ.tok c.worker) st → Alone D x k ka kf P B c m0 i γ st.data.dmem → F i e γ st →
    Eventually (step1 Host.exe) (fun st' => Z st' ∨ ∃ γ', IpBd k ka kf D x (i + 1) c m0 0 (γ'.tok c.worker) st' ∧
      Alone D x k ka kf P B c m0 (i + 1) γ' st'.data.dmem ∧ F (i + 1) 0 γ' st') st := by
  intro n
  induction n with
  | zero =>
    intro e γ st he hO A hF
    obtain rfl : e = 4 := he
    refine (H.own i 4 γ st (.inl ⟨hi, by decide⟩) hO A hF).bindR fun s hs => ?_
    rcases hs with hs | ⟨fr, ⟨-, γ', a1, a2, -, -, a5, a6, a7, a8⟩, hF'⟩
    · exact .done _ (.inl hs)
    have B := A.own h hO a1 a2 a5 a6 a7
    have hN : nextPos (ipTramp D x k ka kf (aloneParts D P)).np (ipTramp D x k ka kf (aloneParts D P)).ne
        (fun c i ↦ ((aloneParts D P).segs c i).length) c (.own i 4) = some (.call i 0) := by
      show (if i < c.stop then (if 4 + 1 < 5 then some (SinkPos.own i (4 + 1)) else some (.call i 0))
        else if 4 + 1 < 1 then some (.own i (4 + 1)) else none) = _
      rw [ite_eq_left hi]
      rfl
    rw [hN] at a8
    obtain ⟨m1, rfl, b1, b2, -, -, b5⟩ := a8
    exact H.call i γ' m1 B b1 b5 b2 (hF' γ' a5)
  | succ n ih =>
    intro e γ st he hO A hF
    refine (H.own i e γ st (.inl ⟨hi, by omega⟩) hO A hF).bindR fun s hs => ?_
    rcases hs with hs | ⟨fr, ⟨-, γ', a1, a2, -, -, a5, a6, a7, a8⟩, hF'⟩
    · exact .done _ (.inl hs)
    have hN : nextPos (ipTramp D x k ka kf (aloneParts D P)).np (ipTramp D x k ka kf (aloneParts D P)).ne
        (fun c i ↦ ((aloneParts D P).segs c i).length) c (.own i e) = some (.own i (e + 1)) := by
      show (if i < c.stop then (if e + 1 < 5 then some (SinkPos.own i (e + 1)) else some (.call i 0))
        else if e + 1 < 1 then some (.own i (e + 1)) else none) = _
      rw [ite_eq_left hi, ite_eq_left (by omega)]
    rw [hN] at a8
    exact ih (e + 1) γ' s (by omega) a8 (A.own h hO a1 a2 a5 a6 a7) (hF' γ' a5)

/-- **The blocks from `i` on, and the return.** -/
theorem Turns.rest (h : IpRun Stp D x k ka kf kr N0 P Bad c m0) (H : Turns D x k ka kf P Bad B c m0 Z F) :
    ∀ (n i : Nat) (γ : Ghost) (st : MachineState), i + n = c.stop → IpBd k ka kf D x i c m0 0 (γ.tok c.worker) st →
    Alone D x k ka kf P B c m0 i γ st.data.dmem → F i 0 γ st →
    Eventually (step1 Host.exe) (fun st' => Z st' ∨ ∃ γ', IpFin D c m0 (γ'.tok c.worker) st' ∧
      Alone D x k ka kf P B c m0 c.stop γ' st'.data.dmem ∧ F c.stop 1 γ' st') st := by
  intro n
  induction n with
  | zero =>
    intro i γ st hi hO A hF
    obtain rfl : i = c.stop := hi
    refine (H.own c.stop 0 γ st (.inr ⟨rfl, by decide⟩) hO A hF).monoR fun s hs => ?_
    rcases hs with hs | ⟨fr, ⟨-, γ', a1, a2, -, -, a5, a6, a7, a8⟩, hF'⟩
    · exact .inl hs
    have hN : nextPos (ipTramp D x k ka kf (aloneParts D P)).np (ipTramp D x k ka kf (aloneParts D P)).ne
        (fun c i ↦ ((aloneParts D P).segs c i).length) c (.own c.stop 0) = none := by
      show (if c.stop < c.stop then (if 0 + 1 < 5 then some (SinkPos.own c.stop (0 + 1)) else some (.call c.stop 0))
        else if 0 + 1 < 1 then some (.own c.stop (0 + 1)) else none) = _
      rw [ite_eq_right (Nat.lt_irrefl _)]
      rfl
    rw [hN] at a8
    exact .inr ⟨γ', a8, A.own h hO a1 a2 a5 a6 a7, hF' γ' a5⟩
  | succ n ih =>
    intro i γ st hi hO A hF
    refine (H.block h (by omega) 4 0 γ st rfl hO A hF).bindR fun s hs => ?_
    rcases hs with hs | ⟨γ', hO', A', hF'⟩
    · exact .done _ (.inl hs)
    · exact ih (i + 1) γ' s (by omega) hO' A' hF'

/-- **From the closure's entry on all tasks**, to a state of `Z`, or to the return. -/
theorem Turns.run (h : IpRun Stp D x k ka kf kr N0 P Bad c m0) (H : Turns D x k ka kf P Bad B c m0 Z F)
    (hpre : ClaimPre D.S D.job D.cell (fun _ => True) (fun _ => False) (fun _ _ => True) c m0)
    (hid : D.idsOk → WordAt m0.dmem (D.idAt c.worker) 8 c.worker) (hm : m0.dmem = D.mem) (hinv : P.j.Inv D.mem)
    (hready : ∀ t < c.stop, BlockReady P.j P.first P.k P.blk t D.mem)
    (hB : ∀ q, JobByte P.J P.H D.mem q → D.mem.get? q = B.get? q) (hF : F 0 0 (entGhost D) ⟨m0, D.job.entry⟩) :
    Eventually (step1 Host.exe) (fun st => Z st ∨ ∃ γ, IpFin D c m0 (γ.tok c.worker) st ∧
      Alone D x k ka kf P B c m0 c.stop γ st.data.dmem ∧ F c.stop 1 γ st) ⟨m0, D.job.entry⟩ := by
  have t := h.ok
  have E := h.site.entryOk
  obtain ⟨i1, i2, i3⟩ := t.init
  have R : poolRep D (aloneParts D P) (ipTramp D x k ka kf (aloneParts D P)) (fun _ => True) m0.dmem (entGhost D)
      (aloneS D) := by
    rw [hm]
    exact ⟨⟨i1, fun _ hb => .inl hb⟩, i2, trivial, i3⟩
  have hO := t.start c m0 (entGhost D) (aloneS D) h.co (by rw [h.first]; exact Nat.zero_le _) hpre h.rsp hid R
    ⟨D.lines c.worker, by rw [hm]; exact (E.tls _ h.co.2.2).1, rfl⟩ fun _ hne => absurd rfl hne
  rw [h.start] at hO
  refine H.rest h c.stop 0 (entGhost D) ⟨m0, D.job.entry⟩ (Nat.zero_add _) hO
    ⟨R, fun b hb => ?_, fun b hb => .inl ?_, fun b hb => .inl hb, ?_, fun u _ hu => ?_, fun q _ => ?_, ?_⟩ hF
  · rw [hm]
    exact hb
  · rw [← hm]
    exact hb
  · rw [hm]
    exact hinv
  · rw [hm]
    exact hready u hu
  · rw [hm]
  · rw [hm]
    exact ⟨B, h.comp.refl _, fun q hq => Classical.byContradiction fun hn =>
      hq ⟨fun hj => hn (hB q hj), .inr hn⟩⟩

end

/-- **The turns with stops**: `SinkSpec` and the C library's contracts, whose allocations may fail. -/
theorem turns_stop (h : IpRun Stp D x k ka kf kr N0 P Bad c m0) :
    Turns D x k ka kf P Bad B c m0 Stp fun _ _ _ _ => True := by
  refine ⟨fun i e γ st hi hO A _ => ?_, fun i γ m1 A hE hF hC _ => ?_⟩
  · refine (h.lib.quiet (run_data (ip_own (JobPlace.alone h.place) (alone_rep h.reads) h.site.alone h.co hi A.rep hO)
      (.of_inv A.rep.1.1.1.1 fun q hq =>
      (h.ok.ownFoot c m0 i e γ st (aloneS D) q h.co h.rsp A.rep hO hq).2.1))).bindR
      fun s hs => ?_
    rcases hs with hs | hs | hs
    · exact .done _ (.inl (h.stop s hs))
    · exact .done _ (.inr ⟨_, hs, fun _ _ => trivial⟩)
    · exact (h.lib.segEnd hs).monoR fun s' hs' => hs'.elim (fun ⟨fr, hs'⟩ => .inr ⟨fr, hs', fun _ _ => trivial⟩) fun hs' => .inl (h.stop s' hs')
  · refine (sinkSpecR_of_sinkSpec h.sink γ.rt P.k (P.first + i * 2 ^ P.k) (P.blk (P.first + i * 2 ^ P.k)) m1
      (A.called h hF.hi hC)).monoR fun st' hr => ?_
    rcases hr with ⟨hpc, hrsp, ⟨σ, hr1⟩, hr2⟩ | hr
    · obtain ⟨b1, b2⟩ := A.back h hE hF hpc hrsp ⟨hr1, hr2⟩
      exact .inr ⟨_, b1, b2, trivial⟩
    · exact .inl hr

/-- **`DeepPass::in_place`'s closure on one thread**: from its entry on all tasks to a stop, or to its return, where
memory is the sink's effect on all blocks, from `B`. -/
theorem ip_alone (h : IpRun Stp D x k ka kf kr N0 P Bad c m0)
    (hpre : ClaimPre D.S D.job D.cell (fun _ => True) (fun _ => False) (fun _ _ => True) c m0)
    (hid : D.idsOk → WordAt m0.dmem (D.idAt c.worker) 8 c.worker) (hm : m0.dmem = D.mem) (hinv : P.j.Inv D.mem)
    (hready : ∀ t < c.stop, BlockReady P.j P.first P.k P.blk t D.mem)
    (hB : ∀ q, JobByte P.J P.H D.mem q → D.mem.get? q = B.get? q) :
    Eventually (step1 Host.exe) (fun st => Stp st ∨ ∃ γ, IpFin D c m0 (γ.tok c.worker) st ∧
      Alone D x k ka kf P B c m0 c.stop γ st.data.dmem) ⟨m0, D.job.entry⟩ := by
  exact ((turns_stop h).run h hpre hid hm hinv hready hB trivial).monoR fun _ hs => hs.imp_right fun ⟨γ, h1, h2, _⟩ =>
    ⟨γ, h1, h2⟩

end

end

#guard_axioms ip_alone

end ProverX64V3Clmul.Ntt.Deep
