module

public import ProverX64V3Clmul.Execute.SegWalk.Callee.ReadK.Env
public import ProverX64V3Clmul.Execute.SegWalk.HeapBase.Descend
public import ProverX64V3Clmul.Execute.SegWalk.OnStep
public import ProverX64V3Clmul.Execute.SegWalk.Ranges

/-!
# `walk::<Segment>::{closure#17}` (x86-64): the run in its body

`RCtx` is the call: its run `E`, its callees' stack `S` (`S + 96` for the call: the six pushes, 40
bytes of locals and a callee's return address), the machine at the entry `m0`. The frame is the 104
bytes at `F`, 96 below the entry's RSP `R`; the body runs at RSP `F + 8`.

`RB c σ h s tb d`: at memory `d`, the run so far is a step of the segment's machine, to `s` in the
tables `h`, the pushes and the return address in place. It is stated at the entry's RSP
(`RCtx.up`: `m0` with memory `d`), where the machine's stack is the call's whole stack.

- `RB.next`: a step writing below the pushes extends the run; `RB.write` one of the body's own
  writes;
- `RB.base`, `RB.off`, `RB.outOff`: the frame, the segment, a part of another region and the result
  for the walks;
- `RB.callPre`, `RB.ofCall`: a call from the body, and its return;
- `RB.finish`: the result written at the return.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.ReadK

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Execute.SegWalk
open ProverX64V3Clmul.Hints
open ProverX64V3Clmul.KeccakGkr (Frame toNat_sub_of_le toNat_add_of_lt not_inRange_of_apart'
  not_isNone_of_isSome scratchRet_iff scratch_iff)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (SegMem)
open ProverX64V3Clmul.Execute.SegWalk.Callee (RAcc)

@[expose] public section

/-- **The call.** -/
structure RCtx where
  E : RunCfg
  S : Nat
  σ : RtState
  h : SegHdrs
  s : SegMem GPow
  pg : Nat → BitVec 64
  pgt : BitVec 64
  ga : BitVec 64
  n : Nat
  gh : GPowHdr
  tb : Option GPowHdr
  m0 : MachineData

namespace RCtx

variable (c : RCtx)

/-- The run's runtime. -/
abbrev rt : Runtime := c.E.rt
/-- The segment. -/
abbrev sa : BitVec 64 := reg c.m0 .rsi
/-- The result. -/
abbrev out : BitVec 64 := reg c.m0 .rdi
/-- The entry's RSP. -/
abbrev R : BitVec 64 := rspOf c.m0
/-- The frame. -/
abbrev F : BitVec 64 := c.R - BitVec.ofNat 64 96

/-- The entry's machine with memory `d`. -/
def up (d : DataMem) : MachineData := { c.m0 with dmem := d }

/-- Below the pushes: the callees' stack, a callee's return address and the locals. -/
def Low (p : BitVec 64) : Prop := InRange (c.F - BitVec.ofNat 64 c.S) (c.S + 48) p

/-- The saved registers, by their offsets in the frame. -/
def saved : List (Nat × Reg64) :=
  [(48, .rbx), (56, .r12), (64, .r13), (72, .r14), (80, .r15), (88, .rbp)]

/-- **The run's bytes that the call takes**: what `ReadKE` asks, and the run's stack and live blocks. -/
structure In [Kraken.Labels] : Prop where
  seg : SegIn c.E (c.S + 96) c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.m0
  out : Owns c.E (InRange c.out faultBytes)
  stk : ∀ d q, c.E.Stk q → c.E.Rd d q ∧ c.E.Wr d q
  live : ∀ σ d, c.rt.Inv σ d → LiveApart σ d → ∀ q, InWords σ.live q → c.E.Rd d q ∧ (¬ c.E.Frozen d q → c.E.Wr d q)
  /-- The segment's lists have room, if the run needs it. -/
  room : Room c.E c.s 1 1

/-- **The call's precondition.** -/
def Pre [Kraken.Labels] : Prop :=
  SegCallPre c.rt (c.S + 96) c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb c.m0 ∧
    SegOutOk c.σ c.m0 (c.S + 96) c.sa c.ga c.pgt c.n c.pg c.h c.gh c.s.mem.g c.tb c.out faultBytes ∧
    c.s.seg.nbump + 1 < 2 ^ 8 ∧ (c.s.slot (u32Arg c.m0 .r8)).1.count + 1 < 2 ^ 32 ∧ c.In

/-- The step from the entry to memory `d`. -/
def Run [Kraken.Labels] (W : BitVec 64 → Prop) (σ1 : RtState) (h1 : SegHdrs) (s1 : SegMem GPow)
    (tb1 : Option GPowHdr) (σ2 : RtState) (h2 : SegHdrs) (s2 : SegMem GPow) (tb2 : Option GPowHdr)
    (m m' : MachineData) : Prop :=
  SegStep c.rt (c.S + 96) σ1 c.sa h1 s1 c.pg c.pgt c.ga c.n c.gh tb1 W σ2 h2 s2 tb2 m m'

end RCtx

/-- **In the body, at memory `d`**: the run from the entry a step to the machine `s1` in the tables
`h1`, on it with the call's stack; the saved registers and the return address in place; the ranges
the entry's. -/
structure RB [Kraken.Labels] (c : RCtx) (σ1 : RtState) (h1 : SegHdrs) (s1 : SegMem GPow)
    (tb1 : Option GPowHdr) (d : DataMem) : Prop where
  step : c.Run (scratch c.m0 (c.S + 96)) c.σ c.h c.s c.tb σ1 h1 s1 tb1 c.m0 (c.up d)
  on : SegOn c.rt (c.S + 96) σ1 c.sa h1 s1 c.pg c.pgt c.ga c.n c.gh tb1 (c.up d)
  saves : ∀ y ∈ RCtx.saved, WordAt d (c.F + BitVec.ofNat 64 y.1) 8 (reg c.m0 y.2).toNat
  retA : ∀ i < 8, d.get? (c.R + BitVec.ofNat 64 i) = c.m0.dmem.get? (c.R + BitVec.ofNat 64 i)
  rng : SegMem.SameRanges c.s s1

end

public section

variable [Kraken.Labels] {c : RCtx}

omit [Kraken.Labels] in
/-- The frame is the 96 bytes below the entry's RSP. -/
theorem RCtx.R_eq (c : RCtx) : c.R = c.F + 96#64 := (BitVec.sub_add_cancel _ _).symm

namespace RCtx.Pre

variable (P : c.Pre)
include P

/-- The run's bytes. -/
theorem acc : c.In := P.2.2.2.2

theorem call : SegCallPre c.rt (c.S + 96) c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb c.m0 := P.1

theorem on : SegOn c.rt (c.S + 96) c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb c.m0 := P.1.1
theorem S_le : c.S + 96 ≤ c.R.toNat := P.call.rt.1.1
theorem top : c.R.toNat + 8 ≤ 2 ^ 64 := P.call.rt.1.2.1
theorem F_toNat : c.F.toNat = c.R.toNat - 96 :=
  ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (by have := P.S_le; omega)

theorem base_toNat : (c.F - BitVec.ofNat 64 c.S).toNat = c.R.toNat - 96 - c.S := by
  have := P.S_le
  rw [ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (by rw [P.F_toNat]; omega), P.F_toNat]

theorem F_lt : c.F.toNat + 96 < 2 ^ 64 := by
  have := P.F_toNat; have := P.S_le; have := P.top; omega

/-- A byte below the pushes, as numbers. -/
theorem low_iff {p : BitVec 64} :
    c.Low p ↔ c.R.toNat - 96 - c.S ≤ p.toNat ∧ p.toNat < c.R.toNat - 48 := by
  have := P.S_le; have := P.top
  rw [RCtx.Low, ProverX64V3Clmul.Execute.SegWalk.inRange_toNat (by
    unfold NoWrap; rw [P.base_toNat]; omega), P.base_toNat]
  omega

theorem stack_iff {p : BitVec 64} : scratchRet c.m0 (c.S + 96) p ↔
    c.R.toNat - 96 - c.S ≤ p.toNat ∧ p.toNat < c.R.toNat + 8 := by
  refine (scratchRet_iff P.S_le P.top).trans ?_
  show c.R.toNat - _ ≤ _ ∧ _ < c.R.toNat + 8 ↔ _
  omega

theorem low_stack {p : BitVec 64} (h : c.Low p) : scratchRet c.m0 (c.S + 96) p := by
  rw [P.low_iff] at h; rw [P.stack_iff]; omega

theorem low_scratch {p : BitVec 64} (h : c.Low p) : scratch c.m0 (c.S + 96) p := by
  rw [P.low_iff] at h; rw [scratch_iff P.S_le]
  show c.R.toNat - _ ≤ _ ∧ _ < c.R.toNat
  omega

theorem stack_ro {p : BitVec 64} (h : scratchRet c.m0 (c.S + 96) p) : ¬ RoByte p := fun hr ↦ by
  obtain ⟨x, hin, -, hca, -⟩ := P.on.ro hr
  exact not_inRange_of_apart' hca.1 (stack_noWrap P.call.rt.1) hca.2.1 hin h

/-- A byte of the frame's 104. -/
theorem frame_stack {i : Nat} (hi : i < fr) :
    scratchRet c.m0 (c.S + 96) (c.F + BitVec.ofNat 64 i) := by
  have := P.S_le; have := P.top; have hF := P.F_toNat
  unfold fr at hi
  rw [P.stack_iff, toNat_add_of_lt (by omega), hF]; omega

theorem ret_low {p : BitVec 64} (h : InRange c.F 8 p) : c.Low p := by
  have := P.S_le; have := P.top; have hF := P.F_toNat
  rw [ProverX64V3Clmul.Execute.SegWalk.inRange_toNat (by unfold NoWrap; omega), hF] at h
  rw [P.low_iff]; omega

/-- The call's stack is the run's. -/
theorem stkE {p : BitVec 64} (h : scratchRet c.m0 (c.S + 96) p) (d : DataMem) : c.E.Rd d p ∧ c.E.Wr d p :=
  P.acc.stk d p (P.acc.seg.stk p h)

/-- The frame and the segment are the run's. -/
theorem ownE (d : DataMem) (q : BitVec 64) (h : InRange c.F fr q ∨ InRange c.sa 272 q) : c.E.Rd d q ∧ c.E.Wr d q := by
  rcases h with h | h
  · have e : c.F + BitVec.ofNat 64 (q - c.F).toNat = q := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
    exact e ▸ P.stkE (P.frame_stack h) d
  · exact P.acc.seg.seg d q h

end RCtx.Pre

variable {σ1 : RtState} {h1 : SegHdrs} {s1 : SegMem GPow} {tb1 : Option GPowHdr} {d : DataMem}

/-- The own cells are the entry's. -/
theorem RB.own (B : RB c σ1 h1 s1 tb1 d) : s1.seg.own = c.s.seg.own := B.rng.1

/-- **An own cell** is the run's. -/
theorem RB.cellE (P : c.Pre) (B : RB c σ1 h1 s1 tb1 d) {k : Nat} (hk : k < pageCells * c.n) (ho : s1.own k = true) (d' : DataMem)
    {q : BitVec 64} (hq : InRange (cellAddr c.pg k) cellBytes q) : c.E.Rd d' q ∧ c.E.Wr d' q :=
  P.acc.seg.own d' q ⟨k, hk, by unfold segOwn; rw [← B.own]; exact ho, hq⟩

/-- **A block of the segment's tables** is the run's. -/
theorem RB.blockE (P : c.Pre) (B : RB c σ1 h1 s1 tb1 d) {b : Region} (hb : b ∈ h1.blocks) {q : BitVec 64}
    (hq : InRange b.1 b.2 q) : c.E.Rd d q ∧ c.E.Wr d q :=
  (P.acc.live σ1 d B.on.rt.2.1 B.on.rt.2.2.1 q ⟨b, (B.on.held.live b hb).1, hq⟩).imp_right fun h ↦
    h (P.acc.seg.not_frozen B.on.held B.step.g hb hq)

/-- **What a call from the body takes.** -/
theorem RB.segIn (P : c.Pre) (B : RB c σ1 h1 s1 tb1 d) {m1 : MachineData} (hr : rspOf m1 = c.F) :
    SegIn c.E c.S c.sa h1 s1 c.pg c.pgt c.ga c.n c.gh m1 where
  stk q hq := P.acc.seg.stk q (P.low_stack (by
    unfold scratchRet at hq
    rw [hr] at hq
    exact Nat.lt_of_lt_of_le hq (by omega)))
  seg := P.acc.seg.seg
  own d q := fun ⟨_, hk, ho, hq⟩ ↦ B.cellE P hk ho d hq
  cells k hk hr := P.acc.seg.cells k hk (B.rng.reads ▸ hr)
  pgt := P.acc.seg.pgt
  ga := P.acc.seg.ga
  gblocks := by rw [B.step.g]; exact P.acc.seg.gblocks
  empty e he := P.acc.seg.empty e (B.step.empty e he)
  consts := P.acc.seg.consts
  pools := P.acc.seg.pools
  frozen := by rw [B.step.g]; exact P.acc.seg.frozen
  paged k hk := P.acc.seg.paged k (by unfold segOwn at hk ⊢; rw [← B.own]; exact hk)

/-- **A byte of the call's stack**: data memory, none of the runtime's, none of the blocks'. -/
theorem RB.stk (B : RB c σ1 h1 s1 tb1 d) {p : BitVec 64} (hp : scratchRet c.m0 (c.S + 96) p) :
    (d.get? p).isSome ∧ ¬ σ1.own p ∧ ¬ InRegions h1.blocks p := by
  refine ⟨mapped_byte (d := d) B.on.rt.1.2.2 hp, B.on.rt.2.2.2.1 p hp, fun ⟨b, hb, hpb⟩ ↦ ?_⟩
  exact not_inRange_of_apart' (B.on.held.disj.1 b (mem_segRegions hb)) (stack_noWrap B.on.rt.1)
    (B.on.stack b (mem_segRegions hb)) hpb hp

/-- **A byte of the call's stack is off the machine's footprint.** -/
theorem notFoot {m : MachineData} {S : Nat}
    (O : SegOn c.rt S σ1 c.sa h1 s1 c.pg c.pgt c.ga c.n c.gh tb1 m) {p : BitVec 64}
    (hp : scratchRet m S p) :
    ¬ Foot c.sa h1 s1 c.pg c.pgt c.ga c.n c.gh tb1 p := by
  have hnw := stack_noWrap O.rt.1
  rintro (⟨x, hx, hin⟩ | (hin | ⟨x, hx, b, hb, hin⟩) | ⟨e, he, hin⟩)
  · exact not_inRange_of_apart' (O.held.disj.1 x hx) hnw (O.stack x hx) hin hp
  · exact not_inRange_of_apart' O.held.table.2.1 hnw O.tableOff.1 hin hp
  · have ht := O.held.table
    rw [hx] at ht
    exact not_inRange_of_apart' (ht.2.2.2.2.2.2.2.2.1.1 b (List.mem_cons_of_mem _ hb)) hnw
      (O.tableOff.2 _ hx b hb) hin hp
  · exact not_inRange_of_apart' (O.held.empty e he).1 hnw (O.emptyStack e he) hin hp

/-- What a call on the segment writes is in the machine's regions. -/
theorem segW_foot {m : MachineData} {S : Nat}
    (O : SegOn c.rt S σ1 c.sa h1 s1 c.pg c.pgt c.ga c.n c.gh tb1 m) {p : BitVec 64}
    (hp : SegW c.sa h1 s1.seg c.pg c.n p) :
    ∃ r ∈ segRegions c.sa c.ga c.pgt c.n c.pg h1 c.gh s1.mem.g, InRange r.1 r.2 p := by
  rcases hp with hin | ⟨b, hb, hin⟩ | hin
  · exact ⟨_, List.mem_cons_self, hin⟩
  · exact ⟨b, mem_segRegions hb, hin⟩
  · exact ownCells_page O.held hin

/-- **A step writing below the pushes extends the run.** -/
theorem RB.next (P : c.Pre) (B : RB c σ1 h1 s1 tb1 d) {W : BitVec 64 → Prop} {σ2 : RtState}
    {h2 : SegHdrs} {s2 : SegMem GPow} {tb2 : Option GPowHdr} {d2 : DataMem}
    (hs : c.Run W σ1 h1 s1 tb1 σ2 h2 s2 tb2 (c.up d) (c.up d2)) (hW : ∀ p, W p → c.Low p)
    (hrng : SegMem.SameRanges s1 s2) : RB c σ2 h2 s2 tb2 d2 := by
  have on2 : SegOn c.rt (c.S + 96) σ2 c.sa h2 s2 c.pg c.pgt c.ga c.n c.gh tb2 (c.up d2) :=
    B.on.of_step hs rfl P.call.df fun p hp ↦ P.stack_ro (P.low_stack (hW p hp))
  have hT := P.S_le
  have htop := P.top
  have hF := P.F_toNat
  -- The pushes and the return address.
  have keep : ∀ p, scratchRet c.m0 (c.S + 96) p → ¬ c.Low p → d2.get? p = d.get? p := by
    intro p hp hl
    obtain ⟨hm, hno, hbl⟩ := B.stk hp
    refine hs.frame.2.2.2.1 p ?_
    rintro (ho | (hsw | hT | hw) | hG | hun)
    · exact hno ho
    · exact notFoot B.on hp (.inl (segW_foot B.on hsw))
    · exact notFoot on2 hp (.inr (.inl hT))
    · exact hl (hW p hw)
    · exact hbl hG
    · exact not_isNone_of_isSome hm hun
  refine ⟨?_, on2, fun y hy ↦ ?_, fun i hi ↦ ?_, B.rng.trans hrng⟩
  · exact (SegStep.trans P.call.rt.2.2.1 P.call.held.live B.step hs B.own fun _ h1 h2 ↦ absurd h1 h2).mono
      fun p hp ↦ hp.elim id fun h ↦ P.low_scratch (hW p h)
  · have hy' : 48 ≤ y.1 ∧ y.1 ≤ 88 := by
      simp only [RCtx.saved, List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    refine WordAt.of_agree (B.saves y hy) fun i hi ↦ ?_
    have e : (c.F + BitVec.ofNat 64 y.1 + BitVec.ofNat 64 i).toNat = c.R.toNat - 96 + y.1 + i := by
      rw [toNat_add_of_lt (by rw [toNat_add_of_lt (by omega)]; omega), toNat_add_of_lt (by omega), hF]
    exact keep _ (by rw [P.stack_iff, e]; omega) (by rw [P.low_iff, e]; omega)
  · have e : (c.R + BitVec.ofNat 64 i).toNat = c.R.toNat + i := toNat_add_of_lt (by omega)
    exact (keep _ (by rw [P.stack_iff, e]; omega) (by rw [P.low_iff, e]; omega)).trans (B.retA i hi)

/-- **The body's own writes**, of the machine's or below the pushes, to a machine held after. -/
theorem RB.write (P : c.Pre) (B : RB c σ1 h1 s1 tb1 d) {X : BitVec 64 → Prop} {h2 : SegHdrs}
    {s2 : SegMem GPow} {d2 : DataMem} (hk : Kept d d2) (hw : SameOutside d d2 X)
    (hX : ∀ p, X p → SegW c.sa h1 s1.seg c.pg c.n p ∨ c.Low p) (hb : h2.blocks = h1.blocks)
    (he : ∀ e ∈ emptyCtrls h2, e ∈ emptyCtrls h1)
    (hh : SegHeld σ1 d2 c.sa h2 s2 c.pg c.pgt c.ga c.n c.gh tb1) (hg : s2.mem.g = s1.mem.g)
    (hrng : SegMem.SameRanges s1 s2) : RB c σ1 h2 s2 tb1 d2 := by
  have H := B.on.held
  refine B.next P (W := c.Low) ?_ (fun _ h ↦ h) hrng
  exact SegStep.of_writes_hdrs (m := c.up d) (m' := c.up d2) B.on.rt.2.1 B.on.rt.2.2.1
    B.on.rt.2.2.2.2.1 H.live hk hw hX
    (fun p hp ↦ (hX p hp).elim (fun h ↦ H.notOwned p (segW_foot B.on h))
      fun h ↦ (B.stk (P.low_stack h)).2.1)
    (fun l hl i hi hp ↦ (hX _ hp).elim (fun h ↦ by
        obtain ⟨r, hr, hin⟩ := segW_foot B.on h
        exact H.got r hr l hl i hi hin)
      fun h ↦ P.call.rt.2.2.2.2.2 l hl i hi (P.low_stack h))
    hb he hh hg fun p hp ↦ (hX p hp).elim (fun h ↦ H.isSome_of_regions (segW_foot B.on h))
      fun h ↦ (B.stk (P.low_stack h)).1

/-- **The frame and the segment**, for the walks. -/
theorem RB.base (P : c.Pre) (B : RB c σ1 h1 s1 tb1 d) : Base c.E c.F c.sa d := by
  have hT := P.S_le
  have htop := P.top
  have hF := P.F_toNat
  have hself : (c.sa, segBytes) ∈ segRegions c.sa c.ga c.pgt c.n c.pg h1 c.gh s1.mem.g :=
    List.mem_cons_self
  have hst : (rspOf (c.up d) - BitVec.ofNat 64 (c.S + 96)).toNat = c.R.toNat - (c.S + 96) :=
    ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (r := c.R) hT
  refine ⟨fun i hi ↦ (B.stk (P.frame_stack hi)).1, by unfold NoWrap fr; omega,
    B.on.held.mapped _ List.mem_cons_self, B.on.held.disj.1 _ hself, ?_, P.ownE⟩
  have := B.on.stack _ hself
  unfold Apart at this ⊢
  unfold fr
  rw [hst] at this
  dsimp only [segBytes] at this
  omega

/-- **A part of another region of the machine**, for the walks. -/
theorem RB.off (P : c.Pre) (B : RB c σ1 h1 s1 tb1 d) {r : Region}
    (hr : r ∈ (segRegions c.sa c.ga c.pgt c.n c.pg h1 c.gh s1.mem.g).tail) {o k : Nat}
    (hle : o + k ≤ r.2) (hk : 0 < k)
    (hrd : ∀ i < k, c.E.Rd d (r.1 + BitVec.ofNat 64 o + BitVec.ofNat 64 i)) : Off c.E c.F c.sa d (r.1 + BitVec.ofNat 64 o) k := by
  have hT := P.S_le
  have htop := P.top
  have hF := P.F_toNat
  have hr' : r ∈ segRegions c.sa c.ga c.pgt c.n c.pg h1 c.gh s1.mem.g := List.mem_of_mem_tail hr
  have H := B.on.held
  have hst : (rspOf (c.up d) - BitVec.ofNat 64 (c.S + 96)).toNat = c.R.toNat - (c.S + 96) :=
    ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (r := c.R) hT
  have hsa : Apart c.sa segBytes r.1 r.2 := by
    have hd := H.disj.2
    unfold segRegions at hd hr
    exact (List.pairwise_cons.1 hd).1 r hr
  refine Off.of_part (n := r.2) ⟨H.regions_mapped r hr', H.disj.1 r hr', ?_, hsa⟩ hle hk hrd
  have := B.on.stack r hr'
  unfold Apart at this ⊢
  unfold fr
  rw [hst] at this
  omega

/-- **A call from the body**: its return address pushed and nothing else written, it is on the
machine with `S` bytes of stack. -/
theorem RB.callPre (P : c.Pre) (B : RB c σ1 h1 s1 tb1 d) {m1 : MachineData} (hr : rspOf m1 = c.F)
    (hdf : m1.df = false) (hk : Kept d m1.dmem) (hw : SameOutside d m1.dmem (InRange c.F 8)) :
    SegCallPre c.rt c.S σ1 c.sa h1 s1 c.pg c.pgt c.ga c.n c.gh tb1 m1 := by
  have hT := P.S_le
  refine ⟨B.on.descend (j := 96) hr hdf hk fun p hp ↦ hw p fun h ↦ hp (Nat.lt_of_lt_of_le h (by decide : 8 ≤ 96)), ?_⟩
  have hal := P.call.align
  have hF := P.F_toNat
  rw [hr, hF]
  show (c.R.toNat - 96) % 16 = 8
  have hal' : c.R.toNat % 16 = 8 := hal
  omega

/-- **The call returned**: the body of the machine the callee left, its result, the callee-saved
registers and the body's locals kept. -/
theorem RB.ofCall (P : c.Pre) (B : RB c σ1 h1 s1 tb1 d) {m1 m2 : MachineData} {s2 : SegMem GPow}
    {ret : SegHdrs → MachineData → Prop} (hr : rspOf m1 = c.F) (hk : Kept d m1.dmem)
    (hw : SameOutside d m1.dmem (InRange c.F 8))
    (hpost : SegCallPost c.rt c.S σ1 c.sa h1 s1 c.pg c.pgt c.ga c.n c.gh tb1 s2 (fun _ ↦ False)
      ret m1 m2) (hrng : SegMem.SameRanges s1 s2) :
    ∃ σ2 h2 tb2, RB c σ2 h2 s2 tb2 m2.dmem ∧ ret h2 m2 ∧
      (∀ r, calleeSaved r = true → m2.regs.get64 r = m1.regs.get64 r) ∧
      ∀ p, InRange (c.F + 8#64) 40 p → m2.dmem.get? p = d.get? p := by
  obtain ⟨σ2, h2, tb2, hsv, -, hs2, hret⟩ := SegStep.of_post hpost
  have hT := P.S_le
  have htop := P.top
  have hF := P.F_toNat
  have H := B.on.held
  have hs1 : c.Run (InRange c.F 8) σ1 h1 s1 tb1 σ1 h1 s1 tb1 (c.up d) m1 :=
    SegStep.of_writes (m := c.up d) B.on.rt.2.1 B.on.rt.2.2.1 B.on.rt.2.2.2.2.1 H.live hk hw
      (fun _ hp ↦ .inr hp) (fun p hp ↦ (B.stk (P.low_stack (P.ret_low hp))).2.1)
      (fun l hl i hi hp ↦ P.call.rt.2.2.2.2.2 l hl i hi (P.low_stack (P.ret_low hp)))
      (H.agree hk fun p hp ↦ hw p fun h ↦ notFoot B.on (P.low_stack (P.ret_low h)) hp) rfl
      fun p hp ↦ (B.stk (P.low_stack (P.ret_low hp))).1
  have hs := SegStep.trans B.on.rt.2.2.1 H.live hs1 hs2 rfl fun p hp _ ↦ B.stk hp
  have B2 : RB c σ2 h2 s2 tb2 m2.dmem := by
    refine B.next P (hs.of_same (m2 := c.up m2.dmem) fun _ ↦ rfl) ?_ hrng
    rintro p (hp | hp | hp)
    · exact P.ret_low hp
    · rw [scratch_iff (by rw [hr]; omega), hr, hF] at hp
      rw [P.low_iff]; omega
    · exact hp.elim
  refine ⟨σ2, h2, tb2, B2, hret, hsv, fun p hp ↦ ?_⟩
  have h8 : (c.F + 8#64).toNat = c.R.toNat - 88 := by
    rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, toNat_add_of_lt (by omega), hF]; omega
  rw [ProverX64V3Clmul.Execute.SegWalk.inRange_toNat (by unfold NoWrap; omega), h8] at hp
  have hst : scratchRet c.m0 (c.S + 96) p := by rw [P.stack_iff]; omega
  obtain ⟨hm, hno, hbl⟩ := B.stk hst
  refine hs.frame.2.2.2.1 p ?_
  rintro (ho | (hsw | hT | hw') | hG | hun)
  · exact hno ho
  · exact notFoot B.on hst (.inl (segW_foot B.on hsw))
  · exact notFoot B2.on hst (.inr (.inl hT))
  · rcases hw' with hq | hq | hq
    · rw [ProverX64V3Clmul.Execute.SegWalk.inRange_toNat (by unfold NoWrap; omega), hF] at hq
      omega
    · rw [scratch_iff (by rw [hr]; omega), hr, hF] at hq
      omega
    · exact hq.elim
  · exact hbl hG
  · exact not_isNone_of_isSome hm hun

/-! ## The return -/

/-- A byte of the result: data memory, none of the runtime's or the segment's blocks'. -/
theorem RCtx.Pre.out0 (P : c.Pre) {p : BitVec 64} (hp : InRange c.out faultBytes p) :
    (c.m0.dmem.get? p).isSome ∧ ¬ c.σ.own p ∧ ¬ InRegions c.h.blocks p := by
  obtain ⟨⟨hm, hnw, hno, -, -⟩, hap, -⟩ := P.2.1
  refine ⟨mapped_byte hm hp, hno p ⟨_, List.mem_singleton_self _, hp⟩, fun ⟨b, hb, hpb⟩ ↦ ?_⟩
  exact not_inRange_of_apart' hnw (P.call.held.disj.1 b (mem_segRegions hb))
    (hap b (mem_segRegions hb)) hp hpb

/-- **The result is apart from the machine**, along the run. -/
theorem RB.outApart (P : c.Pre) (B : RB c σ1 h1 s1 tb1 d) :
    (∀ r ∈ segRegions c.sa c.ga c.pgt c.n c.pg h1 c.gh s1.mem.g, Apart c.out faultBytes r.1 r.2) ∧
      OffTable tb1 [(c.out, faultBytes)] := by
  obtain ⟨⟨hmo, hnwo, hnoo, -, -⟩, hseg, hoff, -⟩ := P.2.1
  have hpos : 0 < faultBytes := by decide
  exact ⟨B.step.apart_regions P.call.held hnwo hpos hmo
      (fun i hi ↦ hnoo _ ⟨_, List.mem_singleton_self _, inRange_off0 hi⟩) hseg,
    OffTable.of_step B.step hnwo hpos hmo (fun _ hp ↦ (P.out0 hp).2.1)
      (fun _ hp ↦ (P.out0 hp).2.2) hoff⟩

/-- **The result**, for the walks. -/
theorem RB.outOff (P : c.Pre) (B : RB c σ1 h1 s1 tb1 d) : Off c.E c.F c.sa d c.out faultBytes := by
  obtain ⟨hmo, hnwo, -, -, hst⟩ := P.2.1.1
  have hT := P.S_le
  have htop := P.top
  have hF := P.F_toNat
  refine ⟨fun i hi ↦ B.step.frame.kept_at (hmo i hi) (P.out0 (inRange_off0 hi)).2.1 (P.out0 (inRange_off0 hi)).2.2, hnwo, ?_,
    apart_symm ((B.outApart P).1 _ List.mem_cons_self), fun i hi ↦ (P.acc.out d _ (inRange_off0 hi)).1⟩
  have hb : (c.R - BitVec.ofNat 64 (c.S + 96)).toNat = c.R.toNat - (c.S + 96) :=
    ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le hT
  have hst' : Apart c.out faultBytes (c.R - BitVec.ofNat 64 (c.S + 96)) (c.S + 96 + 8) := hst
  unfold Apart at hst' ⊢
  unfold fr
  omega

/-- **The result written at the return**: memory changed only in the result's 72 bytes, the
callee-saved registers the entry's, the direction flag clear: `SegCallPost` of the machine `s1`. -/
theorem RB.finish (P : c.Pre) (B : RB c σ1 h1 s1 tb1 d) {st' : MachineData}
    (hk : Kept d st'.dmem) (hw : SameOutside d st'.dmem (InRange c.out faultBytes))
    (hsv : ∀ r, calleeSaved r = true → st'.regs.get64 r = c.m0.regs.get64 r) (hdf : st'.df = false)
    {ret : SegHdrs → MachineData → Prop} (hret : ∀ h', ret h' st') :
    SegCallPost c.rt (c.S + 96) c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb s1
      (InRange c.out faultBytes) ret c.m0 st' := by
  obtain ⟨⟨hmo, hnwo, hnoo, hgoto, -⟩, -, -, hemp⟩ := P.2.1
  obtain ⟨hseg, hoff⟩ := B.outApart P
  have H1 := B.on.held
  -- The result is none of the machine's footprint.
  have hfoot : ∀ p, Foot c.sa h1 s1 c.pg c.pgt c.ga c.n c.gh tb1 p → ¬ InRange c.out faultBytes p := by
    intro p hp hq
    rcases hp with ⟨x, hx, hin⟩ | (hin | ⟨x, hx, b, hb, hin⟩) | ⟨e, he, hin⟩
    · exact not_inRange_of_apart' hnwo (H1.disj.1 x hx) (hseg x hx) hq hin
    · exact not_inRange_of_apart' hnwo H1.table.2.1 (hoff _ List.mem_cons_self).1 hq hin
    · have ht := H1.table
      rw [hx] at ht
      exact not_inRange_of_apart' hnwo (ht.2.2.2.2.2.2.2.2.1.1 b (List.mem_cons_of_mem _ hb))
        ((hoff _ List.mem_cons_self).2 x hx b hb) hq hin
    · exact not_inRange_of_apart' hnwo (H1.empty e he).1 (hemp e (B.step.empty e he)) hq hin
  have hown1 : ∀ p, InRange c.out faultBytes p → ¬ σ1.own p := fun p hp ho ↦ by
    obtain ⟨hm, hno, hbl⟩ := P.out0 hp
    rcases B.step.own ho with h' | h' | h'
    · exact hno h'
    · exact not_isNone_of_isSome hm h'
    · exact hbl h'
  have hs2 : SegStep c.rt (c.S + 96) σ1 c.sa h1 s1 c.pg c.pgt c.ga c.n c.gh tb1
      (InRange c.out faultBytes) σ1 h1 s1 tb1 (c.up d) st' :=
    SegStep.of_writes (m := c.up d) B.on.rt.2.1 B.on.rt.2.2.1 B.on.rt.2.2.2.2.1 H1.live hk hw
      (fun _ hp ↦ .inr hp) hown1 (fun l hl i hi hp ↦ hgoto l hl i hi hp)
      (H1.agree hk fun p hp ↦ hw p (hfoot p hp)) rfl fun p hp ↦ B.step.frame.kept_at (P.out0 hp).1 (P.out0 hp).2.1 (P.out0 hp).2.2
  have hs := SegStep.trans P.call.rt.2.2.1 P.call.held.live B.step hs2 B.own
    fun _ h1 h2 ↦ absurd h1 h2
  exact hs.post (fun r hr ↦ hsv r hr) hdf (fun _ hp ↦ hp) (hret _)

end

end ProverX64V3Clmul.Execute.SegWalk.ReadK
