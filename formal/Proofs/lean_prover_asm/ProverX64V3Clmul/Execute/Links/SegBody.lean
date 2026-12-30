module

public import ProverX64V3Clmul.Execute.Links.SegGlue
public import ProverX64V3Clmul.Execute.SegWalk.Callees
public import ProverX64V3Clmul.Execute.SegWalk.HeapBase.Descend
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Put.Shared

/-!
# `Segment::link` (x86-64): the run in its body

`SCtx` is the call: its runtime, its callees' stack `S` (`S + 64` for the call: the seven pushes and
a callee's return address), the machine at the entry `m0`. The frame is the 72 bytes at `F`, 64
below the entry's RSP `R`; the body runs at RSP `F + 8`.

`SB c σ h s tb d`: at memory `d`, the run so far is a step of the segment's machine, to `s` in the
tables `h`, the pushes and the return address in place. It is stated at the entry's RSP
(`SCtx.up`: `m0` with memory `d`), where the machine's stack is the call's whole stack.

- `SB.next`: a step writing below the pushes extends the run; `SB.write` one of the body's own
  writes;
- `SB.base`, `SB.off`: the frame, the segment and a part of another region for the walks;
- `SB.callPre`, `SB.ofCall`: a call from the body, and its return.
-/

namespace ProverX64V3Clmul.Execute.Links

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Execute.SegWalk
open ProverX64V3Clmul.Hints
open ProverX64V3Clmul.KeccakGkr (Frame toNat_sub_of_le toNat_add_of_lt not_inRange_of_apart'
  not_isNone_of_isSome scratchRet_iff scratch_iff)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (SegMem)

@[expose] public section

/-- **The call.** -/
structure SCtx where
  rt : Runtime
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

namespace SCtx

variable (c : SCtx)

/-- The segment. -/
abbrev sa : BitVec 64 := reg c.m0 .rdi
/-- The entry's RSP. -/
abbrev R : BitVec 64 := rspOf c.m0
/-- The frame. -/
abbrev F : BitVec 64 := c.R - BitVec.ofNat 64 64
/-- The run of a copy `L` of the push. -/
abbrev lctx (L : Lay) : LCtx := ⟨c.rt, c.S, c.F, c.sa, L⟩

/-- The entry's machine with memory `d`. -/
def up (d : DataMem) : MachineData := { c.m0 with dmem := d }

/-- Below the pushes: the callees' stack and a callee's return address. -/
def Low (p : BitVec 64) : Prop := InRange (c.F - BitVec.ofNat 64 c.S) (c.S + 8) p

/-- The saved registers, by their offsets in the frame. -/
def saved : List (Nat × Reg64) :=
  [(16, .rbx), (24, .r12), (32, .r13), (40, .r14), (48, .r15), (56, .rbp)]

/-- **The call's precondition.** -/
def Pre [Kraken.Labels] : Prop :=
  SegCallPre c.rt (c.S + 64) c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb c.m0

/-- The step from the entry to memory `d`. -/
def Run [Kraken.Labels] (W : BitVec 64 → Prop) (σ1 : RtState) (h1 : SegHdrs) (s1 : SegMem GPow)
    (tb1 : Option GPowHdr) (σ2 : RtState) (h2 : SegHdrs) (s2 : SegMem GPow) (tb2 : Option GPowHdr)
    (m m' : MachineData) : Prop :=
  SegStep c.rt (c.S + 64) σ1 c.sa h1 s1 c.pg c.pgt c.ga c.n c.gh tb1 W σ2 h2 s2 tb2 m m'

end SCtx

/-- **In the body, at memory `d`**: the run from the entry a step to the machine `s1` in the tables
`h1`, on it with the call's stack; the saved registers and the return address in place; the own cells
the entry's. -/
structure SB [Kraken.Labels] (c : SCtx) (σ1 : RtState) (h1 : SegHdrs) (s1 : SegMem GPow)
    (tb1 : Option GPowHdr) (d : DataMem) : Prop where
  step : c.Run (scratch c.m0 (c.S + 64)) c.σ c.h c.s c.tb σ1 h1 s1 tb1 c.m0 (c.up d)
  on : SegOn c.rt (c.S + 64) σ1 c.sa h1 s1 c.pg c.pgt c.ga c.n c.gh tb1 (c.up d)
  saves : ∀ y ∈ SCtx.saved, WordAt d (c.F + BitVec.ofNat 64 y.1) 8 (reg c.m0 y.2).toNat
  retA : ∀ i < 8, d.get? (c.R + BitVec.ofNat 64 i) = c.m0.dmem.get? (c.R + BitVec.ofNat 64 i)
  own : s1.seg.own = c.s.seg.own

end

public section

variable [Kraken.Labels] {c : SCtx}

omit [Kraken.Labels] in
/-- The frame is the 64 bytes below the entry's RSP. -/
theorem SCtx.R_eq (c : SCtx) : c.R = c.F + 64#64 := (BitVec.sub_add_cancel _ _).symm

namespace SCtx.Pre

variable (P : c.Pre)
include P

theorem call : SegCallPre c.rt (c.S + 64) c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb c.m0 := P

theorem on : SegOn c.rt (c.S + 64) c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb c.m0 := P.1
theorem S_le : c.S + 64 ≤ c.R.toNat := P.call.rt.1.1
theorem top : c.R.toNat + 8 ≤ 2 ^ 64 := P.call.rt.1.2.1
theorem F_toNat : c.F.toNat = c.R.toNat - 64 :=
  ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (by have := P.S_le; omega)

theorem base_toNat : (c.F - BitVec.ofNat 64 c.S).toNat = c.R.toNat - 64 - c.S := by
  have := P.S_le
  rw [ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (by rw [P.F_toNat]; omega), P.F_toNat]

theorem F_lt : c.F.toNat + 64 < 2 ^ 64 := by
  have := P.F_toNat; have := P.S_le; have := P.top; omega

/-- A byte below the pushes, as numbers. -/
theorem low_iff {p : BitVec 64} :
    c.Low p ↔ c.R.toNat - 64 - c.S ≤ p.toNat ∧ p.toNat < c.R.toNat - 56 := by
  have := P.S_le; have := P.top
  rw [SCtx.Low, ProverX64V3Clmul.Execute.SegWalk.inRange_toNat (by
    unfold NoWrap; rw [P.base_toNat]; omega), P.base_toNat]
  omega

theorem stack_iff {p : BitVec 64} : scratchRet c.m0 (c.S + 64) p ↔
    c.R.toNat - 64 - c.S ≤ p.toNat ∧ p.toNat < c.R.toNat + 8 := by
  refine (scratchRet_iff P.S_le P.top).trans ?_
  show c.R.toNat - _ ≤ _ ∧ _ < c.R.toNat + 8 ↔ _
  omega

theorem low_stack {p : BitVec 64} (h : c.Low p) : scratchRet c.m0 (c.S + 64) p := by
  rw [P.low_iff] at h; rw [P.stack_iff]; omega

theorem low_scratch {p : BitVec 64} (h : c.Low p) : scratch c.m0 (c.S + 64) p := by
  rw [P.low_iff] at h; rw [scratch_iff P.S_le]
  show c.R.toNat - _ ≤ _ ∧ _ < c.R.toNat
  omega

theorem stack_ro {p : BitVec 64} (h : scratchRet c.m0 (c.S + 64) p) : ¬ RoByte p := fun hr ↦ by
  obtain ⟨x, hin, -, hca, -⟩ := P.on.ro hr
  exact not_inRange_of_apart' hca.1 (stack_noWrap P.call.rt.1) hca.2.1 hin h

/-- A byte of the frame's 72. -/
theorem frame_stack {i : Nat} (hi : i < frameBytes) :
    scratchRet c.m0 (c.S + 64) (c.F + BitVec.ofNat 64 i) := by
  have := P.S_le; have := P.top; have hF := P.F_toNat
  unfold frameBytes at hi
  rw [P.stack_iff, toNat_add_of_lt (by omega), hF]; omega

theorem ret_low {p : BitVec 64} (h : InRange c.F 8 p) : c.Low p := by
  have := P.S_le; have := P.top; have hF := P.F_toNat
  rw [ProverX64V3Clmul.Execute.SegWalk.inRange_toNat (by unfold NoWrap; omega), hF] at h
  rw [P.low_iff]; omega

end SCtx.Pre

variable {σ1 : RtState} {h1 : SegHdrs} {s1 : SegMem GPow} {tb1 : Option GPowHdr} {d : DataMem}

/-- **A byte of the call's stack**: data memory, none of the runtime's, none of the blocks'. -/
theorem SB.stk (B : SB c σ1 h1 s1 tb1 d) {p : BitVec 64} (hp : scratchRet c.m0 (c.S + 64) p) :
    (d.get? p).isSome ∧ ¬ σ1.own p ∧ ¬ InRegions h1.blocks p := by
  refine ⟨mapped_byte (d := d) B.on.rt.1.2.2 hp, B.on.rt.2.2.2.1 p hp, fun ⟨b, hb, hpb⟩ ↦ ?_⟩
  exact not_inRange_of_apart' (B.on.held.disj.1 b (mem_segRegions hb)) (stack_noWrap B.on.rt.1)
    (B.on.stack b (mem_segRegions hb)) hpb hp

/-- **A byte of the call's stack is off the machine's footprint.** -/
theorem _root_.ProverX64V3Clmul.Execute.SegWalk.SegOn.stack_foot {m : MachineData} {S : Nat}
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
theorem SB.next (P : c.Pre) (B : SB c σ1 h1 s1 tb1 d) {W : BitVec 64 → Prop} {σ2 : RtState}
    {h2 : SegHdrs} {s2 : SegMem GPow} {tb2 : Option GPowHdr} {d2 : DataMem}
    (hs : c.Run W σ1 h1 s1 tb1 σ2 h2 s2 tb2 (c.up d) (c.up d2)) (hW : ∀ p, W p → c.Low p)
    (hown : s2.seg.own = s1.seg.own) : SB c σ2 h2 s2 tb2 d2 := by
  have on2 : SegOn c.rt (c.S + 64) σ2 c.sa h2 s2 c.pg c.pgt c.ga c.n c.gh tb2 (c.up d2) :=
    B.on.of_step hs rfl P.call.df fun p hp ↦ P.stack_ro (P.low_stack (hW p hp))
  have hT := P.S_le
  have htop := P.top
  have hF := P.F_toNat
  -- The pushes and the return address.
  have keep : ∀ p, scratchRet c.m0 (c.S + 64) p → ¬ c.Low p → d2.get? p = d.get? p := by
    intro p hp hl
    obtain ⟨hm, hno, hbl⟩ := B.stk hp
    refine hs.frame.2.2.2.1 p ?_
    rintro (ho | (hsw | hT | hw) | hG | hun)
    · exact hno ho
    · exact B.on.stack_foot hp (.inl (segW_foot B.on hsw))
    · exact on2.stack_foot hp (.inr (.inl hT))
    · exact hl (hW p hw)
    · exact hbl hG
    · exact not_isNone_of_isSome hm hun
  refine ⟨?_, on2, fun y hy ↦ ?_, fun i hi ↦ ?_, hown.trans B.own⟩
  · exact (SegStep.trans P.call.rt.2.2.1 P.call.held.live B.step hs B.own fun _ h1 h2 ↦ absurd h1 h2).mono
      fun p hp ↦ hp.elim id fun h ↦ P.low_scratch (hW p h)
  · have hy' : 16 ≤ y.1 ∧ y.1 ≤ 56 := by
      simp only [SCtx.saved, List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    refine WordAt.of_agree (B.saves y hy) fun i hi ↦ ?_
    have e : (c.F + BitVec.ofNat 64 y.1 + BitVec.ofNat 64 i).toNat = c.R.toNat - 64 + y.1 + i := by
      rw [toNat_add_of_lt (by rw [toNat_add_of_lt (by omega)]; omega), toNat_add_of_lt (by omega), hF]
    exact keep _ (by rw [P.stack_iff, e]; omega) (by rw [P.low_iff, e]; omega)
  · have e : (c.R + BitVec.ofNat 64 i).toNat = c.R.toNat + i := toNat_add_of_lt (by omega)
    exact (keep _ (by rw [P.stack_iff, e]; omega) (by rw [P.low_iff, e]; omega)).trans (B.retA i hi)

/-- **The body's own writes**, of the machine's or below the pushes, to a machine held after. -/
theorem SB.write (P : c.Pre) (B : SB c σ1 h1 s1 tb1 d) {X : BitVec 64 → Prop} {h2 : SegHdrs}
    {s2 : SegMem GPow} {d2 : DataMem} (hk : Kept d d2) (hw : SameOutside d d2 X)
    (hX : ∀ p, X p → SegW c.sa h1 s1.seg c.pg c.n p ∨ c.Low p) (hb : h2.blocks = h1.blocks)
    (he : ∀ e ∈ emptyCtrls h2, e ∈ emptyCtrls h1)
    (hh : SegHeld σ1 d2 c.sa h2 s2 c.pg c.pgt c.ga c.n c.gh tb1) (hg : s2.mem.g = s1.mem.g)
    (hown : s2.seg.own = s1.seg.own) : SB c σ1 h2 s2 tb1 d2 := by
  have H := B.on.held
  refine B.next P (W := c.Low) ?_ (fun _ h ↦ h) hown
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
theorem SB.base (P : c.Pre) (B : SB c σ1 h1 s1 tb1 d) : Base c.F c.sa 272 d := by
  have hT := P.S_le
  have htop := P.top
  have hF := P.F_toNat
  have hself : (c.sa, segBytes) ∈ segRegions c.sa c.ga c.pgt c.n c.pg h1 c.gh s1.mem.g :=
    List.mem_cons_self
  have hst : (rspOf (c.up d) - BitVec.ofNat 64 (c.S + 64)).toNat = c.R.toNat - (c.S + 64) :=
    ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (r := c.R) hT
  refine ⟨fun i hi ↦ (B.stk (P.frame_stack hi)).1, by unfold NoWrap frameBytes; omega,
    B.on.held.mapped _ List.mem_cons_self, B.on.held.disj.1 _ hself, ?_⟩
  have := B.on.stack _ hself
  unfold Apart at this ⊢
  unfold frameBytes
  rw [hst] at this
  dsimp only [segBytes] at this
  omega

/-- **A part of another region of the machine**, for the walks. -/
theorem SB.off (P : c.Pre) (B : SB c σ1 h1 s1 tb1 d) {r : Region}
    (hr : r ∈ (segRegions c.sa c.ga c.pgt c.n c.pg h1 c.gh s1.mem.g).tail) {o k : Nat}
    (hle : o + k ≤ r.2) (hk : 0 < k) : Off c.F c.sa 272 d (r.1 + BitVec.ofNat 64 o) k := by
  have hT := P.S_le
  have htop := P.top
  have hF := P.F_toNat
  have hr' : r ∈ segRegions c.sa c.ga c.pgt c.n c.pg h1 c.gh s1.mem.g := List.mem_of_mem_tail hr
  have H := B.on.held
  have hst : (rspOf (c.up d) - BitVec.ofNat 64 (c.S + 64)).toNat = c.R.toNat - (c.S + 64) :=
    ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (r := c.R) hT
  have hsa : Apart c.sa segBytes r.1 r.2 := by
    have hd := H.disj.2
    unfold segRegions at hd hr
    exact (List.pairwise_cons.1 hd).1 r hr
  refine Off.sub (n := r.2) ⟨H.regions_mapped r hr', H.disj.1 r hr', ?_, hsa⟩ hle hk
  have := B.on.stack r hr'
  unfold Apart at this ⊢
  unfold frameBytes
  rw [hst] at this
  omega

/-- **A call from the body**: its return address pushed and nothing else written, it is on the
machine with `S` bytes of stack. -/
theorem SB.callPre (P : c.Pre) (B : SB c σ1 h1 s1 tb1 d) {m1 : MachineData} (hr : rspOf m1 = c.F)
    (hdf : m1.df = false) (hk : Kept d m1.dmem) (hw : SameOutside d m1.dmem (InRange c.F 8)) :
    SegCallPre c.rt c.S σ1 c.sa h1 s1 c.pg c.pgt c.ga c.n c.gh tb1 m1 := by
  have hT := P.S_le
  refine ⟨B.on.descend (j := 64) hr hdf hk fun p hp ↦ hw p fun h ↦ hp (inRange_mono h (by decide)), ?_⟩
  have hal := P.call.align
  have hF := P.F_toNat
  rw [hr, hF]
  show (c.R.toNat - 64) % 16 = 8
  have hal' : c.R.toNat % 16 = 8 := hal
  omega

/-- **The call returned**: the body of the machine the callee left, its result, the callee-saved
registers kept. -/
theorem SB.ofCall (P : c.Pre) (B : SB c σ1 h1 s1 tb1 d) {m1 m2 : MachineData} {s2 : SegMem GPow}
    {ret : SegHdrs → MachineData → Prop} (hr : rspOf m1 = c.F) (hk : Kept d m1.dmem)
    (hw : SameOutside d m1.dmem (InRange c.F 8))
    (hpost : SegCallPost c.rt c.S σ1 c.sa h1 s1 c.pg c.pgt c.ga c.n c.gh tb1 s2 (fun _ ↦ False)
      ret m1 m2) (hown : s2.seg.own = s1.seg.own) :
    ∃ σ2 h2 tb2, SB c σ2 h2 s2 tb2 m2.dmem ∧ ret h2 m2 ∧ WalkMem.SavedRegs m1 m2 := by
  obtain ⟨σ2, h2, tb2, hsv, -, hs2, hret⟩ := SegStep.of_post hpost
  have hT := P.S_le
  have htop := P.top
  have hF := P.F_toNat
  have H := B.on.held
  have hs1 : c.Run (InRange c.F 8) σ1 h1 s1 tb1 σ1 h1 s1 tb1 (c.up d) m1 :=
    SegStep.of_writes (m := c.up d) B.on.rt.2.1 B.on.rt.2.2.1 B.on.rt.2.2.2.2.1 H.live hk hw
      (fun _ hp ↦ .inr hp) (fun p hp ↦ (B.stk (P.low_stack (P.ret_low hp))).2.1)
      (fun l hl i hi hp ↦ P.call.rt.2.2.2.2.2 l hl i hi (P.low_stack (P.ret_low hp)))
      (H.agree hk fun p hp ↦ hw p fun h ↦ B.on.stack_foot (P.low_stack (P.ret_low h)) hp) rfl
      fun p hp ↦ (B.stk (P.low_stack (P.ret_low hp))).1
  have hs := SegStep.trans B.on.rt.2.2.1 H.live hs1 hs2 rfl fun p hp _ ↦ B.stk hp
  refine ⟨σ2, h2, tb2, B.next P (hs.of_same (m2 := c.up m2.dmem) fun _ ↦ rfl) ?_ hown, hret, ⟨hsv, fun _ h ↦ (h trivial).elim⟩⟩
  rintro p (hp | hp | hp)
  · exact P.ret_low hp
  · rw [scratch_iff (by rw [hr]; omega), hr, hF] at hp
    rw [P.low_iff]; omega
  · exact hp.elim

end

end ProverX64V3Clmul.Execute.Links
