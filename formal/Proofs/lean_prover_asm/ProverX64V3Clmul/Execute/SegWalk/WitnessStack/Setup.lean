module

public import ProverX64V3Clmul.Execute.SegWalk.WitnessStack.Contract
public import ProverX64V3Clmul.Execute.SegWalk.WitnessStack.Walks
public import ProverX64V3Clmul.Execute.SegWalk.FrameAddress.Setup
import Mathlib.Tactic.IntervalCases

/-!
# `walk::<Segment>`'s `WitnessStack` handler (x86-64): the cuts' frame before the loop

The handler's proof runs its cuts before the loop (`WitnessStack.Cuts`, `rsH`) as `At2` over its
own entry `c.m0`, with `fsz = 8`, the outer memory `FrameAddress.Out` (what the callees write
outside the cuts' regions).

- `gE`: the entry's ghosts, `Gh` what every cut before the loop knows of them;
- `entry_at`: the entry is at the cut `entry`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.WitnessStack

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverAsm.Model.Execute (Run)
open FrameAddress (Out NoH frameBytes known_of_wordAt toNat_ofNat_of_wordAt z0
  apart_shrink not_out below_of_window out_frame out_seg out_hint)

@[expose] public section

/-- The popped stream's 40 bytes, stream `sid` of the streams at `sp`. -/
abbrev blk (sp : BitVec 64) (sid : Nat) : BitVec 64 := sp + BitVec.ofNat 64 (40 * sid)

/-- **The entry's ghosts**: the fixed ones of `c.m0` with `fsz = 8`; the segment, the hint, the
popped stream; `fp`, the hint's `base` and `len`, the program, the pc, the streams' pointer and
count, the stream id. -/
def gE [Kraken.Labels] (c : HCtx) (r : Run) (sp : BitVec 64) (base len : Nat) (j : Nat) :
    BitVec 64 :=
  if j < 18 then fixedG c.m0 8 j
  else if j = 20 then c.sa else if j = 21 then c.q else if j = 24 then blk sp c.sid
  else if j = 30 then BitVec.ofNat 64 c.fp else if j = 33 then BitVec.ofNat 64 base
  else if j = 36 then BitVec.ofNat 64 len else if j = 37 then BitVec.ofNat 64 c.prog
  else if j = 38 then BitVec.ofNat 64 c.pc else if j = 39 then sp
  else if j = 41 then BitVec.ofNat 64 r.streams.size
  else if j = 43 then BitVec.ofNat 64 c.sid else 0

/-- **The ghosts every cut before the loop keeps.** -/
structure Gh [Kraken.Labels] (c : HCtx) (r : Run) (sp : BitVec 64) (base len : Nat)
    (g : Nat → BitVec 64) : Prop where
  fb : g 17 = c.R - 8#64
  sa : g 20 = c.sa
  q : g 21 = c.q
  bk : g 24 = blk sp c.sid
  fp : g 30 = BitVec.ofNat 64 c.fp
  bs : g 33 = BitVec.ofNat 64 base
  len : g 36 = BitVec.ofNat 64 len
  prog : g 37 = BitVec.ofNat 64 c.prog
  pc : g 38 = BitVec.ofNat 64 c.pc
  sp : g 39 = sp
  cnt : g 41 = BitVec.ofNat 64 r.streams.size
  sid : g 43 = BitVec.ofNat 64 c.sid

/-- The ghosts `Gh` names. -/
def ghK : List Nat := [17, 20, 21, 24, 30, 33, 36, 37, 38, 39, 41, 43]

/-- The facts at the entry: the ghosts, the entry's memory, the direction flag. -/
def P0 [Kraken.Labels] (c : HCtx) (r : Run) (sp : BitVec 64) (base len : Nat)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Gh c r sp base len g ∧ (∀ p, d.dmem.get? p = c.m0.dmem.get? p) ∧ d.df = false

end

public section

variable [Host] {k : Nat} {c : HCtx} {rd : BitVec 64 → Prop} {r : Run} {sp : BitVec 64}
  {es : Nat → BitVec 64 × Nat} {base len : Nat}

theorem Gh.of_eq {g g' : Nat → BitVec 64} (hg : Gh c r sp base len g)
    (he : ∀ j ∈ ghK, g' j = g j) : Gh c r sp base len g' :=
  ⟨(he 17 (by decide)).trans hg.fb, (he 20 (by decide)).trans hg.sa,
    (he 21 (by decide)).trans hg.q, (he 24 (by decide)).trans hg.bk,
    (he 30 (by decide)).trans hg.fp, (he 33 (by decide)).trans hg.bs,
    (he 36 (by decide)).trans hg.len, (he 37 (by decide)).trans hg.prog,
    (he 38 (by decide)).trans hg.pc, (he 39 (by decide)).trans hg.sp,
    (he 41 (by decide)).trans hg.cnt, (he 43 (by decide)).trans hg.sid⟩

/-- The kept ghosts across an edge whose new ghosts `σ` are none of them. -/
theorem Gh.over {g : Nat → BitVec 64} (hg : Gh c r sp base len g) {σ : List (Nat × Sym)}
    (hσ : ∀ j ∈ ghK, σ.lookup j = none) {B : Cut2} {d : MachineData} :
    Gh c r sp base len (gOf σ (B.envAt k g d)) :=
  hg.of_eq fun j hj ↦ by
    simp only [gOf, sv, hσ j hj, Option.getD_none]
    rfl

/-- The regions of a cut over `rsH`. -/
theorem regions_rsH {B : Cut2} (hrs : B.rs = rsH) {g : Nat → BitVec 64} {d : MachineData} :
    (B.envAt k g d).regions = [(g 17, frameBytes + 8), (g 20, 272), (g 21, 12), (g 24, 40)] := by
  simp [Cut.envAt, Cut.env, Env.ofMachine, Cut.regions, hrs, rsH, frameBytes]

/-- The regions of a cut over `rsH` at ghosts `Gh` holds of. -/
theorem regions_gh {B : Cut2} (hrs : B.rs = rsH) {g : Nat → BitVec 64}
    (hg : Gh c r sp base len g) {d : MachineData} :
    (B.envAt k g d).regions = [(c.R - 8#64, frameBytes + 8), (c.sa, 272), (c.q, 12),
      (blk sp c.sid, 40)] := by
  rw [regions_rsH (k := k) hrs, hg.fb, hg.sa, hg.q, hg.bk]

/-- The bases of a cut over `rsH`. -/
theorem base_gh {B : Cut2} (hrs : B.rs = rsH) {g : Nat → BitVec 64} (hg : Gh c r sp base len g)
    {d : MachineData} :
    (B.envAt k g d).base 0 = c.R - 8#64 ∧ (B.envAt k g d).base 1 = c.sa ∧
      (B.envAt k g d).base 2 = c.q ∧ (B.envAt k g d).base 3 = blk sp c.sid := by
  simp [Env.base, regions_gh (k := k) hrs hg]

theorem gE_gh (H : HandlerPre c) : Gh c r sp base len (gE c r sp base len) where
  fb := by
    show fixedG c.m0 8 17 = _
    simp [fixedG, H.rsp]
  sa := rfl
  q := rfl
  bk := rfl
  fp := rfl
  bs := rfl
  len := rfl
  prog := rfl
  pc := rfl
  sp := rfl
  cnt := rfl
  sid := rfl

theorem gE_fixed (H : HandlerPre c) : Fixed c.m0 8 (gE c r sp base len) where
  regs x := by
    have : x.idx < 18 := by cases x <;> decide
    simp only [gE, this, ↓reduceIte]
    exact fixedG_reg c.m0 8 x
  ret := by simp [gE, fixedG]
  base := by
    have := (gE_gh (r := r) (sp := sp) (base := base) (len := len) H).fb
    rw [this, H.rsp, BitVec.sub_add_cancel]

/-- The entry's region facts: mapped, not wrapping. -/
theorem entry_regions_ok (H : WitnessPre c rd r sp es) :
    AllOf (fun e : BitVec 64 × Nat ↦ Mapped c.m0.dmem e.1 e.2 ∧ NoWrap e.1 e.2)
      [(c.R - 8#64, frameBytes + 8), (c.sa, 272), (c.q, 12), (blk sp c.sid, 40)] := by
  have hmS := H.on.held.mapped (c.sa, segBytes) List.mem_cons_self
  have hnS := H.on.held.disj.1 (c.sa, segBytes) List.mem_cons_self
  have hnQ := H.hint.noWrap
  exact ⟨⟨H.frame.mapped, H.frame.noWrap⟩, ⟨hmS, hnS⟩,
    ⟨fun i hi ↦ H.hint.mapped i (by simp only [hintBytes] at *; omega),
      by simp only [NoWrap, hintBytes] at *; omega⟩, ⟨H.block.mapped, H.block.noWrap⟩, trivial⟩

/-- **The entry's environment is well formed.** -/
theorem entry_wf (H : WitnessPre c rd r sp es) {g : Nat → BitVec 64}
    (hg : Gh c r sp base len g) : (entry.envAt k g c.m0).WFRo := by
  have hreg := regions_gh (k := k) (B := entry) rfl hg (d := c.m0)
  have A01 := H.frame.seg (c.sa, segBytes) List.mem_cons_self
  have A02 := (apart_shrink H.hint.frame (n' := 12) (by decide)).symm
  have A03 := H.block.frame.symm
  have A12 := (apart_shrink (H.hint.seg (c.sa, segBytes) List.mem_cons_self) (n' := 12)
    (by decide)).symm
  have A13 := (H.block.seg (c.sa, segBytes) List.mem_cons_self).symm
  have A23 := (apart_shrink H.block.hint.symm (n := hintBytes) (n' := 12) (by decide))
  refine Env.wf_of_ro (by rw [hreg]; exact entry_regions_ok H) ?_
  intro r r' b b' n n' hr hne h1 h2
  rw [hreg] at h1 h2
  have hr4 : r < 4 := (List.getElem?_eq_some_iff.mp h1).1
  have hr'4 : r' < 4 := (List.getElem?_eq_some_iff.mp h2).1
  have hro : (entry.envAt k g c.m0).roRegions = [2] := rfl
  rw [hro] at hr
  interval_cases r <;> simp at hr <;>
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at h1 <;>
    obtain ⟨rfl, rfl⟩ := h1 <;>
    interval_cases r' <;> simp only [List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.some.injEq, Prod.mk.injEq] at h2 <;> obtain ⟨rfl, rfl⟩ := h2
  all_goals first
    | exact absurd rfl hne
    | exact A01 | exact A02 | exact A03 | exact A01.symm | exact A12 | exact A13
    | exact A03.symm | exact A13.symm | exact A23.symm

/-- **The entry's state matches the cut `entry`.** -/
theorem entry_match (H : WitnessPre c rd r sp es) (hh : HintAt c.m0.dmem c.q base len)
    {g : Nat → BitVec 64} (hg : Gh c r sp base len g) (hfx : Fixed c.m0 8 g) :
    Match (entry.envAt k g c.m0) entry.S c.m0 := by
  obtain ⟨b0, b1, b2, -⟩ := base_gh (k := k) (B := entry) rfl hg (d := c.m0)
  have L := H.locals
  have L2 := H.locals2
  refine Cut2.match_of (fun p hp ↦ ?_) (fun w hw i hi ↦ ?_) (fun p hp ↦ by cases hp)
    (fun p hp ↦ by cases hp) (fun p hp ↦ by cases hp) (fun p hp ↦ by cases hp)
  · simp only [entry, mkCutH, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false] at hp
    rcases hp with (rfl | rfl | rfl | rfl) | rfl
    · show rspOf c.m0 = (entry.envAt k g c.m0).base 0 + BitVec.ofInt 64 8
      rw [b0, H.rsp]; exact (BitVec.sub_add_cancel _ _).symm
    · show reg c.m0 .rdi = (entry.envAt k g c.m0).base 2 + BitVec.ofInt 64 0
      rw [b2, H.rdi]; exact (BitVec.add_zero _).symm
    · show reg c.m0 .r10 = (entry.envAt k g c.m0).base 1 + BitVec.ofInt 64 0
      rw [b1, H.r10]; exact (BitVec.add_zero _).symm
    · show reg c.m0 .r14 = g 43
      rw [hg.sid, H.r14]
    · exact (hfx.regs .r15).symm
  · simp only [entry, mkCutH, wordsH, frameWordsH, hintWords, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false, or_assoc] at hw
    change c.m0.dmem.get? ((entry.envAt k g c.m0).base w.r + BitVec.ofNat 64 (w.off + i)) =
      some (Sym.byteOf (w.v.eval (entry.envAt k g c.m0)) i)
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only at hi ⊢
    · rw [b0]
      refine known_of_wordAt (FrameAddress.frameW (o := 0) (by
        rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact L.seg)) ?_ i hi
      show ((entry.envAt k g c.m0).base 1 + BitVec.ofInt 64 0).toNat = _
      rw [b1, z0, BitVec.add_zero]
    · rw [b0]
      exact known_of_wordAt (FrameAddress.frameW L2.progW)
        (by show (g 37).toNat = _; rw [hg.prog]; exact toNat_ofNat_of_wordAt L2.progW le_rfl) i hi
    · rw [b0]
      exact known_of_wordAt (FrameAddress.frameW L2.pcW)
        (by show (g 38).toNat = _; rw [hg.pc]; exact toNat_ofNat_of_wordAt L2.pcW (by decide))
        i hi
    · rw [b0]
      refine known_of_wordAt (FrameAddress.frameW H.hintW) ?_ i hi
      show ((entry.envAt k g c.m0).base 2 + BitVec.ofInt 64 0).toNat = _
      rw [b2, z0, BitVec.add_zero]
    · rw [b0]
      exact known_of_wordAt (FrameAddress.frameW L.fpW)
        (by show (g 30).toNat = _; rw [hg.fp]; exact toNat_ofNat_of_wordAt L.fpW le_rfl) i hi
    · rw [b0]
      exact known_of_wordAt (FrameAddress.frameW H.streams.count)
        (by show (g 41).toNat = _; rw [hg.cnt]
            exact toNat_ofNat_of_wordAt H.streams.count le_rfl) i hi
    · rw [b0]
      exact known_of_wordAt (FrameAddress.frameW H.streams.ptr) (by show (g 39).toNat = _; rw [hg.sp]) i hi
    · rw [b2]
      exact known_of_wordAt hh.1
        (by show (g 33).toNat = _; rw [hg.bs]; exact toNat_ofNat_of_wordAt hh.1 (by decide)) i hi
    · rw [b2]
      exact known_of_wordAt hh.2
        (by show (g 36).toNat = _; rw [hg.len]; exact toNat_ofNat_of_wordAt hh.2 (by decide))
        i hi

/-- **No byte of a stream's 40 bytes is the callees' outer memory.** -/
theorem _root_.ProverX64V3Clmul.Execute.SegWalk.StreamBlockOk.not_out (H : HFrame c) {a : BitVec 64} (B : StreamBlockOk c rd a) :
    ∀ i < 40, ¬ Out c (a + BitVec.ofNat 64 i) :=
  FrameAddress.not_out H B.noWrap
    (fun i hi ho ↦ B.notOwned _ ⟨_, List.mem_singleton_self _,
      ProverX64V3Clmul.Hints.inRange_off0 hi⟩ ho)
    (by have := B.stack; simp only [streamBytes] at *; unfold Apart at *; omega)
    (fun x hx ↦ B.seg x (by
      rcases List.mem_append.1 hx with h | h <;> simp [segRegions, h]))
    B.table

/-- **A stream's 40 bytes are kept by a step**: data memory, none of the runtime's, of the
segment's writes, of `TABLE`'s or of the handler's. -/
theorem _root_.ProverX64V3Clmul.Execute.SegWalk.StreamBlockOk.keep (H : HFrame c) {a : BitVec 64} (B : StreamBlockOk c rd a) :
    ∀ i < 40, (c.m0.dmem.get? (a + BitVec.ofNat 64 i)).isSome ∧
      ¬ c.σ.own (a + BitVec.ofNat 64 i) ∧ ¬ SegW c.sa c.h c.s.seg c.pg c.n (a + BitVec.ofNat 64 i) ∧
      ¬ TableMem c.tb (a + BitVec.ofNat 64 i) ∧ ¬ c.W (a + BitVec.ofNat 64 i) := by
  intro i hi
  have hq : InRange a 40 (a + BitVec.ofNat 64 i) := ProverX64V3Clmul.Hints.inRange_off0 hi
  have hnO := B.not_out H i hi
  have hnw : NoWrap a 40 := B.noWrap
  have hT1 := H.on.rt.1.1
  have hT2 := H.on.rt.1.2.1
  rw [H.rsp] at hT1 hT2
  refine ⟨B.mapped i hi, fun h ↦ hnO (.inl h), ?_, fun h ↦ hnO (.inr (.inr (.inr (.inr h)))), ?_⟩
  · rintro (h | h | h)
    · exact ProverX64V3Clmul.KeccakGkr.not_inRange_of_apart' hnw
        (H.on.held.disj.1 _ List.mem_cons_self) (B.seg _ List.mem_cons_self) hq h
    · exact hnO (.inr (.inr (.inl h)))
    · exact hnO (.inr (.inr (.inr (.inl h))))
  · rintro (h | h)
    · have hst : NoWrap (c.R - 8#64 - BitVec.ofNat 64 c.S) (c.S + 16) := by
        unfold NoWrap
        rw [BitVec.sub_sub, ← BitVec.ofNat_add, ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (by omega)]
        omega
      have e : rspOf c.m0 - BitVec.ofNat 64 (c.S + 8) = c.R - 8#64 - BitVec.ofNat 64 c.S := by
        rw [H.rsp, BitVec.sub_sub, Nat.add_comm, BitVec.ofNat_add]
      unfold scratchRet at h
      rw [e] at h
      exact ProverX64V3Clmul.KeccakGkr.not_inRange_of_apart' hnw hst B.stack hq h
    · exact ProverX64V3Clmul.KeccakGkr.not_inRange_of_apart' hnw H.frame.noWrap B.frame hq h

/-- **No byte of the popped stream is the callees' outer memory.** -/
theorem out_blk (H : WitnessPre c rd r sp es) :
    ∀ i < 40, ¬ Out c (blk sp c.sid + BitVec.ofNat 64 i) :=
  H.block.not_out H.toHFrame

/-- **The entry is at the cut `entry`**, the ghosts `gE`. -/
theorem entry_at (H : WitnessPre c rd r sp es) (hh : HintAt c.m0.dmem c.q base len) :
    At2 k c.m0 8 (Out c) NoH entry (P0 c r sp base len) (gE c r sp base len)
      ⟨c.m0, Host.addrOf (k + 886)⟩ where
  pc := rfl
  fixed := gE_fixed H.toHandlerPre
  wf := entry_wf H (gE_gh H.toHandlerPre)
  m := entry_match H hh (gE_gh H.toHandlerPre) (gE_fixed H.toHandlerPre)
  kept := fun _ h ↦ h
  frame := fun _ _ ↦ rfl
  outer j b n hr _ := by
    have hreg := regions_gh (k := k) (B := entry) rfl (gE_gh (r := r) (sp := sp) (base := base)
      (len := len) H.toHandlerPre) (d := c.m0)
    have hr' : (entry.envAt k (gE c r sp base len) c.m0).regions[j]? = some (b, n) := hr
    rw [hreg] at hr'
    have hj4 : j < 4 := (List.getElem?_eq_some_iff.mp hr').1
    interval_cases j <;>
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at hr' <;> obtain ⟨rfl, rfl⟩ := hr'
    · exact out_frame H.toHFrame
    · exact out_seg H.toHFrame
    · exact fun i hi ↦ out_hint H.toHandlerPre i (by simp only [hintBytes] at *; omega)
    · exact out_blk H
  born j hj := by cases hj
  p := ⟨gE_gh H.toHandlerPre, fun _ ↦ rfl, H.on.df⟩

end

end ProverX64V3Clmul.Execute.SegWalk.WitnessStack
