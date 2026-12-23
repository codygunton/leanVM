module

public import ProverX64V3Clmul.Execute.SegWalk.Inverse.Walks
public import ProverX64V3Clmul.Execute.SegWalk.Inverse.Contract
public import ProverX64V3Clmul.Execute.SegWalk.ObsKit.Setup
public import ProverX64V3Clmul.Execute.SegWalk.ObsKit.Err
import Mathlib.Tactic.IntervalCases

/-!
# `walk::<Segment>`'s `Inverse` handler (x86-64): the observe's piece and the entry

The handler's path from its entry to the inverse is a `PutKit` piece (`ObsKit.X`) over the cell
`a = fp + value`, the hint's fields `value` and `dst` its ghosts `60`, `61` (`fs`), its frame
ranges the handler's writes (`fr`, `Contract.fwRs`).

- `IPre`: the handler's precondition and the hint's fields;
- `lpre`: the copy's facts (`PutKit.LPre`) once `a < MAX_CELLS`;
- `entry_at`: the handler's entry is at the cut `entry` (`Inverse.Cuts`), with the kit's facts on
  the entry's machine.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Inverse

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH known_of_wordAt toNat_ofNat_of_wordAt
  out_frame out_seg out_hint apart_shrink wordAt_lt)
open ProverX64V3Clmul.Execute.SegWalk.PutKit (PCtx Gh PF gE LPre regions_rs base_rs)
open ProverX64V3Clmul.Execute.SegWalk.ObsKit (X_exOk ogh)
open ProverAsm.Model.Execute (maxCells)

@[expose] public section

/-- **The hint's fields**: `value` (`4`, ghost 60), `dst` (`8`, ghost 61), each a `u32`. -/
def fs (value dst : Nat) : List (Nat × Nat × Nat) := [(4, 4, value), (8, 4, dst)]

/-- **The observe's piece**: the handler's context, the cell `fp + value`, the hint's fields. -/
def X (c : HCtx) (value dst : Nat) : PCtx := ObsKit.X c (c.fp + value) (fs value dst)

/-- The piece's frame ranges: the handler's writes. -/
abbrev fr : List (Nat × Nat) := fwRs

/-- **The handler's precondition**, the hint's fields. -/
structure IPre [Kraken.Labels] (c : HCtx) (value dst : Nat) : Prop extends HandlerPre c where
  hintAt : HintAt c.m0.dmem c.q value dst

/-- At the entry: the kit's facts on the entry's machine. -/
abbrev PE [Kraken.Labels] (c : HCtx) (value dst : Nat) :
    (Nat → BitVec 64) → MachineData → Prop :=
  PF (X c value dst) fr c.s fun _ ↦ True

end

public section

theorem fr_ok : ∀ q ∈ fr, 0 < q.2 ∧ q.1 + q.2 ≤ 2800 := by decide +kernel

/-- The paths' dirty ranges are the handler's writes. -/
theorem dirty_ok : ObsKit.DirtyIn dirtyRs fwRs = true := by decide +kernel

theorem limErr_ok : ∀ q ∈ limErr, q.1 = 0 ∧ q.2.2 ≤ 2808 := by decide +kernel

variable [Host] {k : Nat} {c : HCtx} {value dst : Nat}

/-- The hint's fields: `u32`s, in its first 12 bytes. -/
theorem IPre.fields (H : IPre c value dst) : ∀ f ∈ fs value dst,
    WordAt c.m0.dmem (c.q + BitVec.ofNat 64 f.1) f.2.1 f.2.2 ∧ f.2.1 ≤ 8 ∧ f.1 + f.2.1 ≤ 12 := by
  intro f hf
  simp only [fs, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl
  · exact ⟨H.hintAt.1, Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩
  · exact ⟨H.hintAt.2, Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩

/-- The numbers the handler adds: `fp`, `value` and `dst`, `u32`s. -/
theorem IPre.nums (H : IPre c value dst) : c.fp < 2 ^ 32 ∧ value < 2 ^ 32 ∧ dst < 2 ^ 32 :=
  ⟨H.locals.fpLt, by simpa using wordAt_lt H.hintAt.1, by simpa using wordAt_lt H.hintAt.2⟩

/-- **The copy's facts** from the handler's, the cell below `MAX_CELLS`. -/
theorem IPre.lpre (H : IPre c value dst) (ht : c.fp + value < maxCells) :
    LPre (X c value dst) fr [] where
  toHFrame := H.toHFrame
  ex := X_exOk
  tlt := by simp only [X, ObsKit.X, maxCells] at ht ⊢; omega
  frIn := PutKit.frIn_of H.toHFrame fr_ok
  osOk := by simp

/-- The ghosts at the entry. -/
theorem gE_gh (H : IPre c value dst) : Gh (X c value dst) (gE (X c value dst)) :=
  PutKit.gE_gh H.toHFrame X_exOk

/-- The entry's regions: the frame, the segment, the hint's 12 bytes. -/
theorem entry_regions (H : IPre c value dst) {d : MachineData} :
    (entry.envAt k (gE (X c value dst)) d).regions =
      [(c.R - 8#64, 2808), (c.sa, 272), (c.q, 12)] := by
  have hg := gE_gh H
  rw [regions_rs (k := k) (B := entry) (rest := [(50, 12)]) rfl, hg.base, hg.sa]
  simp only [List.map_cons, List.map_nil, (ogh hg).q]
  rfl

/-- **The entry's state matches the cut `entry`.** -/
theorem entry_match (H : IPre c value dst) :
    Match (entry.envAt k (gE (X c value dst)) c.m0) entry.S c.m0 := by
  have hg := gE_gh H
  have ho := ogh hg
  have hS := H.on.held.full
  have L := H.locals
  have hreg := entry_regions (k := k) H (d := c.m0)
  have b0 : (entry.envAt k (gE (X c value dst)) c.m0).base 0 = c.R - 8#64 :=
    Env.base_eq (by rw [hreg]; rfl)
  have b1 : (entry.envAt k (gE (X c value dst)) c.m0).base 1 = c.sa :=
    Env.base_eq (by rw [hreg]; rfl)
  have b2 : (entry.envAt k (gE (X c value dst)) c.m0).base 2 = c.q :=
    Env.base_eq (by rw [hreg]; rfl)
  refine Cut2.match_of (fun p hp ↦ ?_) (fun w hw i hi ↦ ?_) (fun p hp ↦ by cases hp)
    (fun p hp ↦ by cases hp) (fun p hp ↦ by cases hp) (fun p hp ↦ by cases hp)
  · simp only [entry, mkCut, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false] at hp
    rcases hp with rfl | rfl | rfl
    · show rspOf c.m0 = (entry.envAt k _ c.m0).base 0 + BitVec.ofInt 64 8
      rw [b0, H.rsp]; exact (BitVec.sub_add_cancel _ _).symm
    · show reg c.m0 .rdi = (entry.envAt k _ c.m0).base 2 + BitVec.ofInt 64 0
      rw [b2, H.rdi]; exact (BitVec.add_zero _).symm
    · exact ((PutKit.gE_fixed (X := X c value dst)).regs .r15).symm
  · change c.m0.dmem.get? ((entry.envAt k _ c.m0).base w.r + BitVec.ofNat 64 (w.off + i)) =
      some (Sym.byteOf (w.v.eval (entry.envAt k _ c.m0)) i)
    simp only [entry, mkCut, words, frameWords, segWords, hintWords,
      List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl <;> dsimp only at hi ⊢
    · rw [b0]
      refine known_of_wordAt (FrameAddress.frameW (o := 0) (by
        rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact L.seg)) ?_ i hi
      show ((entry.envAt k _ c.m0).base 1 + BitVec.ofInt 64 0).toNat = _
      rw [b1, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    · rw [b0]
      exact known_of_wordAt (FrameAddress.frameW H.hintW) (by show (gE _ 50).toNat = _; rw [ho.q])
        i hi
    · rw [b0]
      exact known_of_wordAt (FrameAddress.frameW L.fpW)
        (by show (gE _ 55).toNat = _; rw [ho.fp]
            exact toNat_ofNat_of_wordAt L.fpW le_rfl) i hi
    · rw [b0]
      exact known_of_wordAt (FrameAddress.frameW L.progW)
        (by show (gE _ 56).toNat = _; rw [ho.prog]
            exact toNat_ofNat_of_wordAt L.progW le_rfl) i hi
    · rw [b0]
      exact known_of_wordAt (FrameAddress.frameW L.pcW)
        (by show (gE _ 57).toNat = _; rw [ho.pc]
            exact toNat_ofNat_of_wordAt L.pcW (by decide)) i hi
    · rw [b1]
      exact known_of_wordAt hS.seg.own.1
        (by show (gE _ 40).toNat = _; rw [hg.own0]
            exact toNat_ofNat_of_wordAt hS.seg.own.1 (by decide)) i hi
    · rw [b1]
      exact known_of_wordAt hS.seg.own.2.1
        (by show (gE _ 41).toNat = _; rw [hg.own1]
            exact toNat_ofNat_of_wordAt hS.seg.own.2.1 (by decide)) i hi
    · rw [b1]
      exact known_of_wordAt hS.seg.own.2.2.1
        (by show (gE _ 42).toNat = _; rw [hg.own2]
            exact toNat_ofNat_of_wordAt hS.seg.own.2.2.1 (by decide)) i hi
    · rw [b1]
      exact known_of_wordAt hS.seg.own.2.2.2
        (by show (gE _ 43).toNat = _; rw [hg.own3]
            exact toNat_ofNat_of_wordAt hS.seg.own.2.2.2 (by decide)) i hi
    · rw [b1]
      exact known_of_wordAt hS.pages.1 (by show (gE _ 45).toNat = _; rw [hg.pgt]; rfl) i hi
    · rw [b1]
      exact known_of_wordAt hS.pages.2
        (by show (gE _ 46).toNat = _; rw [hg.n]
            exact toNat_ofNat_of_wordAt hS.pages.2 le_rfl) i hi
    · rw [b1]
      exact known_of_wordAt hS.seg.next.1
        (by show (gE _ 58).toNat = _; rw [ho.next1]
            exact toNat_ofNat_of_wordAt hS.seg.next.1 (by decide)) i hi
    · rw [b1]
      exact known_of_wordAt hS.seg.next.2
        (by show (gE _ 59).toNat = _; rw [ho.next2]
            exact toNat_ofNat_of_wordAt hS.seg.next.2 (by decide)) i hi
    · rw [b2]
      exact known_of_wordAt H.hintAt.1
        (by show (gE _ 60).toNat = _; rw [ho.field 0 (by simp [fs])]
            exact toNat_ofNat_of_wordAt H.hintAt.1 (by decide)) i hi
    · rw [b2]
      exact known_of_wordAt H.hintAt.2
        (by show (gE _ 61).toNat = _; rw [ho.field 1 (by simp [fs])]
            exact toNat_ofNat_of_wordAt H.hintAt.2 (by decide)) i hi

/-- **The entry's environment is well formed.** -/
theorem entry_wf (H : IPre c value dst) : (entry.envAt k (gE (X c value dst)) c.m0).WFRo := by
  have hreg := entry_regions (k := k) H (d := c.m0)
  have hmS := H.on.held.mapped (c.sa, segBytes) List.mem_cons_self
  have hnS := H.on.held.disj.1 (c.sa, segBytes) List.mem_cons_self
  have hnQ := H.hint.noWrap
  have A01 := H.frame.seg (c.sa, segBytes) List.mem_cons_self
  have A02 := (apart_shrink H.hint.frame (n' := 12) (by decide)).symm
  have A12 := (apart_shrink (H.hint.seg (c.sa, segBytes) List.mem_cons_self) (n' := 12)
    (by decide)).symm
  refine Env.wf_of_ro (by
    rw [hreg]
    exact ⟨⟨H.frame.mapped, H.frame.noWrap⟩, ⟨hmS, hnS⟩,
      ⟨fun i hi ↦ H.hint.mapped i (by simp only [hintBytes]; omega),
        by simp only [NoWrap, hintBytes] at *; omega⟩, trivial⟩) ?_
  intro r r' b b' m m' hr hne h1 h2
  rw [hreg] at h1 h2
  have hr3 : r < 3 := (List.getElem?_eq_some_iff.mp h1).1
  have hr'3 : r' < 3 := (List.getElem?_eq_some_iff.mp h2).1
  have hro : (entry.envAt k (gE (X c value dst)) c.m0).roRegions = [2] := rfl
  rw [hro] at hr
  interval_cases r <;> simp at hr <;>
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at h1 <;>
    obtain ⟨rfl, rfl⟩ := h1 <;>
    interval_cases r' <;> simp only [List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.some.injEq, Prod.mk.injEq] at h2 <;> obtain ⟨rfl, rfl⟩ := h2
  all_goals first
    | exact absurd rfl hne
    | exact A01 | exact A02 | exact A12 | exact A01.symm

/-- The entry's regions are data memory at the entry. -/
theorem entry_mapped (H : IPre c value dst) {d : MachineData} :
    ∀ (r : Nat) (b : BitVec 64) (n : Nat),
      (entry.envAt k (gE (X c value dst)) d).regions[r]? = some (b, n) →
      ∀ i < n, (c.m0.dmem.get? (b + BitVec.ofNat 64 i)).isSome := by
  intro r b n hr i hi
  rw [entry_regions H] at hr
  have hr3 : r < 3 := (List.getElem?_eq_some_iff.mp hr).1
  interval_cases r <;>
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at hr <;> obtain ⟨rfl, rfl⟩ := hr
  · exact H.frame.mapped i hi
  · exact H.on.held.mapped (c.sa, segBytes) List.mem_cons_self i hi
  · exact H.hint.mapped i (by simp only [hintBytes]; omega)

/-- **The handler's entry is at the cut `entry`**, with the kit's facts on the entry's machine. -/
theorem entry_at (H : IPre c value dst) :
    At2 k c.m0 8 (Out c) NoH entry (PE c value dst) (gE (X c value dst))
      ⟨c.m0, Host.addrOf (k + 310)⟩ where
  pc := rfl
  fixed := PutKit.gE_fixed (X := X c value dst)
  wf := entry_wf H
  m := entry_match H
  kept := fun _ h ↦ h
  frame := fun _ _ ↦ rfl
  outer r b m hr _ := by
    have hr' : (entry.envAt k (gE (X c value dst)) c.m0).regions[r]? = some (b, m) := hr
    rw [entry_regions H] at hr'
    have hr3 : r < 3 := (List.getElem?_eq_some_iff.mp hr').1
    interval_cases r <;>
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at hr' <;> obtain ⟨rfl, rfl⟩ := hr'
    · exact out_frame H.toHFrame
    · exact out_seg H.toHFrame
    · exact fun i hi ↦ out_hint H.toHandlerPre i (by simp only [hintBytes]; omega)
  born r hr := by cases hr
  p := ⟨gE_gh H, H.on.df, PutKit.stepped_refl H.toHFrame⟩

end

end ProverX64V3Clmul.Execute.SegWalk.Inverse
