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

- `opre_of`: `ObsKit.OPre` from the handler's precondition, the other copies of the program and
  the pc (`HintLocals2`), the hint's fields;
- `lpre`: the copy's facts (`PutKit.LPre`) once `a < MAX_CELLS`;
- `hint_mapped`: a cut over the frame, the segment and the hint's 12 bytes is data memory at the
  entry;
- `entry_at`: the handler's entry is at the cut `entry` (`ObsKit.entry_at`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Inverse

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH wordAt_lt)
open ProverX64V3Clmul.Execute.SegWalk.PutKit (PCtx Gh PF gE LPre)
open ProverX64V3Clmul.Execute.SegWalk.ObsKit (OPre EntryShape)
open ProverAsm.Model.Execute (maxCells)

@[expose] public section

/-- **The hint's fields**: `value` (`4`, ghost 60), `dst` (`8`, ghost 61), each a `u32`. -/
def fs (value dst : Nat) : List (Nat × Nat × Nat) := [(4, 4, value), (8, 4, dst)]

/-- **The observe's piece**: the handler's context, the cell `fp + value`, the hint's fields. -/
def X (c : HCtx) (value dst : Nat) : PCtx := ObsKit.X c (c.fp + value) (fs value dst)

/-- The piece's frame ranges: the handler's writes. -/
abbrev fr : List (Nat × Nat) := fwRs

/-- At the entry: the kit's facts on the entry's machine. -/
abbrev PE [Kraken.Labels] (c : HCtx) (value dst : Nat) :
    (Nat → BitVec 64) → MachineData → Prop :=
  ObsKit.PE c (c.fp + value) (fs value dst) fr

end

public section

theorem fr_ok : ∀ q ∈ fr, 0 < q.2 ∧ q.1 + q.2 ≤ 2800 := by decide +kernel

/-- The paths' dirty ranges are the handler's writes. -/
theorem dirty_ok : ObsKit.DirtyIn dirtyRs fwRs = true := by decide +kernel

theorem limErr_ok : ∀ q ∈ limErr, q.1 = 0 ∧ q.2.2 ≤ 2808 := by decide +kernel

/-- **The entry is an entry cut** of `ObsKit`'s shape. -/
theorem entry_shape (value dst : Nat) : EntryShape entry 12 (fs value dst) [] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

variable [Host] {k : Nat} {c : HCtx} {value dst : Nat}

/-- **The path's precondition** (`ObsKit.OPre`): the handler's, the other copies of the program
and the pc, the hint's fields. -/
theorem opre_of (H : HandlerPre c) (hL : HintLocals2 c.m0.dmem c.R c.prog c.pc)
    (hh : HintAt c.m0.dmem c.q value dst) : OPre c 12 (fs value dst) where
  toHandlerPre := H
  locals2 := hL
  fields f hf := by
    simp only [fs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact ⟨hh.1, Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩
    · exact ⟨hh.2, Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩
  nLe := by decide

/-- The numbers the handler adds: `fp`, `value` and `dst`, `u32`s. -/
theorem nums (H : OPre c 12 (fs value dst)) : c.fp < 2 ^ 32 ∧ value < 2 ^ 32 ∧ dst < 2 ^ 32 :=
  ⟨H.locals.fpLt, by simpa using wordAt_lt (H.fields (4, 4, value) (by simp [fs])).1,
    by simpa using wordAt_lt (H.fields (8, 4, dst) (by simp [fs])).1⟩

/-- **The copy's facts** from the handler's, the cell below `MAX_CELLS`. -/
theorem lpre (H : OPre c 12 (fs value dst)) (ht : c.fp + value < maxCells) :
    LPre (X c value dst) fr [] where
  toHFrame := H.toHFrame
  ex := ObsKit.X_exOk
  tlt := by simp only [X, ObsKit.X, maxCells] at ht ⊢; omega
  frIn := PutKit.frIn_of H.toHFrame fr_ok
  osOk := by simp

/-- **A cut over the frame, the segment and the hint's 12 bytes is data memory at the entry.** -/
theorem hint_mapped (H : OPre c 12 (fs value dst)) {B : Cut2} (hrs : B.rs = rsH)
    {g : Nat → BitVec 64} (hg : Gh (X c value dst) g) {d : MachineData} :
    ∀ (r : Nat) (b : BitVec 64) (n : Nat), (B.envAt k g d).regions[r]? = some (b, n) →
      ∀ i < n, (c.m0.dmem.get? (b + BitVec.ofNat 64 i)).isSome := by
  intro r b n hr i hi
  have hreg := PutKit.regions_eq (k := k) (B := B) (rest := [(50, 12)]) hrs hg (d := d)
  rw [hreg] at hr
  simp only [List.map_cons, List.map_nil] at hr
  rw [(ObsKit.ogh hg).q] at hr
  have hr3 : r < 3 := (List.getElem?_eq_some_iff.mp hr).1
  interval_cases r <;>
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at hr <;> obtain ⟨rfl, rfl⟩ := hr
  · exact H.frame.mapped i hi
  · exact H.on.held.mapped (c.sa, segBytes) List.mem_cons_self i hi
  · exact H.hint.mapped i (by simp only [hintBytes]; omega)

/-- **The handler's entry is at the cut `entry`**, with the kit's facts on the entry's machine. -/
theorem entry_at (H : OPre c 12 (fs value dst)) :
    At2 k c.m0 8 (Out c) NoH entry (PE c value dst) (gE (X c value dst))
      ⟨c.m0, Host.addrOf (k + 310)⟩ :=
  ObsKit.entry_at (k := k) H (by simp) (entry_shape value dst)

end

end ProverX64V3Clmul.Execute.SegWalk.Inverse
