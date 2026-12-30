module

public import ProverX64V3Clmul.Execute.SegWalk.Room
public import ProverX64V3Clmul.Execute.SegWalk.ModelUses
public import ProverX64V3Clmul.Execute.SegWalk.HeapBase.Model
public import ProverX64V3Clmul.Execute.SegWalk.ObsKit.BitsBase
public import ProverX64V3Clmul.Execute.SegWalk.GetKit.Setup
import ProverAsm.Heavy

/-!
# The room after a bit or limb hint's looks (x86-64)

`Room.look`, `Room.bitsBase`: a look and the bits' base (`bitsBaseS`, with a heap pointer's cell one look) each use the room of one event. `g_log_below` only fills the
cache (`gLogBelow_uses`), so `heap_base` uses its look's room (`heapBase_uses`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk

open LeanVM.Prover
open ProverAsm.Runtime
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Execute (bitsBaseS heapBaseS maxCells)
open ProverAsm.Model.Segments ProverAsm.Model.Segments.SegMem

public section

variable {s t : SegMem GPow} {n r b : Nat}

/-- **`heap_base` uses its look's room.** -/
theorem heapBase_uses {cell : Nat} (h : heapBaseS (M := SegMem GPow) cell s = .ok (b, t)) : Uses 1 0 s t := by
  cases hk : ProverAsm.Model.Execute.inK (HeapBase.obsW s cell) with
  | error f => rw [HeapBase.heapBase_notK hk] at h; cases h
  | ok p =>
    rw [HeapBase.heapBase_inK hk, gLogE] at h
    have hu : Uses 1 0 s ((HeapBase.obsS s cell).gLogBelow p maxCells).2 := (Uses.observe s cell).trans (gLogBelow_uses _ p maxCells)
    revert h hu
    generalize (HeapBase.obsS s cell).gLogBelow p maxCells = q
    obtain ⟨_ | e, s1⟩ := q
    · intro h
      cases h
    · intro h hu
      cases h
      exact hu

variable [Kraken.Labels] {E : RunCfg}

/-- **A look uses the room of one event.** -/
theorem Room.look {X : PutKit.PCtx} (h : Room E s (n + 1) r) : Room E (GetKit.soAt s X) n r := h.uses (j := 0) (.observe s X.t)

/-- **The bits' base uses the room of one event at most.** -/
theorem Room.bitsBase {fp len : Nat} {bits : Exec.BitsDest} (h : Room E s (n + 1) r) (hb : bitsBaseS (M := SegMem GPow) fp bits len s = .ok (b, t)) :
    Room E t n r := by
  cases bits with
  | stack base =>
    by_cases hr : fp + base + len ≤ maxCells
    · rw [ObsKit.bits_stack_ok hr] at hb
      cases hb
      exact h.mono (Nat.le_succ n) (Nat.le_refl r)
    · rw [ObsKit.bits_stack_err (Nat.lt_of_not_le hr)] at hb
      cases hb
  | heap p =>
    by_cases hc : fp + p < maxCells
    · rcases hh : heapBaseS (M := SegMem GPow) (fp + p) s with f | ⟨a, s1⟩
      · rw [ObsKit.bits_heap_err hc hh] at hb
        cases hb
      · by_cases hr : a + len ≤ maxCells
        · rw [ObsKit.bits_heap_ok hc hh hr] at hb
          cases hb
          exact h.uses (j := 0) (heapBase_uses hh)
        · rw [ObsKit.bits_heap_run_err hc hh (Nat.lt_of_not_le hr)] at hb
          cases hb
    · rw [ObsKit.bits_heap_cell_err (Nat.le_of_not_lt hc)] at hb
      cases hb

end

end ProverX64V3Clmul.Execute.SegWalk

#guard_axioms ProverX64V3Clmul.Execute.SegWalk.Room.bitsBase
#guard_axioms ProverX64V3Clmul.Execute.SegWalk.Room.look
