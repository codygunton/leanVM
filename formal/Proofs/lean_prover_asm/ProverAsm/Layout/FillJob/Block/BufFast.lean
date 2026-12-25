module

public import ProverAsm.Layout.FillJob.Block.Buf
public import Elf.X64.Sym.Cfg.EdgeFast

/-!
# A row's stores: `slotOk`'s form for the kernel

`slotOk` searches a leaf's writes once for each byte of a slot. `slotOkF` searches them once a slot: the newest write
overlapping the slot (`overlapK`) starts at it, covers it and has its value. `slotOk_of_F` gives `slotOk` back, `slots_of_F` a column's slots.
-/

namespace ProverAsm.Layout.FillJob.Block

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- `slotOk` by one search for the slot. -/
noncomputable def slotOkF (ws : List Write) (r o : Nat) (x v : Sym) (k : Nat) : Bool :=
  match overlapK r (o + 8 * k) 8 ws with
  | some u => Nat.beq u.off (o + 8 * k) && Nat.ble 8 u.n &&
      u.v == Sym.ite (.cmp .eq .W64 x (.lit k)) v (.load r (o + 8 * k) 8)
  | none => false

theorem slotOk_of_F {ws : List Write} {r o : Nat} {x v : Sym} {k : Nat} (h : slotOkF ws r o x v k = true) :
    slotOk ws r o x v k = true := by
  unfold slotOkF at h
  refine List.all_eq_true.mpr fun i hi => ?_
  rw [List.mem_range] at hi
  split at h
  · rename_i u hu
    simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, beq_iff_eq] at h
    obtain ⟨⟨hoff, hn⟩, hv⟩ := h
    rw [overlapK_eq] at hu
    rw [findWrite_some hu (by omega) (by omega) (by omega), hv, hoff, Nat.add_sub_cancel_left]
    exact beq_self_eq_true _
  · cases h

/-- A column's slots (`slotOk`) from their fast checks. -/
theorem slots_of_F {ws : List Write} {r o n : Nat} {x v : Sym}
    (h : ((List.range n).all fun k => slotOkF ws r o x v k) = true) :
    ((List.range n).all fun k => slotOk ws r o x v k) = true :=
  List.all_eq_true.mpr fun k hk => slotOk_of_F (List.all_eq_true.mp h k hk)

end

end ProverAsm.Layout.FillJob.Block
