module

public import ProverAsm.Bus.X64.Table.Prove.Msg.Swept
public import ProverAsm.Bus.X64.Table.Prove.Msg.AccWalks
import ProverAsm.Bus.X64.Kit
import ProverAsm.Bus.X64.BodyKit.Arith

/-!
# The sum of the workers' slots: the sums' words and their places

- `slotW`, `sumW`: the words of a slot, and of the sum of the first slots. `heldFrom`: the blocks that the slots from `w` on hold.
- `AccAt`: the sums in the loop's registers and frame words. `acc_leaf`, `mem_leaf`: a leaf with the terms of `accTerms`, `memTerms` has them.
-/

namespace ProverAsm.Bus.X64.Table.Prove.Msg

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Bus ProverAsm.Contract.Prove.Cut ProverAsm.Bus.X64.BodyKit ProverAsm.Model.Table
open ProverX64V3Clmul.KeccakGkr.RowsSums (den den_cons Term addT)
open ProverAsm.Bus.X64.Table.Prove.Bind (nfB nfB_sound hasTerms leaf_terms)

set_option Elab.async false

@[expose] public section

/-- Word `j` of the sums in worker `w`'s slot, zero where there are none. -/
def slotW (y : ExpandJob) (d0 : DataMem) (w j : Nat) : BitVec 64 := if wordOf d0 (y.slot w) 8 = 2 ^ 64 - 1 then 0 else BitVec.ofNat 64 (wordOf d0 (off (y.slot w) (32 + 8 * j)) 8)

/-- Word `j` of the sum of the first `w` slots. -/
def sumW (y : ExpandJob) (d0 : DataMem) : Nat → Nat → BitVec 64
  | 0, _ => 0
  | w + 1, j => sumW y d0 w j ^^^ slotW y d0 w j

/-- The blocks that the slots from `w` on hold. -/
def heldFrom (y : ExpandJob) (d0 : DataMem) (w : Nat) : List (BitVec 64 × Nat) := (List.range' w (y.T - w)).flatMap fun w ↦ y.K.H w d0

/-- The groups of `locs` are in the frame, word `j` of them `f j`. -/
def FrWords (c : TCall) (f : Nat → BitVec 64) (locs : List (Nat × Nat)) (m : MachineData) : Prop := ∀ p ∈ locs, ∀ t < 4, FW c m (p.2 + 8 * t) (f (4 * p.1 + t)).toNat

/-- **The sums `f` are in the loop's places.** -/
structure AccAt (c : TCall) (f : Nat → BitVec 64) (m : MachineData) : Prop where
  regs : ∀ p ∈ locR, ∀ j < 8, lane64 (m.zmms.get512 p.2) j = if j < 4 then f (4 * p.1 + j) else 0
  mem : FrWords c f locM m

end

public section

theorem den_names (b : Nat → BitVec 64) (i : Nat) : den b (names [i]) = b i := by
  show (b i <<< 0) ^^^ 0#64 = b i
  simp

theorem den_names2 (b : Nat → BitVec 64) (i j : Nat) : den b (names [i, j]) = b i ^^^ b j := by
  show (b i <<< 0) ^^^ ((b j <<< 0) ^^^ 0#64) = b i ^^^ b j
  simp

theorem heldFrom_zero {y : ExpandJob} {d0 : DataMem} : heldFrom y d0 0 = heldBy y d0 := by
  unfold heldFrom heldBy
  rw [Nat.sub_zero, ← List.range_eq_range']

theorem heldFrom_succ {y : ExpandJob} {d0 : DataMem} {w : Nat} (hw : w < y.T) : heldFrom y d0 w = y.K.H w d0 ++ heldFrom y d0 (w + 1) := by
  unfold heldFrom
  rw [show y.T - w = (y.T - (w + 1)) + 1 by omega, List.range'_succ, List.flatMap_cons]

theorem heldFrom_end {y : ExpandJob} {d0 : DataMem} : heldFrom y d0 y.T = [] := by
  unfold heldFrom
  rw [Nat.sub_self]
  rfl

section
variable [Kraken.Labels] {c : TCall} {A : Cut2} {g : Nat → BitVec 64} {d m : MachineData} {ret : BitVec 64} {S : SState} {e : List (Sym × List Term)} {b : Nat → BitVec 64} {t : Nat → List Term}

/-- A leaf has the groups in the frame. -/
theorem mem_leaf (H : HomeC c) (hm : Match (A.env g d ret) S m) (he : ∀ p ∈ e, p.1.eval (A.env g d ret) = den b p.2) {locs : List (Nat × Nat)} (h : memTerms A S e locs t = true) (hr : (A.regions g)[0]? = some (frameReg c.m0)) :
    FrWords c (fun j ↦ den b (t j)) locs m := fun p hp u hu ↦ by
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp h p hp) u (List.mem_range.mpr hu)
  have h2 := leaf_terms hm he h1 hr
  rwa [show (frameReg c.m0).1 + BitVec.ofNat 64 (p.2 + 8 * u + 8) = gf c.m0 (p.2 + 8 * u) from H.slot _] at h2

/-- **A leaf has the sums.** -/
theorem acc_leaf (H : HomeC c) (hm : Match (A.env g d ret) S m) (he : ∀ p ∈ e, p.1.eval (A.env g d ret) = den b p.2) (h : accTerms A S e t = true) (hr : (A.regions g)[0]? = some (frameReg c.m0)) :
    AccAt c (fun j ↦ den b (t j)) m := by
  obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
  refine ⟨fun p hp j hj ↦ ?_, mem_leaf H hm he h2 hr⟩
  have h3 := List.all_eq_true.mp h1 p hp
  unfold regTerms at h3
  split at h3
  swap
  · cases h3
  rename_i ls hls
  have h4 := List.all_eq_true.mp h3 j (List.mem_range.mpr hj)
  split at h4
  swap
  · cases h4
  rename_i l hl
  rw [hm.vregs _ _ hls j (show 64 * j < 512 by omega), nfB_sound he hl, ProverX64V3Clmul.KeccakGkr.RowsSums.eq_of_addT (of_decide_eq_true h4)]
  split <;> rfl

end

end

#guard_axioms acc_leaf
#guard_axioms heldFrom_succ

end ProverAsm.Bus.X64.Table.Prove.Msg
