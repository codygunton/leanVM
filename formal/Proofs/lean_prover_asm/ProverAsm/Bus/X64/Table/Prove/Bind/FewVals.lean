module

public import ProverAsm.Bus.X64.Table.Prove.Bind.FewTerms
import ProverX64V3Clmul.Whir.Slots.Seg
import ProverAsm.Heavy

/-!
# A fold of few rows: the values of the terms

`vecE_ok`: the loads of a vector are its elements' limbs. `den_fold`: the terms of a folded lane are the limbs of `x + (x + y) · z`.
-/

namespace ProverAsm.Bus.X64.Table.Prove.Bind

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.KeccakGkr.RowsSums

set_option Elab.async false

public section

section
open ProverAsm.FieldE ProverAsm.Statement.Commit
variable [Kraken.Labels] {A : Cut2} {d : MachineData} {g : Nat → BitVec 64} {ret : BitVec 64} {el : Nat → F192}

omit [Kraken.Labels] in
theorem den_one (b : Nat → BitVec 64) (i : Nat) : den b (nms [i]) = b i := by
  show den b [(0, .v i)] = _
  rw [den_cons]
  show (b i <<< 0) ^^^ 0#64 = b i
  simp

omit [Kraken.Labels] in
theorem den_two (b : Nat → BitVec 64) (i j : Nat) : den b (nms [i, j]) = b i ^^^ b j := by
  show den b [(0, .v i), (0, .v j)] = _
  rw [den_cons, den_cons]
  show (b i <<< 0) ^^^ ((b j <<< 0) ^^^ 0#64) = _
  simp

/-- The loads of a vector. -/
theorem vecE_ok (hwf : (A.env g d ret).WFRo) {r : Nat} {a : BitVec 64} (hb : (A.regions g)[r]? = some (a, 192)) {f : Nat → F192} (h : VecW d.dmem a f) {nm : Nat → Nat} (hel : ∀ l < 8, el (nm l) = f l) :
    ∀ p ∈ vecE r nm, p.1.eval (A.env g d ret) = den (limbN el) p.2 := fun p hp ↦ by
  obtain ⟨l, hl, hp⟩ := List.mem_flatMap.mp hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  have hl := List.mem_range.mp hl
  have hq := List.mem_range.mp hq
  rw [den_one]
  unfold limbN
  rw [show (3 * nm l + q) / 3 = nm l by omega, show (3 * nm l + q) % 3 = q by omega, hel l hl]
  refine load_at hwf hb (by unfold vecO; omega) fun t ht ↦ ?_
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact h l hl q hq t ht

omit [Kraken.Labels] in
theorem den_fold (x y z : Nat) (q : Nat) (hq : q < 3) : den (limbN el) (addT (nms [3 * x + q]) (redT [x, y] [z] q)) = limb ((el x).add (mul ((el x).add (el y)) (el z))) q := by
  have z0 : ∀ a : F192, a.add ⟨0, 0, 0⟩ = a := fun a ↦ by simp [F192.add]
  rw [den_addT, den_one, den_redT _ _ hq, limb_add]
  simp only [sumE, List.foldr, z0]
  unfold limbN
  rw [show (3 * x + q) / 3 = x by omega, show (3 * x + q) % 3 = q by omega]

omit [Kraken.Labels] in
theorem x8_congr {a : BitVec 64} {v v' : Nat → LeanVM.Parameters.E} (h : ProverAsm.Contract.Bus.Callees.X8At d.dmem a v) (e : ∀ l < 8, v l = v' l) : ProverAsm.Contract.Bus.Callees.X8At d.dmem a v' := by
  obtain ⟨f, h1, h2⟩ := x8At_iff.mp h
  exact x8At_iff.mpr ⟨f, h1, fun l hl ↦ (h2 l hl).trans (e l hl)⟩

end

end

#guard_axioms vecE_ok
#guard_axioms den_fold

end ProverAsm.Bus.X64.Table.Prove.Bind
