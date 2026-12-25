module

public import ProverAsm.Bus.X64.Products.BIN.Nodes
public import ProverAsm.Bus.X64.Products.R.Exit
public import ProverAsm.Bus.X64.Products.BIN.Fold
public import ProverAsm.Bus.X64.ProductsInto.Kernel.Stage

/-!
# The binary layer's values at 2944

A leaf whose memory holds the fold (`foldsOk`) leaves at `2944(%rsp)` the three values `binVals a y`:
each limb the left node's XOR the reduction of `y·(lo + hi)`'s network (`foldOk_eval`), which is the
limb of the product (`Kernel.net_red`), so the limb of `interp lo hi y = lo + y·(lo + hi)`
(`fold_values`).
-/

namespace ProverAsm.Bus.X64.Products.R

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Statement ProverAsm.Statement.Bus ProverAsm.Bus.X64
open ProverAsm.Bus.X64.ProductsInto (limbW)
open ProverAsm.Bus.X64.ProductsInto.Kernel (lwk lwk_eq net_red net cl ch)
open ProverAsm.Model.Gkr (interp)
open LeanVM.Parameters LeanVM.Prover LeanVM.Protocol.Verifier
open ProverAsm.Statement.Bus.X64

public section

theorem lwk_add {m : Nat} (hm : m < 3) (x y : E) : lwk m (x + y) = lwk m x ^^^ lwk m y := by
  match m, hm with
  | 0, _ => exact ProverAsm.Field.Lanes.k_add _ _
  | 1, _ => exact ProverAsm.Field.Lanes.k_add _ _
  | 2, _ => exact ProverAsm.Field.Lanes.k_add _ _

theorem XLanes.lwk {x : E} {xg : Nat} {g : Nat → BitVec 64} (h : XLanes x xg g) {m : Nat} (hm : m < 3) :
    g (xg + m) = lwk m x := by
  rw [lwk_eq hm]; exact h ⟨m, hm⟩

/-- **A limb of the fold**: tree `t`'s value's limb `m`. -/
theorem fold_limb [Kraken.Labels] {env : Env} {a : ProductsArgs} {y : E} {t : Fin 3} (hk : KidLanes a t env.vars)
    (hy : XLanes y 178 env.vars) {m : Nat} (hm : m < 3) {v : Sym}
    (hv : BIN.foldOk v (160 + 6 * t.val + m) m BIN.yS (BIN.dS t.val) = true) :
    v.eval env = lwk m (interp (kid a t 0) (kid a t 1) y) := by
  rw [BIN.foldOk_eval hv]
  have hY : ∀ m' < 3, (BIN.yS m').eval env = lwk m' y := fun m' h => hy.lwk h
  have hD : ∀ m' < 3, (BIN.dS t.val m').eval env = lwk m' (kid a t 1 + kid a t 0) := fun m' h => by
    show env.vars (163 + 6 * t.val + m') ^^^ env.vars (160 + 6 * t.val + m') = _
    rw [hk.2.lwk h, hk.1.lwk h, lwk_add h]
  rw [net_red hm hY hD, hk.1.lwk hm, interp, lwk_add hm, add_comm (kid a t 1)]

/-- **The fold's values** at `2944` past the local area's base `b` (region 8). -/
theorem fold_values [Kraken.Labels] {env : Env} {Sy : SState} {d : MachineData} (hm : Match env Sy d)
    {b : BitVec 64} (h8 : env.regions[8]? = some (b, 3072)) (hnw : b.toNat + 3072 < 2 ^ 64)
    (hf : BIN.foldsOk Sy = true) {a : ProductsArgs} {y : E} (hk : ∀ u, KidLanes a u env.vars)
    (hy : XLanes y 178 env.vars) : EsAt d.dmem (b + BitVec.ofNat 64 2944) (binVals a y) := by
  have e (o : Nat) (ho : o ≤ 3072) : (b + BitVec.ofNat 64 o).toNat = b.toNat + o :=
    toNat_add_ofNat _ _ (by omega)
  have hone : ∀ t : Fin 3, EsAt d.dmem (b + BitVec.ofNat 64 (2944 + 24 * t.val))
      [interp (kid a t 0) (kid a t 1) y] := by
    intro t
    refine LayoutTables.esAt_of_limbs (by unfold NoWrap; rw [e _ (by omega)]; omega) fun j => ?_
    have hq : 3 * t.val + j.val < 9 := by omega
    obtain ⟨v, hw, hv⟩ := BIN.foldsOk_word hf hq
    have ht : (3 * t.val + j.val) / 3 = t.val := by omega
    have hj : (3 * t.val + j.val) % 3 = j.val := by omega
    rw [ht, hj] at hv
    have hu := usizeAt_of_bytes (word_at hm h8 (off := 2944 + 8 * (3 * t.val + j.val)) (by omega) hw)
    rw [fold_limb (hk t) hy j.isLt hv, lwk_eq j.isLt] at hu
    rw [addr_add, show 2944 + 24 * t.val + 8 * j.val = 2944 + 8 * (3 * t.val + j.val) by omega]
    exact hu
  have h0 := hone 0
  have h1 := hone 1
  have h2 := hone 2
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.mul_zero, Nat.add_zero] at h0 h1 h2
  refine esAt_cons (by unfold NoWrap; rw [e _ (by omega)]; simp; omega) h0 ?_
  rw [addr_add]
  refine esAt_cons (by unfold NoWrap; rw [e _ (by omega)]; simp; omega) h1 ?_
  rw [addr_add]
  refine esAt_cons (by unfold NoWrap; rw [e _ (by omega)]; simp; omega) h2 ⟨by unfold NoWrap; simp; omega, ?_⟩
  intro i hi
  simp at hi

end

end ProverAsm.Bus.X64.Products.R
