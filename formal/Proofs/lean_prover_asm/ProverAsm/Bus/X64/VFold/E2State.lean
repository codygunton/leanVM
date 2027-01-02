module

public import ProverAsm.Bus.X64.VFold.N9State
public meta import ProverAsm.Bus.X64.VFold.N9State
public import ProverAsm.Bus.X64.VFold.Ft

/-!
# `vertical::fold`'s task: the end of the first input group's search: what its walks start from

The definitions and facts of `E2` that do not mention its walks, so that the modules after it need
not wait for them.
-/

namespace ProverAsm.Bus.X64.VFold

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Runtime.X64 ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64.Products
open ProverAsm.Bus.X64.Products.Closure
open ProverAsm.Model.Gkr ProverAsm.Contract.Bus.Callees ProverAsm.Commit.X64
open ProverX64V3Clmul.Bus.FoldClosure4

set_option Elab.async false

@[expose] public section

/-- At the run's end `e2`. -/
structure Pe2 [Host] (S : Nat) (inputs : Fin 3 → Vertical.Input) (dst : Fin 3 → BitVec 64)
    (i : Nat) (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop
    extends Ph S inputs dst i m0 g d,
      End (tOnes inputs i) (ibuf m0 (task inputs i).1) (16 * (2 * (g 31).toNat)) g where
  g47 : g 47 = BitVec.ofNat 64 (2 * (g 31).toNat)
  rc : g 46 = BitVec.ofNat 64 (tOnes inputs i).length

/-- The edge from `f2` to `e2`: `32 g + 16` as `s | 16`. -/
def σE2 : List (Nat × Sym) := σEof (.bin .or .W64 (.var 38) (.lit 16))

/-- The edges to the rows' path from the search: the rows and their count. -/
def σRw : List (Nat × Sym) := [(48, .load 14 8 8), (49, .load 14 16 8)]

/-- The edges to `g2` with the identity staged from the search. -/
def σOnes : List (Nat × Sym) := onesE (.var 47) (.var 37) (.var 46)

theorem or16 {x : Nat} (h : 32 * x + 16 < 2 ^ 64) :
    BitVec.ofNat 64 (32 * x) ||| BitVec.ofNat 64 16 = BitVec.ofNat 64 (32 * x + 16) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt h, show 32 * x = x <<< 5 by rw [Nat.shiftLeft_eq]; ring,
    ← Nat.shiftLeft_add_eq_or_of_lt (by decide)]

theorem ult2 {x n : Nat} (hx : 2 * x < 2 ^ 64) (hn : n < 2 ^ 64) :
    CmpOp.apply .ult .W64 (BitVec.ofNat 64 (2 * x)) (BitVec.ofNat 64 n) = decide (2 * x < n) := by
  rw [ProverAsm.Bus.X64.ProductsInto.bult, toNat_of hx, toNat_of hn]

/-- An input's group covered: the identity. -/
theorem get_cov {x : Vertical.Input} {g : Nat} (h : Vertical.covered x.ones (16 * g) (16 * g + 16) = true) :
    x.get g = Vertical.onesGroup := by
  unfold Vertical.Input.get
  rw [h]; rfl

theorem σRw_ok : (∀ j < 37, σRw.lookup j = none) ∧ σRw.lookup 99 = none := by
  refine ⟨fun j hj => ?_, rfl⟩
  interval_cases j <;> rfl

section
variable [Host] {rt : Runtime} {S : Nat} {inputs : Fin 3 → Vertical.Input} {r : E} {eq : SplitEq}
  {dst : Fin 3 → BitVec 64} {i : Nat} {inp : BitVec 64 → Prop} {m0 : MachineData} {k : Nat}
variable {C : WConf} [WIn C (TaskW S (outs inputs dst i m0) m0)]

/-- The groups' facts at a cut of the search: the input's group count fits. -/
theorem groups_size (hpre : VFoldPre rt S inputs r eq dst i inp m0) {gs : Array (Option Vertical.Group)}
    (hd : (vIn inputs (task inputs i).1).data = .groups gs) :
    dlenOf (vIn inputs (task inputs i).1) = gs.size ∧ gs.size < 2 ^ 64 := by
  obtain ⟨⟨-, hdat, -⟩, -, -⟩ := input_at hpre (task_facts hpre).2.2.2.2.2.2.1
  rw [hd] at hdat
  obtain ⟨-, p, -, -, hnw, -⟩ := hdat
  unfold NoWrap at hnw
  exact ⟨by unfold dlenOf; rw [hd], by omega⟩

/-- The search's last test at `f2`. -/
theorem f2_search (hpre : VFoldPre rt S inputs r eq dst i inp m0) (hS : 8888 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k m0 48 (Out S m0) (Hv inputs dst i m0) f2 (Pf2 S inputs dst i m0) g st) :
    (CmpOp.apply .eq .W64 (idxS.eval (f2.envAt k g st.data)) (BitVec.ofNat 64 0) = true →
      Vertical.covered (tOnes inputs i) (16 * (2 * (g 31).toNat)) (16 * (2 * (g 31).toNat) + 16) = false) ∧
    (CmpOp.apply .eq .W64 (idxS.eval (f2.envAt k g st.data)) (BitVec.ofNat 64 0) = false →
      End (tOnes inputs i) (ibuf m0 (task inputs i).1) (16 * (2 * (g 31).toNat))
        (gOf σE2 (f2.envAt k g st.data))) := by
  have hP := hA.p
  obtain ⟨-, h31, -⟩ := stage_ctx hpre hS rfl rfl rfl hA hP.toPh
  obtain ⟨hrs, hw, hs, hlen⟩ := tOnes_facts hpre (inputs := inputs) (by omega)
  have hbl := hP.toLast.lt
  have hb15 : (f2.envAt k g st.data).base 15 = off (ibuf m0 (task inputs i).1) (16 * (g 39).toNat) := by
    rw [Env.base_eq (show (f2.envAt k g st.data).regions[15]? = some (g 44, 16) from rfl), hP.run]
  exact last_step (A := f2) (k := k) (d := st.data) hP.toLast hs hlen (by omega) (rng_obj hrs hw hbl).2.1.1
    ((rng_load hpre (by omega) hP.mem rfl hrs hw hbl).1 hb15) (t38 := .bin .or .W64 (.var 38) (.lit 16)) (by
      show BinOp.apply .or .W64 (g 38) (BitVec.ofNat 64 16) = _
      rw [hP.ps, show BinOp.apply .or .W64 = fun x y => x ||| y by funext x y; simp [BinOp.apply, low, ext],
        show 16 * (2 * (g 31).toNat) = 32 * (g 31).toNat by ring]
      exact or16 (by omega))

end

end

end ProverAsm.Bus.X64.VFold
