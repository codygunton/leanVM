module

public import ProverAsm.Bus.X64.VFold.G3
public import ProverAsm.Bus.X64.VFold.Fast
public meta import ProverAsm.Bus.X64.VFold.G3

/-!
# `vertical::fold`'s task: the second input group's start: what its walks start from

The definitions and facts of `G3Step` that do not mention its walks, so that the modules after it need
not wait for them.
-/

namespace ProverAsm.Bus.X64.VFold

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Runtime.X64 ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64.Products
open ProverAsm.Bus.X64.Products.Closure
open ProverAsm.Model.Gkr ProverAsm.Contract.Bus.Callees ProverAsm.Commit.X64
open ProverAsm.Bus.X64.ProductsInto (badd bult)
open ProverX64V3Clmul.Bus.FoldClosure4

set_option Elab.async false

@[expose] public section

section
variable [Host] {rt : Runtime} {S : Nat} {inputs : Fin 3 → Vertical.Input} {r : E} {eq : SplitEq}
  {dst : Fin 3 → BitVec 64} {i : Nat} {inp : BitVec 64 → Prop} {m0 : MachineData} {k : Nat}
variable {C : WConf} [WIn C (TaskW S (outs inputs dst i m0) m0)]

omit [Host] in
theorem add1 (n : Nat) : BinOp.apply .add .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 1) = BitVec.ofNat 64 (n + 1) := by
  rw [badd, ← BitVec.ofNat_add]

omit [Host] in
theorem ultN {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    CmpOp.apply .ult .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a < b) := by
  rw [bult, toNat_of ha, toNat_of hb]

omit [Host] in
theorem onesσ600_low {j : Nat} (hj : j < 600) : (onesσ 600).lookup j = none := by
  rw [onesσ_eq]
  exact lookup_range'_lt 192 600 j hj

/-- `g2`'s edges' `2 g + 1`. -/
theorem y1_eval {g : Nat → BitVec 64} {d : MachineData} {c : Cut2} (hP : Pg2 S inputs dst i m0 g d) :
    y1.eval (c.envAt k g d) = BitVec.ofNat 64 (2 * (g 31).toNat + 1) := by
  show BinOp.apply .add .W64 (g 47) (BitVec.ofNat 64 1) = _
  rw [hP.g47, add1]

/-- `Q3` after an edge from `g2` setting `2 g + 1` and only ghosts below 400. -/
theorem q3_edge {σ : List (Nat × Sym)} (hσ : keeps400 σ = true) (hσ31 : σ.lookup 31 = none)
    (h47 : σ.lookup 47 = some y1) {g : Nat → BitVec 64} {d d' : MachineData} (hP : Pg2 S inputs dst i m0 g d)
    (hPh : Ph S inputs dst i m0 (gOf σ (g2.envAt k g d)) d') : Q3 S inputs dst i m0 (gOf σ (g2.envAt k g d)) d' :=
  q3_of hP hPh (sv_keep hσ31)
    (by show (sv σ 47).eval _ = _; rw [sv, h47, Option.getD_some]; exact y1_eval hP)
    (st1_keep fun q hq => keeps400_lookup hσ hq)

end

end

end ProverAsm.Bus.X64.VFold
