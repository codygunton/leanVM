module

public import ProverAsm.Bus.X64.VFold.G3WalksState
public import ProverAsm.Bus.X64.VFold.G3StepState

/-!
# `vertical::fold`'s task: the second input group's search: what its walks start from

The definitions and facts of `G3Search` that do not mention its walks, so that the modules after it need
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

section
variable [Host] {rt : Runtime} {S : Nat} {inputs : Fin 3 → Vertical.Input} {r : E} {eq : SplitEq}
  {dst : Fin 3 → BitVec 64} {i : Nat} {inp : BitVec 64 → Prop} {m0 : MachineData} {k : Nat}
variable {C : WConf} [WIn C (TaskW S (outs inputs dst i m0) m0)]

/-- `Q3` after an edge keeping `g` (ghost 31), `2 g + 1` (47) and the first input group staged. -/
theorem Q3.keep {σ : List (Nat × Sym)} (hσ : keeps400 σ = true) (h31 : σ.lookup 31 = none)
    (h47 : σ.lookup 47 = none) {c : Cut2} {g : Nat → BitVec 64} {d d' : MachineData}
    (hQ : Q3 S inputs dst i m0 g d) (hPh : Ph S inputs dst i m0 (gOf σ (c.envAt k g d)) d') :
    Q3 S inputs dst i m0 (gOf σ (c.envAt k g d)) d' := by
  have e31 : gOf σ (c.envAt k g d) 31 = g 31 := gOf_keep c σ h31
  exact { toPh := hPh,
          g47 := by rw [e31, gOf_keep c σ h47]; exact hQ.g47,
          st1 := by rw [st1_keep fun q hq => keeps400_lookup hσ hq, e31]; exact hQ.st1 }

/-- The first input group staged at `G`, whose ghosts from 400 and `g` are `g`'s. -/
theorem Q3.st1_of {g G : Nat → BitVec 64} {d : MachineData} (hQ : Q3 S inputs dst i m0 g d)
    (hG : ∀ q < 192, G (400 + q) = g (400 + q)) (h31 : G 31 = g 31) :
    groupOf (stG G 400) = (vIn inputs (task inputs i).1).get (2 * (G 31).toNat) := by
  rw [h31, ← hQ.st1]
  congr 1
  funext v kk jj
  exact hG _ (by omega)

/-- `Pfo` with group `2 g + 1` the identity, after an edge from a cut with `Q3` staging it. -/
theorem pfo_ones {A : Cut2} {g : Nat → BitVec 64} {d d' : MachineData} (hQ : Q3 S inputs dst i m0 g d)
    (hPh : Ph S inputs dst i m0 (gOf (onesσ 600) (A.envAt k g d)) d')
    (hget : (vIn inputs (task inputs i).1).get (2 * (g 31).toNat + 1) = Vertical.onesGroup) :
    Pfo S inputs dst i m0 (gOf (onesσ 600) (A.envAt k g d)) d' := by
  have k31 : gOf (onesσ 600) (A.envAt k g d) 31 = g 31 := gOf_keep A _ (onesσ600_low (by decide))
  exact { toPh := hPh,
          st1 := hQ.st1_of (fun q hq => gOf_keep A _ (onesσ600_low (by omega))) k31,
          st2 := by rw [stG_ones (fun q hq => onesσ_res 600 hq) hQ.one, k31, hget] }

/-- `Pfo` after the copy of group `2 g + 1` to 7168 from a cut with `Q3`. -/
theorem pfo_copy {g G : Nat → BitVec 64} {d d' : MachineData} (hQ : Q3 S inputs dst i m0 g d)
    (hPh : Ph S inputs dst i m0 G d') (hG : ∀ j < 600, G j = g j)
    (hst : groupOf (stG G 600) = (vIn inputs (task inputs i).1).get (2 * (g 31).toNat + 1)) :
    Pfo S inputs dst i m0 G d' :=
  { toPh := hPh, st1 := hQ.st1_of (fun q hq => hG _ (by omega)) (hG 31 (by decide)),
    st2 := by rw [hG 31 (by decide)]; exact hst }

/-! ## The last probe -/

/-- The search's last test at `f3`. -/
theorem f3_search (hpre : VFoldPre rt S inputs r eq dst i inp m0) (hS : 8888 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k m0 48 (Out S m0) (Hv inputs dst i m0) f3 (Pf3 S inputs dst i m0) g st) :
    (CmpOp.apply .eq .W64 (idxS.eval (f3.envAt k g st.data)) (BitVec.ofNat 64 0) = true →
      Vertical.covered (tOnes inputs i) (16 * (2 * (g 31).toNat + 1)) (16 * (2 * (g 31).toNat + 1) + 16) = false) ∧
    (CmpOp.apply .eq .W64 (idxS.eval (f3.envAt k g st.data)) (BitVec.ofNat 64 0) = false →
      End (tOnes inputs i) (ibuf m0 (task inputs i).1) (16 * (2 * (g 31).toNat + 1))
        (gOf σE (f3.envAt k g st.data))) := by
  have hP := hA.p
  obtain ⟨-, h31, -⟩ := stage_ctx hpre hS rfl rfl rfl hA hP.toPh
  obtain ⟨hrs, hw, hs, hlen⟩ := tOnes_facts hpre (inputs := inputs) (by omega)
  have hbl := hP.toLast.lt
  have hb15 : (f3.envAt k g st.data).base 15 = off (ibuf m0 (task inputs i).1) (16 * (g 39).toNat) := by
    rw [Env.base_eq (show (f3.envAt k g st.data).regions[15]? = some (g 44, 16) from rfl), hP.run]
  exact last_step (A := f3) (k := k) (d := st.data) hP.toLast hs hlen (by omega) (rng_obj hrs hw hbl).2.1.1
    ((rng_load hpre (by omega) hP.mem rfl hrs hw hbl).1 hb15) (t38 := .bin .add .W64 (.lit 16) (.var 38)) (by
      show BinOp.apply .add .W64 (BitVec.ofNat 64 16) (g 38) = _
      rw [ProverAsm.Bus.X64.ProductsInto.badd, hP.ps, ← BitVec.ofNat_add, Nat.add_comm])

end

end

end ProverAsm.Bus.X64.VFold
