module

public import ProverX64V3Clmul.Shim.ProveJoin.LateClaims.PubCuts
import ProverAsm.Runtime.Bytes
import Mathlib.Tactic.Ring
import ProverAsm.Heavy

/-!
# The values of the public input's claims

`pa_vals`, `pb_vals`: the words `paV` and `pbV` are the limbs of `p + r (q + p)`, for `r` in the variables 30 to 32 and the two words `p`, `q` in 33 and 34. `pc_vals`: `pcV` is the zero scalar.
-/

namespace ProverX64V3Clmul.Shim.ProveJoin.LateClaims

open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters ProverAsm.FieldE ProverAsm.Bus.X64.ProductsInto ProverAsm.Bus.X64.ProductsInto.TailMul

set_option Elab.async false

public section

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 8000000 in
theorem pa_vals [Kraken.Labels] (env : Env) (r : E) (p q : K) (h0 : env.vars 30 = limbW r 0) (h1 : env.vars 31 = limbW r 1) (h2 : env.vars 32 = limbW r 2) (h3 : env.vars 33 = limbW (ofK p) 0) (h4 : env.vars 34 = limbW (ofK q) 0) :
    (paV.getD 0 (.lit 0)).eval env = limbW (ofK p + r * (ofK q + ofK p)) 0 ∧ (paV.getD 1 (.lit 0)).eval env = limbW (ofK p + r * (ofK q + ofK p)) 1 ∧ (paV.getD 2 (.lit 0)).eval env = limbW (ofK p + r * (ofK q + ofK p)) 2 := by
  have := LeanVM.Parameters.instCharPK
  refine ⟨?_, ?_, ?_⟩ <;>
  simp only [paV, List.getD_cons_zero, List.getD_cons_succ] <;>
  tail_simp [pa32, pa31, pa30, pa29, pa28, pa27, pa26, pa25, pa24, pa23, pa22, pa21, pa20, pa19, pa18, pa17, pa16, pa15, pa14, pa13, pa12, pa11, pa10, pa09, pa08, pa07, pa06, pa05, pa04, pa03, pa02, pa01, shuf_nib env, BitVec.mul_one, BitVec.add_zero, BitVec.zero_add] <;>
  simp only [lo_xor, hi_xor, shr_xor, body1, body4] <;>
  apply kOf_injective <;>
  simp only [kOf_reduce_xor, kOf_reduce_clmul, kOf_xor, h0, h1, h2, h3, h4,
    kOf_limbW, LeanVM.Parameters.E.limb, LeanVM.Parameters.E.mul_def, LeanVM.Parameters.E.add_def, ofK, Fin.isValue, Fin.reduceEq, ite_true, ite_false] <;>
  ring_nf

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 8000000 in
theorem pb_vals [Kraken.Labels] (env : Env) (r : E) (p q : K) (h0 : env.vars 30 = limbW r 0) (h1 : env.vars 31 = limbW r 1) (h2 : env.vars 32 = limbW r 2) (h3 : env.vars 33 = limbW (ofK p) 0) (h4 : env.vars 34 = limbW (ofK q) 0) :
    (pbV.getD 0 (.lit 0)).eval env = limbW (ofK p + r * (ofK q + ofK p)) 0 ∧ (pbV.getD 1 (.lit 0)).eval env = limbW (ofK p + r * (ofK q + ofK p)) 1 ∧ (pbV.getD 2 (.lit 0)).eval env = limbW (ofK p + r * (ofK q + ofK p)) 2 := by
  have := LeanVM.Parameters.instCharPK
  refine ⟨?_, ?_, ?_⟩ <;>
  simp only [pbV, List.getD_cons_zero, List.getD_cons_succ] <;>
  tail_simp [pb32, pb31, pb30, pb29, pb28, pb27, pb26, pb25, pb24, pb23, pb22, pb21, pb20, pb19, pb18, pb17, pb16, pb15, pb14, pb13, pb12, pb11, pb10, pb09, pb08, pb07, pb06, pb05, pb04, pb03, pb02, pb01, shuf_nib env, BitVec.mul_one, BitVec.add_zero, BitVec.zero_add] <;>
  simp only [lo_xor, hi_xor, shr_xor, body1, body4] <;>
  apply kOf_injective <;>
  simp only [kOf_reduce_xor, kOf_reduce_clmul, kOf_xor, h0, h1, h2, h3, h4,
    kOf_limbW, LeanVM.Parameters.E.limb, LeanVM.Parameters.E.mul_def, LeanVM.Parameters.E.add_def, ofK, Fin.isValue, Fin.reduceEq, ite_true, ite_false] <;>
  ring_nf

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 8000000 in
theorem pc_vals [Kraken.Labels] (env : Env) (r : E) (h0 : env.vars 30 = limbW r 0) (h1 : env.vars 31 = limbW r 1) (h2 : env.vars 32 = limbW r 2) :
    (pcV.getD 0 (.lit 0)).eval env = limbW 0 0 ∧ (pcV.getD 1 (.lit 0)).eval env = limbW 0 1 ∧ (pcV.getD 2 (.lit 0)).eval env = limbW 0 2 := by
  have := LeanVM.Parameters.instCharPK
  have z : (0 : BitVec 64) = limbW (0 : E) 0 := by decide +kernel
  refine ⟨?_, ?_, ?_⟩ <;>
  simp only [pcV, List.getD_cons_zero, List.getD_cons_succ] <;>
  tail_simp [pc30, pc29, pc28, pc27, pc26, pc25, pc24, pc23, pc22, pc21, pc20, pc19, pc18, pc17, pc16, pc15, pc14, pc13, pc12, pc11, pc10, pc09, pc08, pc07, pc06, pc05, pc04, pc03, pc02, pc01, shuf_nib env, BitVec.mul_one, BitVec.add_zero, BitVec.zero_add] <;>
  simp only [lo_xor, hi_xor, shr_xor, body1, body4] <;>
  apply kOf_injective <;>
  simp only [show BitVec.ofNat 64 0 = limbW (0 : E) 0 from z, kOf_reduce_xor, kOf_reduce_clmul, kOf_xor, h0, h1, h2,
    kOf_limbW, LeanVM.Parameters.E.limb, Fin.isValue, Fin.reduceEq, ite_true, ite_false] <;>
  simp only [show (0 : E).c0 = 0 from rfl, show (0 : E).c1 = 0 from rfl, show (0 : E).c2 = 0 from rfl, mul_zero, zero_mul]

#guard_axioms pa_vals
#guard_axioms pb_vals
#guard_axioms pc_vals

end

end ProverX64V3Clmul.Shim.ProveJoin.LateClaims
