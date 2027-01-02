module

public import ProverAsm.Bus.X64.Balance.Serial.Mul
public import ProverAsm.Bus.X64.ProductsInto.TailMul
public import ProverAsm.Field.F192Lanes
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.Ring
import ProverAsm.Heavy
import all ProverAsm.Bus.X64.Balance.Serial.Mul

/-!
# The products of the last elements in the serial pass: their values (x86-64)

`qa`, `qb`, `qc`: the lanes that the three products compute, one definition for each instruction that computes a value. The leaves of the walks have them (`m1_val` and its like). `qa_vals`, `qb_vals`, `qc_vals`: the last
ones are the limbs of the product in `E`: a carry-less product by parts, reduced with the table `.LCPI332_6`.
-/

namespace ProverAsm.Bus.X64.Balance.Serial

open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters ProverAsm.FieldE ProverAsm.Bus.X64.ProductsInto ProverAsm.Bus.X64.ProductsInto.TailMul

set_option Elab.async false

@[expose] public section

def acc : List Sym := [va 7, va 8]
def c5 : List Sym := [.lit 0, .lit 1]
def tbS : List Sym := [.lit nib0, .lit nib1]

def qa01 : List Sym := mkLanes 2 (vlaneAt ([va 3, va 4]))
def qa02 : List Sym := mkLanes 2 (vlaneAt (mkLanes 2 fun _ ↦ va 3))
def qa03 : List Sym := mkLanes 2 (vlaneAt (zipL 2 (mkBin .xor .W64) qa01 qa02))
def qa04 : List Sym := mkLanes 2 (vlaneAt (mkLanes 2 (insLane qa03 [va 5] 0#8)))
def qa05 : List Sym := mkLanes 2 (vlaneAt ([va 5]))
def qa06 : List Sym := mkLanes 2 (vlaneAt (mkLanes 2 fun _ ↦ vlaneAt qa05 0))
def qa07 : List Sym := mkLanes 2 (vlaneAt (zipL 2 (mkBin .xor .W64) qa06 qa01))
def qa08 : List Sym := mkLanes 2 (vlaneAt ([.lit 1, .lit 0]))
def qa09 : List Sym := mkLanes 2 (vlaneAt (mkLanes 2 (clmulLane qa08 qa01 0#8)))
def qa10 : List Sym := mkLanes 2 (vlaneAt ([.lit 0, .lit 0]))
def qa11 : List Sym := mkLanes 2 (vlaneAt (mkLanes 2 (clmulLane qa10 qa01 17#8)))
def qa12 : List Sym := mkLanes 2 (vlaneAt (mkLanes 2 (clmulLane qa08 qa07 0#8)))
def qa13 : List Sym := mkLanes 2 (vlaneAt (mkLanes 2 (clmulLane qa10 qa07 17#8)))
def qa14 : List Sym := mkLanes 2 (vlaneAt (mkLanes 2 (clmulLane qa10 qa04 0#8)))
def qa15 : List Sym := mkLanes 2 (vlaneAt (mkLanes 2 (clmulLane qa03 c5 17#8)))
def qa16 : List Sym := mkLanes 2 (vlaneAt (zipL 2 (mkBin .xor .W64) qa13 qa09))
def qa17 : List Sym := mkLanes 2 (vlaneAt (zipL 2 (mkBin .xor .W64) qa11 qa16))
def qa18 : List Sym := mkLanes 2 (vlaneAt (zipL 2 (mkBin .xor .W64) qa14 qa17))
def qa19 : List Sym := mkLanes 2 (vlaneAt (zipL 2 (mkBin .xor .W64) qa15 qa16))
def qa20 : List Sym := mkLanes 2 (vlaneAt (zipL 2 (mkBin .xor .W64) qa09 qa11))
def qa21 : List Sym := mkLanes 2 (vlaneAt (zipL 2 (mkBin .xor .W64) qa20 qa12))
def qa22 : List Sym := mkLanes 2 (vlaneAt (mkLanes 2 (unpackLane false qa18 qa19)))
def qa23 : List Sym := mkLanes 2 (vlaneAt (mkLanes 2 (unpackLane true qa18 qa19)))
def qa24 : List Sym := mkLanes 2 (vlaneAt (mapL 2 (shrLane 60) qa23))
def qa25 : List Sym := mkLanes 2 (vlaneAt (mkLanes 2 (shufLaneSym tbS qa24)))
def qa26 : List Sym := mkLanes 2 (vlaneAt (zipL 2 (mkBin .xor .W64) qa22 qa25))
def qa27 : List Sym := mkLanes 2 (vlaneAt (zipL 2 (mkBin .add .W64) qa23 qa23))
def qa28 : List Sym := mkLanes 2 (vlaneAt (zipL 2 (mkBin .xor .W64) qa27 qa23))
def qa29 : List Sym := mkLanes 2 (vlaneAt (mapL 2 (shlLane 3) qa28))
def qa30 : List Sym := mkLanes 2 (vlaneAt (zipL 2 (mkBin .xor .W64) qa26 qa29))
def qa31 : List Sym := mkLanes 2 (vlaneAt (zipL 2 (mkBin .xor .W64) qa30 qa28))
def qa32 : List Sym := mkLanes 2 (vlaneAt (mapL 2 (shrLane 60) qa21))
def qa33 : List Sym := mkLanes 2 (vlaneAt (ofDwords 2 fun i ↦ dword qa32 (4 * (i / 4) + (238 >>> (2 * (i % 4))) % 4)))
def qa34 : List Sym := mkLanes 2 (vlaneAt (mkLanes 2 (shufLaneSym tbS qa33)))
def qa35 : Sym := vlaneAt qa21 (1 % 2)
def qa36 : Sym := mkAdd64 (mkAdd64 (qa35) (mkBin .mul .W64 (qa35) (.lit 1))) (.lit 0)
def qa37 : Sym := mkBin .xor .W64 qa36 qa35
def qa38 : Sym := mkAdd64 (mkAdd64 (Sym.lit 0) (mkBin .mul .W64 (qa37) (.lit 8))) (.lit 0)
def qa39 : Sym := vlaneAt qa34 0
def qa40 : Sym := vlaneAt qa21 0
def qa41 : Sym := mkBin .xor .W64 qa40 qa39
def qa42 : Sym := mkBin .xor .W64 qa41 qa38
def qa43 : Sym := mkBin .xor .W64 qa42 qa37
def qb01 : List Sym := mkLanes 2 (vlaneAt ([va 3, va 4]))
def qb02 : List Sym := mkLanes 2 (vlaneAt (mkLanes 2 fun _ ↦ vlaneAt acc 0))
def qb03 : List Sym := mkLanes 2 (vlaneAt (zipL 2 (mkBin .xor .W64) acc qb02))
def qb04 : List Sym := mkLanes 2 (vlaneAt (mkLanes 2 (insLane qb03 [(va 6)] 0#8)))
def qb05 : List Sym := mkLanes 2 (vlaneAt (mkLanes 2 fun _ ↦ va 3))
def qb06 : List Sym := mkLanes 2 (vlaneAt (zipL 2 (mkBin .xor .W64) qb01 qb05))
def qb07 : List Sym := mkLanes 2 (vlaneAt (mkLanes 2 (insLane qb06 [va 5] 0#8)))
def qb08 : List Sym := mkLanes 2 (vlaneAt (mkLanes 2 (clmulLane qb04 qb07 0#8)))
def qb09 : List Sym := mkLanes 2 (vlaneAt ([(va 6)]))
def qb10 : List Sym := mkLanes 2 (vlaneAt (mkLanes 2 fun _ ↦ vlaneAt qb09 0))
def qb11 : List Sym := mkLanes 2 (vlaneAt (zipL 2 (mkBin .xor .W64) qb10 acc))
def qb12 : List Sym := mkLanes 2 (vlaneAt ([va 5]))
def qb13 : List Sym := mkLanes 2 (vlaneAt (mkLanes 2 fun _ ↦ vlaneAt qb12 0))
def qb14 : List Sym := mkLanes 2 (vlaneAt (zipL 2 (mkBin .xor .W64) qb13 qb01))
def qb15 : List Sym := mkLanes 2 (vlaneAt (mkLanes 2 (clmulLane acc qb01 0#8)))
def qb16 : List Sym := mkLanes 2 (vlaneAt (mkLanes 2 (clmulLane acc qb01 17#8)))
def qb17 : List Sym := mkLanes 2 (vlaneAt (mkLanes 2 (clmulLane qb11 qb14 0#8)))
def qb18 : List Sym := mkLanes 2 (vlaneAt (mkLanes 2 (clmulLane qb11 qb14 17#8)))
def qb19 : List Sym := mkLanes 2 (vlaneAt (mkLanes 2 (clmulLane qb03 qb06 17#8)))
def qb20 : List Sym := mkLanes 2 (vlaneAt (zipL 2 (mkBin .xor .W64) qb18 qb15))
def qb21 : List Sym := mkLanes 2 (vlaneAt (zipL 2 (mkBin .xor .W64) qb16 qb20))
def qb22 : List Sym := mkLanes 2 (vlaneAt (zipL 2 (mkBin .xor .W64) qb08 qb21))
def qb23 : List Sym := mkLanes 2 (vlaneAt (zipL 2 (mkBin .xor .W64) qb19 qb20))
def qb24 : List Sym := mkLanes 2 (vlaneAt (zipL 2 (mkBin .xor .W64) qb15 qb16))
def qb25 : List Sym := mkLanes 2 (vlaneAt (zipL 2 (mkBin .xor .W64) qb24 qb17))
def qb26 : List Sym := mkLanes 2 (vlaneAt (mkLanes 2 (unpackLane false qb22 qb23)))
def qb27 : List Sym := mkLanes 2 (vlaneAt (mkLanes 2 (unpackLane true qb22 qb23)))
def qb28 : List Sym := mkLanes 2 (vlaneAt (mapL 2 (shrLane 60) qb27))
def qb29 : List Sym := mkLanes 2 (vlaneAt (mkLanes 2 (shufLaneSym tbS qb28)))
def qb30 : List Sym := mkLanes 2 (vlaneAt (zipL 2 (mkBin .xor .W64) qb26 qb29))
def qb31 : List Sym := mkLanes 2 (vlaneAt (zipL 2 (mkBin .add .W64) qb27 qb27))
def qb32 : List Sym := mkLanes 2 (vlaneAt (zipL 2 (mkBin .xor .W64) qb31 qb27))
def qb33 : List Sym := mkLanes 2 (vlaneAt (mapL 2 (shlLane 3) qb32))
def qb34 : List Sym := mkLanes 2 (vlaneAt (zipL 2 (mkBin .xor .W64) qb30 qb33))
def qb35 : List Sym := mkLanes 2 (vlaneAt (zipL 2 (mkBin .xor .W64) qb34 qb32))
def qb36 : List Sym := mkLanes 2 (vlaneAt (mapL 2 (shrLane 60) qb25))
def qb37 : List Sym := mkLanes 2 (vlaneAt (ofDwords 2 fun i ↦ dword qb36 (4 * (i / 4) + (238 >>> (2 * (i % 4))) % 4)))
def qb38 : List Sym := mkLanes 2 (vlaneAt (mkLanes 2 (shufLaneSym tbS qb37)))
def qb39 : Sym := vlaneAt qb25 (1 % 2)
def qb40 : Sym := mkAdd64 (mkAdd64 (qb39) (mkBin .mul .W64 (qb39) (.lit 1))) (.lit 0)
def qb41 : Sym := mkBin .xor .W64 qb40 qb39
def qb42 : Sym := mkAdd64 (mkAdd64 (Sym.lit 0) (mkBin .mul .W64 (qb41) (.lit 8))) (.lit 0)
def qb43 : Sym := vlaneAt qb38 0
def qb44 : Sym := vlaneAt qb25 0
def qb45 : Sym := mkBin .xor .W64 qb44 qb43
def qb46 : Sym := mkBin .xor .W64 qb45 qb42
def qb47 : Sym := mkBin .xor .W64 qb46 qb41
def qc01 : List Sym := mkLanes 2 (vlaneAt ([va 3, va 4]))
def qc02 : List Sym := mkLanes 2 (vlaneAt (mkLanes 2 fun _ ↦ vlaneAt acc 0))
def qc03 : List Sym := mkLanes 2 (vlaneAt (zipL 2 (mkBin .xor .W64) acc qc02))
def qc04 : List Sym := mkLanes 2 (vlaneAt (mkLanes 2 (insLane qc03 [(va 6)] 0#8)))
def qc05 : List Sym := mkLanes 2 (vlaneAt (mkLanes 2 fun _ ↦ va 3))
def qc06 : List Sym := mkLanes 2 (vlaneAt (zipL 2 (mkBin .xor .W64) qc01 qc05))
def qc07 : List Sym := mkLanes 2 (vlaneAt (mkLanes 2 (insLane qc06 [va 5] 0#8)))
def qc08 : List Sym := mkLanes 2 (vlaneAt (mkLanes 2 (clmulLane qc04 qc07 0#8)))
def qc09 : List Sym := mkLanes 2 (vlaneAt ([(va 6)]))
def qc10 : List Sym := mkLanes 2 (vlaneAt (mkLanes 2 fun _ ↦ vlaneAt qc09 0))
def qc11 : List Sym := mkLanes 2 (vlaneAt (zipL 2 (mkBin .xor .W64) qc10 acc))
def qc12 : List Sym := mkLanes 2 (vlaneAt ([va 5]))
def qc13 : List Sym := mkLanes 2 (vlaneAt (mkLanes 2 fun _ ↦ vlaneAt qc12 0))
def qc14 : List Sym := mkLanes 2 (vlaneAt (zipL 2 (mkBin .xor .W64) qc13 qc01))
def qc15 : List Sym := mkLanes 2 (vlaneAt (mkLanes 2 (clmulLane acc qc01 0#8)))
def qc16 : List Sym := mkLanes 2 (vlaneAt (mkLanes 2 (clmulLane acc qc01 17#8)))
def qc17 : List Sym := mkLanes 2 (vlaneAt (mkLanes 2 (clmulLane qc11 qc14 0#8)))
def qc18 : List Sym := mkLanes 2 (vlaneAt (mkLanes 2 (clmulLane qc11 qc14 17#8)))
def qc19 : List Sym := mkLanes 2 (vlaneAt (mkLanes 2 (clmulLane qc03 qc06 17#8)))
def qc20 : List Sym := mkLanes 2 (vlaneAt (zipL 2 (mkBin .xor .W64) qc18 qc15))
def qc21 : List Sym := mkLanes 2 (vlaneAt (zipL 2 (mkBin .xor .W64) qc16 qc20))
def qc22 : List Sym := mkLanes 2 (vlaneAt (zipL 2 (mkBin .xor .W64) qc08 qc21))
def qc23 : List Sym := mkLanes 2 (vlaneAt (zipL 2 (mkBin .xor .W64) qc19 qc20))
def qc24 : List Sym := mkLanes 2 (vlaneAt (zipL 2 (mkBin .xor .W64) qc15 qc16))
def qc25 : List Sym := mkLanes 2 (vlaneAt (zipL 2 (mkBin .xor .W64) qc24 qc17))
def qc26 : List Sym := mkLanes 2 (vlaneAt (mkLanes 2 (unpackLane false qc22 qc23)))
def qc27 : List Sym := mkLanes 2 (vlaneAt (mkLanes 2 (unpackLane true qc22 qc23)))
def qc28 : List Sym := mkLanes 2 (vlaneAt (mapL 2 (shrLane 60) qc27))
def qc29 : List Sym := mkLanes 2 (vlaneAt (mkLanes 2 (shufLaneSym tbS qc28)))
def qc30 : List Sym := mkLanes 2 (vlaneAt (zipL 2 (mkBin .xor .W64) qc26 qc29))
def qc31 : List Sym := mkLanes 2 (vlaneAt (zipL 2 (mkBin .add .W64) qc27 qc27))
def qc32 : List Sym := mkLanes 2 (vlaneAt (zipL 2 (mkBin .xor .W64) qc31 qc27))
def qc33 : List Sym := mkLanes 2 (vlaneAt (mapL 2 (shlLane 3) qc32))
def qc34 : List Sym := mkLanes 2 (vlaneAt (zipL 2 (mkBin .xor .W64) qc30 qc33))
def qc35 : List Sym := mkLanes 2 (vlaneAt (zipL 2 (mkBin .xor .W64) qc34 qc32))
def qc36 : List Sym := mkLanes 2 (vlaneAt (mapL 2 (shrLane 60) qc25))
def qc37 : List Sym := mkLanes 2 (vlaneAt (ofDwords 2 fun i ↦ dword qc36 (4 * (i / 4) + (238 >>> (2 * (i % 4))) % 4)))
def qc38 : List Sym := mkLanes 2 (vlaneAt (mkLanes 2 (shufLaneSym tbS qc37)))
def qc39 : Sym := vlaneAt qc25 (1 % 2)
def qc40 : Sym := mkAdd64 (mkAdd64 (qc39) (mkBin .mul .W64 (qc39) (.lit 1))) (.lit 0)
def qc41 : Sym := mkBin .xor .W64 qc40 qc39
def qc42 : Sym := mkAdd64 (mkAdd64 (Sym.lit 0) (mkBin .mul .W64 (qc41) (.lit 8))) (.lit 0)
def qc43 : Sym := vlaneAt qc38 0
def qc44 : Sym := vlaneAt qc25 0
def qc45 : Sym := mkBin .xor .W64 qc44 qc43
def qc46 : Sym := mkBin .xor .W64 qc45 qc42
def qc47 : Sym := mkBin .xor .W64 qc46 qc41

end

public section

theorem m1_val : (m1.S0.vreg .mm0 = some qa31 ∧ m1.S0.reg .rcx = some qa43) ∧ (m1.S1.vreg .mm0 = some qa31 ∧ m1.S1.reg .rcx = some qa43) := by decide +kernel
theorem m2_val : (m2.S0.vreg .mm0 = some qb35 ∧ m2.S0.reg .rcx = some qb47) ∧ (m2.S1.vreg .mm0 = some qb35 ∧ m2.S1.reg .rcx = some qb47) := by decide +kernel
theorem m3_val : (m3.S0.vreg .mm0 = some qc35 ∧ m3.S0.reg .rcx = some qc47) := by decide +kernel
theorem n1_val : (n1.S0.vreg .mm0 = some qa31 ∧ n1.S0.reg .rcx = some qa43) ∧ (n1.S1.vreg .mm0 = some qa31 ∧ n1.S1.reg .rcx = some qa43) := by decide +kernel
theorem n2_val : (n2.S0.vreg .mm0 = some qb35 ∧ n2.S0.reg .rcx = some qb47) ∧ (n2.S1.vreg .mm0 = some qb35 ∧ n2.S1.reg .rcx = some qb47) := by decide +kernel
theorem n3_val : (n3.S0.vreg .mm0 = some qc35 ∧ n3.S0.reg .rcx = some qc47) := by decide +kernel

theorem kOf_one : kOf 1#64 = 1 := by decide +kernel
theorem kOf_zero : kOf 0#64 = 0 := by decide +kernel

/-- The body of a reduction, its shift as a multiplication. -/
theorem body4 (p : BitVec 128) :
    ((BitVec.setWidth 64 p ^^^ gSpillOf (BitVec.setWidth 64 (p >>> 64) >>> 60)) ^^^ (BitVec.setWidth 64 (p >>> 64) + BitVec.setWidth 64 (p >>> 64) ^^^ BitVec.setWidth 64 (p >>> 64)) * 8#64) ^^^
      (BitVec.setWidth 64 (p >>> 64) + BitVec.setWidth 64 (p >>> 64) ^^^ BitVec.setWidth 64 (p >>> 64)) = ProverAsm.Field.reduce p := by
  rw [mul8]
  exact body1 p

/-- **The table's lookup**: a lane below 16 picks its spill. -/
theorem shuf_tb [Kraken.Labels] (env : Env) (m : List Sym) (j : Nat) (hj : j < 2) (hm : ((vlaneAt m j).eval env).toNat < 16) : (shufLaneSym tbS m j).eval env = gSpillOf ((vlaneAt m j).eval env) := by
  have h : VecOk env m (BitVec.ofLanes .W128 .W64 (fun k ↦ (vlaneAt m k.val).eval env) (by decide)) := fun k hk ↦ lane64_ofLanes .W128 _ (by decide) (j := k) (by have : AvxWidth.W128.bits = 128 := rfl; omega)
  exact ProverAsm.Field.Lanes.shuf_spill h hj (h j (by have : AvxWidth.W128.bits = 128 := rfl; omega)) hm

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 8000000 in
theorem qa_vals [Kraken.Labels] (env : Env) (x : E) (h3 : env.vars 43 = limbW x 0) (h4 : env.vars 44 = limbW x 1) (h5 : env.vars 45 = limbW x 2) :
    (vlaneAt qa31 0).eval env = limbW (x) 0 ∧ (vlaneAt qa31 1).eval env = limbW (x) 1 ∧ (qa43).eval env = limbW (x) 2 := by
  have := LeanVM.Parameters.instCharPK
  refine ⟨?_, ?_, ?_⟩ <;>
  tail_simp [qa43, qa42, qa41, qa40, qa39, qa38, qa37, qa36, qa35, qa34, qa33, qa32, qa31, qa30, qa29, qa28, qa27, qa26, qa25, qa24, qa23, qa22, qa21, qa20, qa19, qa18, qa17, qa16, qa15, qa14, qa13, qa12, qa11, qa10, qa09, qa08, qa07, qa06, qa05, qa04, qa03, qa02, qa01, acc, c5, shuf_tb env, BitVec.mul_one, BitVec.add_zero, BitVec.zero_add] <;>
  simp only [lo_xor, hi_xor, shr_xor, body1, body2, body3, body4] <;>
  apply kOf_injective <;>
  simp only [kOf_reduce_xor, kOf_reduce_clmul, kOf_xor, h3, h4, h5,
    kOf_limbW, kOf_one, kOf_zero, LeanVM.Parameters.E.limb, LeanVM.Parameters.E.mul_def, Fin.isValue, Fin.reduceEq, ite_true, ite_false] <;>
  ring_nf <;> reduce_mod_char!

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 8000000 in
theorem qb_vals [Kraken.Labels] (env : Env) (y x : E) (h6 : env.vars 46 = limbW y 2) (h7 : env.vars 47 = limbW y 0) (h8 : env.vars 48 = limbW y 1) (h3 : env.vars 43 = limbW x 0) (h4 : env.vars 44 = limbW x 1) (h5 : env.vars 45 = limbW x 2) :
    (vlaneAt qb35 0).eval env = limbW (y * x) 0 ∧ (vlaneAt qb35 1).eval env = limbW (y * x) 1 ∧ (qb47).eval env = limbW (y * x) 2 := by
  have := LeanVM.Parameters.instCharPK
  refine ⟨?_, ?_, ?_⟩ <;>
  tail_simp [qb47, qb46, qb45, qb44, qb43, qb42, qb41, qb40, qb39, qb38, qb37, qb36, qb35, qb34, qb33, qb32, qb31, qb30, qb29, qb28, qb27, qb26, qb25, qb24, qb23, qb22, qb21, qb20, qb19, qb18, qb17, qb16, qb15, qb14, qb13, qb12, qb11, qb10, qb09, qb08, qb07, qb06, qb05, qb04, qb03, qb02, qb01, acc, c5, shuf_tb env, BitVec.mul_one, BitVec.add_zero, BitVec.zero_add] <;>
  simp only [lo_xor, hi_xor, shr_xor, body1, body2, body3, body4] <;>
  apply kOf_injective <;>
  simp only [kOf_reduce_xor, kOf_reduce_clmul, kOf_xor, h3, h4, h5, h6, h7, h8,
    kOf_limbW, kOf_one, kOf_zero, LeanVM.Parameters.E.limb, LeanVM.Parameters.E.mul_def, Fin.isValue, Fin.reduceEq, ite_true, ite_false] <;>
  ring_nf <;> reduce_mod_char!

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 8000000 in
theorem qc_vals [Kraken.Labels] (env : Env) (y x : E) (h6 : env.vars 46 = limbW y 2) (h7 : env.vars 47 = limbW y 0) (h8 : env.vars 48 = limbW y 1) (h3 : env.vars 43 = limbW x 0) (h4 : env.vars 44 = limbW x 1) (h5 : env.vars 45 = limbW x 2) :
    (vlaneAt qc35 0).eval env = limbW (y * x) 0 ∧ (vlaneAt qc35 1).eval env = limbW (y * x) 1 ∧ (qc47).eval env = limbW (y * x) 2 := by
  have := LeanVM.Parameters.instCharPK
  refine ⟨?_, ?_, ?_⟩ <;>
  tail_simp [qc47, qc46, qc45, qc44, qc43, qc42, qc41, qc40, qc39, qc38, qc37, qc36, qc35, qc34, qc33, qc32, qc31, qc30, qc29, qc28, qc27, qc26, qc25, qc24, qc23, qc22, qc21, qc20, qc19, qc18, qc17, qc16, qc15, qc14, qc13, qc12, qc11, qc10, qc09, qc08, qc07, qc06, qc05, qc04, qc03, qc02, qc01, acc, c5, shuf_tb env, BitVec.mul_one, BitVec.add_zero, BitVec.zero_add] <;>
  simp only [lo_xor, hi_xor, shr_xor, body1, body2, body3, body4] <;>
  apply kOf_injective <;>
  simp only [kOf_reduce_xor, kOf_reduce_clmul, kOf_xor, h3, h4, h5, h6, h7, h8,
    kOf_limbW, kOf_one, kOf_zero, LeanVM.Parameters.E.limb, LeanVM.Parameters.E.mul_def, Fin.isValue, Fin.reduceEq, ite_true, ite_false] <;>
  ring_nf <;> reduce_mod_char!

#guard_axioms qa_vals
#guard_axioms qb_vals
#guard_axioms qc_vals
#guard_axioms m1_val
#guard_axioms n3_val

end

end ProverAsm.Bus.X64.Balance.Serial
