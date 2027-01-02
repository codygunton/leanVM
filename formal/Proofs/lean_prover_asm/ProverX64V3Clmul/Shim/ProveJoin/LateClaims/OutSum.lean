module

public import ProverX64V3Clmul.Shim.ProveJoin.LateClaims.OutCuts
public import ProverAsm.Bus.X64.ProductsInto.TailMul
public import ProverAsm.Field.F192Lanes
import ProverAsm.Runtime.Bytes
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.Ring
import ProverAsm.Heavy

/-!
# The output claim's sum: one turn's values

`os..`: the lanes and words that a turn of the loop 5701 to 5756 computes, one definition for each instruction that computes a value, from the element of the table of the seven (variables 30 to 32), the KECCAK table's value (33 to 35)
and the sum before (36 to 38). `out_vals`: the last ones are the limbs of the sum with their product.
-/

namespace ProverX64V3Clmul.Shim.ProveJoin.LateClaims

open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters ProverAsm.FieldE ProverAsm.Bus.X64.ProductsInto ProverAsm.Bus.X64.ProductsInto.TailMul

set_option Elab.async false

@[expose] public section

/-- The two words of the table of a reduction's spill. -/
def nib0 : Nat := 0x6c77415a362d1b00
def nib1 : Nat := 0xc3d8eef59982b4af

/-- The table of a reduction's spill. -/
def nibS : List Sym := [.lit nib0, .lit nib1]
def os01 : List Sym := mkLanes 2 (vlaneAt ([.var 30, .var 31]))
def os02 : List Sym := mkLanes 2 (vlaneAt ([.var 33, .var 34]))
def os03 : List Sym := mkLanes 2 (vlaneAt (mkLanes 2 fun _ ↦ .var 30))
def os04 : List Sym := mkLanes 2 (vlaneAt (zipL 2 (mkBin .xor .W64) os01 os03))
def os05 : List Sym := mkLanes 2 (vlaneAt (mkLanes 2 (insLane os04 [.var 32] 0#8)))
def os06 : List Sym := mkLanes 2 (vlaneAt (mkLanes 2 fun _ ↦ .var 33))
def os07 : List Sym := mkLanes 2 (vlaneAt (zipL 2 (mkBin .xor .W64) os02 os06))
def os08 : List Sym := mkLanes 2 (vlaneAt (mkLanes 2 (insLane os07 [.var 35] 0#8)))
def os09 : List Sym := mkLanes 2 (vlaneAt (mkLanes 2 (clmulLane os05 os08 0#8)))
def os10 : List Sym := mkLanes 2 (vlaneAt ([.var 32]))
def os11 : List Sym := mkLanes 2 (vlaneAt (mkLanes 2 fun _ ↦ vlaneAt os10 0))
def os12 : List Sym := mkLanes 2 (vlaneAt (zipL 2 (mkBin .xor .W64) os11 os01))
def os13 : List Sym := mkLanes 2 (vlaneAt ([.var 35]))
def os14 : List Sym := mkLanes 2 (vlaneAt (mkLanes 2 fun _ ↦ vlaneAt os13 0))
def os15 : List Sym := mkLanes 2 (vlaneAt (zipL 2 (mkBin .xor .W64) os14 os02))
def os16 : List Sym := mkLanes 2 (vlaneAt (mkLanes 2 (clmulLane os01 os02 0#8)))
def os17 : List Sym := mkLanes 2 (vlaneAt (mkLanes 2 (clmulLane os01 os02 17#8)))
def os18 : List Sym := mkLanes 2 (vlaneAt (mkLanes 2 (clmulLane os12 os15 0#8)))
def os19 : List Sym := mkLanes 2 (vlaneAt (mkLanes 2 (clmulLane os12 os15 17#8)))
def os20 : List Sym := mkLanes 2 (vlaneAt (mkLanes 2 (clmulLane os04 os07 17#8)))
def os21 : List Sym := mkLanes 2 (vlaneAt (zipL 2 (mkBin .xor .W64) os19 os16))
def os22 : List Sym := mkLanes 2 (vlaneAt (zipL 2 (mkBin .xor .W64) os17 os21))
def os23 : List Sym := mkLanes 2 (vlaneAt (zipL 2 (mkBin .xor .W64) os09 os22))
def os24 : List Sym := mkLanes 2 (vlaneAt (zipL 2 (mkBin .xor .W64) os20 os21))
def os25 : List Sym := mkLanes 2 (vlaneAt (zipL 2 (mkBin .xor .W64) os16 os17))
def os26 : List Sym := mkLanes 2 (vlaneAt (zipL 2 (mkBin .xor .W64) os25 os18))
def os27 : List Sym := mkLanes 2 (vlaneAt (mkLanes 2 (unpackLane false os23 os24)))
def os28 : List Sym := mkLanes 2 (vlaneAt (mkLanes 2 (unpackLane true os23 os24)))
def os29 : List Sym := mkLanes 2 (vlaneAt (mapL 2 (shrLane 60) os28))
def os30 : List Sym := mkLanes 2 (vlaneAt (mkLanes 2 (shufLaneSym nibS os29)))
def os31 : List Sym := mkLanes 2 (vlaneAt (zipL 2 (mkBin .xor .W64) os27 os30))
def os32 : List Sym := mkLanes 2 (vlaneAt (zipL 2 (mkBin .add .W64) os28 os28))
def os33 : List Sym := mkLanes 2 (vlaneAt (zipL 2 (mkBin .xor .W64) os32 os28))
def os34 : List Sym := mkLanes 2 (vlaneAt (mapL 2 (shlLane 3) os33))
def os35 : List Sym := mkLanes 2 (vlaneAt (zipL 2 (mkBin .xor .W64) os31 os34))
def os36 : List Sym := mkLanes 2 (vlaneAt (mapL 2 (shrLane 60) os26))
def os37 : List Sym := mkLanes 2 (vlaneAt (ofDwords 2 fun i ↦ dword os36 (4 * (i / 4) + (238 >>> (2 * (i % 4))) % 4)))
def os38 : List Sym := mkLanes 2 (vlaneAt (mkLanes 2 (shufLaneSym nibS os37)))
def os39 : Sym := vlaneAt os26 (1 % 2)
def os40 : Sym := mkAdd64 (mkAdd64 os39 (mkBin .mul .W64 os39 (.lit 1))) (.lit 0)
def os41 : Sym := mkBin .xor .W64 os40 os39
def os42 : Sym := mkAdd64 (mkAdd64 (Sym.lit 0) (mkBin .mul .W64 os41 (.lit 8))) (.lit 0)
def os43 : Sym := vlaneAt os38 0
def os44 : Sym := vlaneAt os26 0
def os45 : Sym := mkBin .xor .W64 (.var 38) os44
def os46 : Sym := mkBin .xor .W64 os45 os43
def os47 : Sym := mkBin .xor .W64 os46 os42
def os48 : List Sym := mkLanes 2 (vlaneAt (zipL 2 (mkBin .xor .W64) [.var 36, .var 37] os33))
def os49 : List Sym := mkLanes 2 (vlaneAt (zipL 2 (mkBin .xor .W64) os35 os48))
def os50 : Sym := mkBin .xor .W64 os47 os41

/-- The sum after a turn: XMM9 and R13. -/
abbrev sumV : List Sym := os49
abbrev sumR : Sym := os50

end

public section

/-- The body of a reduction, its shift as a multiplication. -/
theorem body4 (p : BitVec 128) :
    ((BitVec.setWidth 64 p ^^^ gSpillOf (BitVec.setWidth 64 (p >>> 64) >>> 60)) ^^^ (BitVec.setWidth 64 (p >>> 64) + BitVec.setWidth 64 (p >>> 64) ^^^ BitVec.setWidth 64 (p >>> 64)) * 8#64) ^^^
      (BitVec.setWidth 64 (p >>> 64) + BitVec.setWidth 64 (p >>> 64) ^^^ BitVec.setWidth 64 (p >>> 64)) = ProverAsm.Field.reduce p := by
  rw [mul8]
  exact body1 p

/-- A reduction added to `z` in the order of the vector code. -/
theorem acc1 (p : BitVec 128) (z : BitVec 64) :
    ((BitVec.setWidth 64 p ^^^ gSpillOf (BitVec.setWidth 64 (p >>> 64) >>> 60)) ^^^ (BitVec.setWidth 64 (p >>> 64) + BitVec.setWidth 64 (p >>> 64) ^^^ BitVec.setWidth 64 (p >>> 64)) <<< 3) ^^^
      (z ^^^ (BitVec.setWidth 64 (p >>> 64) + BitVec.setWidth 64 (p >>> 64) ^^^ BitVec.setWidth 64 (p >>> 64))) = z ^^^ ProverAsm.Field.reduce p := by
  rw [← body1]; ac_rfl

/-- The same in the order of the scalar code. -/
theorem acc2 (p : BitVec 128) (z : BitVec 64) :
    (((z ^^^ BitVec.setWidth 64 p) ^^^ gSpillOf (BitVec.setWidth 64 (p >>> 64) >>> 60)) ^^^ (BitVec.setWidth 64 (p >>> 64) + BitVec.setWidth 64 (p >>> 64) ^^^ BitVec.setWidth 64 (p >>> 64)) * 8#64) ^^^
      (BitVec.setWidth 64 (p >>> 64) + BitVec.setWidth 64 (p >>> 64) ^^^ BitVec.setWidth 64 (p >>> 64)) = z ^^^ ProverAsm.Field.reduce p := by
  rw [← body4]; ac_rfl

/-- **The table's lookup**: a lane below 16 picks its spill. -/
theorem shuf_nib [Kraken.Labels] (env : Env) (m : List Sym) (j : Nat) (hj : j < 2) (hm : ((vlaneAt m j).eval env).toNat < 16) : (shufLaneSym nibS m j).eval env = gSpillOf ((vlaneAt m j).eval env) := by
  have h : VecOk env m (BitVec.ofLanes .W128 .W64 (fun k ↦ (vlaneAt m k.val).eval env) (by decide)) := fun k hk ↦ lane64_ofLanes .W128 _ (by decide) (j := k) (by have : AvxWidth.W128.bits = 128 := rfl; omega)
  exact ProverAsm.Field.Lanes.shuf_spill h hj (h j (by have : AvxWidth.W128.bits = 128 := rfl; omega)) hm

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 8000000 in
theorem out_vals [Kraken.Labels] (env : Env) (z a b : E) (h0 : env.vars 30 = limbW a 0) (h1 : env.vars 31 = limbW a 1) (h2 : env.vars 32 = limbW a 2) (h3 : env.vars 33 = limbW b 0) (h4 : env.vars 34 = limbW b 1)
    (h5 : env.vars 35 = limbW b 2) (h6 : env.vars 36 = limbW z 0) (h7 : env.vars 37 = limbW z 1) (h8 : env.vars 38 = limbW z 2) :
    (vlaneAt sumV 0).eval env = limbW (z + a * b) 0 ∧ (vlaneAt sumV 1).eval env = limbW (z + a * b) 1 ∧ sumR.eval env = limbW (z + a * b) 2 := by
  have := LeanVM.Parameters.instCharPK
  refine ⟨?_, ?_, ?_⟩ <;>
  tail_simp [os50, os49, os48, os47, os46, os45, os44, os43, os42, os41, os40, os39, os38, os37, os36, os35, os34, os33, os32, os31, os30, os29, os28, os27, os26, os25, os24, os23, os22, os21, os20, os19, os18, os17, os16, os15, os14, os13, os12, os11, os10, os09, os08, os07, os06, os05, os04, os03, os02, os01, shuf_nib env, BitVec.mul_one, BitVec.add_zero, BitVec.zero_add] <;>
  simp only [lo_xor, hi_xor, shr_xor, acc1, acc2] <;>
  apply kOf_injective <;>
  simp only [kOf_reduce_xor, kOf_reduce_clmul, kOf_xor, h0, h1, h2, h3, h4, h5, h6, h7, h8,
    kOf_limbW, LeanVM.Parameters.E.limb, LeanVM.Parameters.E.mul_def, LeanVM.Parameters.E.add_def, Fin.isValue, Fin.reduceEq, ite_true, ite_false] <;>
  ring_nf <;> reduce_mod_char!

#guard_axioms out_vals

end

end ProverX64V3Clmul.Shim.ProveJoin.LateClaims
