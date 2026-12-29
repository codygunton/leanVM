module

public import ProverAsm.Layout.X64.Build.Sources.Step
import ProverAsm.Heavy

/-!
# `block_kappa_sources` inlined into `cpu::prove_execution`: the walks between the extensions

What the kernel checks, for each of the six tables, of the walks that count the columns named `cnt…` and that drop the
table.
-/

namespace ProverAsm.Layout.X64.Sources

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime.HeapRun

@[expose] public section

/-- The ghosts that stay in a turn. -/
def jsT : List Nat := gs0 ++ gsT

/-- A leaf at the cut `B`, its writes the code's own in the frame. -/
def toCut (σs : List (Nat × Sym)) (A B : Cut2) (js : List Nat) (lf : Leaf) : Bool :=
  lf.stop == .at B.i && writesWithin lf.S (limF site) && edgeC σs A B lf.S (limF site) js

/-- A leaf at a call of `l` that returns to the cut `B`, the arguments `args` in their registers. -/
def toCall (σs : List (Nat × Sym)) (l : Label) (args : List (Reg64 × Sym)) (res : List (Reg64 × Nat)) (A B : Cut2)
    (lf : Leaf) : Bool :=
  lf.stop == .call l B.i && lf.S.reg .rsp == some (.ptr 0 0) && args.all (fun p => lf.S.reg p.1 == some p.2) &&
    writesWithin lf.S (limF site) && callOk2 σs res [] A B B.rs.length lf.S (limF site) [] []

/-! ## The count -/

theorem ckC : ∀ t < 6, walkOk (cC t) (toCut [(48, .lit 0), (49, .lit 0), (50, .var 41)] (cC t) (cN0 t) jsT) = true := by
  decide +kernel

/-- The name has three bytes or more. -/
def geq3 : SBool := .not (.cmp .ult .W64 (.var 53) (.lit 3))

/-- The column is the last one. -/
def lastN (t : Nat) : SBool := .cmp .eq .W64 (.lit (nCol t)) (.bin .add .W64 (.var 48) (.lit 1))

/-- The next column, or the end, with the count `c`. -/
def nextN (t : Nat) (A : Cut2) (c : Sym) (lf : Leaf) : Bool :=
  lf.conds.contains (lastN t, true) && toCut [(49, c)] A (cD0 t) jsT lf ||
    lf.conds.contains (lastN t, false) &&
      toCut [(48, .bin .add .W64 (.var 48) (.lit 1)), (49, c), (50, .ptr (ih t) 24)] A (cN0 t) jsT lf

/-- The count after a comparison: one more if `bcmp` returned zero. -/
def cntS : Sym := .bin .add .W64 (.bin .merge .W8 (.lit 0)
  (.ite (.cmp .eq .W32 (.bin .and .W32 (.var 55) (.var 55)) (.lit 0)) (.lit 1) (.lit 0))) (.var 49)

theorem ckN : ∀ t < 6, walkOk (cN t) (fun lf =>
    lf.conds.contains (geq3, true) &&
      toCall [] "bcmp" [(.rdi, .label cntLabel), (.rsi, .var 52), (.rdx, .lit 3)] [(.rax, 55)] (cN t) (cN1 t) lf ||
    lf.conds.contains (geq3, false) && nextN t (cN t) (.var 49) lf) = true := by
  decide +kernel

theorem ckN1 : ∀ t < 6, walkOk (cN1 t) (nextN t (cN1 t) cntS) = true := by decide +kernel

/-! ## The drops -/

/-- A capacity that is zero: a branch that is not taken. -/
def capZ (j : Nat) : SBool × Bool := (.cmp .eq .W64 (.var j) (.lit 0), true)

/-- A leaf at a call of `free` of `p`, if the capacity `j` is not zero. -/
def toFree (j : Nat) (p : Sym) (A B : Cut2) (lf : Leaf) : Bool :=
  lf.conds.contains (capZ j) || toCall [] "free" [(.rdi, p)] [] A B lf

theorem ckE : ∀ t < 6, walkOk (cE t) (toCut [(48, .lit (nCol t)), (50, .var 41)] (cE t) (cF0 t) jsT) = true := by
  decide +kernel

theorem ckF : ∀ t < 6, walkOk (cF t) (toFree 51 (.var 52) (cF t) (cF1 t)) = true := by decide +kernel

/-- The name was the last one. -/
def lastF : SBool := .cmp .eq .W64 (.bin .sub .W64 (.var 48) (.lit 1)) (.lit 0)

theorem ckF1 : ∀ t < 6, walkOk (cF1 t) (fun lf =>
    lf.conds.contains (lastF, true) && toCut [] (cF1 t) (cG t) jsT lf ||
    lf.conds.contains (lastF, false) &&
      toCut [(48, .bin .sub .W64 (.var 48) (.lit 1)), (50, .ptr (ig t) 24)] (cF1 t) (cF0 t) jsT lf) = true := by
  decide +kernel

theorem ckG : ∀ t < 6, walkOk (cG t) (toFree 40 (.var 41) (cG t) (cG1 t)) = true := by decide +kernel

theorem ckG1 : ∀ t < 6, walkOk (cG1 t) (toFree 42 (.var 43) (cG1 t) (cG2 t)) = true := by decide +kernel

/-- `drop_glue::<Flushes>`. -/
def dropFlushesL : Label :=
  "_RINvNtCskADBYZwJmSU_4core3ptr9drop_glueNtNtCs2L9M1WNSt1a_8verifier6layout7FlushesEBF_"

theorem ckG2 : ∀ t < 6, walkOk (cG2 t) (toCall [] dropFlushesL [(.rdi, .ptr 0 536)] [] (cG2 t) (cG3 t)) = true := by
  decide +kernel

theorem ckG3 : ∀ t < 5, walkOk (cG3 t) (toCut [] (cG3 t) (cH (t + 1)) gs0) = true := by decide +kernel

theorem ckG5 : walkOk (cG3 5) (toCut [] (cG3 5) cX gs0) = true := by decide +kernel

/-! ## The end -/

/-- `drop_glue::<[Table]>`. -/
def dropTablesL : Label :=
  "_RINvNtCskADBYZwJmSU_4core3ptr9drop_glueSNtNtCs2L9M1WNSt1a_8verifier6layout5TableEBG_"

theorem ckX : walkOk cX (toCall [] dropTablesL [(.rdi, .ptr 5 624), (.rsi, .lit 0)] [] cX cX1) = true := by
  decide +kernel

theorem ckX1 : walkOk cX1 (fun lf => lf.conds.contains (capZ 36) ||
    toCall [(31, .ptr 6 0), (33, .ptr 7 0), (35, .ptr 8 0)] "free" [(.rdi, .ptr 5 0)] [] cX1 cZ lf) = true := by
  decide +kernel

end

end ProverAsm.Layout.X64.Sources
