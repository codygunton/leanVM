module

public import ProverAsm.Bus.X64.Balance.Runs.ShapeTmpl
import ProverAsm.Heavy

/-!
# The groups in `leaf::prove_balance` (directives 1654 to 2256): the templates up to a group's sorted pointers

| Template | From | To |
| --- | --- | --- |
| `grA`, `grB` | 1654, the buffer of the groups; 1660, its return | a refusal, or 1810 at the first shape |
| `grC` | 1810, the next shape | 1827 with the shape in RBX and R14 |
| `grD`, `grE`, `grF` | 1827, the search for its first block; 1836, the return of `malloc`; 1838 | 1827; a refusal; 1853, or 1893: it is the last block |
| `grH` | 1853, one more block | 1853; 1877: none is left; 1869: it is of the shape; 1862, the same with no room |
| `grI`, `grJ`, `grK` | 1862, the call of `do_reserve_and_handle`; 1868; 1869 | 1868; 1869; 1853 or 1877 with the pointer in the buffer |
| `grL`, `grM`, `grM2`, `grN`, `grN2` | 1877; 2244; 2251; 2250; 2255 | the two sorts of the pointers, and 1884 |
-/

namespace ProverAsm.Bus.X64.Balance.CutState

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Whir.Rec.Kit
open ProverAsm.Contract.Bus.Rows

@[expose] public section

def grA : Cut2 := levTmpl 1654 [(.r15, .var 18)] [] 1660
def grB : Cut2 := levTmpl 1660 [(.rax, .var 18), (.rbx, .lit 8), (.r15, .var 19)] [fw 112 (.var 20)] 1762
def grC : Cut2 := regTmpl 1810 [(18, 16)] [] [fw 664 (.var 19), fw 144 (.var 20), fw 672 (.var 21), fw 656 (.var 22), ⟨1, 0, 8, .var 23⟩, ⟨1, 8, 8, .var 24⟩] 0
  [(.bin .add .W64 (.var 21) (.bin .shl .W64 (.var 20) (.lit 4)), 1, 0)]
def grD : Cut2 := gotTmpl "malloc" 1827 [(19, 88)] [(.r15, .ptr 2 0), (.rax, .var 20), (.rbx, .var 21), (.r14, .var 22)] [⟨2, 40, 8, .var 23⟩, ⟨2, 48, 8, .var 24⟩] 1836
def grE : Cut2 := levTmpl 1836 [(.rax, .var 18)] [] 4493
def grF : Cut2 := regTmpl 1838 [(18, 32)] [(.rax, .ptr 1 0), (.r15, .var 19), (.r12, .var 20), (.r13, .var 21)] []
def grH : Cut2 := regTmpl 1853 [(18, 88)] [(.r15, .ptr 1 0), (.rbx, .var 19), (.r14, .var 20), (.r12, .var 21)] [fw 608 (.var 22), fw 272 (.var 23), ⟨1, 40, 8, .var 24⟩, ⟨1, 48, 8, .var 25⟩]
def grI : Cut2 := levTmpl 1862 [] [fw 608 (.var 18)] 1868
def grJ : Cut2 := levTmpl 1868 [] [fw 280 (.var 18)] 0
def grK : Cut2 := regTmpl 1869 [(18, 8)] [(.rax, .var 19), (.r15, .var 20), (.r12, .var 21), (.r13, .var 22)] [fw 608 (.var 23)] 0 [(.bin .add .W64 (.var 19) (.bin .mul .W64 (.var 23) (.lit 8)), 1, 0)]
def grL : Cut2 := levTmpl 1877 [] [fw 272 (.var 18), fw 280 (.var 19), fw 608 (.var 20)] 0
def grM : Cut2 := levTmpl 2244 [] [fw 160 (.var 18), fw 608 (.var 19)] 2250
def grM2 : Cut2 := levTmpl 2251 [] [fw 160 (.var 18), fw 608 (.var 19)] 2255

def grN : Cut2 := levTmpl 2250 [] [] 0
def grN2 : Cut2 := levTmpl 2255 [] [] 0

def grCuts : List Nat := [1810, 1827, 1838, 1853, 1862, 1869, 1877, 1884, 1893, 1904, 2244, 2251, 2256, 3962]

/-! ## The checks of the leaves -/

/-- A refused allocation: the call of its exit, which would return to `ret`. -/
def refLf (ret : Nat) (lf : Leaf) : Bool :=
  tested (.var 18) false lf && ((lf.stop == .call rawVecHandleErrorLabel ret && regIs lf .rdi (.lit 8)) || lf.stop == .call handleAllocErrorLabel ret)

def grALf (lf : Leaf) : Bool := calls rustAllocLabel 1660 [(0, 0, 8)] [] lf && regIs lf .rdi (.var 18) && regIs lf .rsi (.lit 8) && regIs lf .rbx (.lit 8) && regIs lf .r15 (.var 18)
def grBq (lf : Leaf) : Bool :=
  has (eqC (.var 20) (.lit 0)) true lf || (atStill 1810 [(0, 56, 64), (0, 152, 160), (0, 1144, 1168)] [] lf && frIs grB 48 (.var 18) lf && frIs grB 144 (.lit 0) lf && frIs grB 1136 (.var 20) lf && frIs grB 1144 (.var 18) lf && frIs grB 1152 (.lit 0) lf)
def mul88 (v : Sym) : Sym := .bin .mul .W64 v (.lit 88)
def grCLf (lf : Leaf) : Bool :=
  tested (.var 19) false lf || (atStill 1827 [] [] lf && regIs lf .rax (mul88 (.var 19)) && regIs lf .rbx (.var 23) && regIs lf .r14 (.var 24) && regIs lf .r12 (.bin .add .W64 (.var 22) (mul88 (.var 19))) && regIs lf .r15 (.var 22))
/-- The block is not of the shape. -/
def misLf (a b x y : Sym) (lf : Leaf) : Bool := has (.not (eqC a x)) true lf || has (.not (eqC b y)) true lf
def eqLf (a b x y : Sym) (lf : Leaf) : Bool := has (.not (eqC a x)) false lf && has (.not (eqC b y)) false lf
def sub88 (v : Sym) : Sym := .bin .add .W64 (.lit 18446744073709551528) v
def grDLf (lf : Leaf) : Bool :=
  (misLf (.var 23) (.var 24) (.var 21) (.var 22) lf && (has (eqC (sub88 (.var 20)) (.lit 0)) true lf || (atStill 1827 [] [.r12] lf && regIs lf .rbx (.var 21) && regIs lf .r14 (.var 22) && has (eqC (sub88 (.var 20)) (.lit 0)) false lf && regIs lf .rax (sub88 (.var 20)) && regIs lf .r15 (.ptr 2 88)))) ||
    (eqLf (.var 23) (.var 24) (.var 21) (.var 22) lf && calls "malloc" 1836 [(0, 0, 8)] [.r12] lf && regIs lf .rbx (.var 21) && regIs lf .r14 (.var 22) && regIs lf .rdi (.lit 32) && regIs lf .r13 (.ptr 2 88) && regIs lf .r15 (.ptr 2 0))
def grEq (lf : Leaf) : Bool := atStill 1838 [] [.rbx, .r14, .r12, .r13, .r15] lf && regIs lf .rax (.var 18)
def grFLf (lf : Leaf) : Bool :=
  frIs grF 272 (.lit 4) lf && frIs grF 280 (.ptr 1 0) lf && frIs grF 288 (.lit 1) lf && hasWord grF lf.S 1 0 (.var 19) && regIs lf .rax (.ptr 1 0) && regIs lf .r12 (.var 20) &&
    ((atStill 1893 [(0, 280, 304), (1, 0, 8)] [.rbx, .r14] lf && regIs lf .r15 (.var 19) && has (eqC (.var 21) (.var 20)) true lf) ||
      (atStill 1853 [(0, 280, 304), (0, 616, 624), (1, 0, 8)] [.rbx, .r14] lf && has (eqC (.var 21) (.var 20)) false lf && regIs lf .r15 (.var 21) && frIs grF 608 (.lit 1) lf))
def grHLf (lf : Leaf) : Bool :=
  still [] [.rax] lf && regIs lf .rbx (.var 19) && regIs lf .r14 (.var 20) && regIs lf .r12 (.var 21) && regIs lf .r13 (.ptr 1 88) &&
    ((misLf (.var 24) (.var 25) (.var 19) (.var 20) lf && ((lf.stop == .at 1877 && has (eqC (.ptr 1 88) (.var 21)) true lf) || (lf.stop == .at 1853 && has (eqC (.ptr 1 88) (.var 21)) false lf && regIs lf .r15 (.ptr 1 88)))) ||
      (eqLf (.var 24) (.var 25) (.var 19) (.var 20) lf && regIs lf .r15 (.ptr 1 0) && ((lf.stop == .at 1869 && has (.not (eqC (.var 22) (.var 23))) true lf) || (lf.stop == .at 1862 && has (.not (eqC (.var 22) (.var 23))) false lf))))
def grKeep : List Reg64 := [.rbx, .r14, .r12, .r13, .r15]
def grILf (lf : Leaf) : Bool := calls ProverAsm.Statement.RawVec.coreReserveSym 1868 [(0, 0, 8)] grKeep lf && regIs lf .rdi (frP 272) && regIs lf .rsi (.var 18) && regIs lf .rdx (.lit 1) && regIs lf .rcx (.lit 8) && regIs lf .r8 (.lit 8)
def grJLf (lf : Leaf) : Bool := atStill 1869 [] grKeep lf && regIs lf .rax (.var 18)
def grKLf (lf : Leaf) : Bool :=
  still [(0, 296, 304), (0, 616, 624), (1, 0, 8)] [.rbx, .r14] lf && regIs lf .r12 (.var 21) && frIs grK 608 (add1 (.var 23)) lf && frIs grK 288 (add1 (.var 23)) lf && hasWord grK lf.S 1 0 (.var 20) && regIs lf .rax (.var 19) &&
    ((lf.stop == .at 1853 && has (.not (eqC (.var 22) (.var 21))) true lf && regIs lf .r15 (.var 22)) || (lf.stop == .at 1877 && has (.not (eqC (.var 22) (.var 21))) false lf))
def grLLf (lf : Leaf) : Bool :=
  still [(0, 104, 112), (0, 168, 176)] [] lf && frIs grL 96 (.var 18) lf && frIs grL 160 (.var 19) lf && ((lf.stop == .at 2244 && has (.not (ltC (.var 20) (.lit 2))) true lf) || (lf.stop == .at 1884 && has (.not (ltC (.var 20) (.lit 2))) false lf))
def grSLf (l : Label) (ret : Nat) (lf : Leaf) : Bool := calls l ret [(0, 0, 8)] [] lf && regIs lf .rsi (.var 19) && regIs lf .rdi (.var 18)
def grMLf (lf : Leaf) : Bool :=
  (atStill 2251 [] [] lf && has (.not (ltC (.var 19) (.lit 21))) true lf) || (grSLf ProverAsm.Contract.Sort.insertionBlocksLabel 2250 lf && has (.not (ltC (.var 19) (.lit 21))) false lf)
def grNLf (lf : Leaf) : Bool := atStill 1884 [] [] lf

end

public section

theorem grA_walk : walkOk grCuts grA grALf = true := by decide +kernel
theorem grB_walk : walkOk grCuts grB (fun lf ↦ refLf 1762 lf || (tested (.var 18) true lf && grBq lf)) = true := by decide +kernel
theorem grC_walk : walkOk grCuts grC grCLf = true := by decide +kernel
theorem grD_walk : walkOk grCuts grD grDLf = true := by decide +kernel
theorem grE_walk : walkOk grCuts grE (fun lf ↦ refLf 4493 lf || (tested (.var 18) true lf && grEq lf)) = true := by decide +kernel
theorem grF_walk : walkOk grCuts grF grFLf = true := by decide +kernel
theorem grH_walk : walkOk grCuts grH grHLf = true := by decide +kernel
theorem grI_walk : walkOk grCuts grI grILf = true := by decide +kernel
theorem grJ_walk : walkOk grCuts grJ grJLf = true := by decide +kernel
theorem grK_walk : walkOk grCuts grK grKLf = true := by decide +kernel
theorem grL_walk : walkOk grCuts grL grLLf = true := by decide +kernel
theorem grM_walk : walkOk grCuts grM grMLf = true := by decide +kernel
theorem grM2_walk : walkOk grCuts grM2 (grSLf ProverAsm.Contract.Sort.driftsortBlocksLabel 2255) = true := by decide +kernel
theorem grN_walk : walkOk grCuts grN grNLf = true := by decide +kernel
theorem grN2_walk : walkOk grCuts grN2 grNLf = true := by decide +kernel

end

end ProverAsm.Bus.X64.Balance.CutState
