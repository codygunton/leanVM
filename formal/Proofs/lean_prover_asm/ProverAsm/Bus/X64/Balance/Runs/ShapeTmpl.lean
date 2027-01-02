module

public import ProverAsm.Bus.X64.Balance.Runs.HeapCalls
import ProverAsm.Heavy

/-!
# The shapes in `leaf::prove_balance` (directives 1584 to 1654): the templates

Each walk has its own ghosts, `18` and on, its regions first; a template names only the words that its walk reads.

| Template | From | To |
| --- | --- | --- |
| `shA` | 1584, the scan for the first block of 16 rows or more | 1584, at the next block; the call of `malloc` |
| `shB`, `shC` | 1596, its return; 1598 | a refusal, or 1605 with the first pair in the buffer |
| `shD`, `shE` | 1605, no block left; a block left | 1637; 1605, 1622 (room) or 1615 (none) |
| `shF`, `shG` | 1615; 1621 | the call of `do_reserve_and_handle`; 1622 |
| `shH`, `shI` | 1622; 1625 | 1625; 1605, with the pair in the buffer |
| `shJ` | 1637 | 1702: two pairs or more; 1654: one |
| `shK`, `shK1`, `shK2`, `shK3` | 1702; 1705; 1773; 1777 | the two sorts and their returns to 1708 |
| `shL`, `shM` | 1708; 1719, the search for two equal neighbours | 1719; 1736 (found), 1750 (none left) |
| `shN0`, `shN` | 1736, the pairs after them; 1739 | 1739; 1736 or 1750 |
| `shO` | 1750 | 1654, the shapes are final |
-/

namespace ProverAsm.Bus.X64.Balance.CutState

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Whir.Rec.Kit
open ProverAsm.Contract.Bus.Rows

@[expose] public section

def shA : Cut2 := gotTmpl "malloc" 1584 [(19, 88)] [(.r12, .ptr 2 0), (.rax, .var 20)] [⟨2, 40, 8, .var 21⟩, ⟨2, 48, 8, .var 22⟩] 1596
def shB : Cut2 := levTmpl 1596 [(.rax, .var 18)] [] 1772
def shC : Cut2 := regTmpl 1598 [(18, 16)] [(.rax, .ptr 1 0), (.rbx, .var 19), (.r14, .var 20)] []
def shD : Cut2 := levTmpl 1605 [(.r12, .var 18), (.r13, .var 18)] [] 0
def shE : Cut2 := regTmpl 1605 [(18, 88)] [(.r12, .ptr 1 0), (.r13, .var 19), (.rbx, .var 20)] [⟨1, 40, 8, .var 21⟩, ⟨1, 48, 8, .var 22⟩, fw 272 (.var 23)]
def shF : Cut2 := levTmpl 1615 [(.rbx, .var 18)] [] 1621
def shG : Cut2 := levTmpl 1621 [] [fw 280 (.var 18)] 0
def shH : Cut2 := levTmpl 1622 [(.rbx, .var 18)] [] 0
def shI : Cut2 := regTmpl 1625 [(18, 16)] [(.rax, .var 19), (.rcx, .var 20), (.rbx, .var 21), (.rbp, .var 22), (.r15, .var 23), (.r14, .var 24)] [] 0 [(.bin .add .W64 (.var 19) (.var 20), 1, 0)]
def shJ : Cut2 := levTmpl 1637 [(.rbx, .var 18)] [fw 272 (.var 19), fw 280 (.var 20)] 0
def shK : Cut2 := levTmpl 1702 [(.rbx, .var 18)] [] 0
def shK1 : Cut2 := levTmpl 1705 [(.rbx, .var 18)] [fw 672 (.var 19)] 1708
def shK2 : Cut2 := levTmpl 1773 [(.rbx, .var 18)] [fw 672 (.var 19)] 1777
def shK3 : Cut2 := levTmpl 1777 [] [] 0
def shL : Cut2 := levTmpl 1708 [] [fw 672 (.var 18)] 0
def shM : Cut2 := regTmpl 1719 [(18, 32)] [(.rax, .ptr 1 32), (.rbx, .var 19), (.r14, .var 20)]
  [fw 112 (.var 21), fw 672 (.var 22), ⟨1, 0, 8, .var 23⟩, ⟨1, 8, 8, .var 24⟩, ⟨1, 16, 8, .var 25⟩, ⟨1, 24, 8, .var 26⟩]
def shN0 : Cut2 := levTmpl 1736 [] [fw 112 (.var 18)] 0
def shN : Cut2 := regTmpl 1739 [(18, 32), (19, 16)] [(.rcx, .var 20), (.rdx, .var 21), (.rax, .ptr 2 0), (.r14, .var 22)]
  [fw 112 (.var 23), fw 672 (.var 21), ⟨1, 0, 8, .var 24⟩, ⟨1, 8, 8, .var 25⟩, ⟨2, 0, 8, .var 26⟩, ⟨2, 8, 8, .var 27⟩] 0 [(.bin .add .W64 (.var 21) (.var 20), 1, 16), (.bin .add .W64 (.var 20) (.var 21), 1, 16)]
def shO : Cut2 := levTmpl 1750 [] [fw 112 (.var 18), fw 672 (.var 19)] 0

def shCuts : List Nat := [1584, 1596, 1598, 1605, 1615, 1621, 1622, 1625, 1632, 1637, 1654, 1702, 1705, 1708, 1719, 1736, 1739, 1750, 1757, 1773, 1777, 1785]

/-! ## The checks of the leaves -/

/-- The leaf stops at `i` in the body; it wrote only `lim`, and the registers `ks` are as at the start. -/
def atStill (i : Nat) (lim : List (Nat × Nat × Nat)) (ks : List Reg64) (lf : Leaf) : Bool := lf.stop == .at i && still lim ks lf

/-- The leaf has the word `v` at `o` in the frame. -/
def frIs (A : Cut2) (o : Nat) (v : Sym) (lf : Leaf) : Bool := hasWord A lf.S 0 (o + 8) v

def eqC (a b : Sym) : SBool := .cmp .eq .W64 a b
def ltC (a b : Sym) : SBool := .cmp .ult .W64 a b
def add1 (v : Sym) : Sym := .bin .add .W64 v (.lit 1)
/-- `24 v`, as the code computes it. -/
def x24 (v : Sym) : Sym := .bin .add .W64 (.bin .mul .W64 v (.lit 8)) (.bin .mul .W64 (.bin .mul .W64 v (.lit 8)) (.lit 2))
/-- The end of `n` pairs at `p`. -/
def endP (p n : Sym) : Sym := .bin .add .W64 p (.bin .shl .W64 n (.lit 4))

def shALf (lf : Leaf) : Bool :=
  (lf.stop == .at 1632 && tested (.var 20) false lf) ||
    (atStill 1584 [] [.r13] lf && has (ltC (.var 21) (.lit 4)) true lf && regIs lf .r12 (.ptr 2 88) && regIs lf .rax (.bin .add .W64 (.lit 18446744073709551528) (.var 20))) ||
    (calls "malloc" 1596 [(0, 0, 8)] [.r13] lf && has (ltC (.var 21) (.lit 4)) false lf && regIs lf .rdi (.lit 64) && regIs lf .rbx (.var 21) && regIs lf .r14 (.var 22) && regIs lf .r12 (.ptr 2 88))
def shCLim : List (Nat × Nat × Nat) := [(0, 280, 304), (1, 0, 16)]
def shCLf (lf : Leaf) : Bool :=
  atStill 1605 shCLim [.r12, .r13] lf && regIs lf .rax (.ptr 1 0) && regIs lf .rbx (.lit 1) && regIs lf .r14 (.lit 18446744073709551615) && frIs shC 272 (.lit 4) lf && frIs shC 280 (.ptr 1 0) lf &&
    hasWord shC lf.S 1 0 (.var 19) && hasWord shC lf.S 1 8 (.var 20)
def shDLf (lf : Leaf) : Bool := atStill 1637 [] [.rbx, .r14] lf || (lf.stop == .at 1608 && has (eqC (.var 18) (.var 18)) false lf)
def shERegs : List Reg64 := [.rax, .r14]
def shELf (lf : Leaf) : Bool :=
  has (eqC (.ptr 1 0) (.var 19)) true lf || (still [] shERegs lf && regIs lf .rbx (.var 20) && regIs lf .r12 (.ptr 1 88) && regIs lf .r13 (.var 19) &&
    ((lf.stop == .at 1605 && has (ltC (.var 21) (.lit 4)) true lf) || (has (ltC (.var 21) (.lit 4)) false lf && regIs lf .rbp (.var 21) && regIs lf .r15 (.var 22) &&
      ((lf.stop == .at 1622 && has (.not (eqC (.var 20) (.var 23))) true lf) || (lf.stop == .at 1615 && has (.not (eqC (.var 20) (.var 23))) false lf)))))
def shKeep : List Reg64 := [.r12, .r13, .r14, .r15, .rbp]
def shFLf (lf : Leaf) : Bool :=
  calls ProverAsm.Statement.RawVec.coreReserveSym 1621 [(0, 0, 8)] shKeep lf && regIs lf .rbx (.var 18) && regIs lf .rdi (frP 272) && regIs lf .rsi (.var 18) && regIs lf .rdx (.lit 1) && regIs lf .rcx (.lit 8) && regIs lf .r8 (.lit 16)
def shGLf (lf : Leaf) : Bool := atStill 1622 [] (.rbx :: shKeep) lf && regIs lf .rax (.var 18)
def shHLf (lf : Leaf) : Bool := atStill 1625 [] (.rax :: shKeep) lf && regIs lf .rbx (.var 18) && regIs lf .rcx (.bin .shl .W64 (.var 18) (.lit 4))
def shILim : List (Nat × Nat × Nat) := [(0, 296, 304), (1, 0, 16)]
def shILf (lf : Leaf) : Bool :=
  atStill 1605 shILim [.r12, .r13] lf && regIs lf .rax (.var 19) && regIs lf .rbx (add1 (.var 21)) && regIs lf .r14 (add1 (.var 24)) && hasWord shI lf.S 1 0 (.var 22) && hasWord shI lf.S 1 8 (.var 23)
def shJLf (lf : Leaf) : Bool :=
  (still [(0, 648, 656), (0, 680, 688)] [.r14] lf && lf.stop == .at 1702 && has (.not (ltC (.var 18) (.lit 2))) true lf && regIs lf .rbx (.var 18) && frIs shJ 640 (.var 19) lf && frIs shJ 672 (.var 20) lf) ||
    (lf.stop == .at 1785 && tested (x24 (.var 18)) false lf) ||
    (atStill 1654 [(0, 120, 128), (0, 192, 200), (0, 648, 656), (0, 680, 688)] [] lf && has (.not (ltC (.var 18) (.lit 2))) false lf && frIs shJ 640 (.var 19) lf && frIs shJ 672 (.var 20) lf && frIs shJ 112 (.var 18) lf &&
      frIs shJ 184 (endP (.var 20) (.var 18)) lf && regIs lf .r15 (x24 (.var 18)))
def shKLf (lf : Leaf) : Bool := still [] [.r14] lf && regIs lf .rbx (.var 18) && ((lf.stop == .at 1773 && has (.not (ltC (.var 18) (.lit 21))) true lf) || lf.stop == .at 1705)
def shSLf (l : Label) (ret : Nat) (lf : Leaf) : Bool := calls l ret [(0, 0, 8)] [.r14] lf && regIs lf .rbx (.var 18) && regIs lf .rsi (.var 18) && regIs lf .rdi (.var 19)
def shLLf (lf : Leaf) : Bool := atStill 1719 [(0, 120, 128)] [.rbx, .r14] lf && regIs lf .rax (.bin .add .W64 (.lit 32) (.var 18)) && frIs shL 112 (.lit 1) lf

/-- The two pairs of region 1 are equal. -/
def shMEq (lf : Leaf) : Bool := has (.not (eqC (.var 25) (.var 23))) false lf && has (.not (eqC (.var 26) (.var 24))) false lf
def shMNe (lf : Leaf) : Bool := has (.not (eqC (.var 25) (.var 23))) true lf || has (.not (eqC (.var 26) (.var 24))) true lf
/-- No pair is left, by the carry of the count's decrement. -/
def shMEnd : SBool := .not (.cmp .addC .W64 (.lit 18446744073709551615) (.var 20))
def shMLf (lf : Leaf) : Bool :=
  still [(0, 120, 128)] [] lf &&
    ((shMNe lf && ((lf.stop == .at 1750 && has shMEnd true lf && frIs shM 112 (.var 19) lf) ||
        (lf.stop == .at 1719 && has shMEnd false lf && frIs shM 112 (add1 (.var 21)) lf && regIs lf .rax (.ptr 1 48) && regIs lf .rbx (.var 19) && regIs lf .r14 (.bin .add .W64 (.lit 18446744073709551615) (.var 20))))) ||
      (shMEq lf && frIs shM 112 (.var 21) lf && ((lf.stop == .at 1750 && has (.not (ltC (add1 (.var 21)) (.var 19))) true lf) ||
        (lf.stop == .at 1736 && has (.not (ltC (add1 (.var 21)) (.var 19))) false lf && regIs lf .rax (.ptr 1 32) && regIs lf .rdx (.var 22) && regIs lf .r14 (.var 20)))))

def shN0Lf (lf : Leaf) : Bool := atStill 1739 [] [.rax, .rdx, .r14] lf && regIs lf .rcx (.bin .shl .W64 (.var 18) (.lit 4))

def xorC (a b : Sym) : SBool := .cmp .eq .W64 (.bin .and .W64 (.bin .xor .W64 a b) (.bin .xor .W64 a b)) (.lit 0)
/-- The pair at RAX is the last one kept. -/
def shNEq : SBool := .and (xorC (.var 24) (.var 26)) (.and (xorC (.var 25) (.var 27)) (.lit true))
def shNEnd : SBool := eqC (.bin .sub .W64 (.var 22) (.lit 1)) (.lit 0)
def shNLf (lf : Leaf) : Bool :=
  ((lf.stop == .at 1750 && has shNEnd true lf) || (lf.stop == .at 1736 && has shNEnd false lf && regIs lf .rax (.ptr 2 16) && regIs lf .rdx (.var 21) && regIs lf .r14 (.bin .sub .W64 (.var 22) (.lit 1)))) &&
    ((has shNEq true lf && still [] [] lf) || (has shNEq false lf && still [(0, 120, 128), (1, 16, 32)] [] lf && frIs shN 112 (add1 (.var 23)) lf && hasWord shN lf.S 1 0 (.var 24) && hasWord shN lf.S 1 8 (.var 25) && hasWord shN lf.S 1 16 (.var 26) && hasWord shN lf.S 1 24 (.var 27)))

def capC (v : Sym) : SBool := .or (.cmp .ult .W64 v (.lit 384307168202282325)) (.cmp .eq .W64 v (.lit 384307168202282325))
def shOLf (lf : Leaf) : Bool :=
  (atStill 1654 [(0, 192, 200)] [] lf && frIs shO 184 (endP (.var 19) (.var 18)) lf && regIs lf .r15 (x24 (.var 18))) || (lf.stop == .at 1785 && tested (x24 (.var 18)) false lf) || (lf.stop == .at 1757 && has (capC (.var 18)) false lf)
def shK3Lf (lf : Leaf) : Bool := atStill 1708 [] [.rbx, .r14] lf

end

public section

theorem shA_walk : walkOk shCuts shA shALf = true := by decide +kernel
theorem shB_walk : walkOk shCuts shB (testLf 1772 1598 [.r12, .r13, .r14, .rbx]) = true := by decide +kernel
theorem shC_walk : walkOk shCuts shC shCLf = true := by decide +kernel
theorem shD_walk : walkOk (1608 :: shCuts) shD shDLf = true := by decide +kernel
theorem shE_walk : walkOk shCuts shE shELf = true := by decide +kernel
theorem shF_walk : walkOk shCuts shF shFLf = true := by decide +kernel
theorem shG_walk : walkOk shCuts shG shGLf = true := by decide +kernel
theorem shH_walk : walkOk shCuts shH shHLf = true := by decide +kernel
theorem shI_walk : walkOk shCuts shI shILf = true := by decide +kernel
theorem shJ_walk : walkOk shCuts shJ shJLf = true := by decide +kernel
theorem shK_walk : walkOk shCuts shK shKLf = true := by decide +kernel
theorem shK1_walk : walkOk shCuts shK1 (shSLf ProverAsm.Contract.Sort.insertionUULabel 1708) = true := by decide +kernel
theorem shK2_walk : walkOk shCuts shK2 (shSLf ProverAsm.Contract.Sort.ipnsortUULabel 1777) = true := by decide +kernel
theorem shL_walk : walkOk shCuts shL shLLf = true := by decide +kernel
theorem shM_walk : walkOk shCuts shM shMLf = true := by decide +kernel
theorem shN0_walk : walkOk shCuts shN0 shN0Lf = true := by decide +kernel
theorem shN_walk : walkOk shCuts shN shNLf = true := by decide +kernel
theorem shO_walk : walkOk shCuts shO shOLf = true := by decide +kernel
theorem shK3_walk : walkOk shCuts shK3 shK3Lf = true := by decide +kernel

end

end ProverAsm.Bus.X64.Balance.CutState
