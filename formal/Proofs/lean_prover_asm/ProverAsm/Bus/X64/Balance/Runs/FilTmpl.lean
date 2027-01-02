module

public import ProverAsm.Bus.X64.Balance.Runs.GrpTmpl
public import ProverAsm.Bus.X64.Balance.Runs.GrpCalls
import ProverAsm.Heavy

/-!
# A group's blocks in `leaf::prove_balance` (directives 1884 to 2256): the templates

`filled` is the `Vec<LeafBlock>` at `2080` that the code builds of a group's sorted blocks `L`: the clone of the first, then for each window of two the pair's delta or the clone of its second block.

| Template | From | To |
| --- | --- | --- |
| `flA`, `flB`; `flC`, `flD` | 1884, `filled`'s first buffer; 1893, the same for the only pointer | a refusal, or 1904 |
| `flE`, `flF`, `flG`, `flH` | 1904, the clone of `L[0]`; 1924; 1927, `memcpy`; 1931 | 1958, or 1991: there is a second block |
| `flI`, `flJ`, `flG`, `flK` | 1991, the copy of `L[j]`'s terms to the `Vec` at `272`; 2008; 2013, `memcpy`; 2017 | 2023 |
| `flL` | 2023 | 2034 at the first term of `L[j + 1]`; 2164: it has none |
| `flM`, `flN` | 2034, a term `u`; 2102, 2118, 2057, the search for its source: a column, a product, the index | the next entry; 2125, found; 2064, not found |
| `flO`, `flP`, `flP2` | 2125, the sum of the coefficients; 2146, it is zero: the last entry moves here | 2087 |
| `flQ`, `flR`, `flS` | 2064, `u` is pushed; 2070, after `grow_one`; 2071 | 2087 |
| `flT` | 2087, the next term | 2034, 2164 |
| `flU`, `flV`, `flW` | 2164, the delta is done; 2186, after `grow_one`; 1971, the delta is pushed | 1971, or 2187: the delta has as many terms; 1985 |
| `flX`, `flY`, `flG`, `flZ` | 2187, the clone of `L[j + 1]`; 2205; 2208, `memcpy`; 2212 | 2216 |
| `fmA`, `fmB`, `fmC` | 2216; 2224, the clone is pushed and the delta freed; 2243 | 1985 |
| `fmD` | 1985, the next window | 1991, 1958 |
| `fmE`, `fmF`, `fmG` | 1958, `filled` goes to `272` and the pointers are freed; 1970; 1798, and to the groups' buffer | 1810, 2256 |
| `fmH` | 2256, the groups' `Vec` and the tasks' iterator | 2280 |
-/

namespace ProverAsm.Bus.X64.Balance.CutState

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Whir.Rec.Kit
open ProverAsm.Contract.Bus.Rows ProverAsm.Contract.Bus.BalanceCallees

@[expose] public section

/-! ## Values -/

/-- `48 v`, as the code computes it for a size. -/
def x48 (v : Sym) : Sym := .bin .add .W64 (.bin .shl .W64 v (.lit 4)) (.bin .mul .W64 (.bin .shl .W64 v (.lit 4)) (.lit 2))
/-- `48 v`, as the code computes it for an offset. -/
def m48 (v : Sym) : Sym := .bin .shl .W64 (.bin .add .W64 v (.bin .mul .W64 v (.lit 2))) (.lit 4)
def add48 (v : Sym) : Sym := .bin .add .W64 (.lit 48) v
def decS (v : Sym) : Sym := .bin .sub .W64 v (.lit 1)
def xorS (a b : Sym) : Sym := .bin .xor .W64 a b
/-- The byte `onto` of the block in region 1. -/
def ontoS : Sym := .un (.zext .W8) .W32 (.load 1 80 1)
/-- The low 4 bytes of `v` are `n`. -/
def lowC (v : Sym) (n : Nat) : SBool := .cmp .eq .W32 (.un (.bytes 0 4) .W64 v) (.lit n)

/-! ## The templates -/

def flA : Cut2 := gotTmpl "malloc" 1884 [] [] [] 1887
def flB : Cut2 := regTmpl 1887 [(19, 8)] [(.rax, .var 18)] [fw 160 (.ptr 1 0), ⟨1, 0, 8, .var 20⟩] 3904
def flC : Cut2 := gotTmpl "malloc" 1893 [] [(.rax, .var 19)] [] 1897
def flD : Cut2 := levTmpl 1897 [(.rax, .var 18)] [] 3904
def flE : Cut2 := regTmpl 1904 [(18, 88), (19, 88)] [(.r15, .ptr 1 0), (.rbx, .ptr 2 0)]
  [⟨1, 8, 8, .var 20⟩, ⟨1, 16, 8, .var 21⟩, ⟨1, 24, 8, .var 22⟩, ⟨1, 32, 8, .var 23⟩, ⟨1, 40, 8, .var 24⟩, ⟨1, 48, 8, .var 25⟩, ⟨1, 56, 8, .var 26⟩, ⟨1, 64, 8, .var 27⟩, ⟨1, 72, 8, .var 28⟩, fw 160 (.var 29), fw 608 (.var 30)] 1924 [] [272, 1392]
def flF : Cut2 := levTmpl 1924 [(.rax, .var 18)] [] 4556
/-- The call of `memcpy` at `i`, which returns to `ret`: the new block in RAX, the old one in `r1`, its bytes in `r2`. -/
def flG (i ret : Nat) (r1 r2 : Reg64) : Cut2 := gotTmpl "memcpy" i [] [(.rax, .var 19), (r1, .var 20), (r2, .var 21)] [] ret
def flH : Cut2 := regTmpl 1931 [(18, 88), (19, 88)] [(.r15, .ptr 1 0), (.rbx, .ptr 2 0), (.r13, .var 21), (.r14, .var 20)]
  [fw 64 (.var 21), fw 72 (.var 22), fw 80 (.var 23), fw 88 (.var 24), fw 16 (.var 25), fw 272 (.var 26), fw 280 (.var 27), fw 288 (.var 28), fw 160 (.var 29), fw 608 (.var 30)] 0 [] [272, 1392]
def flI : Cut2 := regTmpl 1991 [(18, 16), (19, 88)] [] [fw 104 (.ptr 1 0), ⟨1, 0, 8, .ptr 2 0⟩, ⟨1, 8, 8, .var 20⟩, ⟨2, 8, 8, .var 21⟩, ⟨2, 16, 8, .var 22⟩] 2008
def flJ : Cut2 := levTmpl 2008 [(.rax, .var 18), (.r13, .var 19)] [] 4171
def flK : Cut2 := levTmpl 2017 [(.r15, .var 18)] [] 0
def flL : Cut2 := regTmpl 2023 [(18, 88)] [(.rdx, .ptr 1 0), (.r13, .var 19)] [⟨1, 8, 8, .var 20⟩, ⟨1, 16, 8, .var 21⟩]
def flM : Cut2 := regTmpl 2034 [(18, 48)] [(.r14, .ptr 1 0), (.r13, .var 19)] [⟨1, 0, 8, .var 20⟩, ⟨1, 8, 8, .var 21⟩, ⟨1, 16, 8, .var 22⟩, ⟨1, 24, 8, .var 23⟩, ⟨1, 32, 8, .var 24⟩, ⟨1, 40, 8, .var 25⟩]
def flN (i : Nat) : Cut2 := regTmpl i [(18, 48)] [(.rbx, .var 19), (.rdx, .var 20), (.rcx, .var 21), (.rax, .var 22), (.r15, .var 23), (.rbp, .var 24)] [⟨1, 0, 8, .var 25⟩, ⟨1, 8, 8, .var 26⟩, ⟨1, 16, 8, .var 27⟩] 0
  [(.bin .add .W64 (.var 19) (.var 20), 1, 0)]
def flO : Cut2 := regTmpl 2125 [(18, 48)] [(.rbx, .var 19), (.rcx, .var 20), (.r13, .var 27)] [⟨1, 0, 8, .var 28⟩, ⟨1, 8, 8, .var 29⟩, ⟨1, 16, 8, .var 30⟩, ⟨1, 24, 8, .var 21⟩, ⟨1, 32, 8, .var 22⟩, ⟨1, 40, 8, .var 23⟩, fw 32 (.var 24), fw 64 (.var 25), fw 16 (.var 26)] 0
  [(.bin .add .W64 (.var 19) (m48 (.var 20)), 1, 0)]
/-- The removed entry is the last one. -/
def flP : Cut2 := regTmpl 2146 [(18, 48)] [(.rax, .var 19), (.rbx, .var 20), (.r13, .var 21)] [⟨1, 0, 8, .var 22⟩, ⟨1, 8, 8, .var 23⟩, ⟨1, 16, 8, .var 24⟩, ⟨1, 24, 8, .var 25⟩, ⟨1, 32, 8, .var 26⟩, ⟨1, 40, 8, .var 27⟩] 0
  [(.bin .add .W64 (.var 20) (.var 19), 1, 0), (.bin .add .W64 (.var 20) (m48 (decS (.var 21))), 1, 0)]
/-- The last entry is another one, in region 2. -/
def flP2 : Cut2 := regTmpl 2146 [(18, 48), (28, 48)] [(.rax, .var 19), (.rbx, .var 20), (.r13, .var 21)] [⟨2, 0, 8, .var 22⟩, ⟨2, 8, 8, .var 23⟩, ⟨2, 16, 8, .var 24⟩, ⟨2, 24, 8, .var 25⟩, ⟨2, 32, 8, .var 26⟩, ⟨2, 40, 8, .var 27⟩] 0
  [(.bin .add .W64 (.var 20) (.var 19), 1, 0), (.bin .add .W64 (.var 20) (m48 (decS (.var 21))), 2, 0)]
def flQ : Cut2 := levTmpl 2064 [(.r13, .var 18)] [fw 272 (.var 19)] 2070
def flR : Cut2 := levTmpl 2070 [] [fw 280 (.var 18)] 0
def flS : Cut2 := regTmpl 2071 [(18, 48)] [(.rbx, .var 19), (.r13, .var 20), (.r12, .var 21), (.r15, .var 22), (.rbp, .var 23)] [fw 32 (.var 24), fw 64 (.var 25), fw 16 (.var 26)] 0 [(.bin .add .W64 (.var 19) (m48 (.var 20)), 1, 0)]
def flT : Cut2 := levTmpl 2087 [(.r14, .var 18)] [fw 8 (.var 19), fw 272 (.var 20), fw 280 (.var 21), fw 288 (.var 22), fw 192 (.var 23)] 0
def flU : Cut2 := regTmpl 2164 [(18, 8), (19, 88), (20, 88)] [(.rdx, .ptr 2 0), (.r13, .var 21)]
  [fw 104 (.var 22), ⟨1, 0, 8, .ptr 2 0⟩, fw 232 (.ptr 3 0), ⟨2, 16, 8, .var 23⟩, ⟨2, 24, 8, .var 24⟩, ⟨2, 32, 8, .var 25⟩, ⟨2, 40, 8, .var 26⟩, ⟨2, 48, 8, .var 27⟩, ⟨2, 56, 8, .var 28⟩, ⟨2, 64, 8, .var 29⟩, ⟨2, 72, 8, .var 30⟩,
    ⟨3, 56, 8, .var 31⟩, ⟨3, 64, 8, .var 32⟩, ⟨3, 72, 8, .var 33⟩, fw 2096 (.var 34), fw 2080 (.var 35)] 2186 [(.bin .add .W64 (.lit 8) (.var 22), 1, 0)] [16]
def flV : Cut2 := levTmpl 2186 [] [] 0
def flW : Cut2 := regTmpl 1971 [(18, 88)] [(.r15, .var 19), (.r12, .var 20), (.rbx, .var 21), (.r13, .var 22), (.r14, .var 23)] [fw 2088 (.var 24), fw 64 (.var 25), fw 72 (.var 26), fw 80 (.var 27), fw 88 (.var 28), fw 16 (.var 29), fw 24 (.var 30)] 0
  [(.bin .add .W64 (.var 24) (mul88 (.var 19)), 1, 0)] [16]
def flX : Cut2 := regTmpl 2187 [(18, 88)] [(.rbp, .ptr 1 0), (.r15, .var 19), (.r12, .var 20)] [⟨1, 8, 8, .var 21⟩, ⟨1, 24, 8, .var 22⟩, ⟨1, 32, 8, .var 23⟩, ⟨1, 40, 8, .var 24⟩, ⟨1, 48, 8, .var 25⟩, ⟨1, 56, 8, .var 26⟩, ⟨1, 64, 8, .var 27⟩, ⟨1, 72, 8, .var 28⟩] 2205 [] [32]
def flY : Cut2 := levTmpl 2205 [(.rax, .var 18)] [] 4321
def flZ : Cut2 := levTmpl 2212 [] [fw 8 (.var 18)] 0
def fmA : Cut2 := regTmpl 2216 [(18, 88)] [(.rbp, .ptr 1 0)] [fw 2096 (.var 19), fw 2080 (.var 20)] 2224
def fmB : Cut2 := gotTmpl "free" 2224 [(19, 88)] [(.r12, .var 20), (.r15, .var 21), (.r14, .var 22), (.r13, .var 23), (.rbp, .var 24), (.rbx, .var 25)]
  [fw 2088 (.var 26), fw 64 (.var 27), fw 72 (.var 28), fw 80 (.var 29), fw 88 (.var 30), fw 32 (.var 31), fw 40 (.var 32), fw 16 (.var 33)] 2243 [(.bin .add .W64 (.var 26) (mul88 (.var 20)), 2, 0)] [32]
def fmC : Cut2 := levTmpl 2243 [] [] 0
def fmD : Cut2 := levTmpl 1985 [] [fw 608 (.var 18)] 0
def fmE : Cut2 := gotTmpl "free" 1958 [] [] [fw 2096 (.var 19), fw 2080 (.var 20), fw 2088 (.var 21), fw 96 (.var 22), fw 160 (.var 23)] 1970
def fmF : Cut2 := levTmpl 1970 [] [] 0
def fmG : Cut2 := regTmpl 1798 [(18, 24)] [] [fw 144 (.var 19), fw 288 (.var 20), fw 48 (.var 21), fw 272 (.var 22), fw 280 (.var 23), fw 112 (.var 24)] 0 [(.bin .add .W64 (.var 21) (.bin .mul .W64 (.bin .add .W64 (.var 19) (.bin .mul .W64 (.var 19) (.lit 2))) (.lit 8)), 1, 0)] [272]
def fmH : Cut2 := levTmpl 2256 [] [fw 1136 (.var 18), fw 1144 (.var 19), fw 112 (.var 20), fw 672 (.var 21), fw 184 (.var 22)] 2281

def flCuts : List Nat := [1798, 1810, 1904, 1927, 1958, 1971, 1985, 1991, 2013, 2023, 2034, 2057, 2064, 2071, 2087, 2102, 2118, 2125, 2146, 2164, 2187, 2208, 2216, 2224, 2256, 2280]

/-! ## The checks of the leaves -/

/-- The leaf left the byte `v` at `o` of region `r`. -/
def hasByte (r o : Nat) (v : Sym) (lf : Leaf) : Bool := findWrite r o (lf.S.mem ++ lf.S.known) == some (v, 0)
/-- The words `ws` (offset, value) are in region `r`. -/
def wordsIn (A : Cut2) (r : Nat) (ws : List (Nat × Sym)) (lf : Leaf) : Bool := ws.all fun p ↦ hasWord A lf.S r p.1 p.2
/-- The words `ws` are in the frame. -/
def frsAre (A : Cut2) (ws : List (Nat × Sym)) (lf : Leaf) : Bool := ws.all fun p ↦ frIs A p.1 p.2 lf
def regsAre (rs : List (Reg64 × Sym)) (lf : Leaf) : Bool := rs.all fun p ↦ regIs lf p.1 p.2
def ne01 (a b : Sym) (x : Bool) (lf : Leaf) : Bool := has (.not (eqC a b)) x lf

def flALf (lf : Leaf) : Bool := calls "malloc" 1887 [(0, 0, 8)] [] lf && regIs lf .rdi (.lit 88)
def flBq (lf : Leaf) : Bool := atStill 1904 [] [] lf && regIs lf .rbx (.var 18) && regIs lf .r15 (.var 20)
def flCLf (lf : Leaf) : Bool := calls "malloc" 1897 [(0, 0, 8), (0, 168, 176)] [.r15] lf && regIs lf .rdi (.lit 88) && frIs flC 160 (.var 19) lf
def flDq (lf : Leaf) : Bool := atStill 1904 [(0, 104, 112), (0, 616, 624)] [.r15] lf && regIs lf .rbx (.var 18) && frIs flD 96 (.lit 4) lf && frIs flD 608 (.lit 1) lf

/-- The words of a block in the order of the ghosts from 21 on, its terms at `tp`. -/
def lbWords (tp : Sym) : List (Nat × Sym) := [(0, .var 21), (8, tp), (16, .var 21), (24, .var 22), (32, .var 23), (40, .var 24), (48, .var 25), (56, .var 26), (64, .var 27), (72, .var 28)]
/-- The clone of `L[0]`, its terms at `tp`, is `filled`. -/
def cloneLf (A : Cut2) (tp : Sym) (lf : Leaf) : Bool :=
  still [(2, 0, 88), (0, 24, 32), (0, 112, 120), (0, 280, 304), (0, 1400, 1424), (0, 2088, 2112)] [] lf && wordsIn A 2 (lbWords tp) lf && hasByte 2 80 (.un .trunc .W8 ontoS) lf && frsAre A [(104, .var 29), (2080, .lit 1), (2088, .ptr 2 0), (2096, .lit 1)] lf &&
    ((lf.stop == .at 1991 && ne01 (.var 30) (.lit 1) true lf) || (lf.stop == .at 1958 && ne01 (.var 30) (.lit 1) false lf))
def flELf (lf : Leaf) : Bool :=
  (tested (.var 21) false lf && cloneLf flE (.lit 8) lf) ||
    (tested (.var 21) true lf && calls rustAllocLabel 1924 [(0, 0, 8), (0, 24, 32), (0, 72, 104), (0, 280, 304)] [] lf && regsAre [(.rdi, x48 (.var 21)), (.rsi, .lit 8), (.rbx, .ptr 2 0), (.r15, .ptr 1 0), (.rbp, .var 20), (.r12, x48 (.var 21)), (.r13, .var 21)] lf &&
      frsAre flE [(64, .var 21), (72, .var 22), (80, .var 23), (88, .var 24), (16, .var 25), (272, .var 26), (280, .var 27), (288, .var 28)] lf)
def flFq (lf : Leaf) : Bool := atStill 1927 [] [.rbx, .r15, .rbp, .r12, .r13] lf && regIs lf .rax (.var 18) && regIs lf .r14 (.var 18)
def flGLf (ret : Nat) (ks : List Reg64) (lf : Leaf) : Bool := calls "memcpy" ret [(0, 0, 8)] ks lf && regIs lf .rdi (.var 19) && regIs lf .rsi (.var 20) && regIs lf .rdx (.var 21)
def flILf (lf : Leaf) : Bool :=
  (tested (.var 22) false lf && atStill 2023 [(0, 240, 248), (0, 280, 296)] [] lf && regsAre [(.rbx, .lit 8), (.rdx, .var 20), (.r13, .var 22)] lf && frsAre flI [(272, .lit 0), (280, .lit 8), (232, .ptr 2 0)] lf) ||
    (tested (.var 22) true lf && calls rustAllocLabel 2008 [(0, 0, 8), (0, 240, 248)] [] lf && regsAre [(.rdi, x48 (.var 22)), (.rsi, .lit 8), (.r12, .var 21), (.r13, .var 22), (.r14, x48 (.var 22)), (.r15, .var 20)] lf && frsAre flI [(232, .ptr 2 0)] lf)
def flJq (lf : Leaf) : Bool := atStill 2013 [(0, 280, 296)] [.r12, .r14, .r15] lf && regsAre [(.rax, .var 18), (.rbx, .var 18), (.r13, .var 19)] lf && frsAre flJ [(272, .var 19), (280, .var 18)] lf
def flKLf (lf : Leaf) : Bool := atStill 2023 [] [.rbx, .r13] lf && regIs lf .rdx (.var 18)
def flLLf (lf : Leaf) : Bool :=
  (tested (.var 21) false lf && atStill 2164 [(0, 296, 304)] [.rbx] lf && regsAre [(.rdx, .ptr 1 0), (.r12, .var 19), (.r13, .var 19)] lf) ||
    (tested (.var 21) true lf && atStill 2034 [(0, 16, 24), (0, 200, 208), (0, 296, 304)] [.rbx] lf && regsAre [(.r14, .var 20), (.r13, .var 19)] lf && frsAre flL [(288, .var 19), (192, .ptr 1 0), (8, .bin .add .W64 (.var 20) (m48 (.var 21)))] lf)
def flMLf (lf : Leaf) : Bool :=
  still [(0, 24, 32), (0, 40, 48), (0, 72, 80)] [.rbx] lf && regsAre [(.r12, .var 20), (.r15, .var 21), (.rbp, .var 22), (.r13, .var 19), (.r14, .ptr 1 0)] lf && frsAre flM [(32, .var 23), (64, .var 24), (16, .var 25)] lf &&
    ((lf.stop == .at 2064 && (tested (.var 19) false lf || (tested (.var 20) true lf && has (eqC (.var 20) (.lit 1)) false lf && ne01 (.var 20) (.lit 2) true lf))) ||
      (tested (.var 19) true lf && regsAre [(.rcx, .lit 0), (.rdx, .lit 0), (.rax, x48 (.var 19))] lf &&
        ((lf.stop == .at 2102 && tested (.var 20) false lf) || (lf.stop == .at 2118 && has (eqC (.var 20) (.lit 1)) true lf) || (lf.stop == .at 2057 && ne01 (.var 20) (.lit 2) false lf))))
/-- The entry has the source that the search at `i` is for. -/
def hitLf : Nat → Leaf → Bool
  | 2102, lf => ne01 (.var 25) (.lit 0) false lf && ne01 (.var 26) (.var 23) false lf
  | 2118, lf => has (.not (lowC (.var 25) 1)) false lf && ne01 (.var 26) (.var 23) false lf && ne01 (.var 27) (.var 24) false lf
  | _, lf => has (lowC (.var 25) 2) true lf
def missLf : Nat → Leaf → Bool
  | 2102, lf => ne01 (.var 25) (.lit 0) true lf || ne01 (.var 26) (.var 23) true lf
  | 2118, lf => has (.not (lowC (.var 25) 1)) true lf || ne01 (.var 26) (.var 23) true lf || ne01 (.var 27) (.var 24) true lf
  | _, lf => has (lowC (.var 25) 2) false lf
def lastC : SBool := eqC (.var 22) (add48 (.var 20))
def flNLf (i : Nat) (lf : Leaf) : Bool :=
  still [] [.r12, .r13, .r14] lf && regsAre [(.rbx, .var 19), (.rbp, .var 24), (.r15, .var 23), (.rax, .var 22)] lf &&
    ((lf.stop == .at 2125 && hitLf i lf && regIs lf .rcx (.var 21)) ||
      (missLf i lf && ((lf.stop == .at 2064 && (has lastC true lf || has (.not lastC) false lf)) ||
        (lf.stop == .at i && (has lastC false lf || has (.not lastC) true lf) && regsAre [(.rcx, add1 (.var 21)), (.rdx, add48 (.var 20))] lf))))
def flOLf (lf : Leaf) : Bool :=
  still [(1, 24, 48)] [.r14] lf && regsAre [(.rbx, .var 19), (.r13, .var 27)] lf && wordsIn flO 1 [(0, .var 28), (8, .var 29), (16, .var 30), (24, xorS (.var 24) (.var 21)), (32, xorS (.var 22) (.var 25)), (40, xorS (.var 23) (.var 26))] lf &&
    ((lf.stop == .at 2087 && (ne01 (xorS (.var 24) (.var 21)) (.lit 0) true lf || ne01 (.var 22) (.var 25) true lf || ne01 (.var 23) (.var 26) true lf)) ||
      (lf.stop == .at 2146 && ne01 (xorS (.var 24) (.var 21)) (.lit 0) false lf && ne01 (.var 22) (.var 25) false lf && ne01 (.var 23) (.var 26) false lf && regIs lf .rax (m48 (.var 20))))
def entW (a : Nat) : List (Nat × Sym) := [(0, .var a), (8, .var (a + 1)), (16, .var (a + 2)), (24, .var (a + 3)), (32, .var (a + 4)), (40, .var (a + 5))]
def flPLf (A : Cut2) (lf : Leaf) : Bool := atStill 2087 [(1, 0, 48), (0, 296, 304)] [.r14] lf && regsAre [(.rbx, .var 20), (.r13, decS (.var 21))] lf && frsAre A [(288, decS (.var 21))] lf && wordsIn A 1 (entW 22) lf
def flQLf (lf : Leaf) : Bool :=
  (atStill 2071 [] [.rbx, .r12, .r14, .r15, .rbp] lf && ne01 (.var 18) (.var 19) true lf && regIs lf .r13 (.var 18)) ||
    (calls termGrowOneLabel 2070 [(0, 0, 8)] [.r12, .r14, .r15, .rbp] lf && ne01 (.var 18) (.var 19) false lf && regIs lf .r13 (.var 18) && regIs lf .rdi (frP 272))
def flRLf (lf : Leaf) : Bool := atStill 2071 [] [.r12, .r13, .r14, .r15, .rbp] lf && regIs lf .rbx (.var 18)
def flSLf (lf : Leaf) : Bool := atStill 2087 [(1, 0, 48), (0, 296, 304)] [.r14] lf && regsAre [(.rbx, .var 19), (.r13, add1 (.var 20))] lf && frsAre flS [(288, add1 (.var 20))] lf && wordsIn flS 1 (entW 21) lf
def flTLf (lf : Leaf) : Bool :=
  (atStill 2034 [] [.rbx, .r13] lf && ne01 (add48 (.var 18)) (.var 19) true lf && regIs lf .r14 (add48 (.var 18))) ||
    (atStill 2164 [] [] lf && ne01 (add48 (.var 18)) (.var 19) false lf && regsAre [(.r12, .var 20), (.rbx, .var 21), (.r13, .var 22), (.rdx, .var 23)] lf)
def flULf (lf : Leaf) : Bool :=
  (atStill 2187 [(0, 112, 120)] [.rbx, .r12] lf && has (.not (ltC (.var 21) (.var 23))) true lf && regsAre [(.rbp, .ptr 2 0), (.r15, .var 23)] lf && frsAre flU [(104, .bin .add .W64 (.lit 8) (.var 22))] lf) ||
    (has (.not (ltC (.var 21) (.var 23))) false lf && regsAre [(.r13, .var 21), (.r14, xorS (.var 30) (.var 33)), (.r15, .var 34)] lf &&
      frsAre flU [(104, .bin .add .W64 (.lit 8) (.var 22)), (64, .var 24), (72, .var 25), (80, .var 26), (88, .var 27), (16, xorS (.var 28) (.var 31)), (24, xorS (.var 29) (.var 32))] lf &&
      ((atStill 1971 [(0, 24, 40), (0, 72, 104), (0, 112, 120)] [.rbx, .r12] lf && ne01 (.var 34) (.var 35) true lf) ||
        (calls leafBlockGrowOneLabel 2186 [(0, 0, 8), (0, 24, 40), (0, 72, 104), (0, 112, 120)] [.rbx, .r12] lf && ne01 (.var 34) (.var 35) false lf && regIs lf .rdi (frP 2080))))
def flVLf (lf : Leaf) : Bool := atStill 1971 [] [.rbx, .r12, .r13, .r14, .r15] lf
def flWLf (lf : Leaf) : Bool :=
  atStill 1985 [(1, 0, 88), (0, 2104, 2112)] [] lf && frsAre flW [(2096, add1 (.var 19))] lf && hasByte 1 80 (.lit 1) lf &&
    wordsIn flW 1 [(0, .var 20), (8, .var 21), (16, .var 22), (24, .var 25), (32, .var 26), (40, .var 27), (48, .var 28), (56, .var 29), (64, .var 30), (72, .var 23)] lf
def flXLf (lf : Leaf) : Bool :=
  frsAre flX [(16, .var 20), (64, .var 22), (72, .var 23), (80, .var 24), (88, .var 25), (32, .var 26), (40, .var 27)] lf && regsAre [(.rbp, .ptr 1 0), (.r15, .var 19)] lf &&
    ((tested (.var 19) false lf && atStill 2216 [(0, 24, 32), (0, 40, 56), (0, 72, 104)] [.rbx] lf && regsAre [(.r14, .lit 8), (.r13, .var 28)] lf) ||
      (tested (.var 19) true lf && calls rustAllocLabel 2205 [(0, 0, 8), (0, 16, 32), (0, 40, 56), (0, 72, 104)] [.rbx] lf && regsAre [(.rdi, x48 (.var 19)), (.rsi, .lit 8), (.r13, .var 21), (.r12, x48 (.var 19))] lf && frsAre flX [(8, .var 28)] lf))
def flYq (lf : Leaf) : Bool := atStill 2208 [] [.r12, .r13, .r15, .rbp, .rbx] lf && regIs lf .rax (.var 18) && regIs lf .r14 (.var 18)
def flZLf (lf : Leaf) : Bool := atStill 2216 [] [.r14, .r15, .rbp, .rbx] lf && regIs lf .r13 (.var 18)
def fmALf (lf : Leaf) : Bool :=
  regsAre [(.rbp, ontoS), (.r12, .var 19)] lf &&
    ((atStill 2224 [] [.r13, .r14, .r15, .rbx] lf && ne01 (.var 19) (.var 20) true lf) || (calls leafBlockGrowOneLabel 2224 [(0, 0, 8)] [.r13, .r14, .r15, .rbx] lf && ne01 (.var 19) (.var 20) false lf && regIs lf .rdi (frP 2080)))
def fmBLf (lf : Leaf) : Bool :=
  frsAre fmB [(2096, add1 (.var 20))] lf && hasByte 2 80 (.un .trunc .W8 (.var 24)) lf &&
    wordsIn fmB 2 [(0, .var 21), (8, .var 22), (16, .var 21), (24, .var 27), (32, .var 28), (40, .var 29), (48, .var 30), (56, .var 31), (64, .var 32), (72, .var 23)] lf &&
    ((atStill 1985 [(2, 0, 88), (0, 2104, 2112)] [] lf && has (eqC (.var 33) (.lit 0)) true lf) || (calls "free" 2243 [(2, 0, 88), (0, 0, 8), (0, 2104, 2112)] [] lf && has (eqC (.var 33) (.lit 0)) false lf && regIs lf .rdi (.var 25)))
def fmCLf (lf : Leaf) : Bool := atStill 1985 [] [] lf
def sub1S (v : Sym) : Sym := .bin .add .W64 v (.lit 18446744073709551615)
def fmDLf (lf : Leaf) : Bool := still [(0, 616, 624)] [] lf && frsAre fmD [(608, sub1S (.var 18))] lf && ((lf.stop == .at 1958 && has (ltC (.var 18) (.lit 3)) true lf) || (lf.stop == .at 1991 && has (ltC (.var 18) (.lit 3)) false lf))
def fmELf (lf : Leaf) : Bool :=
  frsAre fmE [(272, .var 20), (280, .var 21), (288, .var 19)] lf &&
    ((atStill 1798 [(0, 280, 304)] [] lf && has (eqC (.var 22) (.lit 0)) true lf) || (calls "free" 1970 [(0, 0, 8), (0, 280, 304)] [] lf && has (eqC (.var 22) (.lit 0)) false lf && regIs lf .rdi (.var 23)))
def fmFLf (lf : Leaf) : Bool := atStill 1798 [] [] lf
def fmGLf (lf : Leaf) : Bool :=
  still [(1, 0, 24), (0, 152, 160)] [] lf && frsAre fmG [(144, add1 (.var 19))] lf && wordsIn fmG 1 [(0, .var 22), (8, .var 23), (16, .var 20)] lf && ((lf.stop == .at 2256 && has (eqC (add1 (.var 19)) (.var 24)) true lf) || (lf.stop == .at 1810 && has (eqC (add1 (.var 19)) (.var 24)) false lf))
def fmHLf (lf : Leaf) : Bool :=
  atStill 2280 [(0, 824, 848), (0, 1400, 1456), (0, 1496, 1497), (0, 1544, 1545)] [] lf && regsAre [(.rdi, frP 1136), (.rsi, frP 1392)] lf && hasByte 0 1496 (.lit 2) lf && hasByte 0 1544 (.lit 2) lf &&
    frsAre fmH [(816, .var 18), (824, .var 19), (832, .var 20), (1392, .var 21), (1400, .var 22), (1408, .var 19), (1416, .bin .add .W64 (.var 19) (.bin .mul .W64 (.bin .add .W64 (.var 20) (.bin .mul .W64 (.var 20) (.lit 2))) (.lit 8))),
      (1424, .lit 0), (1432, .var 20), (1440, .lit 0)] lf

end

public section

theorem flA_walk : walkOk flCuts flA flALf = true := by decide +kernel
theorem flB_walk : walkOk flCuts flB (fun lf ↦ refLf 3904 lf || (tested (.var 18) true lf && flBq lf)) = true := by decide +kernel
theorem flC_walk : walkOk flCuts flC flCLf = true := by decide +kernel
theorem flD_walk : walkOk flCuts flD (fun lf ↦ refLf 3904 lf || (tested (.var 18) true lf && flDq lf)) = true := by decide +kernel
theorem flE_walk : walkOk flCuts flE flELf = true := by decide +kernel
theorem flF_walk : walkOk flCuts flF (fun lf ↦ refLf 4556 lf || (tested (.var 18) true lf && flFq lf)) = true := by decide +kernel
theorem flG_walk1 : walkOk flCuts (flG 1927 1931 .rbp .r12) (flGLf 1931 [.rbx, .r15, .r13, .r14]) = true := by decide +kernel
theorem flG_walk2 : walkOk flCuts (flG 2013 2017 .r12 .r14) (flGLf 2017 [.rbx, .r13, .r15]) = true := by decide +kernel
theorem flG_walk3 : walkOk flCuts (flG 2208 2212 .r13 .r12) (flGLf 2212 [.r14, .r15, .rbp, .rbx]) = true := by decide +kernel
theorem flH_walk : walkOk flCuts flH (cloneLf flH (.var 20)) = true := by decide +kernel
theorem flI_walk : walkOk flCuts flI flILf = true := by decide +kernel
theorem flJ_walk : walkOk flCuts flJ (fun lf ↦ refLf 4171 lf || (tested (.var 18) true lf && flJq lf)) = true := by decide +kernel
theorem flK_walk : walkOk flCuts flK flKLf = true := by decide +kernel
theorem flL_walk : walkOk flCuts flL flLLf = true := by decide +kernel
theorem flM_walk : walkOk flCuts flM flMLf = true := by decide +kernel
theorem flN_walk0 : walkOk flCuts (flN 2102) (flNLf 2102) = true := by decide +kernel
theorem flN_walk1 : walkOk flCuts (flN 2118) (flNLf 2118) = true := by decide +kernel
theorem flN_walk2 : walkOk flCuts (flN 2057) (flNLf 2057) = true := by decide +kernel
theorem flO_walk : walkOk flCuts flO flOLf = true := by decide +kernel
theorem flP_walk : walkOk flCuts flP (flPLf flP) = true := by decide +kernel
theorem flP2_walk : walkOk flCuts flP2 (flPLf flP2) = true := by decide +kernel
theorem flQ_walk : walkOk flCuts flQ flQLf = true := by decide +kernel
theorem flR_walk : walkOk flCuts flR flRLf = true := by decide +kernel
theorem flS_walk : walkOk flCuts flS flSLf = true := by decide +kernel
theorem flT_walk : walkOk flCuts flT flTLf = true := by decide +kernel
theorem flU_walk : walkOk flCuts flU flULf = true := by decide +kernel
theorem flV_walk : walkOk flCuts flV flVLf = true := by decide +kernel
theorem flW_walk : walkOk flCuts flW flWLf = true := by decide +kernel
theorem flX_walk : walkOk flCuts flX flXLf = true := by decide +kernel
theorem flY_walk : walkOk flCuts flY (fun lf ↦ refLf 4321 lf || (tested (.var 18) true lf && flYq lf)) = true := by decide +kernel
theorem flZ_walk : walkOk flCuts flZ flZLf = true := by decide +kernel
theorem fmA_walk : walkOk flCuts fmA fmALf = true := by decide +kernel
theorem fmB_walk : walkOk flCuts fmB fmBLf = true := by decide +kernel
theorem fmC_walk : walkOk flCuts fmC fmCLf = true := by decide +kernel
theorem fmD_walk : walkOk flCuts fmD fmDLf = true := by decide +kernel
theorem fmE_walk : walkOk flCuts fmE fmELf = true := by decide +kernel
theorem fmF_walk : walkOk flCuts fmF fmFLf = true := by decide +kernel
theorem fmG_walk : walkOk flCuts fmG fmGLf = true := by decide +kernel
theorem fmH_walk : walkOk flCuts fmH fmHLf = true := by decide +kernel

end

end ProverAsm.Bus.X64.Balance.CutState

