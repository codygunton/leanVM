module

public import ProverAsm.Bus.X64.Balance.Runs.HeapCalls
public import Bridge.ProverAsm.Statement.Bus.Layout
import ProverAsm.Heavy

/-!
# The sides' blocks in `leaf::prove_balance` (directives 776 to 1195): the templates

Each walk has its own ghosts, `18` and on, its regions first; a template names only the words that its walk reads. `l` is the side.

| Template | From | To |
| --- | --- | --- |
| `bdA`, `bdB` | 776; 779, the return of `malloc` | the call of `malloc`; 781, or a refusal |
| `bdC` | 781 | 855, with the count side's weights and the array of the sides, twice |
| `bdD`, `bdE` | 855; 871, the return of `malloc` | the call of `malloc`; 873, or a refusal |
| `bdF`, `bdG` | 873; 880 | the two calls of `memcpy` |
| `bdH`, `bdI` | 888; 908, between the two constants | 908; 915, side 0 |
| `sdA l` | 915, the head of side `l` | 1190: no block; 955, 1026, 1052: the three loops of the sum of the sizes |
| `sdB`, `sdC`, `sdD l` | 955, 1026, 1052 | itself; the next loops, and from the last 1065 |
| `bkA l` | 1065, the head of a block | 1084 |
| `bkB l` | 1084 | 1138: no coordinate; the call of `malloc` |
| `bkC`, `bkD` | 1094, its return; 1096 | 1096, or a refusal; 1105 |
| `bkE` | 1105, the head of a coordinate | the call of `push_terms` |
| `bkF l` | 1119, its return | 1105; 1138 |
| `bkG l` | 1138, the terms are made | 1159: the buffer has room; the call of `grow_one` |
| `bkH`, `bkI l` | 1157, its return; 1159 | 1159; 1065, or 1190 after the last block |
| `sdE l` | 1190 | 915, side `l + 1`, or 1195 |
-/

namespace ProverAsm.Bus.X64.Balance.CutState

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Whir.Rec.Kit
open ProverAsm.Contract.Bus.Rows

@[expose] public section

/-- A template with regions that the walk only reads too, the label of a constant at some, and known vector registers. -/
def conTmpl (i : Nat) (rs : List (Nat × Nat)) (regs : List (Reg64 × Sym)) (words : List Write) (ret : Nat) (al : List (Sym × Nat × Int)) (os : List Nat) (ls : List (Label × Nat)) (vr : List (RegMm × List Sym)) : Cut2 :=
  { regTmpl i rs regs words ret al os with labels := ls, vregs := vr }

/-- The words `8 j` from `o` in the region `r`, `j` below `n`, the values `f`. -/
def wds (r o n : Nat) (f : Nat → Sym) : List Write := (List.range n).map fun j ↦ ⟨r, o + 8 * j, 8, f j⟩

def msk4 : List Sym := [.lit 63, .lit 63, .lit 63, .lit 63]
def ones4 : List Sym := [.lit 1, .lit 1, .lit 1, .lit 1]
def lanes (n : Nat) : List Sym := [.var n, .var (n + 1), .var (n + 2), .var (n + 3)]

def maskLabel : Label := ".LCPI332_2"
def unitLabel : Label := ".LCPI332_3"

def bdA : Cut2 := gotTmpl "malloc" 776 [] [] [] 779
def bdB : Cut2 := levTmpl 779 [(.rax, .var 18)] [] 1678
def bdC : Cut2 := conTmpl 781 [(18, 384), (19, 16)] [(.rax, .ptr 1 0), (.r12, .var 20), (.r15, .var 21), (.rbp, .var 22)]
  [⟨2, 0, 8, .lit 1⟩, ⟨2, 8, 8, .lit 0⟩, fw 208 (.var 23), fw 56 (.var 24), fw 1216 (.var 25), fw 1224 (.var 26), fw 1232 (.var 27), fw 16 (.var 28), fw 2464 (.var 29), fw 2480 (.var 30)] 0 [] [1216]
  [(Statement.Bus.oneLabel, 2)] []
def bdD : Cut2 := gotTmpl "malloc" 855 [] [(.rcx, .var 19), (.r13, .lit 16), (.rbx, .var 20)] [fw 64 (.lit 576460752303423487)] 871
def bdE : Cut2 := levTmpl 871 [(.rax, .var 18)] [] 865
def bdF : Cut2 := gotTmpl "memcpy" 873 [] [(.rax, .var 19)] [fw 2472 (.var 20), fw 2480 (.var 21)] 880
def bdG : Cut2 := gotTmpl "memcpy" 880 [] [(.r13, .lit 16), (.r14, .var 19), (.rbx, .var 20)] [fw 600 (.var 21)] 888
def bdH : Cut2 := conTmpl 888 [(18, 8)] [(.r12, .var 19), (.r15, .var 20), (.rbx, .var 21), (.r13, .lit 16)] [⟨1, 0, 8, .lit 63⟩] 0 [] [] [(maskLabel, 1)] []
def bdI : Cut2 := conTmpl 908 [(18, 8)] [(.r13, .lit 16)] [⟨1, 0, 8, .lit 1⟩] 0 [] [] [(unitLabel, 1)] [(.mm0, msk4)]

def sdA (l : Nat) : Cut2 := conTmpl 915 [] [(.r11, .lit (64 * l)), (.r14, .lit l)] (wds 0 (1896 + 64 * l) 8 (fun j ↦ .var (18 + j)) ++ wds 0 616 4 (fun _ ↦ .lit 63) ++ wds 0 680 4 (fun _ ↦ .lit 1)) 0 [] [1136] [] []
def sdB : Cut2 := conTmpl 955 [(18, 640)] [(.rax, .var 19), (.rsi, .ptr 1 624), (.rdx, .var 20), (.r8, .var 21), (.rcx, .var 22), (.rbx, .var 23)]
  ((List.range 16).map (fun j ↦ ⟨1, 24 + 40 * j, 8, .var (24 + j)⟩) ++ wds 0 680 4 (fun _ ↦ .lit 1)) 0 [] [] [] [(.mm0, lanes 40), (.mm1, lanes 44), (.mm2, lanes 48), (.mm3, lanes 52), (.mm10, msk4), (.mm11, ones4)]
def sdC : Cut2 := conTmpl 1026 [(18, 160)] [(.rax, .var 19), (.rsi, .ptr 1 144), (.rdx, .var 20), (.rcx, .var 22), (.rbx, .var 23)]
  ((List.range 4).map fun j ↦ ⟨1, 24 + 40 * j, 8, .var (24 + j)⟩) 0 [] [] [] [(.mm0, lanes 40), (.mm4, msk4), (.mm5, ones4)]
def sdD (l : Nat) : Cut2 := conTmpl 1052 [(18, 8)] [(.rcx, .ptr 1 0), (.rax, .var 19), (.rdx, .var 20), (.rsi, .var 21), (.rbx, .var 22), (.r10, .lit 1), (.r15, .var 23), (.r14, .lit l)] [⟨1, 0, 8, .var 24⟩] 0 [] [] [] []
def sdE (l : Nat) : Cut2 := levTmpl 1190 [(.r11, .lit (64 * l)), (.r14, .lit l)] [] 0

/-- The two forms of the address of entry `b` of a table. -/
def entryAl (p b : Nat) (r n : Nat) : List (Sym × Nat × Int) := [(.bin .add .W64 (.var p) (.bin .mul .W64 (.var b) (.lit n)), r, 0), (.bin .add .W64 (.bin .mul .W64 (.var b) (.lit n)) (.var p), r, 0)]

def bkA (l : Nat) : Cut2 := conTmpl 1065 [(18, 40), (19, 8)] [(.r15, frP (1296 + 32 * l)), (.rbp, .var 20), (.rbx, .ptr 1 0), (.r9, .lit 192153584101141162), (.r10, .lit 1), (.r14, .lit l)]
  [fw (1304 + 32 * l) (.var 21), fw (1312 + 32 * l) (.var 22), fw (1112 + 8 * l) (.var 23), fw 1136 (.var 24), fw 1144 (.var 25), fw 1152 (.var 26), ⟨1, 16, 8, .var 27⟩, ⟨1, 24, 8, .var 28⟩, ⟨2, 0, 8, .var 29⟩] 0
  (entryAl 21 20 2 8) [1136, 2080] [] []
def bkB (l : Nat) : Cut2 := gotTmpl "malloc" 1084 [] [(.r15, .var 19), (.r11, .lit (64 * l)), (.rbx, .var 20), (.rsi, .var 21), (.rbp, .var 22)] [fw 64 (frP (1296 + 32 * l))] 1094
def bkC : Cut2 := levTmpl 1094 [(.rax, .var 18)] [] 1701
def bkD : Cut2 := regTmpl 1096 [(18, 40)] [(.rax, .var 19), (.r15, .var 20), (.rbx, .ptr 1 0)] [fw 104 (.var 21), ⟨1, 8, 8, .var 22⟩] 0
def bkE : Cut2 := regTmpl 1105 [(18, 24)] [(.rbx, .var 19), (.r12, .lit 16), (.r13, .ptr 1 0), (.r14, .var 20)] [fw 2480 (.var 21), ⟨1, 0, 8, .var 22⟩, ⟨1, 8, 8, .var 23⟩, ⟨1, 16, 8, .var 24⟩] 1119 [] [272]
def bkF (l : Nat) : Cut2 := levTmpl 1119 [(.r14, .var 18), (.r15, .var 19), (.r13, .var 20), (.rbp, .var 21)] [fw 64 (frP (1296 + 32 * l)), fw (1312 + 32 * l) (.var 22)] 0
def bkG (l : Nat) : Cut2 := conTmpl 1138 [(18, 40), (19, 8)] [(.rbp, .var 20), (.rax, frP (1296 + 32 * l))]
  [fw (1304 + 32 * l) (.var 21), fw 32 (.var 18), fw 2080 (.var 22), fw 2088 (.var 23), fw 2096 (.var 24), fw 1392 (.var 25), fw 1400 (.var 26), fw 1408 (.var 27), fw 16 (.var 28), fw 648 (.var 29), ⟨1, 24, 8, .var 30⟩,
    ⟨1, 32, 8, .var 31⟩, ⟨2, 0, 8, .var 32⟩] 1157 (entryAl 21 20 2 8 ++ [(.var 18, 1, 0)]) [112, 272, 2080] [] []
def bkH : Cut2 := levTmpl 1157 [] [fw 656 (.var 18)] 0
def bkI (l : Nat) : Cut2 := conTmpl 1159 [(18, 88)] [(.rbp, .var 19), (.rbx, .var 20), (.r13, .var 21), (.r14, .var 22), (.r15, .var 23)]
  [fw 8 (.var 24), fw 16 (.var 25), fw 32 (.var 26), fw 96 (.lit l), fw 112 (.var 27), fw 120 (.var 28), fw 272 (.var 29), fw 280 (.var 30), fw 288 (.var 31), fw 232 (.var 32), fw 160 (.lit 192153584101141162),
    fw 144 (.lit (64 * l)), fw 64 (frP (1296 + 32 * l))] 0 (entryAl 24 25 1 88) [112, 272] [] []

def bdCuts : List Nat := [779, 781, 855, 871, 873, 880, 888, 915, 955, 1026, 1052, 1065, 1084, 1094, 1096, 1105, 1119, 1138, 1157, 1159, 1190, 1195, 864, 1314, 1563, 1683, 1700]

/-! ## The checks of the leaves -/

/-- The leaf stops at `i` in the body; it wrote only `lim`, and the registers `ks` are as at the start. -/
def atStill (i : Nat) (lim : List (Nat × Nat × Nat)) (ks : List Reg64) (lf : Leaf) : Bool := lf.stop == .at i && still lim ks lf

/-- The leaf has the word `v` at `o` in the frame. -/
def frIs (A : Cut2) (o : Nat) (v : Sym) (lf : Leaf) : Bool := hasWord A lf.S 0 (o + 8) v

def eqC (a b : Sym) : SBool := .cmp .eq .W64 a b
def ltC (a b : Sym) : SBool := .cmp .ult .W64 a b
/-- `a` is above `b`. -/
def gtC (a b : Sym) : SBool := .and (.not (ltC a b)) (.not (eqC a b))
def plus (a b : Sym) : Sym := .bin .add .W64 a b

def bdALf (lf : Leaf) : Bool := calls "malloc" 779 [(0, 0, 8)] [.r12, .r13, .r14, .r15, .rbp] lf && regIs lf .rdi (.lit 384)

/-- The array of the sides as the leaf has it, from `o`: the words of `bdC`. -/
def sidesAre (o : Nat) (lf : Leaf) : Bool :=
  ([.var 23, .var 24, frP 1296, .var 20, .lit 16, .var 25, .var 26, .var 27, .var 21, .var 22, frP 1328, .var 20, .lit 16, .var 25, .var 26, .var 27, .var 28, .var 29, frP 1360, .ptr 1 0, .lit 16, .lit 0, .lit 0, .lit 0] : List Sym).zipIdx.all
    fun p ↦ frIs bdC (o + 8 * p.2) p.1 lf
def bdCLim : List (Nat × Nat × Nat) := [(0, 1392, 1400), (0, 1688, 1880), (0, 1896, 2088), (1, 0, 384)]
def bdCLf (lf : Leaf) : Bool :=
  atStill 855 bdCLim [.r13] lf && regIs lf .r12 (.var 20) && regIs lf .r15 (.var 21) && regIs lf .rbp (.var 22) && regIs lf .rbx (.ptr 1 0) && regIs lf .rcx (.var 30) && sidesAre 1680 lf && sidesAre 1888 lf &&
    hasWord bdC lf.S 1 0 (.lit 1) && (List.range 47).all fun j ↦ hasWord bdC lf.S 1 (8 + 8 * j) (.lit 0)

def sum16 : Sym := plus (.var 19) (.lit 16)
def bigC : SBool := .or (ltC sum16 (.lit 576460752303423487)) (eqC sum16 (.lit 576460752303423487))
def bdDLf (lf : Leaf) : Bool :=
  has bigC false lf || (calls "malloc" 871 [(0, 0, 8), (0, 248, 256)] [.r12] lf && regIs lf .r13 (.lit 16) && regIs lf .rbx (.var 20) && has bigC true lf && regIs lf .rdi (.bin .shl .W64 sum16 (.lit 4)) && regIs lf .r15 sum16 && frIs bdD 240 (.var 20) lf)
def bdFLf (lf : Leaf) : Bool :=
  calls "memcpy" 880 [(0, 0, 8)] [.r12, .r13, .r15] lf && regIs lf .rdi (.var 19) && regIs lf .rsi (.var 20) && regIs lf .rdx (.bin .shl .W64 (.var 21) (.lit 4)) && regIs lf .r14 (.bin .shl .W64 (.var 21) (.lit 4)) && regIs lf .rbx (.var 19)
def bdGLf (lf : Leaf) : Bool := calls "memcpy" 888 [(0, 0, 8)] [.r12, .r15] lf && regIs lf .r13 (.lit 16) && regIs lf .rbx (.var 20) && regIs lf .rdi (plus (.var 19) (.var 20)) && regIs lf .rsi (.var 21) && regIs lf .rdx (.lit 256)
def vIs (lf : Leaf) (r : RegMm) (v : List Sym) : Bool := lf.S.vreg r == some v
def bdHLim : List (Nat × Nat × Nat) := [(0, 16, 24), (0, 56, 64), (0, 600, 608), (0, 656, 680), (0, 880, 904), (0, 1120, 1144)]
def bdHLf (lf : Leaf) : Bool :=
  atStill 908 bdHLim [] lf && regIs lf .r13 (.lit 16) && regIs lf .r9 (.lit 192153584101141162) && regIs lf .r10 (.lit 1) && vIs lf .mm0 msk4 && frIs bdH 592 (.var 19) lf && frIs bdH 872 (.var 20) lf && frIs bdH 880 (.var 21) lf &&
    frIs bdH 888 (.var 20) lf && frIs bdH 648 (.lit 0) lf && frIs bdH 656 (.lit 8) lf && frIs bdH 664 (.lit 0) lf && (List.range 3).all (fun j ↦ frIs bdH (1112 + 8 * j) (.lit 1) lf) && frIs bdH 8 (.lit 8) lf
def bdILim : List (Nat × Nat × Nat) := [(0, 24, 32), (0, 616, 648), (0, 680, 712), (0, 1104, 1112)]
def bdILf (lf : Leaf) : Bool :=
  atStill 915 bdILim [.r9, .r10] lf && regIs lf .r11 (.lit 0) && regIs lf .r14 (.lit 0) && (List.range 4).all (fun j ↦ frIs bdI (608 + 8 * j) (.lit 63) lf) && (List.range 4).all (fun j ↦ frIs bdI (672 + 8 * j) (.lit 1) lf) &&
    frIs bdI 16 (.lit 0) lf && frIs bdI 1096 (.lit 16) lf

/-! ### The sum of the sizes -/

/-- `2 ^ v` for a shift count `v` that the code masks; `f` says how it is written. -/
def pwS (v : Sym) : Sym := .ite (ltC v (.lit 64)) (.bin .shl .W64 (.lit 1) v) (.lit 0)
def pwB (n : Nat) : Sym := pwS (.bin .and .W64 (.lit 63) (.var n))
def pwC (n : Nat) : Sym := pwS (.bin .and .W64 (.var n) (.lit 63))
/-- Lane `j` of accumulator `i` after a round of the loop of sixteen. -/
def lnB (i j : Nat) : Sym := plus (pwB (24 + 4 * i + j)) (.var (40 + 4 * i + j))
def lnC (j : Nat) : Sym := plus (pwC (24 + j)) (.var (40 + j))
def lst4 (f : Nat → Sym) : List Sym := (List.range 4).map f
/-- The two halves of a word put together again. -/
def halves (x : Sym) : Sym := .bin .or .W64 (.un .trunc .W32 x) (.bin .shl .W64 (.bin .shr .W64 x (.lit 32)) (.lit 32))
/-- The sum of four lanes, as the code makes it. -/
def add4 (f : Nat → Sym) : Sym := plus (plus (f 0) (f 2)) (halves (plus (f 1) (f 3)))
def colB (j : Nat) : Sym := plus (lnB 3 j) (plus (lnB 2 j) (plus (lnB 1 j) (lnB 0 j)))

/-- `x` modulo `m + 1`, or `m + 1` for a multiple of it. -/
def remS (x : Sym) (m : Nat) : Sym := .ite (.cmp .eq .W32 (.bin .and .W32 (.un .trunc .W32 x) (.lit m)) (.lit 0)) (.lit (m + 1)) (.bin .and .W32 (.un .trunc .W32 x) (.lit m))
def minus (a b : Sym) : Sym := .bin .sub .W64 a b
/-- The address of block `i` at `p`. -/
def at40 (p i : Sym) : Sym := plus p (.bin .mul .W64 (plus i (.bin .mul .W64 i (.lit 4))) (.lit 8))

def sdALim : List (Nat × Nat × Nat) := [(0, 112, 120), (0, 1144, 1168)]
/-- What each leaf of the side's head has. -/
def sdAKeep (i l : Nat) (lf : Leaf) : Bool :=
  atStill i sdALim [.r9, .r10] lf && regIs lf .r11 (.lit (64 * l)) && regIs lf .r14 (.lit l) && regIs lf .rax (.var 19) && regIs lf .rbx (.var 18) && regIs lf .r12 (.var 22) && regIs lf .r15 (.var 20) && frIs (sdA l) 104 (.var 21) lf &&
    frIs (sdA l) 1136 (.var 23) lf && frIs (sdA l) 1144 (.var 24) lf && frIs (sdA l) 1152 (.var 25) lf
def sdALf (l : Nat) (lf : Leaf) : Bool :=
  (sdAKeep 1190 l lf && tested (.var 19) false lf) ||
  (sdAKeep 955 l lf && tested (.var 19) true lf && has (ltC (.var 19) (.lit 17)).not true lf && regIs lf .rcx (minus (.var 19) (remS (.var 19) 15)) && regIs lf .rdx (remS (.var 19) 15) && regIs lf .rsi (plus (.var 18) (.lit 624)) &&
    regIs lf .r8 (.var 19) && vIs lf .mm0 [.lit 0, .lit 0] && vIs lf .mm1 [.lit 0, .lit 0] && vIs lf .mm2 [.lit 0, .lit 0] && vIs lf .mm3 [.lit 0, .lit 0] && vIs lf .mm10 msk4 && vIs lf .mm11 ones4) ||
  (sdAKeep 1026 l lf && tested (.var 19) true lf && has (ltC (.var 19) (.lit 5)).not true lf && regIs lf .rcx (minus (.var 19) (remS (.var 19) 3)) && regIs lf .rdx (minus (remS (.var 19) 3) (.var 19)) && regIs lf .rsi (plus (.lit 144) (.var 18)) &&
    vIs lf .mm0 [.lit 0] && vIs lf .mm4 msk4 && vIs lf .mm5 ones4) ||
  (sdAKeep 1052 l lf && tested (.var 19) true lf && regIs lf .rcx (plus (.lit 24) (.var 18)) && regIs lf .rdx (.var 19) && regIs lf .rsi (.lit 0))

def sdKs : List Reg64 := [.r9, .r10, .r11, .r12, .r14, .r15]
def r8B : Sym := plus (.lit 18446744073709551600) (.var 21)
def sdBC : SBool := (eqC (.var 20) r8B).not
def sdBLf (lf : Leaf) : Bool :=
  (atStill 955 [] sdKs lf && has sdBC true lf && regIs lf .rax (.var 19) && regIs lf .rbx (.var 23) && regIs lf .rcx (.var 22) && regIs lf .rdx (.var 20) && regIs lf .rsi (.ptr 1 1264) && regIs lf .r8 r8B && vIs lf .mm0 (lst4 (lnB 0)) &&
    vIs lf .mm1 (lst4 (lnB 1)) && vIs lf .mm2 (lst4 (lnB 2)) && vIs lf .mm3 (lst4 (lnB 3)) && vIs lf .mm10 msk4 && vIs lf .mm11 ones4) ||
  (atStill 1052 [] sdKs lf && has sdBC false lf && regIs lf .rax (.var 19) && regIs lf .rbx (.var 23) && regIs lf .rcx (plus (.lit 24) (at40 (.var 23) (.var 22))) && regIs lf .rdx (minus (.var 19) (.var 22)) && regIs lf .rsi (add4 colB)) ||
  (atStill 1026 [] sdKs lf && has sdBC false lf && has (.cmp .ult .W32 (.var 20) (.lit 5)) false lf && regIs lf .rax (.var 19) && regIs lf .rbx (.var 23) && regIs lf .rcx (minus (.var 19) (remS (.var 19) 3)) &&
    regIs lf .rdx (minus (plus (.var 22) (remS (.var 19) 3)) (.var 19)) && regIs lf .rsi (plus (.lit 144) (at40 (.var 23) (.var 22))) && vIs lf .mm0 [add4 colB] && vIs lf .mm4 msk4 && vIs lf .mm5 ones4)
def sdCC : SBool := (eqC (plus (.lit 4) (.var 20)) (.lit 0)).not
def sdCLf (lf : Leaf) : Bool :=
  (atStill 1026 [] sdKs lf && has sdCC true lf && regIs lf .rax (.var 19) && regIs lf .rbx (.var 23) && regIs lf .rcx (.var 22) && regIs lf .rdx (plus (.lit 4) (.var 20)) && regIs lf .rsi (.ptr 1 304) && vIs lf .mm0 (lst4 lnC) &&
    vIs lf .mm4 msk4 && vIs lf .mm5 ones4) ||
  (atStill 1052 [] sdKs lf && has sdCC false lf && regIs lf .rax (.var 19) && regIs lf .rbx (.var 23) && regIs lf .rcx (plus (.lit 24) (at40 (.var 23) (.var 22))) && regIs lf .rdx (minus (.var 19) (.var 22)) && regIs lf .rsi (add4 lnC))
/-- `2 ^ v` for a word `v` whose low byte the code loads. -/
def pwD (n : Nat) : Sym := .bin .shl .W64 (.lit 1) (.un (.zext .W8) .W32 (b1 n))
def sdDC : SBool := (eqC (minus (.var 20) (.lit 1)) (.lit 0)).not
def sdDLim (l : Nat) : List (Nat × Nat × Nat) := [(0, 72, 80), (0, 240, 248), (0, 1120 + 8 * l, 1128 + 8 * l)]
def sdDLf (l : Nat) (lf : Leaf) : Bool :=
  (atStill 1052 [] [.r9, .r11, .r12] lf && has sdDC true lf && regIs lf .rcx (.ptr 1 40) && regIs lf .rax (.var 19) && regIs lf .rbx (.var 22) && regIs lf .rdx (minus (.var 20) (.lit 1)) && regIs lf .rsi (plus (pwD 24) (.var 21)) &&
    regIs lf .r10 (.lit 1) && regIs lf .r14 (.lit l) && regIs lf .r15 (.var 23)) ||
  (atStill 1065 (sdDLim l) [.r9, .r11, .r12] lf && has sdDC false lf && regIs lf .rbx (.var 22) && regIs lf .rbp (.lit 0) && regIs lf .r10 (.lit 1) && regIs lf .r14 (.lit l) && regIs lf .r15 (.var 23) && frIs (sdD l) 64 (.var 23) lf &&
    frIs (sdD l) 232 (at40 (.var 22) (.var 19)) lf && frIs (sdD l) (1112 + 8 * l) (plus (pwD 24) (.var 21)) lf)
def sdELf (l i : Nat) (lf : Leaf) : Bool := atStill i [] [.r9, .r10] lf && regIs lf .r11 (.lit (64 * (l + 1))) && regIs lf .r14 (.lit (l + 1))

/-! ### A block -/

def capR : Sym := .lit 192153584101141162
def bkALim : List (Nat × Nat × Nat) := [(0, 104, 112), (0, 168, 176), (0, 2088, 2112)]
def endS : Sym := plus (.var 29) (pwD 28)
def bkALf (l : Nat) (lf : Leaf) : Bool :=
  has (ltC (.var 20) (.var 22)).not true lf || has (gtC endS (.var 23)) true lf || has (gtC (.var 27) capR) true lf ||
  (atStill 1084 bkALim [.r11, .r12] lf && regIs lf .rsi (.var 22) && regIs lf .r15 (.var 27) && regIs lf .rbx (.ptr 1 0) && regIs lf .rbp (.var 20) && frIs (bkA l) 96 (.lit l) lf && frIs (bkA l) 160 capR lf && frIs (bkA l) 2080 (.var 24) lf &&
    frIs (bkA l) 2088 (.var 25) lf && frIs (bkA l) 2096 (.var 26) lf)
def bkBLim : List (Nat × Nat × Nat) := [(0, 0, 8), (0, 40, 48), (0, 56, 64), (0, 152, 160), (0, 200, 208), (0, 1400, 1424)]
/-- `48 v`, as the code computes it. -/
def x48 (v : Sym) : Sym := plus (.bin .shl .W64 v (.lit 4)) (.bin .mul .W64 (.bin .shl .W64 v (.lit 4)) (.lit 2))
def bkBLf (l : Nat) (lf : Leaf) : Bool :=
  has (ltC (.var 22) (.var 21)).not true lf ||
  (atStill 1138 bkBLim [.r12] lf && tested (.var 19) false lf && regIs lf .rax (frP (1296 + 32 * l)) && regIs lf .rbp (.var 22) && frIs (bkB l) 32 (.var 20) lf && frIs (bkB l) 144 (.lit (64 * l)) lf && frIs (bkB l) 1392 (.lit 0) lf &&
    frIs (bkB l) 1400 (.lit 8) lf && frIs (bkB l) 1408 (.lit 0) lf) ||
  (calls "malloc" 1094 bkBLim [.r12] lf && tested (.var 19) true lf && regIs lf .rdi (x48 (.var 19)) && regIs lf .rbp (.var 22) && regIs lf .rbx (.var 20) && regIs lf .r15 (.var 19) && frIs (bkB l) 32 (.var 20) lf && frIs (bkB l) 144 (.lit (64 * l)) lf)
def bkDLim : List (Nat × Nat × Nat) := [(0, 200, 208), (0, 1400, 1424)]
def bkDLf (lf : Leaf) : Bool :=
  atStill 1105 bkDLim [.rbp, .r12] lf && regIs lf .rbx (.lit 18446744073709551615) && regIs lf .r13 (.var 21) && regIs lf .r14 (.var 22) && regIs lf .r15 (.bin .shl .W64 (.var 20) (.lit 5)) && frIs bkD 1392 (.var 20) lf && frIs bkD 1400 (.var 19) lf &&
    frIs bkD 1408 (.lit 0) lf
def bkELim : List (Nat × Nat × Nat) := [(0, 0, 8), (0, 280, 304)]
def bkELf (lf : Leaf) : Bool :=
  has (eqC (.lit 16) (plus (.var 19) (.lit 1))) true lf ||
  (calls ProverAsm.Contract.Bus.Callees.pushTermsLabel 1119 bkELim [.rbp, .r15] lf && regIs lf .rdi (.var 20) && regIs lf .rsi (frP 272) && regIs lf .rdx (.var 21) && regIs lf .rcx (frP 1392) && regIs lf .r8 (frP 2080) &&
    regIs lf .rbx (plus (.var 19) (.lit 1)) && regIs lf .r12 (.lit 16) && regIs lf .r13 (.ptr 1 0) && regIs lf .r14 (.var 20) && frIs bkE 272 (.var 22) lf && frIs bkE 280 (.var 23) lf && frIs bkE 288 (.var 24) lf)
def leftS : Sym := plus (.lit 18446744073709551584) (.var 19)
def bkFLf (l : Nat) (lf : Leaf) : Bool :=
  has (ltC (.var 21) (.var 22)) false lf ||
  (atStill 1105 [] [.rbx, .r12] lf && tested leftS true lf && regIs lf .rbp (.var 21) && regIs lf .r13 (plus (.lit 24) (.var 20)) && regIs lf .r14 (plus (.lit 32) (.var 18)) && regIs lf .r15 leftS) ||
  (atStill 1138 [] [.r12] lf && tested leftS false lf && regIs lf .rbp (.var 21) && regIs lf .rax (frP (1296 + 32 * l)))
def bkGLim : List (Nat × Nat × Nat) := [(0, 0, 8), (0, 120, 136), (0, 280, 304)]
def bkGAre (l : Nat) (lf : Leaf) : Bool :=
  regIs lf .rbp (.var 20) && regIs lf .rbx (.var 32) && regIs lf .r13 (.var 27) && regIs lf .r14 (.var 26) && regIs lf .r15 (.var 25) && frIs (bkG l) 112 (.var 30) lf && frIs (bkG l) 120 (.var 31) lf && frIs (bkG l) 272 (.var 22) lf &&
    frIs (bkG l) 280 (.var 23) lf && frIs (bkG l) 288 (.var 24) lf
def bkGLf (l : Nat) (lf : Leaf) : Bool :=
  (atStill 1159 bkGLim [.r12] lf && has (eqC (.var 28) (.var 29)).not true lf && bkGAre l lf) ||
  (calls ProverAsm.Contract.Bus.BalanceCallees.leafBlockGrowOneLabel 1157 bkGLim [.r12] lf && has (eqC (.var 28) (.var 29)).not false lf && regIs lf .rdi (frP 648) && bkGAre l lf)
def bkHLf (lf : Leaf) : Bool := atStill 1159 [(0, 16, 24)] [.rbx, .rbp, .r12, .r13, .r14, .r15] lf && frIs bkH 8 (.var 18) lf
def bkILim : List (Nat × Nat × Nat) := [(0, 24, 32), (0, 672, 680), (1, 0, 88)]
/-- The leaf has the byte `v` at `o` in the region `r`. -/
def byteIs (A : Cut2) (r o v : Nat) (lf : Leaf) : Bool := findWrite r o (lf.S.mem ++ lf.S.known) == some (.lit v, 0) && Nat.ble (o + 1) (sizeAt A.toCut r)
def nextS : Sym := plus (.lit 40) (.var 26)
def bkILf (l : Nat) (lf : Leaf) : Bool :=
  ((lf.stop == .at 1065 && has (eqC nextS (.var 32)).not true lf) || (lf.stop == .at 1190 && has (eqC nextS (.var 32)).not false lf)) && still bkILim [.r12] lf && regIs lf .rbx nextS && regIs lf .rbp (plus (.var 19) (.lit 1)) && regIs lf .r9 capR &&
    regIs lf .r10 (.lit 1) && regIs lf .r11 (.lit (64 * l)) && regIs lf .r14 (.lit l) && regIs lf .r15 (frP (1296 + 32 * l)) && frIs (bkI l) 16 (plus (.var 25) (.lit 1)) lf && frIs (bkI l) 664 (plus (.var 25) (.lit 1)) lf &&
    (([.var 23, .var 22, .var 21, .lit l, .var 20, .var 27, .var 28, .var 29, .var 30, .var 31] : List Sym).zipIdx.all fun p ↦ hasWord (bkI l) lf.S 1 (8 * p.2) p.1) && byteIs (bkI l) 1 80 0 lf

end

public section

theorem bdA_walk : walkOk bdCuts bdA bdALf = true := by decide +kernel
theorem bdB_walk : walkOk [781] bdB (testLf 1678 781 [.r12, .r13, .r14, .r15, .rbp]) = true := by decide +kernel
theorem bdC_walk : walkOk bdCuts bdC bdCLf = true := by decide +kernel
theorem bdD_walk : walkOk bdCuts bdD bdDLf = true := by decide +kernel
theorem bdE_walk : walkOk [873] bdE (testLf 865 873 [.r12, .r13, .r15, .rbx]) = true := by decide +kernel
theorem bdF_walk : walkOk bdCuts bdF bdFLf = true := by decide +kernel
theorem bdG_walk : walkOk bdCuts bdG bdGLf = true := by decide +kernel
theorem bdH_walk : walkOk [908] bdH bdHLf = true := by decide +kernel
theorem bdI_walk : walkOk bdCuts bdI bdILf = true := by decide +kernel
theorem sdA_walk : ∀ l < 3, walkOk bdCuts (sdA l) (sdALf l) = true := by decide +kernel
theorem sdB_walk : walkOk bdCuts sdB sdBLf = true := by decide +kernel
theorem sdC_walk : walkOk bdCuts sdC sdCLf = true := by decide +kernel
theorem sdD_walk : ∀ l < 3, walkOk bdCuts (sdD l) (sdDLf l) = true := by decide +kernel
theorem sdE_walk : ∀ l < 3, walkOk bdCuts (sdE l) (sdELf l (if l = 2 then 1195 else 915)) = true := by decide +kernel
theorem bkA_walk : ∀ l < 3, walkOk bdCuts (bkA l) (bkALf l) = true := by decide +kernel
theorem bkB_walk : ∀ l < 3, walkOk bdCuts (bkB l) (bkBLf l) = true := by decide +kernel
theorem bkC_walk : walkOk [1096] bkC (testLf 1701 1096 [.r12, .r15, .rbx, .rbp]) = true := by decide +kernel
theorem bkD_walk : walkOk bdCuts bkD bkDLf = true := by decide +kernel
theorem bkE_walk : walkOk bdCuts bkE bkELf = true := by decide +kernel
theorem bkF_walk : ∀ l < 3, walkOk bdCuts (bkF l) (bkFLf l) = true := by decide +kernel
theorem bkG_walk : ∀ l < 3, walkOk bdCuts (bkG l) (bkGLf l) = true := by decide +kernel
theorem bkH_walk : walkOk bdCuts bkH bkHLf = true := by decide +kernel
theorem bkI_walk : ∀ l < 3, walkOk bdCuts (bkI l) (bkILf l) = true := by decide +kernel

end

end ProverAsm.Bus.X64.Balance.CutState
