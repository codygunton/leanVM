module

public import Elf.X64.Sym.Cfg.Got
public import ProverX64V3Clmul.Field.Inv.Ops
public import Bridge.ProverX64V3Clmul.Code.Whir.WhirInduceEvalSkAtVks

/-!
# `whir_induce::eval_sk_at_vks`' cuts

`eval_sk_at_vks(out, log_n)` (RDI, RSI) of the pinned `x86v3clmul` tier, as the ingested code
`ProverX64V3Clmul.Whir.WhirInduceEvalSkAtVks.code`: `sks_vks` in a block of `8 log_n + 8` bytes, zeroed by `memset`;
the layer, `1 << i` for `i` from `1` to `log_n`, in a block of `8 log_n` bytes, filled by sixteens, by fours and one by
one; then the passes `i < log_n` over the layer; `free` of the layer as a tail call.

The frame (region 0) is the seven pushes and the callee's return slot: 64 bytes below the return address, RSP at its
offset 8 in the body. Region 1 is the result's 24 bytes. Regions 2 to 4 are the GOT slots of `malloc`, `memset` and
`free`, 5 to 13 the constants: all read-only label regions. From 14 on, a cut's own regions in the blocks.

Ghosts: 4 `log_n`; 18 to 29 the label regions' bases; 30 `sks_vks`' block, 31 its last word, 32 the layer's block; 33
the fill's count, 34 the count where the fill by sixteens or fours ends, 35 the words about to be written; 36 the pass
`i` and at the pass's steps `i + 1`, 37 the pass's length `log_n - i`, 38 the word `sks_vks[i]`'s address; 39 a step's
index less one, 40 the pass's steps less one, 41 `sks_vks[i]`, 42 the address of the step's words in the layer.
-/

namespace ProverAsm.Whir.X64.EvalSk

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Field.Inv (spillLanes spillLo spillHi)

@[expose] public section

/-- The runtime's functions that the code calls. -/
def syms : List Label := ["malloc", "memset", "free"]

/-- The label regions: the GOT slots and the constants. -/
def labs : List (Label × Nat) :=
  gotLabs syms ++ [(".LCPI685_0", 32), (".LCPI685_7", 32), (".LCPI685_1", 8), (".LCPI685_2", 8),
    (".LCPI685_3", 8), (".LCPI685_4", 8), (".LCPI685_5", 8), (".LCPI685_6", 8), (".LCPI685_8", 16)]

/-- The label regions' words. -/
def labW : List Write :=
  gotWords 1 syms ++ [⟨5, 0, 8, .lit 1⟩, ⟨5, 8, 8, .lit 2⟩, ⟨5, 16, 8, .lit 3⟩, ⟨5, 24, 8, .lit 4⟩,
    ⟨6, 0, 8, .lit 0⟩, ⟨6, 8, 8, .lit 1⟩, ⟨6, 16, 8, .lit 2⟩, ⟨6, 24, 8, .lit 3⟩, ⟨7, 0, 8, .lit 4⟩,
    ⟨8, 0, 8, .lit 8⟩, ⟨9, 0, 8, .lit 12⟩, ⟨10, 0, 8, .lit 63⟩, ⟨11, 0, 8, .lit 1⟩, ⟨12, 0, 8, .lit 16⟩,
    ⟨13, 0, 8, .lit spillLo⟩, ⟨13, 8, 8, .lit spillHi⟩]

/-- The read-only regions. -/
def roL : List Nat := [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]

/-- The two constants the code loads with an aligned move. -/
def alignB : List (Sym × Nat) := [alignFact 5 32, alignFact 13 16]

/-- The entry. -/
def entry : Cut2 := Cut2.entry 64 [(5, 24)] labs labW 12 roL alignB

/-- The regions every cut has. -/
def rs0 : List (Nat × Nat) :=
  [(17, 72), (5, 24), (18, 8), (19, 8), (20, 8), (21, 32), (22, 32), (23, 8), (24, 8), (25, 8), (26, 8), (27, 8),
    (28, 8), (29, 16)]

/-- The label regions' places. -/
def labsAt : List (Label × Nat) := labs.mapIdx fun j q => (q.1, 2 + j)

/-- The pushed registers and the return address. -/
def pushW : List Write :=
  [⟨0, 64, 8, .var 16⟩, ⟨0, 56, 8, .var 7⟩, ⟨0, 48, 8, .var 15⟩, ⟨0, 40, 8, .var 14⟩, ⟨0, 32, 8, .var 13⟩,
    ⟨0, 24, 8, .var 12⟩, ⟨0, 16, 8, .var 1⟩]

/-- `log_n + 1`, the capacity, as the code computes it. -/
def capS : Sym := .bin .add .W64 (.var 4) (.lit 1)

/-- `8 log_n + 8`, as the code computes it. -/
def szS : Sym := .bin .add .W64 (.bin .mul .W64 (.var 4) (.lit 8)) (.lit 8)

/-- A cut at directive `i`, its call returning to `ret`: the registers `R` besides RSP, R12 (the result's address) and
R13 (`log_n`), the vector registers `V`, the regions `B` in the blocks with their addresses `A`. -/
def mk (i : Nat) (R : List (Reg64 × Sym)) (B : List (Nat × Nat) := []) (A : List (Sym × Nat × Int) := [])
    (V : List (RegMm × List Sym) := []) (ret : Nat := 0) : Cut2 where
  i := i
  rs := rs0 ++ B
  regs := [(.rsp, .ptr 0 8), (.r12, .ptr 1 0), (.r13, .var 4)] ++ R
  vregs := V
  words := pushW ++ labW
  dirty := [(0, 0, 64)]
  born := (List.range B.length).map (14 + ·)
  labels := labsAt
  bounds := alignB
  aliases := A
  ro := roL
  ret := ret

/-- After the first `malloc`: RAX its result. -/
def a1 : Cut2 := mk 12 [(.rax, .var 30), (.r15, szS)] (ret := 236)

/-- `sks_vks`' block, its first word about to be written when `log_n` is `0`. -/
def b1 : Cut2 := mk 14 [(.rax, .var 30), (.r15, szS)] [(30, 8)] [(.var 30, 14, 0)]

/-- `log_n` is not `0`: `memset` returns to 23. -/
def b2 : Cut2 := mk 18 [(.rbx, .var 30), (.r14, capS), (.r15, szS)] (ret := 23)

/-- After `memset`: the first and the last word of `sks_vks`; `malloc` returns to 28. -/
def a2 : Cut2 :=
  mk 23 [(.rbx, .var 30), (.r14, capS)] [(30, 8), (31, 8)]
    [(.var 30, 14, 0), (.bin .add .W64 (.var 30) (.bin .mul .W64 (.var 4) (.lit 8)), 15, 0)] (ret := 28)

/-- After the second `malloc`: RAX its result. -/
def a3 : Cut2 := mk 28 [(.rbx, .var 30), (.r14, capS), (.rax, .var 32), (.rbp, .bin .mul .W64 (.var 4) (.lit 8))]
  (ret := 240)

/-- The registers of the loops: `sks_vks`' and the layer's blocks, the capacity. -/
def lR : List (Reg64 × Sym) := [(.rbx, .var 30), (.r14, capS), (.r15, .var 32)]

/-- `log_n - 1`, as the code computes it. -/
def lastS : Sym := .bin .add .W64 (.var 4) (.lit (2 ^ 64 - 1))

/-- The address of the layer's word at the count `j`. -/
def wordA (j : Nat) : Sym := .bin .add .W64 (.var 32) (.bin .mul .W64 (.var j) (.lit 8))

/-- Four copies of a literal. -/
def quad (n : Nat) : List Sym := List.replicate 4 (.lit n)

/-- The fill's next exponent, `k + 1 + j`. -/
def expS (j : Nat) : Sym := .bin .add .W64 (.var 33) (.lit (1 + j))

/-- The fill by sixteens. -/
def v16 : Cut2 :=
  mk 75 (lR ++ [(.rcx, .lit 1), (.rsi, lastS), (.rdi, .var 33), (.rax, .var 34), (.rdx, .var 43)])
    [(35, 128)] [(wordA 33, 14, 0)]
    [(.mm0, [.var 44, .var 45, .var 46, .var 47]), (.mm1, quad 4), (.mm2, quad 8), (.mm3, quad 12), (.mm4, quad 63),
      (.mm5, quad 1), (.mm6, quad 16)]

/-- Before the fill by fours, at the count RAX. -/
def e4 : Cut2 := mk 99 (lR ++ [(.rcx, .lit 1), (.rsi, lastS), (.rax, .var 33), (.rdx, .var 43)])

/-- The fill by fours. -/
def v4 : Cut2 :=
  mk 111 (lR ++ [(.rcx, .lit 1), (.rsi, lastS), (.rdi, .var 33), (.rax, .var 34), (.rdx, .var 43)])
    [(35, 32)] [(wordA 33, 14, 0)]
    [(.mm0, [.var 44, .var 45, .var 46, .var 47]), (.mm1, quad 63), (.mm2, quad 1), (.mm3, quad 4)]

/-- The fill one by one. -/
def f1 : Cut2 :=
  mk 122 (lR ++ [(.rcx, .lit 1), (.rax, .var 33), (.rdx, .var 43)]) [(35, 8)] [(wordA 33, 14, 0)]

/-- The layer's last word. -/
def lw : Cut2 := mk 130 (lR ++ [(.rax, .var 33)]) [(35, 8)] [(wordA 33, 14, 0)]

/-- The registers of the passes: the layer's length and its last index, the reduction's constants. -/
def pV : List (RegMm × List Sym) := [(.mm0, [.lit 27, .lit 0]), (.mm1, spillLanes)]

/-- A pass's head: `sks_vks[i]` and `sks_vks[i + 1]`, the layer's first word. -/
def ph : Cut2 :=
  mk 147 (lR ++ [(.rax, .var 33), (.rdi, .var 48), (.rcx, .var 36), (.rsi, .var 37)])
    [(38, 16), (32, 8)] [(.bin .add .W64 (.var 30) (.bin .mul .W64 (.var 36) (.lit 8)), 14, 0), (.var 32, 15, 0)] pV
    (ret := 227)

/-- A pass's end: `i + 1` in RCX, free of the layer or the next pass. -/
def pe : Cut2 := mk 143 (lR ++ [(.rax, .var 33), (.rdi, .var 48), (.rcx, .var 36), (.rsi, .var 37)]) (V := pV)

/-- A pass's step `j + 1`: the layer's words `j` and `j + 1`. -/
def ps : Cut2 :=
  mk 178 (lR ++ [(.rax, .var 33), (.rdi, .var 48), (.rcx, .var 36), (.rsi, .var 37), (.r8, .var 40), (.r9, .var 39)])
    [(42, 16)] [(wordA 39, 14, 0)] ((.mm2, [.var 41, .lit 0]) :: pV) (ret := 227)

/-- The cuts' directives. -/
def cuts : List Nat := [12, 14, 18, 23, 28, 75, 99, 111, 122, 130, 147, 143, 178]

end

end ProverAsm.Whir.X64.EvalSk
