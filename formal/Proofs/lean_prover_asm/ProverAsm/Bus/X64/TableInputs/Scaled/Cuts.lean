module

public import Elf.X64.Sym.Cfg.Got
public import ProverAsm.Field.F192Lanes
public import ProverAsm.Bus.X64.ProductsInto.Kernel.Reduce
public import Bridge.ProverX64V3Clmul.Code.Bus.BusFormScaled

/-!
# `BusForm::scaled`: its cuts

`ProverX64V3Clmul.Bus.BusFormScaled.code`: the coefficients times `w` in a new buffer (`malloc(24 n)`, a loop), the
products with their coefficients times `w` in another (`malloc(40 k)`, a loop), the constant times `w`, then the form
stored. An empty vector takes no block, its address is `8`. A null block ends at `handle_error`.

The frame (region 0) is the six pushes, 24 bytes of spills and the callee's return slot: 80 bytes below the return
address, RSP at its offset 8. Region 1 is the result (RDI, 72 bytes), region 2 the form (RSI, 72), region 3 `w` (RDX,
24), region 4 `malloc`'s GOT slot, region 5 the reduction's table, all read-only from region 2 on. In a loop, region 6
is the element read (read-only) and region 7 the one written, a window of its block (born).

Ghosts: 20 `n`, 21 the coefficients' buffer, 22 `k`, 23 the products' buffer; 25 and 26 the new buffers; 27 the loop's
offset, 28 its countdown; 30, 31, 34 `w`'s limbs; 40 the element read, 41 the one written; 50, 51 the columns' words; 60
to 65 a product's unreduced coefficients.
-/

namespace ProverAsm.Bus.X64.TableInputs.Scaled

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Field.Lanes
open ProverX64V3Clmul.Bus.BusFormScaled (code)
open ProverAsm.Bus.X64.ProductsInto.Kernel (xo)

set_option Elab.async false

@[expose] public section

/-- The frame below the return address. -/
abbrev fsz : Nat := 80

/-- The label regions: `malloc`'s GOT slot and the table. -/
def labs : List (Label × Nat) := [(gotLabel "malloc", 8), (".LCPI334_0", 16)]

/-- The label regions' words. -/
def labW : List Write := [⟨4, 0, 8, .label "malloc"⟩, ⟨5, 0, 8, .lit tab0⟩, ⟨5, 8, 8, .lit tab1⟩]

/-- The entry; `malloc` returns to directive 21. -/
def entry : Cut2 := Cut2.entry fsz [(5, 72), (4, 72), (3, 24)] labs labW 21 [2, 3, 4, 5]

/-- The pushed callee-saved registers and the return address, in the frame. -/
def pushW : List Write :=
  [⟨0, 80, 8, .var 16⟩, ⟨0, 72, 8, .var 7⟩, ⟨0, 64, 8, .var 15⟩, ⟨0, 56, 8, .var 14⟩, ⟨0, 48, 8, .var 13⟩,
    ⟨0, 40, 8, .var 12⟩, ⟨0, 32, 8, .var 1⟩]

/-- The regions every cut has. -/
def rs0 : List (Nat × Nat) := [(17, 88), (5, 72), (4, 72), (3, 24), (18, 8), (19, 16)]

/-- The label regions' places. -/
def labsAt : List (Label × Nat) := [(gotLabel "malloc", 4), (".LCPI334_0", 5)]

/-- What a cut may have changed: the frame and the result. -/
def dirt : List (Nat × Nat × Nat) := [(0, 0, 80), (1, 0, 72)]

/-- A cut with no block open: the registers beyond RSP, R12 (`w`) and RBX (the result), the spilled words, the vector
registers. -/
def flat (i ret : Nat) (regs : List (Reg64 × Sym)) (words : List Write) (vregs : List (RegMm × List Sym) := []) :
    Cut2 where
  i := i
  rs := rs0
  regs := [(.rsp, .ptr 0 8), (.r12, .ptr 3 0)] ++ regs
  vregs := vregs
  words := words ++ pushW ++ labW
  dirty := dirt
  labels := labsAt
  ro := [2, 3, 4, 5]
  bounds := [alignFact 5 16]
  ret := ret

/-- A loop's cut: the element read (`rd` bytes) in region 6, the one written in region 7; `al` their addresses. -/
def loop (i rd : Nat) (regs : List (Reg64 × Sym)) (words : List Write) (vregs : List (RegMm × List Sym))
    (al : List (Sym × Nat × Int)) : Cut2 :=
  { flat i 0 regs words vregs with
    rs := rs0 ++ [(40, rd), (41, rd)], born := [7], ro := [2, 3, 4, 5, 6], aliases := al }

/-- `w`'s Karatsuba operands from its limbs. -/
def wV : List (RegMm × List Sym) :=
  [(.mm0, [.var 30, .var 31]), (.mm1, [.var 34, xo (.var 31) (.var 30)]),
    (.mm2, [xo (.var 34) (.var 30), xo (.var 34) (.var 31)])]

/-- The unreduced coefficients in three registers. -/
def coV (a b c : RegMm) : List (RegMm × List Sym) :=
  [(a, [.var 60, .var 61]), (b, [.var 62, .var 63]), (c, [.var 64, .var 65])]

/-- An address `b + o` in a loop, as the code computes it. -/
def key (b : Nat) : Sym := .bin .add .W64 (.var b) (.var 27)

/-! ## The coefficients -/

/-- After `malloc(24 n)`; `handle_error` returns to 245. -/
def pm1 : Cut2 :=
  flat 21 245 [(.rbx, .ptr 1 0), (.rax, .var 25), (.r15, .var 20), (.rbp, .var 21)] [⟨0, 16, 8, .ptr 2 0⟩]

/-- The registers of the first loop. -/
def regs1 : List (Reg64 × Sym) :=
  [(.rbx, .ptr 1 0), (.r14, .var 25), (.r9, .var 20), (.rbp, .var 21), (.rax, .var 27), (.rcx, .var 28)]

/-- The first loop's head. -/
def hd1 : Cut2 := loop 37 24 regs1 [⟨0, 16, 8, .ptr 2 0⟩] (wV ++ [(.mm3, tabV)]) [(key 21, 6, 16), (key 25, 7, 16)]

/-- Before its reduction. -/
def rq1 : Cut2 :=
  loop 58 24 regs1 [⟨0, 16, 8, .ptr 2 0⟩] (wV ++ [(.mm3, tabV)] ++ coV .mm6 .mm5 .mm4)
    [(key 21, 6, 16), (key 25, 7, 16)]

/-! ## The products -/

/-- The first buffer is done, `k` products. -/
def regsK : List (Reg64 × Sym) := [(.rbx, .ptr 1 0), (.r14, .var 25), (.r9, .var 20), (.r10, .var 22), (.r15, .ptr 2 0)]

/-- `k ≠ 0`. -/
def nk : Cut2 := flat 89 98 regsK []

/-- After `malloc(40 k)`; `handle_error` returns to 249. -/
def pm2 : Cut2 :=
  flat 98 249 [(.rax, .var 26), (.rbx, .var 22), (.r14, .var 25), (.rbp, .var 23), (.r15, .ptr 2 0)]
    [⟨0, 16, 8, .var 20⟩, ⟨0, 24, 8, .ptr 1 0⟩]

/-- The registers of the second loop. -/
def regs2 : List (Reg64 × Sym) :=
  [(.rax, .var 26), (.r14, .var 25), (.r10, .var 22), (.rbp, .var 23), (.rcx, .var 27), (.rdx, .var 28),
    (.r15, .ptr 2 0)]

/-- The second loop's head. -/
def hd2 : Cut2 :=
  loop 113 40 regs2 [⟨0, 16, 8, .var 20⟩, ⟨0, 24, 8, .ptr 1 0⟩] (wV ++ [(.mm3, tabV)])
    [(key 23, 6, 32), (key 26, 7, 32)]

/-- Before its reduction: the columns' words in XMM4. -/
def rq2 : Cut2 :=
  loop 135 40 regs2 [⟨0, 16, 8, .var 20⟩, ⟨0, 24, 8, .ptr 1 0⟩]
    (wV ++ [(.mm3, tabV), (.mm4, [.var 50, .var 51])] ++ coV .mm7 .mm6 .mm5) [(key 23, 6, 32), (key 26, 7, 32)]

/-! ## The constant -/

/-- `k = 0`. -/
def z2 : Cut2 := flat 171 0 regsK []

/-- The two buffers done. -/
def fin : Cut2 := flat 181 0 (regsK ++ [(.rax, .var 26)]) [] wV

/-- Before the constant's reduction. -/
def rqf : Cut2 := flat 202 0 (regsK ++ [(.rax, .var 26)]) [] (coV .mm4 .mm1 .mm0)

/-- The cuts' directives. -/
def cuts : List Nat := [21, 37, 58, 89, 98, 113, 135, 171, 181, 202]

end

end ProverAsm.Bus.X64.TableInputs.Scaled
