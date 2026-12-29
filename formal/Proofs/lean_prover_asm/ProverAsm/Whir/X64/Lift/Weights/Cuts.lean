module

public import Elf.X64.Sym.Cfg.At2
public import Elf.X64.Sym.Cfg.EdgeFast
public import ProverAsm.Whir.X64.FoldRows.Cuts
public import ProverAsm.Field.F192Lanes
public import Bridge.ProverX64V3Clmul.Code.Whir.BasisTermsClosure03

/-!
# The cuts of the job that weighs the patterns

The trampoline of `Terms::lift`'s first `parallel::chunks_mut` (`stack_open/basis.rs`), as the ingested code
`ProverX64V3Clmul.Whir.BasisTermsClosure03.code`: for each block `t` of the claim and each pattern `p`, the sum of
`a[c] * gamma[c * nBlocks + t]` over the pattern's claims `c`, stored at entry `p` of chunk `t`.

The frame (region 0) is the six pushes and 56 bytes below the return address, 104 bytes, RSP at its start. Its slots:
the terms at 0, `t` at 8, the chunk's address at 16, the closure's two words at 24, `stop` at 32, the patterns at 40,
the number of patterns at 48.

Read-only regions: 1 the environment's word, 2 the byte shuffle, 3 the closure's two words, 4 the chunks' view, 5 the
closure's capture, 6 the captured terms and row (pointer, length), 7 the terms' 136 bytes, 8 the two words (pointer,
length) of a pattern's claims, 9 the claim's word, 10 the entry of the row, 11 the entry of `gamma`. The cut `wr` has
the written entry as region 8.

The cuts: `th` a block's start (`.LBB667_2`), `ph` a pattern's start (`.LBB667_12`), `fc` its first claim, `l1` and
`l2` before the two lookups of the first product's reduction, `ch` the next claim (`.LBB667_21`), `m1` and `m2` its two
lookups, `wr` the sum stored (`.LBB667_28`).

Ghosts: 3 `stop`; 18 the shuffle; 20 to 24 the bases of regions 3 to 7; 25 to 29 those of regions 8 to 11 and of the
written entry; 30 `t`, 31 `p`, 32 and 33 the row's length and address, 34 the patterns, 35 the chunk, 36 the number of
patterns, 39 the terms; 40 the shift, 41 the number of blocks, 42 to 46 `gamma`'s length, the claims' address and
number, `gamma`'s
address, `3 t`; 37 the claims summed, 38 `gamma`'s entry `t`; 47 and 48 the quotient and the remainder of the count of
tasks; 49 to 51 the sum (limb 2, limbs 0 and 1); 60 to 67 the product's words, as `fold_rows` names them.
-/

namespace ProverAsm.Whir.X64.Lift.Weights

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Whir.BasisTermsClosure03
open ProverAsm.Whir.X64.FoldRows (zS nibS shr60)
open ProverAsm.Field.Lanes (tab0 tab1 tabV)

set_option Elab.async false

@[expose] public section

/-- The job's trampoline. -/
def jobLabel : Label :=
  "_RNCINvCsbEINLP2WzYj_8parallel8for_eachNCINvB4_19for_each_chunks_mutINtNtNtCskADBYZwJmSU_4core3mem12maybe_uninit11MaybeUninitNtNtNtCs7VU6Pm764Vb_21primitives_x86v3clmul5field8gf2_64x34F192EKj1_NCINvB4_10chunks_mutB13_NCNCNvMs_NtNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul10stack_open5basisNtB3B_5Terms4lifts_00E0E0E0B3F_"

/-- The byte shuffle. -/
def tabLabel : Label := ".LCPI667_0"

/-- The frame below the entry's RSP. -/
abbrev frameSize : Nat := 104

def labs : List (Label × Nat) := [(tabLabel, 16)]

/-- The table's words. -/
def labW : List Write := [⟨2, 0, 8, .lit tab0⟩, ⟨2, 8, 8, .lit tab1⟩]

/-- The entry: the frame, the environment's word (RDI), the table. -/
def entryC : Cut2 := Cut2.entry frameSize [(5, 8)] labs labW 0 [1, 2] [alignFact 2 16]

/-- The return address and the six pushed registers. -/
def pushW : List Write :=
  [⟨0, 104, 8, .var 16⟩, ⟨0, 96, 8, .var 7⟩, ⟨0, 88, 8, .var 15⟩, ⟨0, 80, 8, .var 14⟩, ⟨0, 72, 8, .var 13⟩,
    ⟨0, 64, 8, .var 12⟩, ⟨0, 56, 8, .var 1⟩]

/-- The regions of every cut after the entry. -/
def rs0 : List (Nat × Nat) :=
  [(17, 112), (5, 8), (18, 16), (20, 16), (21, 24), (22, 8), (23, 24), (24, 136)]

def ro0 : List Nat := [1, 2, 3, 4, 5, 6, 7]

def labsAt : List (Label × Nat) := [(tabLabel, 2)]

def dirt : List (Nat × Nat × Nat) := [(0, 0, 104)]

/-- The frame's words that stay through a block. -/
def blockW : List Write :=
  pushW ++ labW ++ [⟨0, 0, 8, .var 39⟩, ⟨0, 8, 8, .var 30⟩, ⟨0, 16, 8, .var 35⟩, ⟨0, 24, 8, .ptr 3 0⟩,
    ⟨0, 32, 8, .var 3⟩, ⟨0, 40, 8, .var 34⟩, ⟨0, 48, 8, .var 36⟩]

/-- **A block's start.** -/
def th : Cut2 where
  i := 22
  rs := rs0
  regs := [(.rsp, .ptr 0 0), (.rax, .ptr 3 0), (.rsi, .var 30)]
  vregs := [(.mm0, tabV)]
  words := pushW ++ labW ++ [⟨0, 24, 8, .ptr 3 0⟩, ⟨0, 32, 8, .var 3⟩]
  dirty := dirt
  labels := labsAt
  ro := ro0
  aliases := [(.load 3 8 8, 4, 0), (.load 3 0 8, 5, 0), (.load 5 0 8, 6, 0), (.load 6 0 8, 7, 0)]

/-- The registers that stay through a block. -/
def regsB : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 0), (.rcx, .var 31), (.rax, .var 32), (.rbp, .var 33)]

/-- **A pattern's start.** -/
def ph : Cut2 where
  i := 94
  rs := rs0 ++ [(25, 16)]
  regs := regsB ++ [(.rsi, .var 34)]
  vregs := [(.mm0, tabV)]
  words := blockW
  dirty := dirt
  labels := labsAt
  ro := ro0 ++ [8]
  aliases := [(.var 39, 7, 0), (.bin .add .W64 (.var 34) (.bin .mul .W64 (.var 31) (.lit 120)), 8, -32)]

/-- `3 x`, as `lea` computes it. -/
def tri (x : Sym) : Sym := .bin .add .W64 x (.bin .mul .W64 x (.lit 2))

/-- `b + 24 x`, from `3 x` as an index scaled by `8`. -/
def at24 (b x : Sym) : Sym := .bin .add .W64 b (.bin .mul .W64 (tri x) (.lit 8))

/-- The shift from a claim to its first block. -/
def cntS : Sym := .bin .and .W32 (.bin .sub .W32 (.load 7 120 4) (.load 7 128 4)) (.lit 63)

/-- The claim. -/
def clS : Sym := .load 9 0 8

/-- **A pattern's first claim.** -/
def fc : Cut2 where
  i := 100
  rs := rs0 ++ [(25, 16), (26, 8), (27, 24), (28, 24)]
  regs := regsB ++ [(.r14, .var 43), (.rbx, .var 44)]
  vregs := [(.mm0, tabV)]
  words := blockW
  dirty := dirt
  labels := labsAt
  ro := ro0 ++ [8, 9, 10, 11]
  aliases := [(.var 39, 7, 0), (.var 43, 9, 0), (at24 (.var 33) clS, 10, 0),
    (at24 (at24 (.load 7 8 8) (.bin .shl .W64 clS cntS)) (.var 30), 11, 0)]

/-- The registers that stay through a pattern's claims. -/
def regsC : List (Reg64 × Sym) :=
  regsB ++ [(.r14, .var 43), (.rbx, .var 44), (.r15, .var 40), (.r8, .var 41), (.rdx, .var 42)]

/-- **Before the first product's first lookup.** -/
def l1 : Cut2 where
  i := 156
  rs := rs0
  regs := regsC ++ [(.rsi, .var 45), (.rdi, .var 46)]
  vregs := [(.mm0, tabV), (.mm1, [.var 64, .var 65]), (.mm3, [.var 62, .var 63]),
    (.mm4, [shr60 (.var 62), shr60 (.var 63)]), (.mm2, [.var 60, .var 61])]
  words := blockW
  dirty := dirt
  labels := labsAt
  ro := ro0

/-- **Before its second.** -/
def l2 : Cut2 where
  i := 165
  rs := rs0
  regs := regsC ++ [(.rsi, .var 45), (.rdi, .var 46)]
  vregs := [(.mm0, tabV), (.mm1, [.var 66, .var 67]), (.mm3, [nibS (.var 61), nibS (.var 61)]),
    (.mm2, [.var 60, .var 61])]
  words := blockW
  dirty := dirt
  labels := labsAt
  ro := ro0

/-- The registers of the claims' loop. -/
def regsL : List (Reg64 × Sym) := regsC ++ [(.rsi, .var 38), (.r13, .var 37), (.r9, .var 49)]

/-- **The next claim.** -/
def ch : Cut2 where
  i := 184
  rs := rs0 ++ [(25, 16), (26, 8), (27, 24), (28, 24)]
  regs := regsL
  vregs := [(.mm0, tabV), (.mm1, [.var 50, .var 51])]
  words := blockW
  dirty := dirt
  labels := labsAt
  ro := ro0 ++ [8, 9, 10, 11]
  aliases := [(.bin .add .W64 (.var 43) (.bin .mul .W64 (.var 37) (.lit 8)), 9, 0), (at24 (.var 33) clS, 10, 0),
    (at24 (.var 38) (.bin .shl .W64 clS (.var 40)), 11, 0)]

/-- **Before its product's first lookup.** -/
def m1 : Cut2 where
  i := 227
  rs := rs0
  regs := regsL
  vregs := [(.mm0, tabV), (.mm1, [.var 50, .var 51]), (.mm3, [.var 64, .var 65]), (.mm4, [.var 62, .var 63]),
    (.mm5, [shr60 (.var 62), shr60 (.var 63)]), (.mm2, [.var 60, .var 61])]
  words := blockW
  dirty := dirt
  labels := labsAt
  ro := ro0

/-- **Before its second.** -/
def m2 : Cut2 where
  i := 235
  rs := rs0
  regs := regsL
  vregs := [(.mm0, tabV), (.mm1, [.var 50, .var 51]), (.mm3, [.var 66, .var 67]),
    (.mm4, [zS (.var 62), zS (.var 63)]), (.mm5, [nibS (.var 61), nibS (.var 61)]), (.mm2, [.var 60, .var 61])]
  words := blockW
  dirty := dirt
  labels := labsAt
  ro := ro0

/-- **The sum stored.** -/
def wr : Cut2 where
  i := 84
  rs := rs0 ++ [(29, 24)]
  regs := regsB ++ [(.rdi, .var 49)]
  vregs := [(.mm0, tabV), (.mm1, [.var 50, .var 51])]
  words := blockW
  dirty := dirt
  labels := labsAt
  ro := ro0
  aliases := [(at24 (.var 35) (.var 31), 8, 0)]

end

end ProverAsm.Whir.X64.Lift.Weights
