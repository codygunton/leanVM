module

public import Elf.X64.Sym.WalkCmd
public import ProverAsm.Heavy
public import ProverX64V3Clmul.Pool.GPowers.Exec
public import Bridge.ProverX64V3Clmul.Code.Bus.BusFormScaled
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Pool.GPowers.Exec
public meta import Bridge.ProverX64V3Clmul.Code.Bus.BusFormScaled

/-!
# `BusForm::scaled`'s walks (x86-64)

`BusFormScaled.code`, 259 directives (a directive index below is the code's): the prologue (six pushes,
`subq $24`), the coefficients' `Vec` (`malloc(24 n)` at 20 unless `n = 0`, its loop's head at 37, the product at 41 to
79), the products' `Vec` (`malloc(40 k)` at 97 unless `k = 0`, its loop's head at 113, the product at 120 to 156), the
constant's loads and product (182 to 224), the result's stores and the epilogue (225 to 240), and the two calls of
`handle_error` (after 241 and 245).

The walks, each from a state of its own; the products run on Kraken's semantics (`Scaled.Site`):
- `wEntry` from the entry, region 0 the frame (80 bytes and the return address), 1 the form, 2 `w`, 3 `malloc`'s
  GOT slot, 4 the table: to the call of `malloc` (back at 21), or to 166 (`n = 0`);
- `wAlloc1` from 21, region 0 `w`, 1 the table: to the loop's head (37), or to 241 (`malloc` failed);
- `wLoad1` from 37, region 0 the coefficient: to the product (41);
- `wStep1` from 80, region 0 the coefficient's slot, 1 the frame, 2 the form: to the head (37), to 89 (`k ≠ 0`) or
  to 171 (`k = 0`);
- `wEmpty1` from 166, region 0 the form: to 89 or to 171;
- `wMalloc2` from 89, region 0 the frame, 1 the form, 2 `malloc`'s GOT slot: to the call of `malloc` (back at 98);
- `wAlloc2` from 98, as `wAlloc1`: to the loop's head (113), or to 245;
- `wLoad2` from 113, region 0 the product: to the product (120);
- `wStep2` from 157, region 0 the product's slot, 1 the frame, 2 the form: to the head (113) or to 185;
- `wK0` from 171, region 0 the form, 1 `w`: to 185;
- `wExit` from 225, region 0 the frame, 1 the result: its stores, the pops and `ret`;
- `wErr1`, `wErr2` from 241 and 245: the call of `handle_error`.
-/

namespace ProverAsm.Bus.X64.Scaled

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Bus.BusFormScaled

@[expose] public section

/-- The table's label. -/
def spillLabel : Label := ".LCPI334_0"

/-- XMM0 to XMM7 their atoms. -/
def seeded (S : SState) : SState :=
  [RegMm.mm0, .mm1, .mm2, .mm3, .mm4, .mm5, .mm6, .mm7].foldl (fun S r ↦ S.setVReg r (mkLanes 8 (Sym.vreg r))) S

/-- At the entry. -/
def entryS : SState :=
  (initRo [1, 2, 3, 4] [88, 72, 24, 8, 16] [(.rsp, .ptr 0 80), (.rsi, .ptr 1 0), (.rdx, .ptr 2 0)]
    [(spillLabel, 4)] [alignFact 4 16] [(.label "malloc@GOTPCREL", 3, 0)]).withKnownBytes 3 0 8
    (.label "malloc")

/-- After a `malloc`: region 0 `w` at R12, region 1 the table. -/
def allocS : SState :=
  initRo [0, 1] [24, 16] [(.r12, .ptr 0 0)] [(spillLabel, 1)] [alignFact 1 16]

/-- The coefficients' loop: region 0 the coefficient at RBP + RAX - 16. -/
def load1S : SState :=
  seeded (initRo [0] [24] [] [] [] [(.bin .add .W64 (.reg .rbp) (.reg .rax), 0, 16)])

/-- After the coefficients' product: region 0 the slot at R14 + RAX - 16, 1 the frame (RSP its offset 8), 2 the form,
whose address the frame's word at 16 holds. -/
def step1S : SState :=
  seeded (initRo [2] [24, 88, 72] [(.rsp, .ptr 1 8)] [] []
    [(.bin .add .W64 (.reg .r14) (.reg .rax), 0, 16), (.load 1 16 8, 2, 0)])

/-- `n = 0`: region 0 the form at R15. -/
def empty1S : SState :=
  initRo [0] [72] [(.r15, .ptr 0 0)]

/-- `k = 0`: region 0 the form at R15, 1 `w` at R12. -/
def k0S : SState :=
  initRo [0, 1] [72, 24] [(.r15, .ptr 0 0), (.r12, .ptr 1 0)]

/-- `k ≠ 0`: region 0 the frame (RSP its offset 8), 1 the form at R15, 2 `malloc`'s GOT slot. -/
def malloc2S : SState :=
  (initRo [1, 2] [88, 72, 8] [(.rsp, .ptr 0 8), (.r15, .ptr 1 0)] [] [] [(.label "malloc@GOTPCREL", 2, 0)]).withKnownBytes
    2 0 8 (.label "malloc")

/-- The products' loop: region 0 the product at RBP + RCX - 32. -/
def load2S : SState :=
  seeded (initRo [0] [40] [] [] [] [(.bin .add .W64 (.reg .rbp) (.reg .rcx), 0, 32)])

/-- After the products' product: region 0 the slot at RAX + RCX - 32, 1 the frame (RSP its offset 8), 2 the form at
R15. -/
def step2S : SState :=
  seeded (initRo [2] [40, 88, 72] [(.rsp, .ptr 1 8), (.r15, .ptr 2 0)] [] []
    [(.bin .add .W64 (.reg .rax) (.reg .rcx), 0, 32)])

/-- The exit: region 0 the frame (RSP its offset 8), 1 the result at RBX. -/
def exitS : SState :=
  seeded (init [88, 72] [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0)])

/-- Before a call of a stop entry: region 0 the return slot, RSP its end. -/
def stopS : SState := init [8] [(.rsp, .ptr 0 8)]

end

set_option Elab.async false

sym_walk wEntry := run code (jumpTable code) [166] 0 entryS
sym_walk wAlloc1 := run code (jumpTable code) [37, 241] 21 allocS
sym_walk wLoad1 := run code (jumpTable code) [41] 37 load1S
sym_walk wStep1 := run code (jumpTable code) [37, 89, 171] 80 step1S
sym_walk wEmpty1 := run code (jumpTable code) [89, 171] 166 empty1S
sym_walk wMalloc2 := run code (jumpTable code) [] 89 malloc2S
sym_walk wAlloc2 := run code (jumpTable code) [113, 245] 98 allocS
sym_walk wLoad2 := run code (jumpTable code) [120] 113 load2S
sym_walk wStep2 := run code (jumpTable code) [113, 185] 157 step2S
sym_walk wK0 := run code (jumpTable code) [185] 171 k0S
sym_walk wExit := run code (jumpTable code) [] 225 exitS
sym_walk wErr1 := run code (jumpTable code) [] 241 stopS
sym_walk wErr2 := run code (jumpTable code) [] 245 stopS

end ProverAsm.Bus.X64.Scaled
