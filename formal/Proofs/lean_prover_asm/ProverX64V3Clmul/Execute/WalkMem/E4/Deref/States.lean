module

public import ProverX64V3Clmul.Execute.WalkMem.Bridge
public import ProverX64V3Clmul.Field.Inv.Ops

/-!
# `walk::<Mem>`'s `Deref` handler (x86-64): the walks' states

`Op::Deref { o1, o2, o3, mode }` (`execute.rs`): `a1 = at(fp, o1)`, `Machine::read(a1)` inlined
(the cell's page and the cell, `Mem::grow` below `used`, the unwritten read pushed), the pointer's
logarithm by the g-power index (hashbrown's probe, inlined) or `GPow::log_miss`, `a2` from it and
`o2` (`ExecError::new` on a wild pointer or past `MAX_CELLS`), then by `mode`: `Cell` (the cell
`a2` and the cell `a3`: `Mem::link`, `Mem::spread`, `Mem::conflict`), `Pc`/`Fp` (`GPow::extend`,
`Index::insert`, the cell put: `Mem::spread`, `Mem::conflict`); the bumps of `a2` and `a3`; the
`Drow` push (`malloc`, `grow_one`). Directives of `ProverX64V3Clmul.Execute.ExecuteMem.code`, the
entry `3387` (`.LBB484_567`).

| directive | what |
|---|---|
| `3387` | the entry: `a1 = fp + o1` (R14), its check against `MAX_CELLS` |
| `3410` | `read(a1)`: the cell's page and the cell (R15 `a1`), its count and state; `760` |
| `3445` | the unwritten read pushed: the `Vec`'s slot R12 |
| `3451` | `p`'s upper limbs; the home slot of `p` (RBP) |
| `3470` | the home slot's tag byte (RSI the tags, R12 the slot) |
| `3479` | the probe loop (RCX the slots, R12 the slot); found: `a2`'s log at `8` |
| `3634` | `GPow::log_miss(p)` |
| `4733`–`4782` | `g^o2` by squaring (`4742`, `4766`), `p · g^o2` (`4782`), its home slot |
| `4809` | the product's tag byte (RDI the tags, R12 the slot) |
| `4818` | the probe loop for the product (RCX the slots, R12 the slot) |
| `4854` | the mode; `Cell`: the cells `a2` (R14) and `a3` (R10) read |
| `4870`, `4926` | `Pc`/`Fp`: `g^k` (the stride R12, `k % 64`), its home slot |
| `4899`, `4956` | its tag byte (R9 the tags, RDI the slot) |
| `4907`, `4964` | the probe loop (RDX the slots, RDI the slot) |
| `5007`, `5216` | `Cell`: the cell put (R12 its page, R15 `a2` or R13 `a3`) |
| `5053`, `5122` | `Pc`/`Fp`: `g^k` again (R12 the stride, RBX `k % 64`), the word |
| `5074`, `5143` | `Pc`/`Fp`: the cell `a2` (R13) put |
| `5262`–`5285` | the bumps of `a3` (R13) and `a2` (R15) |
| `5309` | a full last chunk: `malloc` |
| `5322` | the new chunk's header (RBX the chunks' count) |
| `5335` | the last chunk's header (RBX), against its capacity |
| `5340` | the row, then the back edge `5720` |

The cuts are the handler's join points, loop heads, call returns and the accesses at a computed
index (`3470`, `4809`, `4899`, `4956`); every walk's state is `handlerS` (`WalkMem/Bridge.lean`).
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E4.Deref

open NativeRustcX64 NativeRustcX64.Sym

@[expose] public section

/-- No extra region. -/
def sNone : SState := handlerS [] [] [] []

/-! ## A cell: its page's entry and the cell -/

/-- The page table's entry for the cell `a` (a 32-bit value): the table's pointer at the `Mem`'s
`8` plus `8 (a >> 16)`. -/
def entryOf (a : Sym) : Sym :=
  .bin .add .W64 (.load 2 8 8) (.bin .mul .W64 (.bin .shr .W32 a (.lit 16)) (.lit 8))

/-- The page table's entry at the page R12. -/
def entryR12 : Sym := .bin .add .W64 (.load 2 8 8) (.bin .mul .W64 (.reg .r12) (.lit 8))

/-- The cell `a` (the register's value whose low 16 bits the code reads) in the page region `e`
points to: the page plus `32 (a & 0xffff)`. -/
def cellOf (e : Nat) (a : Sym) : Sym :=
  .bin .add .W64 (.load e 0 8) (.bin .shl .W32 (.un (.zext .W16) .W32 a) (.lit 5))

/-- The cell `a` as `addq` forms it, the offset first (`cellOf`'s sum swapped). -/
def cellOf' (e : Nat) (a : Sym) : Sym :=
  .bin .add .W64 (.bin .shl .W32 (.un (.zext .W16) .W32 a) (.lit 5)) (.load e 0 8)

/-- The cell `a` in register `r` read and its count bumped: region `5` the page's entry
(read-only), `6` the cell. -/
def sCell (r : Reg64) : SState :=
  handlerS [8, 32] [5] [] [] [(entryOf (.un .trunc .W32 (.reg r)), 5, 0), (cellOf 5 (.reg r), 6, 0)]

/-- `read(a1)` (`3410`), R15 `a1`. -/
def s3410 : SState := sCell .r15

/-- The unwritten reads' slot R12: the `Vec`'s pointer (the `Mem`'s `32`) plus `4` R12. -/
def pushA : Sym := .bin .add .W64 (.load 2 32 8) (.bin .mul .W64 (.reg .r12) (.lit 4))

/-- The unwritten read pushed (`3445`): region `5` the slot. -/
def s3445 : SState := handlerS [4] [] [] [] [(pushA, 5, 0)]

/-! ## The g-power index: the tag bytes and the probe loops -/

/-- The tag byte: the tags' pointer `t` plus the slot `i`. -/
def tagOf (t i : Reg64) : Sym := .bin .add .W64 (.reg t) (.reg i)

/-- At a tag test: region `5` the tag byte (read-only); `rs` the registers known. -/
def sTag (t i : Reg64) (rs : List (Reg64 × Sym) := []) : SState :=
  handlerS [1] [5] rs [] [(tagOf t i, 5, 0)]

/-- The slot: the slots' pointer `p` plus `16` times the slot `i`. -/
def slotOf (p i : Reg64) : Sym := .bin .add .W64 (.reg p) (.bin .shl .W64 (.reg i) (.lit 4))

/-- At a probe loop's head: region `5` the slot's 16 bytes (read-only). -/
def sSlot (p i : Reg64) : SState := handlerS [16] [5] [] [] [(slotOf p i, 5, 0)]

/-! ## The `F64` product -/

/-- The product's lookup. -/
def lcpiLabel : Label := ".LCPI484_1"

/-- The lookup's words (`G_SPILL`), in region `r`. -/
def spillWords (r : Nat) : List Write :=
  [⟨r, 0, 8, .lit ProverX64V3Clmul.Field.Inv.spillLo⟩,
    ⟨r, 8, 8, .lit ProverX64V3Clmul.Field.Inv.spillHi⟩]

/-- At a product (`4766`, `4782`): region `5` the lookup `.LCPI484_1` (16-aligned). -/
def sProd : SState := handlerS [16] [5] [] (spillWords 5) [] [(lcpiLabel, 5)] [alignFact 5 16]

/-- The stride's address: the strides' pointer (the `Mem`'s `56`) plus `8` R12. -/
def strideA : Sym := .bin .add .W64 (.load 2 56 8) (.bin .mul .W64 (.reg .r12) (.lit 8))

/-- `k % 64` from the 32-bit `k`. -/
def kLoOf (k : Sym) : Sym := .bin .and .W32 k (.lit 63)

/-- At `g^k`, R11 the `Mem`: region `5` the stride R12, `6` the lookup; the frame's aligned words
`al`, the first power's index `k` below `64`. -/
def sPow (k : Sym) (al : List Nat := []) : SState :=
  handlerS [8, 16] [5, 6] [(.r11, .ptr 2 0)] (spillWords 6) [(strideA, 5, 0)] [(lcpiLabel, 6)]
    ((k, 64) :: alignFact 6 16 :: al.map fun o ↦ alignFactAt 0 o 16)

/-- `Pc` (`4870`): `k = pc + 2` (R13). -/
def s4870 : SState := sPow (kLoOf (.un .trunc .W32 (.reg .r13)))

/-- `Fp` (`4926`): `k = fp` (`48(%rsp)`). -/
def s4926 : SState := sPow (kLoOf (.load 0 56 8))

/-- `g^k` again (`5053`, `5122`), RBX `k % 64`; the word spilled at `112(%rsp)`. -/
def s5053 : SState := sPow (.reg .rbx) [120]

/-! ## The mode's cells -/

/-- `Cell` (`4854`): region `5` `a2`'s page entry, `6` the cell `a2` (R14); `7` `a3`'s, `8` the
cell `a3` (R10); all read-only. The cell's words spilled at `1024(%rsp)`, `1680(%rsp)`. -/
def s4854 : SState :=
  handlerS [8, 32, 8, 32] [5, 6, 7, 8] [] []
    [(entryOf (.un .trunc .W32 (.reg .r14)), 5, 0), (cellOf 5 (.un .trunc .W32 (.reg .r14)), 6, 0),
      (cellOf' 5 (.un .trunc .W32 (.reg .r14)), 6, 0),
      (entryOf (.un .trunc .W32 (.reg .r10)), 7, 0), (cellOf 7 (.un .trunc .W32 (.reg .r10)), 8, 0),
      (cellOf' 7 (.un .trunc .W32 (.reg .r10)), 8, 0)]
    [] [alignFactAt 0 1032 16, alignFactAt 0 1688 16]

/-- `Cell`'s put (`5007`, `5216`), R11 the `Mem`: region `5` the page R12's entry, `6` the cell in
register `r`; the word at `1024(%rsp)`. -/
def sPut (r : Reg64) : SState :=
  handlerS [8, 32] [5] [(.r11, .ptr 2 0)] [] [(entryR12, 5, 0), (cellOf 5 (.reg r), 6, 0)] []
    [alignFactAt 0 1032 16]

/-- `Pc`/`Fp`'s put (`5074`, `5143`): the cell `a2` (R13); the word at `112(%rsp)`. -/
def sPutA2 : SState :=
  handlerS [8, 32] [5] [] []
    [(entryOf (.un .trunc .W32 (.reg .r13)), 5, 0), (cellOf 5 (.reg .r13), 6, 0)] []
    [alignFactAt 0 120 16]

/-! ## The bumps and the row -/

/-- Before the bumps (`5262`): RSI the `Mem`. -/
def s5262 : SState := handlerS [] [] [(.rsi, .ptr 2 0)] []

/-- At `malloc`'s call (`5309`): region `5` its GOT slot. -/
def s5309 : SState :=
  handlerS [8] [5] [] [⟨5, 0, 8, .label "malloc"⟩] [] [(gotLabel "malloc", 5)]

/-- The new chunk's header, the table at slot `t` (`1584(%rsp)` for the `Drow` table): `24 n` past
the chunks' pointer (`t + 8`), RBX `n`. -/
def newHdrA (t : Nat) : Sym :=
  .bin .add .W64 (.load 0 (t + 8 + 8) 8)
    (.bin .mul .W64 (.bin .add .W64 (.reg .rbx) (.bin .mul .W64 (.reg .rbx) (.lit 2))) (.lit 8))

/-- At the new chunk's header (`5322`), the table at slot `t`: region `5` the header. -/
def s5322 (t : Nat) : SState := handlerS [24] [] [] [] [(newHdrA t, 5, 0)]

/-- The end of the chunks' headers: `rP` the chunks' pointer, `rN` `3 n` (R13 and RBP for
`Deref`). -/
def endA (rP rN : Reg64) : Sym := .bin .add .W64 (.reg rP) (.bin .mul .W64 (.reg rN) (.lit 8))

/-- At the last chunk's capacity test (`5335`): RBX the last chunk's header, region `5` (the end of
the headers `24` past it, `endA rP rN`). -/
def s5335 (rP rN : Reg64) : SState := handlerS [24] [] [(.rbx, .ptr 5 0)] [] [(endA rP rN, 5, 24)]

/-- The row: the last chunk's pointer plus `24` times its length R15. -/
def rowA : Sym :=
  .bin .add .W64 (.load 5 8 8)
    (.bin .mul .W64 (.bin .add .W64 (.reg .r15) (.bin .mul .W64 (.reg .r15) (.lit 2))) (.lit 8))

/-- At the row (`5340`): RBX the last chunk's header, region `5` (the end of the headers `24` past
it, `endA rP rN`); region `6` the row. -/
def s5340 (rP rN : Reg64) : SState :=
  handlerS [24, 24] [] [(.rbx, .ptr 5 0)] [] [(endA rP rN, 5, 24), (rowA, 6, 0)]

/-- After `ExecError::new` for a wild pointer (`7347`): the error read at `144(%rsp)`, aligned. -/
def s7347 : SState := handlerS [] [] [] [] [] [] [alignFactAt 0 152 16]

end

end ProverX64V3Clmul.Execute.WalkMem.E4.Deref
