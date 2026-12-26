module

public import ProverX64V3Clmul.Execute.SegWalk.RowKit.Cuts
public import Elf.X64.Sym.Cfg.Call2

/-!
# An opcode handler's row (x86-64): a table's cuts

`Machine::row(t)` (`segments.rs:689`), inlined, and the row's push are the same code in every
handler that pushes a row (`Xor`/`Mul` to tables `0`/`1`, `Set` to `2`, `Deref` to `3`, `Jump` to
`4`), at other directives, frame offsets and registers:

1. the pending counts drained into the fixups (`Fixup { row, cell, field, table }`, 12 bytes),
   `grow_one<Fixup>` when the fixups are full;
2. `nbump = 0`; if the table's rows' count is a multiple of `2^14`, a new chunk of `2^14` rows
   (`malloc`; a null pointer is `handle_alloc_error`, the stop entry 10657) pushed to the chunks'
   `Vec` (`grow_one<Vec<…>>` when it is full);
3. the row pushed to the last chunk, the count raised.

`DT` is one table's instance: its directives, its table's frame offset, the registers the code
keeps the drain's and the push's values in, the pending counts' length as the drain's start reads
it, the row's offset in its chunk as the code forms it, the end's registers. The cuts below are
`mkCut`'s over `DT`; the walks and their checks are the instance's (`DW`, `RowKit.Tbl`).

The module holds only data (no proofs), so that an instance's walks module can `meta import` it:
the edges' checks'
helpers (`low`, `highBorn`, `limOk`), the table's cuts, ghosts, tests, writes and checks.

| cut | directive | regions from 3 |
|---|---|---|
| `tagCut` | `tag`, the drain's start (after `bump`'s last write) | |
| `loopCut` | `loop`, the drain's head | pending count `i` (25) |
| `grownCut` | `grown`, after `grow_one<Fixup>` | pending count `i` |
| `bodyCut` | `body`, a fixup's store | pending count `i`, the fixup's slot (26) |
| `drainedCut` | `drained` | |
| `mretCut` | `mret`, after `malloc` | |
| `pushedCut` | `pushed`, the new chunk's room | |
| `hdrStore` | `hdrS`, the new chunk's header's store | the header's slot (28) |
| `hdrCut` | `hdr`, the last chunk | its header (29) |
| `rowCut` | `row`, the row's room | its header, the row's slot (35) |
| `endCut` | `fin` | |
-/


namespace ProverX64V3Clmul.Execute.SegWalk.RowKit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-! ## The edges' checks -/

/-- A range of the cut's regions from `3` on lies in a born region. -/
def highBorn (A : Cut2) (l : List (Nat × Nat × Nat)) : Bool :=
  l.all fun q ↦ decide (q.1 < 3) || (A.born.contains q.1 && decide (q.2.2 ≤ sizeAt A.toCut q.1))

/-- The ranges of the frame, the segment and the GOT slot among `l`: what `covered` checks (the
born regions' are the callees', `Out`). -/
def low (l : List (Nat × Nat × Nat)) : List (Nat × Nat × Nat) := l.filter (·.1 < 3)

/-- The ranges of a leaf's writes: the frame's below the rows' area, the segment's, or a region's
from `3` on. -/
def limOk (lim : List (Nat × Nat × Nat)) : Bool :=
  lim.all fun q ↦ (q.1 == 0 && decide (q.2.2 ≤ 1160)) || (q.1 == 1 && decide (q.2.2 ≤ 272)) ||
    decide (3 ≤ q.1)

end

@[expose] public section

/-- **A table's drain and push**: the table `t` (also the fixup's table byte), its 32 frame bytes'
offset `off` (`rowsOff t`), the directives, the registers, the forms the code gives the pending
counts' length (`lenS`) and the row's offset in its chunk (`rowOff`, of the chunk's length), the
end's registers, the chunks' and a chunk's `grow_one`, the piece's own dirty ranges `dirty`. -/
structure DT where
  t : Nat
  /-- A row's bytes. -/
  rb : Nat
  off : Nat
  tag : Nat
  loop : Nat
  body : Nat
  grown : Nat
  drained : Nat
  mret : Nat
  pushed : Nat
  hdrS : Nat
  hdr : Nat
  row : Nat
  fin : Nat
  /-- The registers at the drain's start. -/
  tagRegs : List (Reg64 × Sym)
  /-- The pending counts' length, as the drain's start reads it. -/
  lenS : Sym
  /-- The drain's cursor (past pending count `i`), the fixups' length, its `12 len + 9`. -/
  cur : Reg64
  fl : Reg64
  n12 : Reg64
  /-- The pending count's place and cell. -/
  pl : Reg64
  ce : Reg64
  /-- `malloc`'s block, the chunks' count, their pointer, `3 n`, the last chunk's header, its
  length. -/
  blk : Reg64
  n : Reg64
  outer : Reg64
  n3 : Reg64
  last : Reg64
  len : Reg64
  /-- The row's offset in its chunk, of the chunk's length. -/
  rowOff : Sym → Sym
  endRegs : List (Reg64 × Sym)
  chunksSym : Label
  rowGrowSym : Label
  dirty : List (Nat × Nat × Nat)
  /-- The drain's `Drain` iterator's frame offset (its end, start, length and tail): `200` in
  every handler but `KECCAK`, which keeps it at `536`. -/
  dv : Nat := 200
  /-- The register that holds the segment at the drain's end. -/
  dReg : Reg64 := .rdx
  /-- The new row's fields, `(offset, bytes, the code's value)` at the row's room. -/
  flds : List (Nat × Nat × Sym) := []
  /-- The row's bytes the drain's end stages in the frame, `(to, from, bytes)`: `KECCAK`'s. -/
  stg : List (Nat × Nat × Nat) := []

/-- The frame's bytes `o` to `o + n` are none the drain or the push writes. -/
def offDirty (T : DT) (o n : Nat) : Bool :=
  (kitDirty ++ T.dirty).all fun q ↦ (q.1 == 1 && decide (q.2.2 ≤ 272)) ||
    (q.1 == 0 && (decide (q.2.2 ≤ o + 8) || decide (o + 8 + n ≤ q.2.1)))

/-- The cell's `trunc32` and friends are as `Sym`; the drain's words: the row's index
(`48(%rsp)`, ghost 45), the pending counts' end (`96(%rsp)`, ghost 44). -/
def drainWords : List Write := [⟨0, 56, 8, .var 45⟩, ⟨0, 104, 8, .var 44⟩]

variable (T : DT)

/-- A row's count from the frame's word of `n` bytes at `o(%rsp)`: `4`, or the low half of `8`. -/
def cntLd (n o : Nat) : Sym :=
  if n = 4 then .load 0 (o + 8) 4 else .un .trunc .W32 (.load 0 (o + 8) 8)

/-- **The fields of a row that is no `KECCAK`'s, as the code writes them**: the pc (`12(%rsp)`),
`fp` (`124(%rsp)`), the reads' counts from the frame's words of `n` bytes at `os`, the bytecode
count (`816(%rsp)`). -/
def drowFlds (os : List Nat) (n : Nat := 8) : List (Nat × Nat × Sym) :=
  [(0, 4, .un (.bytes 0 4) .W64 (.var 33)), (4, 4, .load 0 132 4)] ++
    (List.range os.length).map (fun i ↦
      (8 + 4 * i, 4, cntLd n (os.getD i 0))) ++
    [(8 + 4 * os.length, 4, .un .trunc .W32 (.load 0 824 8))]

/-- The drain's start. -/
def tagCut : Cut2 := mkCut T.dirty T.tag [] T.tagRegs []

/-- The drain's head: the cursor past pending count `i` (ghost 41), the fixups' length (42), its
`12 len + 9` (43); region 3 pending count `i` (ghost 25); `grow_one<Fixup>` returns to `grown`. -/
def loopCut : Cut2 :=
  mkCut T.dirty T.loop [(25, 8)] [(T.fl, .var 42), (T.cur, .var 41), (T.n12, .var 43)] drainWords
    [(.var 41, 3, 8)] (ret := T.grown)

/-- After `grow_one<Fixup>`: the count's place (ghost 46), its cell (47). -/
def grownCut : Cut2 :=
  mkCut T.dirty T.grown [(25, 8)]
    [(T.fl, .var 42), (T.cur, .var 41), (T.n12, .var 43), (T.pl, .var 46), (T.ce, .var 47)]
    drainWords [(.var 41, 3, 8)]

/-- The fixup's slot, `fixups.ptr + 12 len` (`-9(%rcx,·)`'s `+ 9`). -/
def fixSlotS : Sym := mkAdd64 (.load 1 32 8) (.var 43)

/-- A fixup's store, its room there: region 4 the fixup's slot (ghost 26). -/
def bodyCut : Cut2 :=
  mkCut T.dirty T.body [(25, 8), (26, 12)]
    [(T.fl, .var 42), (T.cur, .var 41), (T.n12, .var 43), (T.pl, .var 46), (T.ce, .var 47)]
    drainWords [(.var 41, 3, 8), (fixSlotS, 4, 9)]

/-- The drain's end: the row's index at `48(%rsp)`; `T.dReg` the segment. -/
def drainedCut : Cut2 :=
  mkCut T.dirty T.drained [] [(T.dReg, .ptr 1 0)] [⟨0, 56, 8, .var 45⟩] (ret := T.mret)

/-- After `malloc` of a chunk: RAX the block (ghost 48). -/
def mretCut : Cut2 := mkCut T.dirty T.mret [] [(.rax, .var 48)] [] (ret := T.pushed)

/-- The new chunk's room in the chunks' `Vec`: the block (ghost 48), the chunks' count `n`
(ghost 49). -/
def pushedCut : Cut2 := mkCut T.dirty T.pushed [] [(T.blk, .var 48), (T.n, .var 49)] []

/-- `3 n`, as `leaq (%r,%r,2)` forms it. -/
def n3Of (n : Sym) : Sym := .bin .add .W64 n (.bin .mul .W64 n (.lit 2))

/-- `3 n` of the chunks' count. -/
def n3S : Sym := n3Of (.var 49)

/-- The new chunk's header's slot, `outer.ptr + 24 n`. -/
def newHdrS : Sym := mkAdd64 (.var 53) (mkBin .mul .W64 n3S (.lit 8))

/-- The new chunk's header's store: the chunks' pointer (ghost 53), RAX `3 n`; region 3 the
header's slot (ghost 28). -/
def hdrStore : Cut2 :=
  mkCut T.dirty T.hdrS [(28, 24)] [(T.blk, .var 48), (T.n, .var 49), (T.outer, .var 53), (.rax, n3S)]
    [] [(newHdrS, 3, 0)]

/-- The last chunk's header, `outer.ptr + 24 (n - 1)` (ghost 50), and the chunks' pointer plus
`8 · 3n` its end (ghost 53, ghost 52 `3 n`). -/
def lastAl : List (Sym × Nat × Int) :=
  [(.var 50, 3, 0), (mkAdd64 (.var 53) (mkBin .mul .W64 (.var 52) (.lit 8)), 3, 24)]

/-- The last chunk's header: region 3 (ghost 29); a chunk's `grow_one` (never called) would return
to `row`. -/
def hdrCut : Cut2 :=
  mkCut T.dirty T.hdr [(29, 24)] [(T.n3, .var 52), (T.last, .var 50), (T.outer, .var 53)] [] lastAl
    (ret := T.row)

/-- The row's slot in the last chunk, `ptr + rowOff len`. -/
def rowSlotS : Sym := mkAdd64 (.load 3 8 8) (T.rowOff (.var 51))

/-- The row's room in the last chunk: its length (ghost 51); region 4 the row's slot (ghost 35). -/
def rowCut : Cut2 :=
  mkCut T.dirty T.row [(29, 24), (35, T.rb)]
    [(T.n3, .var 52), (T.last, .var 50), (T.outer, .var 53), (T.len, .var 51)] []
    (lastAl ++ [(rowSlotS T, 4, 0)])

/-- The row's end. -/
def endCut : Cut2 := mkCut T.dirty T.fin [] T.endRegs []

end

/-! ## The edges' ghosts -/

@[expose] public section

variable (T : DT)

/-- The drain's end, `pending.ptr + 8 len`. -/
def endS : Sym := .bin .add .W64 (.load 1 56 8) (.bin .mul .W64 T.lenS (.lit 8))

/-- The drain's start to its head: the cursor, the fixups' length, `12 len + 9`, the end, the row's
index, pending count `0`. -/
def σTagLoop : List (Nat × Sym) :=
  [(41, mkAdd64 (.load 1 56 8) (.lit 8)), (42, .load 1 40 8),
    (43, .bin .add .W64 (.bin .mul .W64 (n3Of (.load 1 40 8)) (.lit 4)) (.lit 9)),
    (44, endS T), (45, .load 0 (T.off + 32) 8), (25, .load 1 56 8)]

/-- The drain's start to its end, nothing to drain: the row's index. -/
def σTagDone : List (Nat × Sym) := [(45, .load 0 (T.off + 32) 8)]

/-- The pending count's place and cell. -/
def σPc : List (Nat × Sym) := [(46, .un (.zext .W8) .W32 (.load 3 0 1)), (47, .load 3 4 4)]

/-- The fixup's slot, `fixSlotS - 9`. -/
def σSlot : List (Nat × Sym) := [(26, .bin .add .W64 fixSlotS (.lit (2 ^ 64 - 9)))]

/-- A fixup's store to the drain's head: the next pending count. -/
def σNext : List (Nat × Sym) :=
  [(41, .bin .add .W64 (.var 41) (.lit 8)), (42, .bin .add .W64 (.var 42) (.lit 1)),
    (43, .bin .add .W64 (.var 43) (.lit 12)), (25, .var 41)]

/-- The chunks' count after the new chunk's room. -/
def σPushed : List (Nat × Sym) := [(49, .load 0 (T.off + 24) 8)]

/-- The new chunk's header's slot. -/
def σHdrS : List (Nat × Sym) :=
  [(53, .load 0 (T.off + 16) 8), (28, mkAdd64 (.load 0 (T.off + 16) 8) (mkBin .mul .W64 n3S (.lit 8)))]

/-- The last chunk's header, `P + 24 (n - 1)` for `n ≠ 0`, as `cmovne` forms it. -/
def lastHdrOf (P n : Sym) : Sym :=
  .ite (.not (.cmp .eq .W64 (.bin .and .W64 n n) (.lit 0)))
    (.bin .add .W64 (.bin .add .W64 P (.bin .mul .W64 (n3Of n) (.lit 8))) (.lit (2 ^ 64 - 24))) n

/-- The last chunk's header from the drain's end. -/
def σHdr : List (Nat × Sym) :=
  let n := .load 0 (T.off + 24) 8
  let P := .load 0 (T.off + 16) 8
  [(52, n3Of n), (53, P), (50, lastHdrOf P n), (29, lastHdrOf P n)]

/-- The last chunk's header after the new chunk's push. -/
def σHdrN : List (Nat × Sym) :=
  let n := .bin .add .W64 (.var 49) (.lit 1)
  [(52, n3Of n), (50, lastHdrOf (.var 53) n), (29, lastHdrOf (.var 53) n)]

/-- The row's slot. -/
def σRow : List (Nat × Sym) :=
  [(51, .load 3 16 8), (35, mkAdd64 (.load 3 8 8) (T.rowOff (.load 3 16 8)))]

end

/-! ## The leaves' tests and writes -/

@[expose] public section

variable (T : DT)

def lenZ : SBool := .cmp .eq .W64 (.bin .and .W64 T.lenS T.lenS) (.lit 0)
def roomC : SBool := (SBool.cmp .eq .W64 (.var 42) (.load 1 24 8)).not
def endC : SBool := .cmp .eq .W64 (.bin .add .W64 (.var 41) (.lit 0)) (.var 44)
def chunkC : SBool := .cmp .eq .W64 (.bin .shl .W64 (.var 45) (.lit 50)) (.lit 0)
def nullC : SBool := .cmp .eq .W64 (.bin .and .W64 (.var 48) (.var 48)) (.lit 0)
def fullC : SBool := (SBool.cmp .eq .W64 (.load 0 (T.off + 24) 8) (.load 0 (T.off + 8) 8)).not
def rowRoomC : SBool := (SBool.cmp .eq .W64 (.load 3 16 8) (.load 3 0 8)).not

/-- The drain's start's writes, table `T`'s count read at `T.off + 32`, the `Drain` iterator at
`T.dv`. -/
def tagMem : List Write :=
  [⟨0, T.dv + 32, 8, .lit 0⟩, ⟨0, T.dv + 24, 8, T.lenS⟩, ⟨0, T.dv + 16, 8, .ptr 1 48⟩,
    ⟨0, T.dv + 8, 8, endS T⟩, ⟨0, 104, 8, endS T⟩, ⟨1, 64, 8, .lit 0⟩,
    ⟨0, 56, 8, .load 0 (T.off + 32) 8⟩]

/-- A fixup's store, its table's tag `t`. -/
def bodyMem : List Write :=
  [⟨1, 40, 8, .bin .add .W64 (.var 42) (.lit 1)⟩, ⟨4, 9, 1, .lit T.t⟩,
    ⟨4, 8, 1, .un .trunc .W8 (.var 46)⟩, ⟨4, 4, 4, .un .trunc .W32 (.var 47)⟩,
    ⟨4, 0, 4, .un .trunc .W32 (.var 45)⟩]

/-- The drain's end: the row's index shifted, `nbump = 0`. -/
def drainedMem : List Write := [⟨0, 56, 8, .bin .shl .W64 (.var 45) (.lit 50)⟩, ⟨1, 265, 1, .lit 0⟩]

/-- The new chunk's header and the chunks' count. -/
def hdrSMem : List Write :=
  [⟨0, T.off + 24, 8, .bin .add .W64 (.var 49) (.lit 1)⟩, ⟨3, 16, 8, .lit 0⟩, ⟨3, 8, 8, .var 48⟩,
    ⟨3, 0, 8, .lit 16384⟩]

/-- The row's push's writes: table `T`'s count raised, the last chunk's length raised. -/
def rowMemOk (S : SState) : Prop :=
  ∀ i < 8, findWrite 0 (T.off + 32 + i) S.mem =
      some (.bin .add .W64 (.load 0 (T.off + 32) 8) (.lit 1), i) ∧
    findWrite 3 (16 + i) S.mem = some (.bin .add .W64 (.var 51) (.lit 1), i)

/-- **The row's push writes the table's fields** (`DT.flds`), each inside the row. -/
def rowFldOk (T : DT) (S : SState) : Bool :=
  T.flds.all fun f ↦ decide (f.1 + f.2.1 ≤ T.rb) && decide (f.2.1 ≤ 8) &&
    (List.range f.2.1).all fun i ↦ findWrite 4 (f.1 + i) S.mem == some (f.2.2, i)

/-- RSP at the push's leaves: `R` at a cut, `R - 8` at a call, `R` at the allocation failure. -/
def pushRsp (mret0 drained1 mret1 pushed hdrS hdr0 row : SState) : Prop :=
  mret0.reg .rsp = some (.ptr 0 8) ∧ drained1.reg .rsp = some (.ptr 0 8) ∧
    mret1.reg .rsp = some (.ptr 0 8) ∧ pushed.reg .rsp = some (.ptr 0 8) ∧
    hdrS.reg .rsp = some (.ptr 0 8) ∧ hdr0.reg .rsp = some (.ptr 0 8) ∧
    row.reg .rsp = some (.ptr 0 8)

end

/-! ## The checks -/

@[expose] public section

def limTag (T : DT) : List (Nat × Nat × Nat) :=
  [(0, 56, 64), (0, 104, 112), (0, T.dv + 8, T.dv + 40), (1, 64, 72)]

def limBody : List (Nat × Nat × Nat) := [(1, 40, 48), (4, 0, 10)]

def limDrained : List (Nat × Nat × Nat) := [(0, 56, 64), (1, 265, 266)]

def limHdrS (T : DT) : List (Nat × Nat × Nat) := [(0, T.off + 24, T.off + 32), (3, 0, 24)]

def limRow (T : DT) : List (Nat × Nat × Nat) :=
  [(0, T.off + 32, T.off + 40), (3, 16, 24), (4, 0, T.rb)]

/-- The drain's checks: its start to its end or head, the head to a fixup's store (or through
`grow_one<Fixup>`), a store to the next head or the end. -/
def drainDChecks (T : DT) (tag0 tag1 loop0 loop1 grown body : SState) : List Bool := [
  -- the drain's start: nothing to drain, or the head
  edgeOk2 (σTagDone T) (tagCut T) (drainedCut T) 3 tag0 (limTag T) &&
    (low ((tagCut T).dirty ++ limTag T)).all (covered (σTagDone T) [] (tagCut T) (drainedCut T)),
  edgeOk2 (σTagLoop T) (tagCut T) (loopCut T) 3 tag1 (limTag T) &&
    (low ((tagCut T).dirty ++ limTag T)).all (covered (σTagLoop T) [] (tagCut T) (loopCut T)),
  -- the head: the fixup's room, or `grow_one<Fixup>`
  edgeOk2 (σPc ++ σSlot) (loopCut T) (bodyCut T) 4 loop0 [] &&
    (low (loopCut T).dirty).all (covered (σPc ++ σSlot) [] (loopCut T) (bodyCut T)),
  callOk2 σPc [] [] (loopCut T) (grownCut T) 4 loop1 [(0, 0, 8)] [(1, 0, 272), (3, 0, 8)] [] &&
    writesWithin loop1 [(0, 0, 8)] &&
    (low ((loopCut T).dirty ++ [(0, 0, 8)] ++ [(1, 0, 272), (3, 0, 8)])).all
      (covered σPc [] (loopCut T) (grownCut T)) &&
    loop1.reg .rdi == some (.ptr 1 24) && loop1.reg .rsp == some (.ptr 0 0),
  edgeOk2 σSlot (grownCut T) (bodyCut T) 4 grown [] &&
    (low (grownCut T).dirty).all (covered σSlot [] (grownCut T) (bodyCut T)),
  -- a fixup's store: the next count, or the end
  edgeOk2 σNext (bodyCut T) (loopCut T) 3 body limBody &&
    (low ((bodyCut T).dirty ++ limBody)).all (covered σNext [] (bodyCut T) (loopCut T)),
  edgeOk2 [] (bodyCut T) (drainedCut T) 3 body limBody &&
    (low ((bodyCut T).dirty ++ limBody)).all (covered [] [] (bodyCut T) (drainedCut T))]

/-- The drain's end's checks: `malloc` of a chunk, or the last chunk. -/
def drainedChecks (T : DT) (drained0 drained1 : SState) : List Bool := [
  -- the end: `malloc` of a chunk, or the last chunk
  callOk2 [] [(.rax, 48)] [] (drainedCut T) (mretCut T) 3 drained0 ((0, 0, 8) :: limDrained) [] [] &&
    writesWithin drained0 ((0, 0, 8) :: limDrained) &&
    (low ((drainedCut T).dirty ++ (0, 0, 8) :: limDrained ++ [])).all
      (covered [] (exOf [(.rax, 48)] []) (drainedCut T) (mretCut T)) &&
    drained0.reg .rdi == some (.lit (16384 * T.rb)) &&
    drained0.reg .rsp == some (.ptr 0 0),
  edgeOk2 (σHdr T) (drainedCut T) (hdrCut T) 3 drained1 limDrained &&
    (low ((drainedCut T).dirty ++ limDrained)).all (covered (σHdr T) [] (drainedCut T) (hdrCut T))]

/-- A new chunk's checks after `malloc`: its room in the chunks' `Vec` (or through their
`grow_one`), its header. -/
def newChecks (T : DT) (mret1 mret2 pushed hdrS : SState) : List Bool := [
  -- after `malloc`: the chunk's room, or the chunks' `grow_one`
  edgeOk2 (σPushed T) (mretCut T) (pushedCut T) 3 mret1 [] &&
    (low (mretCut T).dirty).all (covered (σPushed T) [] (mretCut T) (pushedCut T)),
  callOk2 (σPushed T) [] [] (mretCut T) (pushedCut T) 3 mret2 [(0, 0, 8)]
      [(0, T.off + 8, T.off + 24)] [] &&
    writesWithin mret2 [(0, 0, 8)] &&
    (low ((mretCut T).dirty ++ [(0, 0, 8)] ++ [(0, T.off + 8, T.off + 24)])).all
      (covered (σPushed T) [] (mretCut T) (pushedCut T)) &&
    mret2.reg .rdi == some (.ptr 0 (T.off + 8)) && mret2.reg .rsp == some (.ptr 0 0),
  -- the chunk's header
  edgeOk2 (σHdrS T) (pushedCut T) (hdrStore T) 3 pushed [] &&
    (low (pushedCut T).dirty).all (covered (σHdrS T) [] (pushedCut T) (hdrStore T)),
  edgeOk2 σHdrN (hdrStore T) (hdrCut T) 3 hdrS (limHdrS T) &&
    (low ((hdrStore T).dirty ++ limHdrS T)).all (covered σHdrN [] (hdrStore T) (hdrCut T))]

/-- The row's checks: the last chunk's room, the row's push. -/
def rowChecks (T : DT) (hdr0 row : SState) : List Bool := [
  -- the row's room, its push
  edgeOk2 (σRow T) (hdrCut T) (rowCut T) 4 hdr0 [] &&
    (low (hdrCut T).dirty).all (covered (σRow T) [] (hdrCut T) (rowCut T)),
  edgeOk2 [] (rowCut T) (endCut T) 3 row (limRow T) &&
    (low ((rowCut T).dirty ++ limRow T)).all (covered [] [] (rowCut T) (endCut T))]

/-- The drain's and the row's push's checks for table `T`, its walks' states. -/
def drainChecks (T : DT) (tag0 tag1 loop0 loop1 grown body drained0 drained1 mret1 mret2 pushed
    hdrS hdr0 row : SState) : List Bool :=
  drainDChecks T tag0 tag1 loop0 loop1 grown body ++ drainedChecks T drained0 drained1 ++
    newChecks T mret1 mret2 pushed hdrS ++ rowChecks T hdr0 row

/-- All of `drainChecks`. -/
def drainOk (T : DT) (tag0 tag1 loop0 loop1 grown body drained0 drained1 mret1 mret2 pushed
    hdrS hdr0 row : SState) : Bool :=
  (drainChecks T tag0 tag1 loop0 loop1 grown body drained0 drained1 mret1 mret2 pushed hdrS hdr0
    row).all id

/-- The drain's born ranges' checks. -/
def bornDList (T : DT) : List Bool :=
  [highBorn (tagCut T) ((tagCut T).dirty ++ limTag T),
    highBorn (loopCut T) ((loopCut T).dirty ++ []),
    highBorn (grownCut T) ((grownCut T).dirty ++ []),
    highBorn (bodyCut T) ((bodyCut T).dirty ++ limBody),
    highBorn (loopCut T) ((loopCut T).dirty ++ [(0, 0, 8)] ++ [(1, 0, 272), (3, 0, 8)])]

/-- The row's born ranges' checks. -/
def bornRList (T : DT) : List Bool :=
  [highBorn (hdrCut T) ((hdrCut T).dirty ++ []), highBorn (rowCut T) ((rowCut T).dirty ++ limRow T)]

/-- **The born ranges' checks** the leaves' `next` needs, a check per instance (`highBorn` reads
the piece's `dirty`). -/
def bornList (T : DT) : List Bool :=
  [highBorn (tagCut T) ((tagCut T).dirty ++ limTag T),
    highBorn (loopCut T) ((loopCut T).dirty ++ []),
    highBorn (grownCut T) ((grownCut T).dirty ++ []),
    highBorn (bodyCut T) ((bodyCut T).dirty ++ limBody),
    highBorn (drainedCut T) ((drainedCut T).dirty ++ limDrained),
    highBorn (mretCut T) ((mretCut T).dirty ++ []),
    highBorn (pushedCut T) ((pushedCut T).dirty ++ []),
    highBorn (hdrStore T) ((hdrStore T).dirty ++ limHdrS T),
    highBorn (hdrCut T) ((hdrCut T).dirty ++ []),
    highBorn (rowCut T) ((rowCut T).dirty ++ limRow T),
    highBorn (loopCut T) ((loopCut T).dirty ++ [(0, 0, 8)] ++ [(1, 0, 272), (3, 0, 8)]),
    highBorn (drainedCut T) ((drainedCut T).dirty ++ (0, 0, 8) :: limDrained ++ []),
    highBorn (mretCut T) ((mretCut T).dirty ++ [(0, 0, 8)] ++ [(0, T.off + 8, T.off + 24)])]

/-- `RawVec<Vec<Drow>>::grow_one`, the chunks' `Vec` of a table of `Drow`s (24 bytes aligned to 8);
the tables share it, rustc emits one copy. -/
def drowChunksSym : Label :=
  "_RNvMs4_NtCsgFX3jaOk65H_5alloc7raw_vecINtB5_6RawVecINtNtB7_3vec3VecNtNtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu5trace4DrowEE8grow_oneB18_"

end

/-! ## The cuts' shapes -/

public section

theorem rsp_mkCut {D : List (Nat × Nat × Nat)} {i : Nat} {more : List (Nat × Nat)}
    {regs : List (Reg64 × Sym)} {ws : List Write} {al : List (Sym × Nat × Int)} {ret : Nat}
    {ro : List Nat} : (mkCut D i more regs ws al ret ro).S.reg .rsp = some (.ptr 0 8) := rfl

theorem ro2_mkCut {D : List (Nat × Nat × Nat)} {i : Nat} {more : List (Nat × Nat)}
    {regs : List (Reg64 × Sym)} {ws : List Write} {al : List (Sym × Nat × Int)} {ret : Nat}
    {ro : List Nat} : 2 ∈ (mkCut D i more regs ws al ret ro).ro := List.mem_cons_self

/-- Region `3 + j` of a cut without read-only regions beside the GOT slot is born. -/
theorem mem_born {D : List (Nat × Nat × Nat)} {i : Nat} {more : List (Nat × Nat)}
    {regs : List (Reg64 × Sym)} {ws : List Write} {al : List (Sym × Nat × Int)} {ret : Nat}
    {j : Nat} (hj : j < more.length) : 3 + j ∈ (mkCut D i more regs ws al ret []).born := by
  simp only [mkCut]
  exact List.mem_filter.2 ⟨List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩, by simp⟩

end

end ProverX64V3Clmul.Execute.SegWalk.RowKit
