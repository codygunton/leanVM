module

public import Elf.X64.Sym.Walk
public import Elf.X64.Sym.Cfg.Frame

/-!
# `GatheredPass::run`'s closure: a plain drain's loops, for any of the five copies

rustc emits the plain drain (`copy_from_nonoverlapping` over the group's rows, in pieces) five times
(`PieceSite`): a row's head spills its cursors and calls `memcpy` on the row's first piece (`headOk`); after a call the
code goes on to the row's next piece, or reloads the cursors one row on and takes the next row or leaves (`retOk`).

Both walks run from one state (`frS`): the frame from the return address's slot, 8 bytes below RSP (region `0`), and
`memcpy`'s GOT slot (region `1`, read-only).
-/

namespace ProverX64V3Clmul.Ntt.Gathered

open NativeRustcX64 NativeRustcX64.Sym

@[expose] public section

/-- The bytes of the frame a plain drain uses, from the return address's slot. -/
abbrev frN : Nat := 176

/-- **The state of the plain drains' walks**: RSP `8` bytes into the frame, `memcpy`'s GOT slot. -/
def frS : SState :=
  { initRo [1] [frN, 8] [(.rsp, .ptr 0 8)] [("memcpy@GOTPCREL", 1)] with known := [⟨1, 0, 8, .label "memcpy"⟩] }

/-- **A copy of the plain drain's loops** in the closure, by directives, registers and frame offsets (above RSP):
- `head`: a row's head; `ret`: after `memcpy`; `exit`: after the last row;
- at a row's head: `rem` the words left, `dstH` the row's place, `srcH` its words;
- in a row: `iRem` the words left, `dst`, `src` the piece's cursors; over all rows `pc` the piece's words, `by` its
  bytes, `st` the pieces' stride in bytes;
- the head's spills: `sRem`, `sDst`, `sSrc`;
- the words it reads: `oW` a row's words, less a partial piece, `oRW` a row's words, `oRB` its bytes, `oST` the
  rows' stride in bytes; `rl` a register the row's end reloads, and from where;
- `keep`: registers the loops leave alone, the calls keeping them. -/
structure PieceSite where
  head : Nat
  ret : Nat
  exit : Nat
  rem : Reg64
  dstH : Reg64
  srcH : Reg64
  iRem : Reg64
  pc : Reg64
  dst : Reg64
  src : Reg64
  by_ : Reg64
  st : Reg64
  sRem : Nat
  sDst : Nat
  sSrc : Nat
  oW : Nat
  oRW : Nat
  oRB : Nat
  oST : Nat
  rl : List (Reg64 × Nat)
  keep : List Reg64

namespace PieceSite

variable (L : PieceSite)

/-- The spill slots. -/
def slots : List Nat := [L.sRem, L.sDst, L.sSrc]

/-- The frame's words the loops read and never write. -/
def reads : List Nat := [L.oW, L.oRW, L.oRB, L.oST] ++ L.rl.map (·.2)

/-- The frame's word at offset `o` above RSP. -/
def fw (o : Nat) : Sym := .load 0 (o + 8) 8

/-- The registers of a piece's call the callee keeps. -/
def callRegs : List Reg64 := [L.pc, L.by_, L.st] ++ L.keep

/-- The spill slots and the reads: within the frame, apart from one another; the registers of a call callee-saved. -/
def wellFormed : Bool :=
  L.slots.all (fun s ↦ decide (s + 16 ≤ frN)) && L.reads.all (fun o ↦ decide (o + 16 ≤ frN)) &&
    L.reads.all (fun o ↦ L.slots.all fun s ↦ decide (o + 8 ≤ s ∨ s + 8 ≤ o)) &&
    decide (L.sRem + 8 ≤ L.sDst ∨ L.sDst + 8 ≤ L.sRem) && decide (L.sRem + 8 ≤ L.sSrc ∨ L.sSrc + 8 ≤ L.sRem) &&
    decide (L.sDst + 8 ≤ L.sSrc ∨ L.sSrc + 8 ≤ L.sDst) &&
    ([L.iRem, L.dst, L.src] ++ L.callRegs).all fun r ↦ calleeSaved r

/-- A call of `memcpy` on a piece at `d` from `s`, `n` words left in the row after it. -/
def callOk (S : SState) (d s n : Sym) : Bool :=
  S.reg .rdi == some d && S.reg .rsi == some s && S.reg .rdx == some (.reg L.by_) && S.reg .rsp == some (.ptr 0 0) &&
    S.reg L.dst == some d && S.reg L.src == some s && S.reg L.iRem == some n &&
    L.callRegs.all fun r ↦ S.reg r == some (.reg r)

/-- The slot `o` holds the register `r`. -/
def spilled (S : SState) (o : Nat) (r : Reg64) : Bool :=
  (List.range 8).all fun u ↦ findWrite 0 (o + 8 + u) S.mem == some (.reg r, u)

/-- **A row's head**: the cursors spilled, `memcpy` called on the row's first piece. -/
def headOk (lv : List Leaf) : Bool :=
  lv.all fun lf ↦ lf.stop == .call "memcpy" L.ret &&
    L.callOk lf.S (.reg L.dstH) (.reg L.srcH) (.bin .sub .W64 (fw L.oW) (.reg L.pc)) &&
    spilled lf.S L.sRem L.rem && spilled lf.S L.sDst L.dstH && spilled lf.S L.sSrc L.srcH &&
    writesWithin lf.S [(0, 0, 8), (0, L.sRem + 8, L.sRem + 16), (0, L.sDst + 8, L.sDst + 16),
      (0, L.sSrc + 8, L.sSrc + 16)]

/-- At least one more piece in the row. -/
def pieceC : SBool :=
  .or (.cmp .ult .W64 (.reg L.pc) (.reg L.iRem)) (.cmp .eq .W64 (.reg L.pc) (.reg L.iRem))

/-- The words left after the row. -/
def leftS : Sym := .bin .sub .W64 (fw L.sRem) (fw L.oRW)

/-- At least one more row. -/
def rowC : SBool := .or (.cmp .ult .W64 (fw L.oRW) L.leftS) (.cmp .eq .W64 (fw L.oRW) L.leftS)

/-- **After a call**: the row's next piece; or, the row done, the cursors one row on and the next row's head, or
the exit. -/
def retOk (lv : List Leaf) : Bool :=
  lv.all fun lf ↦
    (lf.conds == [(L.pieceC, true)] && lf.stop == .call "memcpy" L.ret &&
      L.callOk lf.S (.bin .add .W64 (.reg L.st) (.reg L.dst)) (.bin .add .W64 (.reg L.by_) (.reg L.src))
        (.bin .sub .W64 (.reg L.iRem) (.reg L.pc)) && writesWithin lf.S [(0, 0, 8)]) ||
    (lf.S.mem == [] && lf.S.reg .rsp == some (.ptr 0 8) && L.callRegs.all (fun r ↦ lf.S.reg r == some (.reg r)) &&
      lf.S.reg L.rem == some L.leftS && lf.S.reg L.dstH == some (.bin .add .W64 (fw L.oST) (fw L.sDst)) &&
      lf.S.reg L.srcH == some (.bin .add .W64 (fw L.oRB) (fw L.sSrc)) &&
      L.rl.all (fun p ↦ lf.S.reg p.1 == some (fw p.2)) &&
      ((lf.conds == [(L.rowC, true), (L.pieceC, false)] && lf.stop == .at L.head) ||
        (lf.conds == [(L.rowC, false), (L.pieceC, false)] && lf.stop == .at L.exit)))

/-- **A copy's walks** in `code`, with their checks. -/
structure Code (code : List Directive) where
  jt : List (Nat × Nat)
  cuts : List Nat
  lvH : List Leaf
  wH : run code jt cuts L.head frS = some lvH
  okH : L.headOk lvH = true
  lvR : List Leaf
  wR : run code jt cuts L.ret frS = some lvR
  okR : L.retOk lvR = true
  wf : L.wellFormed = true

end PieceSite

end

end ProverX64V3Clmul.Ntt.Gathered
