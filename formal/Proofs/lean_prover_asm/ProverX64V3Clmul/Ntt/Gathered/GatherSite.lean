module

public import ProverX64V3Clmul.Ntt.Gathered.PieceSite

/-!
# `GatheredPass::run`'s closure: a gather's loop, for either of the two copies

`GatheredPass::gather` copies a group's rows from the window to a buffer, a row a call of `memcpy`: once for the
replicas (into the scratch), once in place (into the stage) (`GatherSite`). A row's head counts the words left and calls
`memcpy` (`headOk`); after the call the cursors go one row on, to the next row's head or the exit (`retOk`). The walks
run from the plain drains' state (`frS`).
-/

namespace ProverX64V3Clmul.Ntt.Gathered

open NativeRustcX64 NativeRustcX64.Sym

@[expose] public section

/-- **A copy of the gather's loop**: `rem` the words left, `pc` a row's words, `dst`, `src` the cursors, `by` a row's
bytes; `oPc` the frame's word that holds a row's words, if the head reads them; `stR` the register of the rows' stride
in bytes, or `oSt` the frame's word; `ind` when the code calls through R12; `keep` as a `PieceSite`'s. -/
structure GatherSite where
  head : Nat
  ret : Nat
  exit : Nat
  rem : Reg64
  pc : Reg64
  dst : Reg64
  src : Reg64
  by_ : Reg64
  oPc : Option Nat
  st : Reg64 ⊕ Nat
  ind : Bool
  keep : List Reg64

namespace GatherSite

variable (L : GatherSite)

/-- A row's words, at the head. -/
def pcS : Sym := match L.oPc with
  | some o => PieceSite.fw o
  | none => .reg L.pc

/-- The rows' stride in bytes. -/
def stS : Sym := match L.st with
  | .inl r => .reg r
  | .inr o => PieceSite.fw o

/-- The registers over all rows. -/
def rowRegs : List Reg64 := (match L.st with
  | .inl r => [r]
  | .inr _ => []) ++ (if L.ind then [.r12] else []) ++ L.keep

/-- The frame's words the loop reads. -/
def reads : List Nat := L.oPc.toList ++ (match L.st with
  | .inl _ => []
  | .inr o => [o])

/-- The reads within the frame; the registers of a call callee-saved. -/
def wellFormed : Bool :=
  L.reads.all (fun o ↦ decide (o + 16 ≤ frN)) &&
    ([L.rem, L.pc, L.dst, L.src, L.by_] ++ L.rowRegs).all fun r ↦ calleeSaved r

/-- **A row's head**: `memcpy` called on the row. -/
def headOk (lv : List Leaf) : Bool :=
  lv.all fun lf ↦ lf.stop == (if L.ind then .callAt (.reg .r12) L.ret else .call "memcpy" L.ret) &&
    lf.S.reg .rdi == some (.reg L.dst) && lf.S.reg .rsi == some (.reg L.src) &&
    lf.S.reg .rdx == some (.bin .mul .W64 L.pcS (.lit 8)) && lf.S.reg .rsp == some (.ptr 0 0) &&
    lf.S.reg L.by_ == some (.bin .mul .W64 L.pcS (.lit 8)) && lf.S.reg L.pc == some L.pcS &&
    lf.S.reg L.dst == some (.reg L.dst) && lf.S.reg L.src == some (.reg L.src) &&
    lf.S.reg L.rem == some (.bin .sub .W64 (.reg L.rem) L.pcS) &&
    L.rowRegs.all (fun r ↦ lf.S.reg r == some (.reg r)) && writesWithin lf.S [(0, 0, 8)]

/-- At least one more row. -/
def rowC : SBool :=
  .or (.cmp .ult .W64 (.reg L.pc) (.reg L.rem)) (.cmp .eq .W64 (.reg L.pc) (.reg L.rem))

/-- **After a call**: the cursors one row on, the next row's head or the exit. -/
def retOk (lv : List Leaf) : Bool :=
  lv.all fun lf ↦ lf.S.mem == [] && lf.S.reg .rsp == some (.ptr 0 8) && lf.S.reg L.rem == some (.reg L.rem) &&
    lf.S.reg L.pc == some (.reg L.pc) && lf.S.reg L.dst == some (.bin .add .W64 (.reg L.by_) (.reg L.dst)) &&
    lf.S.reg L.src == some (.bin .add .W64 L.stS (.reg L.src)) &&
    L.rowRegs.all (fun r ↦ lf.S.reg r == some (.reg r)) &&
    ((lf.conds == [(L.rowC, true)] && lf.stop == .at L.head) ||
      (lf.conds == [(L.rowC, false)] && lf.stop == .at L.exit))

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

end GatherSite

end

end ProverX64V3Clmul.Ntt.Gathered
