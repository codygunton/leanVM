module

public import Elf.X64.Sym.Walk
public import Elf.X64.Sym.Cfg.Frame

/-!
# `GatheredPass::run`'s closure: a streamed drain's loops, for any of the five copies

rustc emits the streamed drain (`Stream::copy_lines` over the group's rows) five times, with the same inner loop
and different registers around it (`StreamSite`). A row of `K` lines goes out line by line, 64 bytes each by two
`vmovntdq`: the outer loop's head sets the row's source cursor, end and first word (`outOk`), the inner loop copies
a line (`innerOk`), the row's tail counts the lines left and takes the next row or leaves (`tailOk`).

The three walks run from states of their own (`headS`, `innerS`, `tailS`), each region a word or a line:
the frame's word the head reads (`fo` above RSP); the pass's `piece_stride`, the line and its place.
-/

namespace ProverX64V3Clmul.Ntt.Gathered

open NativeRustcX64 NativeRustcX64.Sym

@[expose] public section

/-! ## Values -/

section
variable [Kraken.Labels] {env : Env}

theorem ev_add (a b : Sym) : (Sym.bin .add .W64 a b).eval env = a.eval env + b.eval env := by
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]

theorem ev_sub (a b : Sym) : (Sym.bin .sub .W64 a b).eval env = a.eval env - b.eval env := by
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]

theorem ev_mul (a b : Sym) : (Sym.bin .mul .W64 a b).eval env = a.eval env * b.eval env := by
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]

theorem ev_lit (n : Nat) : (Sym.lit n).eval env = BitVec.ofNat 64 n := rfl

theorem ev_reg (r : Reg64) : (Sym.reg r).eval env = env.regs r := rfl

/-- An equality test. -/
theorem ev_eq (a b : Sym) : (SBool.cmp .eq .W64 a b).eval env = decide (a.eval env = b.eval env) := by
  simp only [SBool.eval, CmpOp.apply, low_W64]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]

/-- An unsigned comparison. -/
theorem ev_ult (a b : Sym) :
    (SBool.cmp .ult .W64 a b).eval env = decide ((a.eval env).toNat < (b.eval env).toNat) := by
  simp only [SBool.eval, CmpOp.apply, low_W64, BitVec.ult]

end

/-! ## A copy of the loops -/

/-- **A copy of the streamed drain's loops** in the closure, by directives and registers:
- `head`: a row's head; `inner`: a line's; `tail`: after a row's lines; `exit`: after the last row;
- `e`: the source's cursor between the rows, the row's end in its lines; `c`: the row;
- `st`: the register of the rows' stride, saved in `tmp` over the row's lines; `none` when the frame's word `fo`
  above RSP holds it;
- `reload`: the row's head reads the pass's address from the frame's word `fo` into R15;
- `keep`: registers no directive of the loops writes. -/
structure StreamSite where
  head : Nat
  inner : Nat
  tail : Nat
  exit : Nat
  e : Reg64
  c : Reg64
  st : Option Reg64
  tmp : Reg64
  reload : Bool
  fo : Nat
  keep : List Reg64

namespace StreamSite

variable (L : StreamSite)

/-- The rows' stride in words, at a row's head. -/
def strideS : Sym := match L.st with
  | some r => .reg r
  | none => .load 0 0 8

/-- The pass's address after a row's head. -/
def passS : Sym := if L.reload then .load 0 0 8 else .reg .r15

/-- At a row's head: the frame's word at `fo` above RSP (region `0`). -/
def headS : SState := initRo [0] [8] [(.rsp, .ptr 0 (-(L.fo : Int)))]

/-- The row's first word in the window. -/
def rowS' : Sym :=
  .bin .add .W64 (.reg .rdx) (.bin .mul .W64 (.bin .mul .W64 (.reg L.c) L.strideS) (.lit 8))

/-- A register the row's head keeps. -/
def headKeep : List Reg64 := [.rax, .rcx, .rdx, .rsi, L.c] ++ L.keep

/-- **A row's head**: to the row's first line, R9 and `e` the row's source and its end, R10 its place, R11 `0`. -/
def outOk (lv : List Leaf) : Bool :=
  lv.all fun lf ↦ lf.stop == .at L.inner && lf.S.mem == [] && lf.S.reg .rsp == some (.ptr 0 (-(L.fo : Int))) &&
    lf.S.reg .r9 == some (.reg L.e) && lf.S.reg L.e == some (.bin .add .W64 (.reg .rsi) (.reg L.e)) &&
    lf.S.reg .r10 == some L.rowS' && lf.S.reg .r11 == some (.lit 0) && lf.S.reg .r15 == some L.passS &&
    (L.st.isNone || lf.S.reg L.tmp == some L.strideS) && L.headKeep.all fun r ↦ lf.S.reg r == some (.reg r)

/-- A line's place in the window: R10 plus `8 · piece_stride · R11`. -/
def dstS : Sym :=
  .bin .add .W64 (.reg .r10) (.bin .mul .W64 (.bin .mul .W64 (.reg .r11) (.load 0 0 8)) (.lit 8))

/-- At a line: the pass's `piece_stride` (region `0`), the line (`1`, at R9), its place (`2`, 32-aligned). -/
def innerS : SState :=
  initRo [0, 1] [8, 64, 64] [(.r15, .ptr 0 (-184)), (.r9, .ptr 1 0)] [] [alignFactAt 2 0 32]
    [(dstS, 2, 0), (.bin .add .W64 (.lit 32) dstS, 2, 32)]

/-- The registers a line keeps. -/
def innerKeep : List Reg64 := [.rax, .rcx, .rdx, .rsi, .r10, L.e, L.c] ++
    (if L.st.isSome then [L.tmp] else []) ++ L.keep

/-- After the line: more lines in the row. -/
def moreC : SBool := .not (.cmp .eq .W64 (.ptr 1 64) (.reg L.e))

/-- **A line**: copied to its place, R9 and R11 one line on, then the next line or the row's tail. -/
def innerOk (lv : List Leaf) : Bool :=
  lv.all fun lf ↦ lf.S.reg .r9 == some (.ptr 1 64) && lf.S.reg .r11 == some (.bin .add .W64 (.reg .r11) (.lit 1)) &&
    lf.S.reg .r15 == some (.ptr 0 (-184)) && lf.S.reg .rsp == some (.reg .rsp) &&
    L.innerKeep.all (fun r ↦ lf.S.reg r == some (.reg r)) &&
    writesWithin lf.S [(2, 0, 64)] &&
    (List.range 64).all (fun i ↦ findWrite 2 i lf.S.mem == some (.load 1 (8 * (i / 8)) 8, i % 8)) &&
    ((lf.conds == [(L.moreC, true)] && lf.stop == .at L.inner) ||
      (lf.conds == [(L.moreC, false)] && lf.stop == .at L.tail))

/-- The registers a row's tail keeps. -/
def tailKeep : List Reg64 := [.rcx, .rdx, .rsi, .rsp, .r15, L.e] ++ L.keep

/-- The lines left after the row. -/
def leftS : Sym := .bin .sub .W64 (.reg .rax) (.reg .rcx)

/-- After a row: at least one more row's lines are left. -/
def nextC : SBool := .or (.cmp .ult .W64 (.reg .rcx) leftS) (.cmp .eq .W64 (.reg .rcx) leftS)

/-- **A row's tail**: the lines left, the next row's index, the stride back; to the next row's head or the exit. -/
def tailOk (lv : List Leaf) : Bool :=
  lv.all fun lf ↦ lf.S.mem == [] && lf.S.reg .rax == some leftS &&
    lf.S.reg L.c == some (.bin .add .W64 (.reg L.c) (.lit 1)) &&
    (match L.st with
      | some r => lf.S.reg r == some (.reg L.tmp)
      | none => true) &&
    L.tailKeep.all (fun r ↦ lf.S.reg r == some (.reg r)) &&
    ((lf.conds == [(nextC, true)] && lf.stop == .at L.head) ||
      (lf.conds == [(nextC, false)] && lf.stop == .at L.exit))

/-- **A copy's walks** in `code`, with their checks. -/
structure Code (code : List Directive) where
  jt : List (Nat × Nat)
  cuts : List Nat
  lvO : List Leaf
  wO : run code jt cuts L.head L.headS = some lvO
  okO : L.outOk lvO = true
  lvI : List Leaf
  wI : run code jt cuts L.inner innerS = some lvI
  okI : L.innerOk lvI = true
  lvT : List Leaf
  wT : run code jt cuts L.tail (init []) = some lvT
  okT : L.tailOk lvT = true

end StreamSite

end

end ProverX64V3Clmul.Ntt.Gathered
