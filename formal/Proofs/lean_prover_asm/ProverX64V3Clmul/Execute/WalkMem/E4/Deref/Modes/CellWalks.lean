module

public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Modes.States
public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Modes.CellCopy
public import ProverX64V3Clmul.Execute.WalkMem.Jt
public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Modes.Kit
public import ProverX64V3Clmul.Execute.WalkMem.E3.Set.Walks
public meta import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Modes.States
public meta import ProverX64V3Clmul.Execute.WalkMem.Jt
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `walk::<Mem>`'s `Deref` handler (x86-64): the `Cell` mode's walks

From the cell reads (`4981`: `a2`, R13; `5190`: `a3`, R15) to the cuts the `Cell` mode needs:

| walk | from | to |
|---|---|---|
| `w4981`, `w5190` | a cell's read | `Mem::link` (`5259`), the other cell (`5190`), `Mem::grow` (`6937`, `6949`), the put (`5007`, `5216`) |
| `w6938`, `w6950` | `Mem::grow`'s return | the put |
| `w5007`, `w5216` | the put (`a3` in R15, `a2` in R13), the word at `1024(%rsp)` | stored (`5246`), `Mem::spread` (`5043`, `6969`), `Mem::conflict` (`6868`, `6913`) |
| `w5246` | stored, not linked, RAX `Ok`'s niche | the bumps (`5262`) |
| `w6869`, `w6914` | `Mem::conflict`'s return | the error exit (`7658`) |
| `w5044`, `w6970` | `Mem::spread`'s return | the bumps, the error exit |

The calls are the shared walks `wC<i>` (`Modes.Walks`). The leaves' facts are decided here, in the
walks' own module.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Modes

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem

set_option Elab.async false

sym_walk w4981 := run code jt [5007, 5190, 5043, 5050, 5112, 5119, 5181, 5259, 6775, 6796, 6816, 6826, 6836, 6842, 6868, 6913, 6937, 6949, 6969, 8085, 8376] 4981 (sRead .r13)
sym_walk w5190 := run code jt [5216, 5043, 5050, 5112, 5119, 5181, 5259, 6775, 6796, 6816, 6826, 6836, 6842, 6868, 6913, 6937, 6949, 6969, 8085, 8376] 5190 (sRead .r15)
sym_walk w6938 := run code jt [5007, 5043, 5050, 5112, 5119, 5181, 5259, 6775, 6796, 6816, 6826, 6836, 6842, 6868, 6913, 6937, 6949, 6969, 8085, 8376] 6938 sNone
sym_walk w6950 := run code jt [5216, 5043, 5050, 5112, 5119, 5181, 5259, 6775, 6796, 6816, 6826, 6836, 6842, 6868, 6913, 6937, 6949, 6969, 8085, 8376] 6950 sNone
sym_walk w5007 := run code jt [5246, 5262, 7658, 5043, 5050, 5112, 5119, 5181, 5259, 6775, 6796, 6816, 6826, 6836, 6842, 6868, 6913, 6937, 6949, 6969, 8085, 8376] 5007 (sPut .r15)
sym_walk w5216 := run code jt [5246, 5262, 7658, 5043, 5050, 5112, 5119, 5181, 5259, 6775, 6796, 6816, 6826, 6836, 6842, 6868, 6913, 6937, 6949, 6969, 8085, 8376] 5216 (sPut .r13)
sym_walk w5246 := run code jt [5262, 7658, 5043, 5050, 5112, 5119, 5181, 5259, 6775, 6796, 6816, 6826, 6836, 6842, 6868, 6913, 6937, 6949, 6969, 8085, 8376] 5246 sNone
sym_walk w6869 := run code jt [5262, 7658, 5043, 5050, 5112, 5119, 5181, 5259, 6775, 6796, 6816, 6826, 6836, 6842, 6868, 6913, 6937, 6949, 6969, 8085, 8376] 6869 sNone
sym_walk w6914 := run code jt [5262, 7658, 5043, 5050, 5112, 5119, 5181, 5259, 6775, 6796, 6816, 6826, 6836, 6842, 6868, 6913, 6937, 6949, 6969, 8085, 8376] 6914 sNone
sym_walk w5044 := run code jt [5262, 7658, 5043, 5050, 5112, 5119, 5181, 5259, 6775, 6796, 6816, 6826, 6836, 6842, 6868, 6913, 6937, 6949, 6969, 8085, 8376] 5044 sNone
sym_walk w6970 := run code jt [5262, 7658, 5043, 5050, 5112, 5119, 5181, 5259, 6775, 6796, 6816, 6826, 6836, 6842, 6868, 6913, 6937, 6949, 6969, 8085, 8376] 6970 sNone

@[expose] public section

/-! ## The leaves' kinds -/

/-- The cell's word spilled from region `6` to `1024(%rsp)` and `1680(%rsp)` (region `0`'s `1032`,
`1688`). -/
def spills (S : SState) : Prop :=
  (∀ i < 8, findWrite 0 (1032 + i) S.mem = some (.load 6 0 8, i)) ∧
  (∀ i < 8, findWrite 0 (1040 + i) S.mem = some (.load 6 8 8, i)) ∧
  (∀ i < 8, findWrite 0 (1048 + i) S.mem = some (.load 6 16 8, i)) ∧
  (∀ i < 8, findWrite 0 (1688 + i) S.mem = some (.load 6 0 8, i)) ∧
  (∀ i < 8, findWrite 0 (1696 + i) S.mem = some (.load 6 8 8, i)) ∧
  (∀ i < 8, findWrite 0 (1704 + i) S.mem = some (.load 6 16 8, i))


instance instDecidableCellSpills (S : SState) : Decidable (spills S) := by unfold spills; infer_instance

/-- The spills' ranges. -/
def spillLim : List (Nat × Nat × Nat) := [(0, 1032, 1056), (0, 1688, 1712)]

/-- **A leaf back at `R`** whose writes `lim` (region `0` or `2`) are spills off the locals, the
bytecode count's and the read count's slots (`ModeRun.leaf`'s conditions, no extra region). -/
abbrev spillLeaf (S : SState) (lim : List (Nat × Nat × Nat)) : Prop :=
  S.reg .rsp = some (.ptr 0 8) ∧ writesWithin S lim = true ∧ frameFree false [] lim = true ∧
    countFree lim [] = true ∧ slotOff 720 8 lim [] = true

/-- The registers a leaf keeps. -/
abbrev keeps (S : SState) (rs : List Reg64) : Prop := ∀ r ∈ rs, S.reg r = some (.reg r)


/-- **A cell's read** at a `Cell` cut: R11 the `Mem`, the cells' registers kept. -/
abbrev cellKept (S : SState) : Prop :=
  S.reg .r11 = some (.ptr 2 0) ∧ keeps S [.r13, .r14, .r15, .r10, .rbx]

/-- **At a put's cut** (`5007`, `5216`) for the cell in `r`: R12 its page. -/
abbrev putRegs (S : SState) (r : Reg64) : Prop :=
  cellKept S ∧ S.reg .r12 = some (.bin .shr .W32 (.un .trunc .W32 (.reg r)) (.lit 16))

/-- **At `Mem::conflict`'s or `Mem::spread`'s call** (a cut before it): RDI the result at
`144(%rsp)`, RSI the `Mem`, EDX the cell (`ri`'s low half), RCX the word's slot `ov`. -/
abbrev errCall (S : SState) (ri : Reg64) (ov : Nat) : Prop :=
  S.reg .rdi = some (.ptr 0 152) ∧ S.reg .rsi = some (.ptr 2 0) ∧
    S.reg .rdx = some (.un .trunc .W32 (.reg ri)) ∧ S.reg .rcx = some (.ptr 0 (ov + 8)) ∧
    keeps S [.r13, .r15]

/-- **The store** of the cell (region `6`) from the word at `1024(%rsp)`: its lanes, the state
`2`, its count untouched (`On.store_leaf`'s conditions). -/
def storeLeaf (S : SState) : Prop :=
  S.reg .rsp = some (.ptr 0 8) ∧ writesWithin S [(6, 0, 24), (6, 28, 29)] = true ∧
    (∀ i < 8, findWrite 6 (0 + i) S.mem = some (.load 0 1032 8, i)) ∧
    (∀ i < 8, findWrite 6 (8 + i) S.mem = some (.load 0 1040 8, i)) ∧
    (∀ i < 8, findWrite 6 (16 + i) S.mem = some (.load 0 1048 8, i)) ∧
    (∀ i < 4, findWrite 6 (24 + i) S.mem = none) ∧ findWrite 6 28 S.mem = some (.lit 2, 0)

instance instDecidableCellStore (S : SState) : Decidable (storeLeaf S) := by unfold storeLeaf; infer_instance

/-- **At the bumps** (`5262`): a spill leaf at `47(%rsp)`'s byte, RSI the `Mem`, R13 and R15
kept. -/
abbrev tailLeaf (S : SState) : Prop :=
  spillLeaf S [(0, 47, 48)] ∧ S.reg .rsi = some (.ptr 2 0) ∧ keeps S [.r13, .r15]

/-- The error's frame stagings (`464(%rsp)`, `752(%rsp)`). -/
def errLim : List (Nat × Nat × Nat) := [(0, 472, 567), (0, 760, 855)]

/-- **At the error exit** (`7658`): the result's 104 bytes the error's at `144(%rsp)`
(`copiesAt'`), the frame written only in the stagings. -/
abbrev errLeaf (S : SState) : Prop :=
  S.reg .rsp = some (.ptr 0 8) ∧ writesWithin S (errLim ++ [(1, 0, 104)]) = true ∧
    frameFree false [] errLim = true ∧ copiesAt' S.mem 1 0 104 152 = true


/-! ## The leaves by kind

A walk's leaves are checked by kind, whatever their order: after a call that returns a
`Result<(), ExecError>` at `144(%rsp)` (`Ok` its niche `2^64 - 1` in the first word), every leaf
either says which way the niche went (`saysEq`, `saysNe`) and is excluded, or is the bumps (the
niche `Ok`) or the error exit (an error). -/

/-- **The conditions hold `p`**: `p` itself, or `q` the other way round when `p` is `not q` (the
walk records a test either way). -/
def hasC (cs : List (SBool × Bool)) (p : SBool × Bool) : Bool :=
  cs.contains p || match p.1 with
    | .not q => cs.contains (q, !p.2)
    | _ => false

/-- `Ok`'s niche, the first word `2^64 - 1`. -/
abbrev nicheM : Nat := 18446744073709551615

/-- The niche's test on `t`. -/
def eqM (t : Sym) : SBool := .cmp .eq .W64 t (.lit nicheM)

/-- The conditions say `t` is the niche. -/
def saysEq (t : Sym) (cs : List (SBool × Bool)) : Bool :=
  hasC cs (eqM t, true) || hasC cs (.not (eqM t), false)

/-- The conditions say `t` is not the niche. -/
def saysNe (t : Sym) (cs : List (SBool × Bool)) : Bool :=
  hasC cs (eqM t, false) || hasC cs (.not (eqM t), true)

/-- A leaf at a cut (no call, no return). -/
def atStop : Stop → Bool
  | .at _ => true
  | _ => false

/-- **`t` the niche**: every leaf is the bumps or says `t` is not the niche. -/
def okLeaves (t : Sym) (lv : List Leaf) : Bool :=
  lv.all fun lf ↦ atStop lf.stop && ((lf.stop == .at 5262 && decide (tailLeaf lf.S) &&
    saysEq t lf.conds) || saysNe t lf.conds)

/-- **`t` not the niche**: every leaf is the error exit or says `t` is the niche. -/
def errLeaves (t : Sym) (lv : List Leaf) : Bool :=
  lv.all fun lf ↦ atStop lf.stop && ((lf.stop == .at 7658 && decide (errLeaf lf.S) &&
    saysNe t lf.conds) || saysEq t lf.conds)

/-- The cell's state against `2` (written), as the put tests it. -/
def cSt (b : Bool) : SBool × Bool := (.not (.cmp .eq .W8 (.un (.zext .W8) .W32 (.load 6 28 1)) (.lit 2)), b)

/-- The cell's lane at `off` against the word's lane `t`. -/
def cLane (off : Nat) (t : Sym) (b : Bool) : SBool × Bool :=
  (.not (.cmp .eq .W64 (.load 6 off 8) t), b)

/-- The linked test's value: the low byte of a merge into `x` of the old state's `linked`
(`lkRcx` for `x` the state, CL; `Pc`'s and `Fp`'s put merge into the cell's address, AL). -/
def lkOf (x : Sym) : Sym :=
  .bin .merge .W8 x
    (.ite (.cmp .eq .W8 (.un (.zext .W8) .W32 (.load 6 28 1)) (.lit 1)) (.lit 1) (.lit 0))

/-- Whether the cell was linked. -/
def cLink (x : Sym) (b : Bool) : SBool × Bool := (.not (.cmp .eq .W8 (lkOf x) (.lit 1)), b)

/-- **How a put's code is laid out**: the word's lanes as it compares them (`lanes`), the merge
its linked test reads (`lk`), where it goes stored and not linked (`jOk`, a register's value
there `okR`), the word's slot `Mem::spread` takes (`ovS`), and the register of the bounds check (`pg`), if not
the calls'. -/
structure PutKind where
  lanes : Sym × Sym × Sym
  lk : Sym
  jOk : Nat
  okR : Reg64 × Sym
  ovS : Nat
  pg : Option Reg64

/-- `Cell`'s put (`5007`, `5216`): the word at `1024(%rsp)` (region `0`'s `1032`), CL; stored and
not linked, the join `5246` with RAX `Ok`'s niche; the word for `Mem::spread` at `1680(%rsp)`. -/
def cellKind : PutKind :=
  ⟨(.load 0 1032 8, .load 0 1040 8, .load 0 1048 8), .un (.zext .W8) .W32 (.load 6 28 1), 5246,
    (.rax, .lit nicheM), 1680, none⟩

/-- `Pc`'s and `Fp`'s put (`5074`, `5143`): `g^k` at `112(%rsp)` (region `0`'s `120`), then `0`,
`0`; AL; stored and not linked, the bumps (`5262`) with RSI the `Mem`; the word for
`Mem::spread` at `1024(%rsp)`. -/
def powKind : PutKind :=
  ⟨(.load 0 120 8, .lit 0, .lit 0), cellOf 5 (.reg .r13), 5262, (.rsi, .ptr 2 0), 1024, some .r13⟩

/-- The conditions say the cell is not written, or holds the word whose lanes are `t`. -/
def noConf (t : Sym × Sym × Sym) (cs : List (SBool × Bool)) : Bool :=
  hasC cs (cSt true) ||
    (hasC cs (cLane 0 t.1 false) && hasC cs (cLane 8 t.2.1 false) &&
      hasC cs (cLane 16 t.2.2 false))

/-- The conditions say the cell is written with another word. -/
def conf (t : Sym × Sym × Sym) (cs : List (SBool × Bool)) : Bool :=
  hasC cs (cSt false) && (hasC cs (cLane 0 t.1 true) ||
    hasC cs (cLane 8 t.2.1 true) || hasC cs (cLane 16 t.2.2 true))

/-- The page of the cell in `ri` not below the pages' count: the bounds check's failure. -/
def pastC (ri : Reg64) : SBool :=
  .not (.cmp .ult .W64 (.bin .shr .W32 (.un .trunc .W32 (.reg ri)) (.lit 16)) (.load 2 16 8))

/-- **A put's leaves** (`pk`), `ri` the cell's register for the calls: stored and not linked
(`pk.jOk`); stored and linked (`Mem::spread`'s call `jSp`); a conflict (`Mem::conflict`'s call
`jCf`, no store, the word at `1024(%rsp)`); or the bounds panic (`8085`), under the page past the table
(dead: the cell is below `used`). -/
def putLeaves (pk : PutKind) (ri : Reg64) (jSp jCf : Nat) (lv : List Leaf) : Bool :=
  lv.all fun lf ↦ atStop lf.stop && (
    (lf.stop == .at pk.jOk && decide (storeLeaf lf.S) && lf.S.reg pk.okR.1 == some pk.okR.2 &&
      decide (keeps lf.S [.r13, .r15]) && noConf pk.lanes lf.conds &&
      hasC lf.conds (cLink pk.lk true)) ||
    (lf.stop == .at jSp && decide (storeLeaf lf.S) && decide (errCall lf.S ri pk.ovS) &&
      noConf pk.lanes lf.conds && hasC lf.conds (cLink pk.lk false)) ||
    (lf.stop == .at jCf && lf.S.mem == [] && lf.S.reg .rsp == some (.ptr 0 8) &&
      decide (errCall lf.S ri 1024) && conf pk.lanes lf.conds) ||
    (lf.stop == .at 8085 && hasC lf.conds (pastC (pk.pg.getD ri), true)))

/-! ## The reads' leaves -/

/-- The page test of the cell in `r`: `a >> 16` below the page table's length. -/
def pgS (r : Reg64) : SBool :=
  .cmp .ult .W64 (.bin .shr .W32 (.un .trunc .W32 (.reg r)) (.lit 16)) (.load 2 16 8)

/-- The cover test of the cell in `r`: `used` (RAX) at most it. -/
def geS (r : Reg64) : SBool :=
  .or (.cmp .ult .W64 (.reg .rax) (.reg r)) (.cmp .eq .W64 (.reg .rax) (.reg r))

/-- The read cell's state against `2` (written). -/
def wrS : SBool := .cmp .eq .W8 (.load 6 28 1) (.lit 2)

/-- **At `Mem::link`'s call** (`5259`): RDI the `Mem`, ESI `a2` (R14), EDX `a3` (RBX), R13 and R15
kept, no store. -/
abbrev linkLeaf (S : SState) : Prop :=
  spillLeaf S [] ∧ S.reg .rdi = some (.ptr 2 0) ∧ S.reg .rsi = some (.un .trunc .W32 (.reg .r14)) ∧
    S.reg .rdx = some (.un .trunc .W32 (.reg .rbx)) ∧ keeps S [.r13, .r15]

/-- **A read's leaves** (from `4981`, `two`, or `5190`), the read cell in `rr`, the other in `ro`:
the page of either cell past the table (excluded, the read cell below `used`, the other when
below it); not written, `Mem::link` (from `4981` the other not covered); from `4981`, not written
and the other covered, its read (`5190`); written and the other not covered, `Mem::grow` (`jG`);
written and the other covered, the put (`jP`). -/
def readLeaves (two : Bool) (rr ro : Reg64) (jG jP : Nat) (lv : List Leaf) : Bool :=
  lv.all fun lf ↦ atStop lf.stop && (
    hasC lf.conds (.not (pgS rr), true) ||
    (hasC lf.conds (.not (pgS ro), true) && hasC lf.conds (geS ro, false)) ||
    (lf.stop == .at 5259 && hasC lf.conds (.not wrS, true) &&
      (!two || hasC lf.conds (geS ro, true)) && decide (linkLeaf lf.S)) ||
    (two && lf.stop == .at 5190 && hasC lf.conds (.not wrS, true) &&
      hasC lf.conds (geS ro, false) &&
      decide (spillLeaf lf.S [] ∧ cellKept lf.S ∧ keeps lf.S [.rax])) ||
    (lf.stop == .at jG && hasC lf.conds (.not wrS, false) && hasC lf.conds (geS ro, true) &&
      decide (spillLeaf lf.S spillLim ∧ spills lf.S ∧ cellKept lf.S ∧
        lf.S.reg .rdi = some (.ptr 2 0) ∧ lf.S.reg .rsi = some (.reg ro))) ||
    (lf.stop == .at jP && hasC lf.conds (.not wrS, false) &&
      hasC lf.conds (geS ro, false) &&
      decide (spillLeaf lf.S spillLim ∧ spills lf.S ∧ putRegs lf.S ro)))

/-- **Back from `Mem::grow`** (`6938`, `6950`): the cell in `ro`'s page past the table (excluded), or
the put (`jP`). -/
def growLeaves (ro : Reg64) (jP : Nat) (lv : List Leaf) : Bool :=
  lv.all fun lf ↦ atStop lf.stop && (hasC lf.conds (pgS ro, false) ||
    (lf.stop == .at jP && hasC lf.conds (pgS ro, true) &&
      decide (spillLeaf lf.S [] ∧ putRegs lf.S ro)))

/-! ## The leaves' facts -/

/-- The reads' and `Mem::grow`'s returns' leaves. -/
public theorem read_kinds :
    (∀ lv, run code jt [5007, 5190, 5043, 5050, 5112, 5119, 5181, 5259, 6775, 6796, 6816, 6826, 6836, 6842, 6868, 6913, 6937, 6949, 6969, 8085, 8376] 4981 (sRead .r13) = some lv →
      readLeaves true .r13 .r15 6937 5007 lv = true) ∧
    (∀ lv, run code jt [5216, 5043, 5050, 5112, 5119, 5181, 5259, 6775, 6796, 6816, 6826, 6836, 6842, 6868, 6913, 6937, 6949, 6969, 8085, 8376] 5190 (sRead .r15) = some lv →
      readLeaves false .r15 .r13 6949 5216 lv = true) ∧
    (∀ lv, run code jt [5007, 5043, 5050, 5112, 5119, 5181, 5259, 6775, 6796, 6816, 6826, 6836, 6842, 6868, 6913, 6937, 6949, 6969, 8085, 8376] 6938 sNone = some lv →
      growLeaves .r15 5007 lv = true) ∧
    (∀ lv, run code jt [5216, 5043, 5050, 5112, 5119, 5181, 5259, 6775, 6796, 6816, 6826, 6836, 6842, 6868, 6913, 6937, 6949, 6969, 8085, 8376] 6950 sNone = some lv →
      growLeaves .r13 5216 lv = true) := by
  refine ⟨fun lv h ↦ ?_, fun lv h ↦ ?_, fun lv h ↦ ?_, fun lv h ↦ ?_⟩
  · obtain rfl := Option.some.inj (w4981.symm.trans h); decide +kernel
  · obtain rfl := Option.some.inj (w5190.symm.trans h); decide +kernel
  · obtain rfl := Option.some.inj (w6938.symm.trans h); decide +kernel
  · obtain rfl := Option.some.inj (w6950.symm.trans h); decide +kernel


/-- The puts' leaves. -/
public theorem put_kinds : (∀ lv, run code jt [5246, 5262, 7658, 5043, 5050, 5112, 5119, 5181, 5259, 6775, 6796, 6816, 6826, 6836, 6842, 6868, 6913, 6937, 6949, 6969, 8085, 8376] 5007 (sPut .r15) = some lv →
      putLeaves cellKind .rbx 5043 6868 lv = true) ∧
    (∀ lv, run code jt [5246, 5262, 7658, 5043, 5050, 5112, 5119, 5181, 5259, 6775, 6796, 6816, 6826, 6836, 6842, 6868, 6913, 6937, 6949, 6969, 8085, 8376] 5216 (sPut .r13) = some lv →
      putLeaves cellKind .r14 6969 6913 lv = true) := by
  refine ⟨fun lv h ↦ ?_, fun lv h ↦ ?_⟩
  · obtain rfl := Option.some.inj (w5007.symm.trans h); decide +kernel
  · obtain rfl := Option.some.inj (w5216.symm.trans h); decide +kernel

/-- The returns' leaves: after `Mem::conflict` (`6869`, `6914`) and `Mem::spread` (`5044`,
`6970`), by the result's first word; the join `5246`, by RAX. -/
public theorem ret_kinds :
    (∀ lv, run code jt [5262, 7658, 5043, 5050, 5112, 5119, 5181, 5259, 6775, 6796, 6816, 6826, 6836, 6842, 6868, 6913, 6937, 6949, 6969, 8085, 8376] 6869 sNone = some lv →
      errLeaves (.load 0 152 8) lv = true) ∧
    (∀ lv, run code jt [5262, 7658, 5043, 5050, 5112, 5119, 5181, 5259, 6775, 6796, 6816, 6826, 6836, 6842, 6868, 6913, 6937, 6949, 6969, 8085, 8376] 6914 sNone = some lv →
      errLeaves (.load 0 152 8) lv = true) ∧
    (∀ lv, run code jt [5262, 7658, 5043, 5050, 5112, 5119, 5181, 5259, 6775, 6796, 6816, 6826, 6836, 6842, 6868, 6913, 6937, 6949, 6969, 8085, 8376] 5044 sNone = some lv →
      okLeaves (.load 0 152 8) lv = true ∧ errLeaves (.load 0 152 8) lv = true) ∧
    (∀ lv, run code jt [5262, 7658, 5043, 5050, 5112, 5119, 5181, 5259, 6775, 6796, 6816, 6826, 6836, 6842, 6868, 6913, 6937, 6949, 6969, 8085, 8376] 6970 sNone = some lv →
      okLeaves (.load 0 152 8) lv = true ∧ errLeaves (.load 0 152 8) lv = true) ∧
    (∀ lv, run code jt [5262, 7658, 5043, 5050, 5112, 5119, 5181, 5259, 6775, 6796, 6816, 6826, 6836, 6842, 6868, 6913, 6937, 6949, 6969, 8085, 8376] 5246 sNone = some lv →
      okLeaves (.reg .rax) lv = true) := by
  refine ⟨fun lv h ↦ ?_, fun lv h ↦ ?_, fun lv h ↦ ?_, fun lv h ↦ ?_, fun lv h ↦ ?_⟩
  · obtain rfl := Option.some.inj (w6869.symm.trans h); decide +kernel
  · obtain rfl := Option.some.inj (w6914.symm.trans h); decide +kernel
  · obtain rfl := Option.some.inj (w5044.symm.trans h); decide +kernel
  · obtain rfl := Option.some.inj (w6970.symm.trans h); decide +kernel
  · obtain rfl := Option.some.inj (w5246.symm.trans h); decide +kernel


end

end ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Modes
