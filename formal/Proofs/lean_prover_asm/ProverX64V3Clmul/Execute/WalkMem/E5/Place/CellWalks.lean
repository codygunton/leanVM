module

public import ProverX64V3Clmul.Execute.WalkMem.E5.Place.Walks
public import ProverX64V3Clmul.Execute.WalkMem.E5.Row.Walks
public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Modes.CellCopy
public meta import ProverX64V3Clmul.Execute.WalkMem.E5.Place.Walks
public meta import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Modes.CellCopy
public meta import ProverX64V3Clmul.Execute.WalkMem.E5.Row.Walks

/-!
# `walk::<Mem>`'s `KECCAK` handler (x86-64): the placed write's cells, the walks

Past `next`'s first `Some` (`5771`), the handler collects the output's cells into a `Vec<u32>`
(capacity `1320(%rsp)`, pointer `1328(%rsp)`, length `1336(%rsp)`), its block region `5` of the
walks that write it. The placed write has two or three cells, so the `Vec`'s first block (four
cells) never grows: the walks run with the capacity `4` known and the length `j` a literal, and
the capacity's test folds.

| directive | what |
|---|---|
| `5771` | `wC0`: the cell to EBP, `malloc(16)` (`s5309`), back at `5774` |
| `5774` | `wC1`: null, on to `8392` (`handle_error`, `wCN`); else `5776` |
| `5776` | `wC2`: the cell at the block's `0`; capacity `4`, the pointer, length `1`; the iterator copied from `1968(%rsp)` to `1680(%rsp)`; R13 `1`, RBX the block; `next(1680(%rsp))`, back at `5796` |
| `5796` | `cellLoopOk j`: `None`, on to `6085`; `Some`: the cell at the block's `4 j`, the length and R13 `j + 1`, `next` again |
| `6085` | `collectOk j`: the residual an error: the error's words staged (RBX, R14, R15, R12, `1024(%rsp)`), `free` of the block, back at `8048`; else on to `6091`, RBP the block |
| `6091` | `capOk j`: the capacity's overflow (`7108`, dead: `deadZ`); else on to `6102`, R15 `16 j`, RBX the `Mem` |
| `6102` | `malCallOk j`: `malloc(16 j)`, back at `6106` |
| `6077` | `wE0`: `next`'s first `None`: the residual an error, copied to the result (`8019`), the error exit (`exitLeafOk 464`); else `6091` |
| `8048` | `wE2`: the staged error to the result, the error exit |
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E5.Place

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.WalkMem.E2 (hasC isStop)
open ProverX64V3Clmul.Execute.WalkMem.E5.Out (walkOk wordW)
open ProverX64V3Clmul.Execute.WalkMem.E5.Row (wordAtR word4AtR)
open ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Modes (copiesAt')

@[expose] public section

/-! ## The states -/

/-- At `5776`: region `5` the cells' block, RAX its pointer. -/
def sC2 : SState := handlerS [16] [] [(.rax, .ptr 5 0)] []

/-- Back from `next` in the loop (`5796`), `j` cells collected: region `5` the cells' block, RBX
its pointer, R13 `j`, the capacity `4`. -/
def sLoop (j : Nat) : SState :=
  handlerS [16] [] [(.rbx, .ptr 5 0), (.r13, .lit j)] [⟨0, 1328, 8, .lit 4⟩]

/-- At `6085`, `j` cells collected: region `5` the GOT slot of `free`, R13 `j`, the capacity `4`. -/
def sColl (j : Nat) : SState :=
  handlerS [8] [5] [(.r13, .lit j)] [⟨5, 0, 8, .label "free"⟩, ⟨0, 1328, 8, .lit 4⟩] []
    [(gotLabel "free", 5)]

/-! ## The checks -/

/-- The cell `v` (a `u32`) at region `r`'s `o`. -/
def cellW (S : SState) (r o : Nat) (v : Sym) : Bool := word4AtR S r o v

/-- **`5796`'s leaves**, `j` cells collected: `None` (`6085`), nothing written, R13 `j`; or `Some`:
the cell (EDX's low half) at the block's `4 j`, the length `j + 1`, R13 `j + 1`, RBX the block,
`next(1680(%rsp))`. -/
def cellLoopOk (j : Nat) (lf : Leaf) : Bool :=
  (isStop lf (.at 6085) && hasC lf.conds (noneC, true) && lf.S.mem == [] &&
    lf.S.reg .rsp == some (.ptr 0 8) && lf.S.reg .r13 == some (.lit j)) ||
  (isStop lf (.call Callee.shuntNextLabel 5796) && hasC lf.conds (noneC, false) &&
    writesWithin lf.S [(5, 4 * j, 4 * j + 4), (0, 0, 8), (0, 1344, 1352)] &&
    cellW lf.S 5 (4 * j) (.un .trunc .W32 (.reg .rdx)) && wordW lf.S 1344 (.lit (j + 1)) &&
    lf.S.reg .rsp == some (.ptr 0 0) && lf.S.reg .rdi == some (.ptr 0 1688) &&
    lf.S.reg .rbx == some (.ptr 5 0) && lf.S.reg .r13 == some (.lit (j + 1)))

/-- The residual is `Ok` (`-1` at `464(%rsp)`), in either polarity. -/
def resOk (lf : Leaf) (b : Bool) : Bool :=
  hasC lf.conds (okAt 464, b) || hasC lf.conds (nicheAt 464, !b)

/-- A value whose low byte is zero by its form: a literal, a byte merged in, an `or` or a
truncation of such. -/
def lowZero8 : Sym → Bool
  | .lit n => n % 256 == 0
  | .bin .merge .W8 _ y => lowZero8 y
  | .bin .or .W8 a b => lowZero8 a && lowZero8 b
  | .un .trunc .W8 a => lowZero8 a
  | _ => false

/-- A condition that cannot hold: an 8-bit value of low byte zero (`lowZero8`) not zero. -/
def deadZ : SBool × Bool → Bool
  | (.not (.cmp .eq .W8 v (.lit 0)), true) => lowZero8 v
  | (.cmp .eq .W8 v (.lit 0), false) => lowZero8 v
  | _ => false

section
variable [Kraken.Labels] {env : Env}

omit [Kraken.Labels] in
/-- The low byte of `replaceLow`. -/
theorem setWidth_replaceLow8 (v : BitVec 64) (y : BitVec 8) :
    BitVec.setWidth 8 (v.replaceLow y) = y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.replaceLow, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
  have h := BitVec.getLsbD_append (x := v.drop 8) (y := y) (i := i)
  simp only [hi, ite_true] at h
  rw [BitVec.getLsbD_eq_getElem hi, BitVec.getLsbD_eq_getElem (by omega)] at h
  simp [hi, show i < 64 by omega]
  exact h

/-- **`lowZero8`'s values have low byte zero.** -/
theorem lowZero8_eval (x : Sym) (h : lowZero8 x = true) : (x.eval env).setWidth 8 = 0#8 := by
  fun_induction lowZero8 x with
  | case1 n =>
    apply BitVec.eq_of_toNat_eq
    simp only [beq_iff_eq] at h
    simp only [Sym.eval, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  | case2 x y ih =>
    show ((x.eval env).replaceLow (low .W8 (y.eval env))).setWidth 8 = _
    rw [setWidth_replaceLow8]
    exact ih h
  | case3 a b iha ihb =>
    simp only [Bool.and_eq_true] at h
    show (ext .W8 (low .W8 (a.eval env) ||| low .W8 (b.eval env))).setWidth 8 = _
    have e1 : low .W8 (a.eval env) = 0#8 := iha h.1
    have e2 : low .W8 (b.eval env) = 0#8 := ihb h.2
    rw [e1, e2]
    rfl
  | case4 a iha =>
    show (ext .W8 (low .W8 (a.eval env))).setWidth 8 = _
    have e1 : low .W8 (a.eval env) = 0#8 := iha h
    rw [e1]
    rfl
  | case5 => exact absurd h (by simp)

/-- **A `deadZ` condition is false.** -/
theorem deadZ_false {cb : SBool × Bool} (h : deadZ cb = true) : cb.1.eval env ≠ cb.2 := by
  match cb, h with
  | (.not (.cmp .eq .W8 v (.lit 0)), true), h =>
    have e : low .W8 (v.eval env) = 0#8 := lowZero8_eval v h
    show (!CmpOp.apply .eq .W8 (v.eval env) (BitVec.ofNat 64 0)) ≠ true
    simp only [CmpOp.apply, e]
    decide
  | (.cmp .eq .W8 v (.lit 0), false), h =>
    have e : low .W8 (v.eval env) = 0#8 := lowZero8_eval v h
    show CmpOp.apply .eq .W8 (v.eval env) (BitVec.ofNat 64 0) ≠ false
    simp only [CmpOp.apply, e]
    decide

end

/-- **`6085`'s leaves**, `j` cells collected: the residual an error: its first 32 bytes in RBX,
R14, R15, R12, the rest staged at `1024(%rsp)`, `free` of the block (`1328(%rsp)`), back at
`8048`; else on to `6091`, nothing written, RBP the block, R12 the capacity `4`, R13 `j`. -/
def collectOk (j : Nat) (lf : Leaf) : Bool :=
  (isStop lf (.call "free" 8048) && resOk lf false &&
    writesWithin lf.S [(0, 0, 8), (0, 1032, 1104)] && copiesAt' lf.S.mem 0 1032 72 504 &&
    lf.S.reg .rsp == some (.ptr 0 0) && lf.S.reg .rdi == some (.load 0 1336 8) &&
    lf.S.reg .rbx == some (.load 0 472 8) && lf.S.reg .r14 == some (.load 0 480 8) &&
    lf.S.reg .r15 == some (.load 0 488 8) && lf.S.reg .r12 == some (.load 0 496 8)) ||
  (isStop lf (.at 6091) && resOk lf true && lf.S.mem == [] && lf.S.reg .rsp == some (.ptr 0 8) &&
    lf.S.reg .rbp == some (.load 0 1336 8) && lf.S.reg .r12 == some (.lit 4) &&
    lf.S.reg .r13 == some (.lit j))

/-- At `6091`, `j` cells collected: R13 `j`. -/
def sCap (j : Nat) : SState := handlerS [] [] [(.r13, .lit j)] []

/-- **`6091`'s leaves**: the capacity's overflow (a stop, `7108`) under a condition that cannot
hold (`deadZ`: `16 j` and `j` against their bounds fold to `0`); else on to `6102`, nothing
written, R15 `16 j`, RBX the `Mem`, R13 `j`, RBP and R12 kept. -/
def capOk (j : Nat) (lf : Leaf) : Bool :=
  (isStop lf (.call "_RNvNtCsgFX3jaOk65H_5alloc7raw_vec17capacity_overflow" 7110) &&
    lf.conds.any deadZ) ||
  (isStop lf (.at 6102) && lf.S.mem == [] && lf.S.reg .rsp == some (.ptr 0 8) &&
    lf.S.reg .r15 == some (.lit (16 * j)) && lf.S.reg .rbx == some (.ptr 2 0) &&
    lf.S.reg .r13 == some (.lit j) && lf.S.reg .rbp == some (.reg .rbp) &&
    lf.S.reg .r12 == some (.reg .r12))

/-- At `6102`: region `5` `malloc`'s GOT slot, R15 `16 j`. -/
def sMalC (j : Nat) : SState :=
  handlerS [8] [5] [(.r15, .lit (16 * j))] [⟨5, 0, 8, .label "malloc"⟩] [] [(gotLabel "malloc", 5)]

/-- **`6102`'s leaf**: `malloc(16 j)`, back at `6106`, the return address the only write. -/
def malCallOk (j : Nat) (lf : Leaf) : Bool :=
  isStop lf (.call "malloc" 6106) && writesWithin lf.S [(0, 0, 8)] &&
    lf.S.reg .rsp == some (.ptr 0 0) && lf.S.reg .rdi == some (.lit (16 * j))

/-- **`8048`'s leaf**: the result's first 32 bytes RBX, R14, R15, R12, its rest `1024(%rsp)`'s 72
bytes; the error exit. -/
def errOutOk (S : SState) : Bool :=
  wordAtR S 1 0 (.reg .rbx) && wordAtR S 1 8 (.reg .r14) && wordAtR S 1 16 (.reg .r15) &&
    wordAtR S 1 24 (.reg .r12) && copiesAt' S.mem 1 32 72 1032 &&
    writesWithin S [(1, 0, 104)] && S.reg .rsp == some (.ptr 0 8)

end

set_option Elab.async false

sym_walk wC0 := run code jt [5774] 5771 E4.Deref.s5309
sym_walk wC1 := run code jt [8392, 5776] 5774 E4.Deref.sNone
sym_walk wCN := run code jt [] 8392 E4.Deref.sNone
sym_walk wC2 := run code jt [5796] 5776 sC2
sym_walk wE0 := run code jt [7658, 6091] 6077 E4.Deref.sNone
sym_walk wE2 := run code jt [7658] 8048 E4.Deref.sNone

/-- **`malloc(16)`'s call** (`wC0`): the cell to EBP. -/
public theorem c0_ok : ∃ S, run code jt [5774] 5771 E4.Deref.s5309 =
    some [⟨[], S, .call "malloc" 5774⟩] ∧ writesWithin S [(0, 0, 8)] = true ∧
    S.reg .rsp = some (.ptr 0 0) ∧ S.reg .rdi = some (.lit 16) ∧
    S.reg .rbp = some (.un .trunc .W32 (.reg .rdx)) :=
  ⟨_, wC0, by decide +kernel⟩

/-- **`malloc`'s result** (`wC1`): null, `8392`; else `5776`, RAX and RBP kept; nothing written. -/
public theorem c1_ok : ∃ S0 S1, run code jt [8392, 5776] 5774 E4.Deref.sNone =
    some [⟨[(E4.Deref.Tail.nullC, true)], S0, .at 8392⟩,
      ⟨[(E4.Deref.Tail.nullC, false)], S1, .at 5776⟩] ∧
    S0.mem = [] ∧ S0.reg .rsp = some (.ptr 0 8) ∧ S1.mem = [] ∧ S1.reg .rsp = some (.ptr 0 8) ∧
    S1.reg .rax = some (.reg .rax) ∧ S1.reg .rbp = some (.reg .rbp) :=
  ⟨_, _, wC1, by decide +kernel⟩

/-- **`malloc`'s null result** (`8392`): a stop's call. -/
public theorem cN_ok : ∃ i S, run code jt [] 8392 E4.Deref.sNone =
    some [⟨[], S, .call "_RNvNtCsgFX3jaOk65H_5alloc7raw_vec12handle_error" i⟩] :=
  ⟨_, _, wCN⟩

/-- **The first cell stored** (`wC2`), the `Vec`'s header, the iterator's copy, `next`'s call. -/
public theorem c2_ok : ∃ S, run code jt [5796] 5776 sC2 =
    some [⟨[], S, .call Callee.shuntNextLabel 5796⟩] ∧
    writesWithin S [(5, 0, 4), (0, 0, 8), (0, 1328, 1352), (0, 1688, 1720)] = true ∧
    cellW S 5 0 (.un .trunc .W32 (.reg .rbp)) = true ∧ wordW S 1328 (.lit 4) = true ∧
    wordW S 1336 (.ptr 5 0) = true ∧ wordW S 1344 (.lit 1) = true ∧
    copiesAt S.mem 0 1688 32 1976 = true ∧
    S.reg .rsp = some (.ptr 0 0) ∧ S.reg .rdi = some (.ptr 0 1688) ∧
    S.reg .rbx = some (.ptr 5 0) ∧ S.reg .r13 = some (.lit 1) :=
  ⟨_, wC2, by decide +kernel⟩

/-- **The loop's walks** from `next`'s return, `j < 4` cells collected. -/
public theorem cellLoop_ok : ∀ j < 4, walkOk [6085, 5796] 5796 (sLoop j) (cellLoopOk j) = true := by
  decide +kernel

/-- **The collection's end's walks**, `1 ≤ j < 4` cells collected. -/
public theorem collect_ok : ∀ j < 4, 1 ≤ j →
    walkOk [6091, 8048] 6085 (sColl j) (collectOk j) = true := by
  decide +kernel

/-- **The capacity's test**, `1 ≤ j < 4` cells collected. -/
public theorem cap_ok : ∀ j < 4, 1 ≤ j → walkOk [6102] 6091 (sCap j) (capOk j) = true := by
  decide +kernel

/-- **`malloc(16 j)`'s call**. -/
public theorem malC_ok : ∀ j < 4, 1 ≤ j → walkOk [] 6102 (sMalC j) (malCallOk j) = true := by
  decide +kernel

/-- **`next`'s first `None`** (`wE0`, `6077`): the residual an error, copied to the result, the
error exit; else `6091` (`exitLeafOk 464`'s `Ok` leaf). -/
public theorem e0_ok : ∃ lv, run code jt [7658, 6091] 6077 E4.Deref.sNone = some lv ∧
    lv.all (exitLeafOk 464 [(0, 1032, 1104)]) = true :=
  ⟨_, wE0, by decide +kernel⟩

/-- **The staged error to the result** (`wE2`, `8048`): the error exit. -/
public theorem e2_ok : ∃ S, run code jt [7658] 8048 E4.Deref.sNone = some [⟨[], S, .at 7658⟩] ∧
    errOutOk S = true :=
  ⟨_, wE2, by decide +kernel⟩

end ProverX64V3Clmul.Execute.WalkMem.E5.Place
