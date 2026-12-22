module

public import ProverAsm.Witness.X64.Tramp.Slice.Walks
public meta import ProverAsm.Witness.X64.Tramp.Slice.Walks

/-!
# The walks of the slice's gather

The gather loop of `block`'s first loop (`.LBB213_17`, directive `141`) reads two rows a turn: row
`RDI` at `R10` and row `RDI + 1` at `R10 + 200` (the next instance's lane), each `0` past the
inputs' count `RBX`, into the frame's 16 bytes at `RSP + R11 + 256`; then `R11 += 16`,
`R10 += 400`, `RDI += 2`, until `R11 = 512`.

A turn's template has the frame's 16 bytes as region 0 (an alias of `RSP + R11`, ghosts 40 and 41)
and as region 1 the rows' bytes that are inputs: both rows (`gT 208`, 208 bytes from `R10`), the
first (`gT 8`) or none (`gT 0`, `R10` the ghost 44). The walks (`wA`, `wB`, `wC`) run the turn to
the loop's head (`141`) or its end (`161`), both sides of each bound check; a path that reads past
the region stops (`stuck`), and its conditions contradict the template's case.

The leaves' checks follow, here where the leaves are defined: every leaf of each walk is good
(`LeafGood`, `wA_good`, `wB_good`, `wC_good`).
-/

namespace ProverAsm.Witness.X64.Tramp.Slice

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Witness.X64.Lanes (Tpl)

@[expose] public section

/-- The registers of a gather turn: RSP, R11, RDI, RBX the ghosts 40 to 43, R10 `r10`. -/
def gRegs (r10 : Sym) : List (Reg64 × Sym) :=
  [(.rsp, .var 40), (.r11, .var 41), (.rdi, .var 42), (.rbx, .var 43), (.r10, r10)]

/-- The frame's 16 bytes of the turn: `RSP + R11 = base − 256`. -/
def gAlias : List (Sym × Nat × Int) := [(.bin .add .W64 (.var 40) (.var 41), 0, -256)]

/-- **A gather turn's template**, `n` bytes of rows from `R10` inputs: both rows (`n = 208`), the
first (`n = 8`) or none (`n = 0`, R10 the ghost 44). -/
def gT (n : Nat) : Tpl where
  sizes := 16 :: if n = 0 then [] else [n]
  ro := if n = 0 then [] else [1]
  regs := gRegs (if n = 0 then .var 44 else .ptr 1 0)
  aliases := gAlias

end

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

public section

sym_walk wA := run runT.code (jumpTable runT.code) [141, 161] 141 (gT 208).S

sym_walk wB := run runT.code (jumpTable runT.code) [141, 161] 141 (gT 8).S

sym_walk wC := run runT.code (jumpTable runT.code) [141, 161] 141 (gT 0).S

end

@[expose] public section

/-- The loop's end condition: `R11 + 16 = 512`. -/
def cEnd : SBool := .cmp .eq .W64 (.bin .add .W64 (.lit 16) (.var 41)) (.lit 512)

/-- The first row past the inputs: `¬ RDI < RBX`. -/
def cOut0 : SBool := (SBool.cmp .ult .W64 (.var 42) (.var 43)).not

/-- The second row an input: `RDI + 1 < RBX`. -/
def cIn1 : SBool := .cmp .ult .W64 (.bin .add .W64 (.var 42) (.lit 1)) (.var 43)

/-- The registers the gather keeps. -/
def gKept : List Reg64 := [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r13, .r14]

/-- A leaf's registers are a turn's: RDI, R11, R10 advanced, RSP and RBX kept, `gKept` kept. -/
def RegsGood (n : Nat) (S : SState) : Bool :=
  S.reg .rdi == some (.bin .add .W64 (.lit 2) (.var 42)) &&
    S.reg .r11 == some (.bin .add .W64 (.lit 16) (.var 41)) &&
    S.reg .rsp == some (.var 40) && S.reg .rbx == some (.var 43) &&
    S.reg .r10 == some (if n = 0 then .bin .add .W64 (.lit 400) (.var 44) else .ptr 1 400) &&
    gKept.all fun r ↦ S.reg r == some (.reg r)

/-- A row's word at a leaf: the row's when the condition says it is an input (and the case has its
bytes), `0` when it says it is not. -/
def RowGood (n : Nat) (cs : List (SBool × Bool)) (v : Sym) (cIn : SBool × Bool) (cOut : SBool × Bool)
    (o : Nat) : Bool :=
  (decide (cIn ∈ cs) && decide (o + 8 ≤ n) && v == .load 1 o 8) ||
    (decide (cOut ∈ cs) && v == .lit 0)

/-- **A good leaf** of a turn in case `n`. -/
def LeafGood (n : Nat) (lf : Leaf) : Bool :=
  match lf.stop with
  | .at j =>
    ((j == 141 && decide ((cEnd, false) ∈ lf.conds)) || (j == 161 && decide ((cEnd, true) ∈ lf.conds))) &&
      RegsGood n lf.S && writesWithin lf.S [(0, 0, 16)] &&
      RowGood n lf.conds (loadSym lf.S.mem 0 0 8) (cOut0, false) (cOut0, true) 0 &&
      RowGood n lf.conds (loadSym lf.S.mem 0 8 8) (cIn1, true) (cIn1, false) 200
  | .stuck _ =>
    (decide (n < 208) && decide ((cIn1, true) ∈ lf.conds)) ||
      (decide (n < 8) && decide ((cOut0, false) ∈ lf.conds))
  | _ => false

end

public theorem wA_good : ∀ lv, run runT.code (jumpTable runT.code) [141, 161] 141 (gT 208).S = some lv →
    lv.all (LeafGood 208) = true := by
  intro lv h; rw [wA] at h; cases h; decide +kernel

public theorem wB_good : ∀ lv, run runT.code (jumpTable runT.code) [141, 161] 141 (gT 8).S = some lv →
    lv.all (LeafGood 8) = true := by
  intro lv h; rw [wB] at h; cases h; decide +kernel

public theorem wC_good : ∀ lv, run runT.code (jumpTable runT.code) [141, 161] 141 (gT 0).S = some lv →
    lv.all (LeafGood 0) = true := by
  intro lv h; rw [wC] at h; cases h; decide +kernel

end ProverAsm.Witness.X64.Tramp.Slice
