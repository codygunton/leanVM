module

public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsRun
public import Elf.X64.Sym.State
public import Elf.X64.Sym.Types
public import Elf.X64.Sym.Walk
public import Elf.X64.Sym.WalkCmd
public import ProverX64V3Clmul.Execute.SegRun.Top.Leave.Env
public meta import ProverAsm.Runtime.X64.GrowOne
public meta import Bridge.ProverX64V3Clmul.Code.Std.RawVecGrowOne4
public meta import Bridge.ProverX64V3Clmul.Code.Std.RawVecGrowOne7
public meta import Bridge.ProverX64V3Clmul.Code.Execute.MemoryWord
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsRun
public import ProverX64V3Clmul.Hints.Contract
public meta import ProverX64V3Clmul.Execute.Ends.DropDef
public meta import ProverX64V3Clmul.Execute.SegRun.Top.Leave.Env

/-!
# `segments::run`'s tail (x86-64): its walks

| from | what | to |
|---|---|---|
| 4693 | the outputs' block freed (if its capacity is not `0`) | 4698 |
| 4698 | `memcpy(R + 1024, R + 1744, 648)`: the real table out of the way | 4706 |
| 4706 | the `Mem`'s placeholder table dropped | 4709 |
| 4709 | `memcpy(Mem + 48, R + 1024, 648)` | 4713 |
| 4713 | the pages' `Vec` | 4717 |
| 4717 | BL: `0` to 4972; else the bounds freed | 4722 |
| 4722, 4726, 4731 | the prediction's three `Vec`s | 4736 |
| 4736 | the next pass's words | 4753 |
| 4972 | the result `Ok(false)`, the bounds freed | 4978 |
| 4978, 4875, 4881 | the prediction's three `Vec`s | 4887 |
| 4887, 4893 | `frame1`'s buffer, if its flag is `0` | 4843 |

Each walk's leaves are of the shapes `atSp`, `freeSp` and the ones named for their directive.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Leave
open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Execute.Ends (LSpec meets cZ)
open ProverX64V3Clmul.Execute.SegmentsRun
open ProverX64V3Clmul.Hints (gpowDropLabel)
@[expose] public section
/-- The return address's write of a call. -/
def retM : List Write := [⟨0, 0, 8, .retAddr⟩]
/-- On to `i`, nothing written, the register `r` holding `y`. -/
def atSp (b : SBool) (z : Bool) (i : Nat) (r : Reg64) (y : Sym) : LSpec :=
  ⟨[(b, z)], .at i, [], [(.rsp, .ptr 0 8), (r, y)]⟩
/-- `free(x)`, returning to `i`, the register `r` holding `y`. -/
def freeSp (b : SBool) (z : Bool) (i : Nat) (x : Sym) (r : Reg64) (y : Sym) : LSpec :=
  ⟨[(b, z)], .callAt (.load 1 0 8) i, retM, [(.rsp, .ptr 0 0), (.rdi, x), (r, y)]⟩
/-- A `Vec`'s free: its header at the frame's word `o`, on to `i`. -/
def vecSp (o i : Nat) : List LSpec :=
  [atSp (cZ (.load 0 (o + 8) 8)) true i .rbx (.reg .rbx),
    freeSp (cZ (.load 0 (o + 8) 8)) false i (.load 0 (o + 8 + 8) 8) .rbx (.reg .rbx)]
/-- `4693`: the outputs'. -/
def outSp : List LSpec :=
  [atSp (cZ (.load 0 200 8)) true 4699 .rbp (.reg .rbp),
    freeSp (cZ (.load 0 200 8)) false 4698 (.load 0 32 8) .rbp (.reg .rbp)]
/-- `4698`: the table's copy to `R + 1024`. -/
def outCopySp : List LSpec :=
  [⟨[], .callAt (.load 2 0 8) 4706, retM, [(.rsp, .ptr 0 0), (.rdi, .ptr 0 1032),
    (.rsi, .ptr 0 1752), (.rdx, .lit 648), (.rbx, .un .trunc .W32 (.reg .rbp)),
    (.r12, .load 2 0 8), (.r15, .ptr 0 1032)]⟩]
/-- `4706`: the placeholder's drop. -/
def dropSp : List LSpec :=
  [⟨[], .call gpowDropLabel 4709, retM, [(.rsp, .ptr 0 0), (.rdi, .load 0 664 8),
    (.r14, .load 0 664 8), (.rbx, .reg .rbx), (.r12, .reg .r12), (.r15, .reg .r15)]⟩]
/-- `4709`: the table's copy into the `Mem`. -/
def backSp : List LSpec :=
  [⟨[], .callAt (.reg .r12) 4713, retM, [(.rsp, .ptr 0 0), (.rdi, .reg .r14), (.rsi, .reg .r15),
    (.rdx, .lit 648), (.rbx, .reg .rbx)]⟩]
/-- `BL = 0`. -/
def cBl : SBool := .cmp .eq .W8 (.bin .and .W8 (.reg .rbx) (.reg .rbx)) (.lit 0)
/-- `4717`: BL. -/
def blSp : List LSpec :=
  [atSp cBl true 4972 .rbx (.reg .rbx), freeSp cBl false 4722 (.load 0 120 8) .rbx (.reg .rbx)]
/-- `4736`'s writes: the next pass's words. -/
def nextM : List Write :=
  [⟨0, 44, 4, .load 0 108 4⟩, ⟨0, 80, 4, .un .trunc .W32 (.load 0 208 8)⟩, ⟨0, 168, 8, .load 0 152 8⟩,
    ⟨0, 176, 4, .load 0 164 4⟩, ⟨0, 96, 4, .load 0 104 4⟩, ⟨0, 200, 8, .load 0 272 8⟩,
    ⟨0, 184, 8, .load 0 216 8⟩, ⟨0, 256, 8, .load 0 224 8⟩]
/-- `4736`: them. -/
def nextSp : List LSpec := [⟨[], .at 4753, nextM, [(.rsp, .ptr 0 8)]⟩]
/-- `4972`'s writes: `Ok(false)`, the call's return address. -/
def falseM : List Write :=
  [⟨0, 0, 8, .retAddr⟩, ⟨3, 0, 8, .lit 18446744073709551615⟩, ⟨3, 8, 1, .lit 0⟩]
/-- `4972`: the result, the bounds' free. -/
def falseSp : List LSpec :=
  [⟨[], .callAt (.load 1 0 8) 4978, falseM, [(.rsp, .ptr 0 0), (.rdi, .load 0 120 8)]⟩]
/-- `4978`: the cursors', RBX `frame1`'s buffer. -/
def curSp : List LSpec :=
  [freeSp (cZ (.load 0 336 8)).not true 4875 (.load 0 344 8) .rbx (.load 0 56 8),
    atSp (cZ (.load 0 336 8)).not false 4875 .rbx (.load 0 56 8)]
/-- `frame1`'s buffer's flag not `0`. -/
def cFlag : SBool := (SBool.cmp .eq .W8 (.load 0 15 1) (.lit 0)).not
/-- `4887`: `frame1`'s buffer. -/
def bufSp : List LSpec :=
  [atSp cFlag true 4843 .rbx (.reg .rbx), freeSp cFlag false 4893 (.reg .rbx) .rbx (.reg .rbx)]
/-- `4893`: on. -/
def onSp : List LSpec := [⟨[], .at 4843, [], [(.rsp, .ptr 0 8)]⟩]
end
section
set_option Elab.async false
sym_walk wT1 := run code jumpTargets [4699] 4693 tS
sym_walk wT2 := run code jumpTargets [] 4698 tS
sym_walk wT3 := run code jumpTargets [] 4706 tS
sym_walk wT4 := run code jumpTargets [] 4709 tS
sym_walk wT5 := run code jumpTargets [4717] 4713 tS
sym_walk wT6 := run code jumpTargets [4722, 4972] 4717 tS
sym_walk wT7 := run code jumpTargets [4726] 4722 tS
sym_walk wT8 := run code jumpTargets [4731] 4726 tS
sym_walk wT9 := run code jumpTargets [4736] 4731 tS
sym_walk wT10 := run code jumpTargets [4753] 4736 tS
sym_walk wF1 := run code jumpTargets [4978] 4972 tS
sym_walk wF2 := run code jumpTargets [4875] 4978 tS
sym_walk wF3 := run code jumpTargets [4881] 4875 tS
sym_walk wF4 := run code jumpTargets [4887] 4881 tS
sym_walk wF5 := run code jumpTargets [4843, 4893] 4887 tS
sym_walk wF6 := run code jumpTargets [4843] 4893 tS
end
public section
theorem out_meets : ∃ lv, run code jumpTargets [4699] 4693 tS = some lv ∧
    meets lv outSp = true := ⟨_, wT1, by decide +kernel⟩
theorem outCopy_meets : ∃ lv, run code jumpTargets [] 4698 tS = some lv ∧
    meets lv outCopySp = true := ⟨_, wT2, by decide +kernel⟩
theorem drop_meets : ∃ lv, run code jumpTargets [] 4706 tS = some lv ∧
    meets lv dropSp = true := ⟨_, wT3, by decide +kernel⟩
theorem back_meets : ∃ lv, run code jumpTargets [] 4709 tS = some lv ∧
    meets lv backSp = true := ⟨_, wT4, by decide +kernel⟩
theorem pages_meets : ∃ lv, run code jumpTargets [4717] 4713 tS = some lv ∧
    meets lv (vecSp 776 4717) = true := ⟨_, wT5, by decide +kernel⟩
theorem bl_meets : ∃ lv, run code jumpTargets [4722, 4972] 4717 tS = some lv ∧
    meets lv blSp = true := ⟨_, wT6, by decide +kernel⟩
theorem cursors_meets : ∃ lv, run code jumpTargets [4726] 4722 tS = some lv ∧
    meets lv (vecSp 328 4726) = true := ⟨_, wT7, by decide +kernel⟩
theorem steps_meets : ∃ lv, run code jumpTargets [4731] 4726 tS = some lv ∧
    meets lv (vecSp 360 4731) = true := ⟨_, wT8, by decide +kernel⟩
theorem args_meets : ∃ lv, run code jumpTargets [4736] 4731 tS = some lv ∧
    meets lv (vecSp 384 4736) = true := ⟨_, wT9, by decide +kernel⟩
theorem next_meets : ∃ lv, run code jumpTargets [4753] 4736 tS = some lv ∧
    meets lv nextSp = true := ⟨_, wT10, by decide +kernel⟩
theorem false_meets : ∃ lv, run code jumpTargets [4978] 4972 tS = some lv ∧
    meets lv falseSp = true := ⟨_, wF1, by decide +kernel⟩
theorem fcursors_meets : ∃ lv, run code jumpTargets [4875] 4978 tS = some lv ∧
    meets lv curSp = true := ⟨_, wF2, by decide +kernel⟩
theorem fsteps_meets : ∃ lv, run code jumpTargets [4881] 4875 tS = some lv ∧
    meets lv (vecSp 360 4881) = true := ⟨_, wF3, by decide +kernel⟩
theorem fargs_meets : ∃ lv, run code jumpTargets [4887] 4881 tS = some lv ∧
    meets lv (vecSp 384 4887) = true := ⟨_, wF4, by decide +kernel⟩
theorem fbuf_meets : ∃ lv, run code jumpTargets [4843, 4893] 4887 tS = some lv ∧
    meets lv bufSp = true := ⟨_, wF5, by decide +kernel⟩
theorem fon_meets : ∃ lv, run code jumpTargets [4843] 4893 tS = some lv ∧
    meets lv onSp = true := ⟨_, wF6, by decide +kernel⟩
end
end ProverX64V3Clmul.Execute.SegRun.Top.Leave
