module

public import ProverX64V3Clmul.Execute.WalkMem.HeadKit
public import ProverX64V3Clmul.Execute.WalkMem.Jt
public meta import ProverX64V3Clmul.Execute.WalkMem.Bridge
public meta import ProverX64V3Clmul.Execute.WalkMem.HeadKit
public meta import ProverX64V3Clmul.Execute.WalkMem.Jt
public meta import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteMem
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `walk::<Mem>`'s op dispatch: its walks (x86-64)

- `wDispGrow` (`.LBB484_544`, 3251): `upto = max(pc + 2, fp)` (`fp` at slot `48`, the pc at `432`);
  its stride covered (`upto >> 6` below the strides' length, the `Mem`'s word `64`): on to
  `.LBB484_545` (3262); else `GPow::extend(&m.g, upto)` from `.LBB484_970` (6632), returning to
  6636;
- `wDispBack` (6636): the jump back to 3262;
- `wDispCnt` (3262): `bytecode_count[pc] += 1` (the count's word, region `5`; the count before to slot
  `1264`), the bounds' panics, the op's 48 bytes (region `7`, from the program's ops, region `6` the
  program's words `8` and `16`) into R15, R10, R9, RBX, R8, RBP, R14, and the jump through
  `.LJTI484_2` (region `8`) by the op's tag.
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier

@[expose] public section

/-- `pc + 2`, the pc at slot `432`. -/
def dPc2 : Sym := .bin .add .W64 (.load 0 440 8) (.lit 2)

/-- `max(pc + 2, fp)`, as the code selects it. -/
def dUpto : Sym :=
  .ite ((SBool.cmp .ult .W64 (.load 0 56 8) dPc2).not.and (SBool.cmp .eq .W64 (.load 0 56 8) dPc2).not)
    (.load 0 56 8) dPc2

/-- The stride not covered: `upto >> 6` at least the strides' length. -/
def dExt : SBool := (SBool.cmp .ult .W64 (.bin .shr .W64 dUpto (.lit 6)) (.load 2 64 8)).not

/-- The count's address: the counts' pointer (slot `1376`) plus `4 pc`, the pc in RBX. -/
def dCntA : Sym := .bin .add .W64 (.load 0 1384 8) (.bin .mul .W64 (.reg .rbx) (.lit 4))

/-- The op's address: the ops' pointer (the program's word `8`) plus `48 pc`. -/
def dOpOff : Sym := .bin .shl .W64 (.bin .add .W64 (.reg .rbx) (.bin .mul .W64 (.reg .rbx) (.lit 2))) (.lit 4)

def dOpA : Sym := .bin .add .W64 (.load 6 0 8) dOpOff

/-- The op's tag. -/
def dOpTag : Sym := .un (.zext .W8) .W32 (.un (.zext .W8) .W32 (.load 7 0 1))

/-- The dispatch's walk at 3262: the count (`5`), the program's words (`6`), the op (`7`), the
jump table (`8`). -/
def dCntS : SState :=
  handlerS [4, 16, 48, 24] [6, 7, 8] [] [] [(dCntA, 5, 0), (.load 0 48 8, 6, -8), (dOpA, 7, 0)]
    [(jtLabel 2, 8)] [(dOpTag, 6)]

/-- The jump's target. -/
def dCntJmp : Sym :=
  .bin .add .W64 (.label (jtLabel 2)) (.un (.sext .W32) .W64 (.loadx 8 0 (.bin .mul .W64 dOpTag (.lit 4)) 4))

end

set_option Elab.async false

sym_walk wDispGrow := run ExecuteMem.code jt [3262] 3251 (handlerS [] [] [(.rbp, .ptr 2 0)] [])
sym_walk wDispBack := run ExecuteMem.code jt [3262] 6636 (handlerS [] [] [] [])
sym_walk wDispCnt := run ExecuteMem.code jt [] 3262 dCntS

public section

/-- The counts' bound: the pc at or past the counts' length (slot `1456`). -/
def dB1 : SBool := (SBool.cmp .ult .W64 (.load 0 1464 8) (.reg .rbx)).or
  (SBool.cmp .eq .W64 (.load 0 1464 8) (.reg .rbx))

/-- The ops' bound: the pc at or past the ops' length (the program's word `16`). -/
def dB2 : SBool := (SBool.cmp .ult .W64 (.load 6 8 8) (.reg .rbx)).or
  (SBool.cmp .eq .W64 (.load 6 8 8) (.reg .rbx))

/-- **`wDispGrow`'s leaves**: `GPow::extend` where the stride is not covered, else 3262. -/
theorem dispGrow_leaves : run ExecuteMem.code jt [3262] 3251 (handlerS [] [] [(.rbp, .ptr 2 0)] []) =
    some [⟨[(dExt, true)], wDispGrow.S0, .call ProverX64V3Clmul.Hints.gpowExtendLabel 6636⟩,
      ⟨[(dExt, false)], wDispGrow.S1, .at 3262⟩] := by
  rw [wDispGrow]; rfl

/-- The call: the return address pushed; RDI the `Mem`'s g-power table, RSI `upto`; RBX the pc,
R13 `pc + 2`. -/
theorem dispGrow_S0 : wDispGrow.S0.mem = [⟨0, 0, 8, .retAddr⟩] ∧ wDispGrow.S0.reg .rdi = some (.ptr 2 48) ∧
    wDispGrow.S0.reg .rsi = some dUpto ∧ wDispGrow.S0.reg .rsp = some (.ptr 0 0) ∧
    wDispGrow.S0.reg .rbx = some (.load 0 440 8) ∧ wDispGrow.S0.reg .r13 = some dPc2 ∧
    writesWithin wDispGrow.S0 [(0, 0, 8)] = true ∧ frameFree true [] [(0, 0, 8)] = true := by
  decide +kernel

/-- The covered stride: nothing written; RBX the pc, R13 `pc + 2`. -/
theorem dispGrow_S1 : wDispGrow.S1.mem = [] ∧ wDispGrow.S1.reg .rsp = some (.ptr 0 8) ∧
    wDispGrow.S1.reg .rbx = some (.load 0 440 8) ∧ wDispGrow.S1.reg .r13 = some dPc2 := by
  decide +kernel

/-- **`wDispBack`**: to 3262, nothing written, RBX and R13 kept. -/
theorem dispBack_leaves : run ExecuteMem.code jt [3262] 6636 (handlerS [] [] [] []) =
    some [⟨[], wDispBack.S0, .at 3262⟩] := by
  rw [wDispBack]

theorem dispBack_S0 : wDispBack.S0.mem = [] ∧ wDispBack.S0.reg .rsp = some (.ptr 0 8) ∧
    wDispBack.S0.reg .rbx = some (.reg .rbx) ∧ wDispBack.S0.reg .r13 = some (.reg .r13) := by
  decide +kernel

/-- **`wDispCnt`'s leaves**: the two bounds' panics, and the jump by the op's tag. -/
theorem dispCnt_leaves : run ExecuteMem.code jt [] 3262 dCntS =
    some [⟨[(dB1, true)], wDispCnt.S0, .call "_RNvNtCskADBYZwJmSU_4core9panicking18panic_bounds_check" 8339⟩,
      ⟨[(dB2, true), (dB1, false)], wDispCnt.S1,
        .call "_RNvNtCskADBYZwJmSU_4core9panicking18panic_bounds_check" 8339⟩,
      ⟨[(dB2, false), (dB1, false)], wDispCnt.S2, .jmpAt dCntJmp⟩] := by
  rw [wDispCnt]; rfl

/-- **The jump's state**: the count one more and the count before at slot `1264`; the op's bytes
in R15, R10, R9, RBX, R8, RBP, R14; RAX the ops, RCX `48 pc`; R13 kept. -/
theorem dispCnt_S2 : wDispCnt.S2.mem = [⟨5, 0, 4, .bin .add .W32 (.load 5 0 4) (.lit 1)⟩,
      ⟨0, 1272, 8, .load 5 0 4⟩] ∧
    wDispCnt.S2.reg .r15 = some (.un (.zext .W8) .W32 (.load 7 0 1)) ∧
    wDispCnt.S2.reg .r10 = some (.un (.zext .W8) .W32 (.load 7 1 1)) ∧
    wDispCnt.S2.reg .r9 = some (.load 7 4 4) ∧ wDispCnt.S2.reg .rbx = some (.load 7 8 8) ∧
    wDispCnt.S2.reg .r8 = some (.bin .shr .W64 (.load 7 8 8) (.lit 32)) ∧
    wDispCnt.S2.reg .rbp = some (.load 7 16 8) ∧ wDispCnt.S2.reg .r14 = some (.load 7 24 8) ∧
    wDispCnt.S2.reg .rax = some (.load 6 0 8) ∧ wDispCnt.S2.reg .rcx = some dOpOff ∧
    wDispCnt.S2.reg .r13 = some (.reg .r13) ∧ wDispCnt.S2.reg .rsp = some (.ptr 0 8) ∧
    writesWithin wDispCnt.S2 [(0, 1272, 1280), (5, 0, 4)] = true ∧
    frameFree true [6, 7, 8] [(0, 1272, 1280)] = true := by
  decide +kernel

end

end ProverX64V3Clmul.Execute.WalkMem
