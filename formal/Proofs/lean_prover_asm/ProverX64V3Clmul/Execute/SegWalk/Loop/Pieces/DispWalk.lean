module

public import ProverX64V3Clmul.Execute.SegWalk.Loop.Pieces.Env
public meta import ProverX64V3Clmul.Execute.SegWalk.Loop.Pieces.Env
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import ProverAsm.Heavy
public meta import ProverAsm.Heavy

/-!
# `walk::<Segment>`'s op dispatch: its walk (x86-64)

`.LBB520_806` (directive 4470) to the op's handler, one walk (`wDisp`): `upto = max(pc + 2, fp)`
(the pc at slot `184`, `fp` at `64`), the segment's `abandoned` byte (`264(sa)`) or-ed with
`upto >> 6` at least the g-power table's strides' length (the table's header at `184(sa)`, region
`5`); `bytecode_count[pc] += 1` (the count's word, region `6`; the count before to slot `816`);
the two bounds' panics (`pc` against the counts' length, slot `1360`, and the ops' length, the
program's word `16`, region `7`); the op's 48 bytes (region `8`) into RDI, R11, R8, R13, R12, R14
and the high half of its word `8` to slot `48`; the jump through `.LJTI520_1` (region `9`) by the
op's tag.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Loop

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegRun (segJtLabel)

@[expose] public section

/-- The pc (slot `184`). -/
def dPc : Sym := .load 0 192 8

/-- `pc + 2`. -/
def dPc2 : Sym := .bin .add .W64 dPc (.lit 2)

/-- `max(pc + 2, fp)`, as `cmova` selects it (`fp` at slot `64`). -/
def dUpto : Sym :=
  .ite ((SBool.cmp .ult .W64 (.load 0 72 8) dPc2).not.and (SBool.cmp .eq .W64 (.load 0 72 8) dPc2).not)
    (.load 0 72 8) dPc2

/-- The stride not covered: `upto >> 6` at least the strides' length (`setae`). -/
def dNc : SBool := (SBool.cmp .ult .W64 (.bin .shr .W64 dUpto (.lit 6)) (.load 5 16 8)).not

/-- The `abandoned` byte written: the old one or-ed with `setae`'s, merged into RAX. -/
def dAb : Sym :=
  .bin .or .W8 (.load 4 264 1) (.bin .merge .W8 (.bin .shr .W64 dUpto (.lit 6)) (.ite dNc (.lit 1) (.lit 0)))

/-- The count's address: the counts' pointer (slot `1112`) plus `4 pc`. -/
def dCntA : Sym := .bin .add .W64 (.load 0 1120 8) (.bin .mul .W64 dPc (.lit 4))

/-- `48 pc`, as the code forms it. -/
def dOpOff : Sym := .bin .shl .W64 (.bin .add .W64 dPc (.bin .mul .W64 dPc (.lit 2))) (.lit 4)

/-- The op's address: the ops' pointer (the program's word `8`) plus `48 pc`. -/
def dOpA : Sym := .bin .add .W64 (.load 7 0 8) dOpOff

/-- The op's tag. -/
def dOpTag : Sym := .un (.zext .W8) .W32 (.un (.zext .W8) .W32 (.load 8 0 1))

/-- The dispatch's state: R10 the segment; the g-power table's header (`5`), the pc's count (`6`),
the program's words `8` and `16` (`7`), the op (`8`), the jump table (`9`). -/
def dispS : SState :=
  handlerS [648, 4, 16, 48, 24] [5, 7, 8, 9] [(.r10, .ptr 4 0)] []
    [(.load 4 184 8, 5, 0), (dCntA, 6, 0), (.load 0 96 8, 7, -8), (dOpA, 8, 0)]
    [(segJtLabel 1, 9)] [(dOpTag, 6)]

/-- The counts' bound: the pc at or past the counts' length (slot `1360`). -/
def dB1 : SBool := (SBool.cmp .ult .W64 (.load 0 1368 8) dPc).or (SBool.cmp .eq .W64 (.load 0 1368 8) dPc)

/-- The ops' bound: the pc at or past the ops' length (the program's word `16`). -/
def dB2 : SBool := (SBool.cmp .ult .W64 (.load 7 8 8) dPc).or (SBool.cmp .eq .W64 (.load 7 8 8) dPc)

/-- The jump's target. -/
def dJmp : Sym :=
  .bin .add .W64 (.label (segJtLabel 1))
    (.un (.sext .W32) .W64 (.loadx 9 0 (.bin .mul .W64 dOpTag (.lit 4)) 4))

/-- The dispatch's writes: slot `48`, slot `816`, the count, the `abandoned` byte. -/
def dispLim : List (Nat × Nat × Nat) := [(0, 56, 64), (0, 824, 832), (6, 0, 4), (4, 264, 265)]

end

set_option Elab.async false

sym_walk wDisp := run code [] [] 4470 dispS

public section

/-- **The leaves**: the two bounds' panics, and the jump by the op's tag. -/
theorem disp_leaves : run code [] [] 4470 dispS =
    some [⟨[(dB1, true)], wDisp.S0, .out ".LSegmentsSegment_1694"⟩,
      ⟨[(dB2, true), (dB1, false)], wDisp.S1, .out ".LSegmentsSegment_1693"⟩,
      ⟨[(dB2, false), (dB1, false)], wDisp.S2, .jmpAt dJmp⟩] := by
  rw [wDisp]; rfl

/-- **The jump's state**: the high half of the op's word `8` to slot `48`, the count one more, the
count before to slot `816`, the `abandoned` byte; the op's bytes in RDI, R11, R8, R13, R12, R14;
RBP `pc + 2`, R10 the segment; RSP and R15 kept. -/
theorem disp_S2 : wDisp.S2.mem = [⟨0, 56, 8, .bin .shr .W64 (.load 8 8 8) (.lit 32)⟩,
      ⟨6, 0, 4, .bin .add .W32 (.load 6 0 4) (.lit 1)⟩, ⟨0, 824, 8, .load 6 0 4⟩, ⟨4, 264, 1, dAb⟩] ∧
    wDisp.S2.reg .rdi = some (.un (.zext .W8) .W32 (.load 8 0 1)) ∧
    wDisp.S2.reg .r11 = some (.un (.zext .W8) .W32 (.load 8 1 1)) ∧
    wDisp.S2.reg .r8 = some (.load 8 4 4) ∧ wDisp.S2.reg .r13 = some (.load 8 8 8) ∧
    wDisp.S2.reg .r12 = some (.load 8 16 8) ∧ wDisp.S2.reg .r14 = some (.load 8 24 8) ∧
    wDisp.S2.reg .rbp = some dPc2 ∧ wDisp.S2.reg .r10 = some (.ptr 4 0) ∧
    wDisp.S2.reg .rax = some (.load 7 0 8) ∧ wDisp.S2.reg .rcx = some dOpOff ∧
    wDisp.S2.reg .rsp = some (.ptr 0 8) ∧ wDisp.S2.reg .r15 = some (.reg .r15) ∧
    writesWithin wDisp.S2 dispLim = true := by
  decide +kernel

/-- The frame's writes miss what the loop keeps there, the step count too. -/
theorem disp_free : frameFree true [5, 7, 8, 9] [(0, 56, 64), (0, 824, 832)] = true := by
  decide +kernel

end

end ProverX64V3Clmul.Execute.SegWalk.Loop
