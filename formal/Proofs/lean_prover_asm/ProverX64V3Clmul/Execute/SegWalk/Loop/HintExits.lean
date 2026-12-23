module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Exits
public meta import ProverX64V3Clmul.Execute.SegWalk.Loop.Pieces.HeadWalk
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `walk::<Segment>`'s hint handlers (x86-64): their error exits to the walk's

`.LBB520_1567` (9716), the error exit of `FrameAddress` and `CellAddress`, copies the error at
`192(%rsp)` to the result through `.LBB520_1552` (9608): its first word from RCX, its `u32` at `8`
from EAX (`ErrExitRegs`), the rest from the frame's `204..296`, then goes on to the walk's error
exit (10251). `exit_9716`: it is `ExitOk`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Loop

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.Arith (RegExitS res_regs get_of_wordAt byteOf_trunc32)

@[expose] public section

/-- The exit's jumps: `.LBB520_1567`'s to `.LBB520_1552` (9720 to 9608), and its copy's to
`.LBB520_1616` (10251). -/
def hintExitJt : List (Nat × Nat) := [(9720, 9608), (9615, 10251)]

end

set_option Elab.async false

sym_walk wx9716 := run code hintExitJt [10251] 9716 hSA

public section

theorem wx9716_leaves : run code hintExitJt [10251] 9716 hSA = some [⟨[], wx9716.S0, .at 10251⟩] := by
  rw [wx9716]

theorem wx9716_S0 : RegExitS wx9716.S0 .rcx (.un .trunc .W32 (.reg .rax)) := by decide +kernel

variable [Host] {k : Nat}

/-- **`.LBB520_1567` reaches the walk's error exit.** -/
theorem exit_9716 (hpl : Placed code k) : ExitOk k 9716 := by
  obtain ⟨-, -, -, hww, hrsp, hr15⟩ := wx9716_S0
  refine exit_of_leaf hpl wx9716_leaves hrsp hr15 hww fun c s oc m m' hR h hregs hm ↦ ?_
  obtain ⟨h192, h200⟩ := hregs
  rw [hR] at h192 h200
  exact res_regs h hm wx9716_S0 h192 fun i hi ↦
    ((get_of_wordAt h200 hi).trans (congrArg some (byteOf_trunc32 _ i)).symm).symm

end

#guard_axioms ProverX64V3Clmul.Execute.SegWalk.Loop.exit_9716

end ProverX64V3Clmul.Execute.SegWalk.Loop
