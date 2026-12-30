module

public import ProverX64V3Clmul.Execute.SegWalk.ErrCall
public meta import ProverX64V3Clmul.Execute.SegWalk.ErrCall.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `walk::<Segment>`'s `Jump` handler (x86-64), `tail`: the branch's walk

At 5153 the code tests `c` (`cmpq $0, 24(%rsp)`, `je .LBB520_1544`): `c = 0` goes to
`.LBB520_1544` (9532), `incl %ebp`, and on to the back edge `.LBB520_1545` (9534); else on to
`jumpD`'s entry (5155). The walk runs from `ErrCall`'s path entry at 5153 (`T`: the frame, the
program and the pc), writing nothing.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Jump.Tail

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegmentsSegment

@[expose] public section

/-- The test of `c` at `24(%rsp)` (region 0's `32`): zero. -/
def zeroC : SBool := .cmp .eq .W64 (.load 0 32 8) (.lit 0)

/-- `je .LBB520_1544`: 5154 to 9532. -/
def jt : List (Nat × Nat) := [(5154, 9532)]

/-- The tail's entry, as `ErrCall`'s path entry: the frame, the program and the pc. -/
abbrev T : Cut2 := ErrCall.entry 0 5153 0

end

set_option Elab.async false

sym_walk wT := run code jt [5155, 9534] T.i T.S

public section

theorem ok_T : run code jt [5155, 9534] T.i T.S =
    some [⟨[(zeroC, true)], wT.S0, .at 9534⟩, ⟨[(zeroC, false)], wT.S1, .at 5155⟩] :=
  wT.trans rfl

/-- `c = 0`: nothing written, RSP and R15 kept, EBP incremented. -/
theorem ok_S0 : wT.S0.mem = [] ∧ wT.S0.reg .rsp = some (.ptr 0 8) ∧
    wT.S0.reg .r15 = some (.var 15) ∧
    wT.S0.reg .rbp = some (.bin .add .W32 (.reg .rbp) (.lit 1)) := by
  decide +kernel

/-- `c ≠ 0`: nothing written, RSP, R15 and RBP kept. -/
theorem ok_S1 : wT.S1.mem = [] ∧ wT.S1.reg .rsp = some (.ptr 0 8) ∧
    wT.S1.reg .r15 = some (.var 15) ∧ wT.S1.reg .rbp = some (.reg .rbp) := by
  decide +kernel

end

end ProverX64V3Clmul.Execute.SegWalk.Jump.Tail
