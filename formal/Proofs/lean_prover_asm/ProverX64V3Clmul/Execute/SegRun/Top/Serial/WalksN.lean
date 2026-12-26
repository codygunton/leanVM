module

public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.WalksM
public meta import ProverX64V3Clmul.Execute.SegRun.Top.Serial.WalksM
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsRun
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `segments::run`'s serial part (x86-64): the walk from the second call's return

`wW2x`: from `w2` (98), with stops at the shared exits (4795, 4839), at the loop's head (44), at the
copy of the cursors (`w2n`, 126) and at the path without streams (306).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegmentsRun

set_option Elab.async false

@[expose] public section

/-- At the copy of the first iteration's cursors: RCX `fp` there, RBP `fp` at the mark; the frame
holds the entries' length, both `next_free`s and the streams' count. -/
def w2n : Cut2 :=
  sc 126 [(.rcx, hi32 61), (.rbx, lo32 47), (.r12, .var 51), (.r14, .var 55), (.rbp, hi32 47)]
    [⟨0, 120, 8, .var 56⟩, ⟨0, 88, 8, lo32 58⟩, ⟨0, 112, 4, lo32 62⟩, ⟨0, 24, 8, .var 64⟩,
      ⟨4, 8, 8, .var 63⟩] (ret := 139)

/-- What the leaf to `w2n` writes: the streams' count, `next_free`. -/
def limN : List (Nat × Nat × Nat) := [(0, 24, 32), (0, 112, 116)]

end

sym_walk wW2x := run code jt [44, 126, 306, 4795, 4839] w2.i w2.S

public section

/-- **The error's leaf after the second walk** (to 4795). -/
theorem w2_err : wW2x.S0.mem = [] ∧ wW2x.S0.reg .rsp = some (.ptr 0 8) ∧
    wW2x.S0.reg .rcx = some (.var 59) ∧
    wW2x.S0.reg .rax = some (.un (.zext .W8) .W32 (.un (.bytes 0 1) .W64 (.var 60))) := by
  decide +kernel

/-- **The end's leaf after the second walk** (to 4839). -/
theorem w2_done : wW2x.S1.mem = [] ∧ wW2x.S1.reg .rsp = some (.ptr 0 8) := by
  decide +kernel

/-- **The leaf to the copy of the cursors** (126). -/
theorem w2_go : writesWithin wW2x.S2 limN = true ∧ wW2x.S2.reg .rsp = some (.ptr 0 8) ∧
    edgeOk2 [] w2 w2n 13 wW2x.S2 limN = true ∧
    (w2.dirty ++ limN).all (covered [] [] w2 w2n) = true := by
  decide +kernel

theorem limN_fr : Prep.FrLim limN := by decide

end

end ProverX64V3Clmul.Execute.SegRun.Top.Serial
