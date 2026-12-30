module

public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Cells.Stop
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Stop
public meta import ProverX64V3Clmul.Execute.SegWalk.Arith.Stop
public meta import ProverAsm.Witness.X64.Lanes.Tpl
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment

/-!
# `walk::<Segment>`'s `KECCAK` handler (x86-64): a `Krow` chunk's allocation failure

A `Krow` chunk's `malloc` that returns null goes to `.LBB520_1708` (directive 10706), which jumps
to `.LBB520_1700` (10659) and calls `raw_vec::handle_error`, an allocation failure's entry
(`Placed.Cells.stop_alloc`), as `RowKit.stop10657` the other tables'.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Keccak.Row

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Execute.SegmentsSegment
open ProverAsm.Statement (allocFailureEntries)
open ProverX64V3Clmul.Execute.SegWalk.Arith (stT)

set_option Elab.async false

sym_walk wAllocErrK := run code [(10708, 10659)] [] 10706 stT.S

public section

/-- **A `Krow` chunk's `malloc` fails.** -/
theorem allocErrK_walk : ∃ l S' j, l ∈ allocFailureEntries ∧ (l = ProverAsm.Runtime.rawVecHandleErrorLabel ∧ ∃ v : Nat, S'.reg .rdi = some (.lit v) ∧ BitVec.ofNat 64 v ≠ 0#64) ∧
    run code [(10708, 10659)] [] 10706 stT.S = some [⟨[], S', .call l j⟩] :=
  ⟨_, _, _, by simp [allocFailureEntries, ProverAsm.Runtime.rawVecHandleErrorLabel], ⟨rfl, _, rfl, by decide⟩, wAllocErrK⟩

end

end ProverX64V3Clmul.Execute.SegWalk.Keccak.Row
