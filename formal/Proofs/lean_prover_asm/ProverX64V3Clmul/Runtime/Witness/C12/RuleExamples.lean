import ProverX64V3Clmul.Runtime.Witness.C12.Vec
import ProverX64V3Clmul.Runtime.Witness.Joint.GotPre
import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Desc.SplitCall
import ProverAsm.Layout.X64.Tables.CallocPad
import ProverAsm.Runtime.X64.GrowOne

/-!
# States that meet the preconditions with the calling rule

`CallRule` says that RSP is 8 modulo 16, as at a function's entry. In the precondition of code inside a frame it is false, and a theorem from such a precondition says
nothing. Most preconditions with the rule stand in a contract at a function's label. Those below do not name a label, so each has a state here, on the host of the joint
examples, that meets it: `malloc`'s and `realloc`'s (`MallocP`, `ReallocP`), the one of `finish_grow` without its layout registers (`FgCore`)
and at any alignment (`FgPreQ`), a copy's (`CopyFacts`)
and the padding functions' (`PadPre`). The states are built: no run is shown to reach them.
-/

namespace ProverX64V3Clmul.Runtime.Witness.C12

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Runtime.LibcWitness ProverAsm.Runtime.X64.FinishGrow
open ProverAsm.Witness ProverAsm.Witness.Place.Stand ProverAsm.Witness.Place.All ProverX64V3Clmul.Runtime.Witness.Joint

attribute [local instance high] instLabelsOfHost
attribute [local instance] hostS

theorem mallocP_example : ∃ m, MallocP (wrt 64) 64 TwoState.sT m :=
  let ⟨_, _, a, _, _, _, _, h, _⟩ := malloc_call; ⟨a, h⟩

theorem reallocP_example : ∃ m, ReallocP (wrt 64) 64 TwoState.sT 64 m :=
  let ⟨_, _, a, _, _, _, _, h, _⟩ := realloc_call; ⟨a, h⟩

/-- The growth of an empty vector to four elements. -/
theorem fgCore_example : ProverAsm.Runtime.X64.GrowOne.FgCore (wrt 64) 144 8 ColdFill.σC ⟨0, 0⟩ mG :=
  have ⟨h1, h2, _, _, _, h3, h4, h5, h6, h7, h8, h9⟩ := finishGrow_pre
  ⟨h1, h2, by decide, by decide, h3, h4, h5, h6, h7, h8, h9⟩

/-- The same growth, the alignment 8 as `finish_grow` with any alignment asks it. -/
theorem fgPreQ_example : FgPreQ 8 (wrt 64) 144 8 ColdFill.σC mG :=
  have ⟨h1, h2, _, h3, _, h⟩ := finishGrow_pre
  ⟨h1, h2, ⟨by decide, by decide⟩, h3, ⟨by decide, by decide⟩, h⟩

/-- A copy of 64 bytes from `0x20003000` to `0x20002000`. -/
def mCopy : MachineData where
  regs := { rsp := 0x40000008, rdi := 0x20002000, rsi := 0x20003000, rdx := 64 }
  dmem := dP
  fsBase := ProverAsm.Runtime.LibcWitness.modelTp

theorem atCopy : AtP mCopy := ⟨rfl, rfl⟩

theorem copyFacts_example : ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.CopyFacts (wrt 64) 64 mCopy 0x20002000#64 0x20003000#64 64 true := by
  have hd := atCopy.buf (S := 64) (A := 0x20002000) (n := 64) (by decide) (by decide) (by decide)
  have hs := atCopy.buf (S := 64) (A := 0x20003000) (n := 64) (by decide) (by decide) (by decide)
  refine ⟨atCopy.stack (by decide), atCopy.stack (by decide), (atCopy.dataRule rfl (S := 64) (A := 0x20002000) (n := 64) (by decide) (by decide) (by decide)).mono
    fun p hp ↦ hp.elim .inr .inl, rfl, rfl, by decide, hd.1, hs.1, hd.2.1, hs.2.1, ?_, fun _ ↦ by unfold Apart; decide⟩
  show Apart 0x20002000#64 64 0x40000008#64 8
  unfold Apart
  decide

/-- The result's 24 bytes at `0x20001000`. -/
theorem padPre_example : ProverAsm.Layout.X64.Tables.PadPre (wrt 64) 64 ColdFill.σC mG := by
  have hb := atG.buf (S := 64) (A := 0x20001000) (n := 24) (by decide) (by decide) (by decide)
  refine ⟨atG.rtPre (by decide), finishGrow_pre.1, hb.1, hb.2.1, hb.2.2, gotAtOne atG (S := 64) (A := 0x20001000) (n := 24) (by decide) (by decide) (by decide) (by decide) (by decide), fun i hi ↦ not_own ?_⟩
  show 0x20000000 ≤ (0x20001000#64 + BitVec.ofNat 64 i).toNat
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

#guard_axioms mallocP_example
#guard_axioms reallocP_example
#guard_axioms fgCore_example
#guard_axioms fgPreQ_example
#guard_axioms copyFacts_example
#guard_axioms padPre_example

end ProverX64V3Clmul.Runtime.Witness.C12
