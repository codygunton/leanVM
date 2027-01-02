import ProverX64V3Clmul.Runtime.Witness.Joint.PreC2C3
import ProverAsm.Runtime.X64.FinishGrow
import ProverAsm.Runtime.LibcWitness.AnyHost
import ProverAsm.Heavy

/-!
# C12.18: the conditions of `rawVecNullFailureSource` hold together

`rawVecNullFailureSource_example`: on the host of the joint examples, one copy of `finish_grow` is placed, the library meets its contracts, and the state `mG` meets `finish_grow`'s entry condition: an empty vector grows to four elements of `8` bytes.

**What is not shown**: a growth that fails. The heap of this state has room, so this is an example of the premises, not of the error.
-/

namespace ProverX64V3Clmul.Runtime.Witness.C12

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Runtime.LibcWitness ProverAsm.Runtime.X64.FinishGrow
open ProverAsm.Statement.TranscriptTier
open ProverAsm.Witness ProverAsm.Witness.Place.Stand ProverAsm.Witness.Place.All ProverX64V3Clmul.Runtime.Witness.Joint

attribute [local instance high] instLabelsOfHost
attribute [local instance] hostS

/-- **The growth of an empty vector to four elements of `8` bytes**, the result's `24` bytes at `0x20001000`. -/
def mG : MachineData where
  regs := { rsp := 0x40000008, rdi := 0x20001000, rsi := 0, rdx := 8, rcx := 4, r8 := 8, r9 := 8 }
  dmem := dP
  fsBase := ProverAsm.Runtime.LibcWitness.modelTp

theorem atG : AtP mG := ⟨rfl, rfl⟩

theorem finishGrow_pre : FgPreAl (wrt 64) 144 8 ColdFill.σC mG := by
  have ho : old 8 mG = [] := rfl
  have hb := atG.buf (S := 144) (A := 0x20001000) (n := 24) (by decide) (by decide) (by decide)
  refine ⟨⟨show (0x40000008#64).toNat % 16 = 8 by decide, rfl⟩, atG.rtPre (by decide), ⟨by decide, by decide⟩, by decide, by decide, ?_, hb.1, hb.2.1, hb.2.2, fun i hi ↦ not_own ?_, ?_, gotApart (by decide) (by decide)⟩
  · rw [ho]
    nofun
  · show 0x20000000 ≤ (0x20001000#64 + BitVec.ofNat 64 i).toNat
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  · rw [ho]
    nofun

/-- **C12.18: all premises of `rawVecNullFailureSource` hold together**, those of the entry of `finish_grow` included. -/
theorem rawVecNullFailureSource_example : ∃ k, Placed (ProverX64V3Clmul.Runtime.FinishGrowCore.code.map (relabel id)) k ∧ MallocSpec (wrt 64) 64 ∧ ReallocSpec (wrt 64) 64 ∧
    64 + 80 ≤ 144 ∧ FgPreAl (wrt 64) 144 8 ColdFill.σC mG := by
  obtain ⟨k, hk⟩ := placedS (f := Place.Runtime1.fFinishGrowCore) (Place.Lists.in_Runtime1 (by simp [Place.Runtime1.fns])) (by decide +kernel)
  obtain ⟨⟨_, h1⟩, ⟨_, h2⟩, ⟨_, h3⟩, -, -⟩ := stand_placed
  have C := cContracts (B := 64) (S := 64) h1 flagsS h2 h3
  exact ⟨k, by rw [map_relabel_id]; exact hk, C.malloc, C.realloc, by decide, finishGrow_pre⟩

#guard_axioms rawVecNullFailureSource_example

end ProverX64V3Clmul.Runtime.Witness.C12
