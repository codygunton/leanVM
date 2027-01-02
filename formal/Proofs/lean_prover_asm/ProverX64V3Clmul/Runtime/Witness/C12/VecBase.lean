import ProverX64V3Clmul.Runtime.Witness.Joint.PreC2C3
import ProverAsm.Runtime.X64.FinishGrow
import ProverAsm.Runtime.LibcWitness.AnyHost
import ProverX64V3Clmul.Runtime.Witness.Joint.GotPre
import ProverX64V3Clmul.Runtime.Witness.Joint.LibBase
import ProverX64V3Clmul.Shim.C12.VecSourceTarget
import ProverAsm.Heavy

/-!
# C12.18 (`rawVecNullFailureSource`) on the base state

`rawVecNullFailureSource_base` takes all the premises of the row's statement at once, on the base state (`LibBase`: a pool of two threads, a live block of 64 bytes at `0x100004D0`, the
allocator's bump word owned): one copy of `finish_grow` is placed, `malloc` and `realloc` meet their contracts, the stack has `144` bytes, and `FgPreAl` holds at the entry of the copy
(a growth of an empty vector to four elements of `8` bytes, the result at `0x20002000`). Its last conjunct is the row's theorem (`Deployment.C12.Target.rawVecNullFailureSource_holds`)
at that state.

**What is not shown**: a growth that fails. The heap of this state has room, so this is an example of the premises, not of the error.
-/

namespace ProverX64V3Clmul.Runtime.Witness.C12

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Runtime.LibcWitness ProverAsm.Runtime.X64.FinishGrow
open ProverAsm.Statement.TranscriptTier
open ProverAsm.Runtime.LibcWitness.Two (End)
open ProverAsm.Witness ProverAsm.Witness.PlaceCells ProverAsm.Witness.Place.Stand ProverAsm.Witness.Place.All ProverAsm.Witness.TwoState
open ProverX64V3Clmul.Runtime.Witness.Joint

attribute [local instance high] instLabelsOfHost
attribute [local instance] hostS

/-- The growth of an empty vector to four elements of `8` bytes on the base memory: the result's `24` bytes at `0x20002000`, RSP `0x20100008`. -/
def mFg [End] : MachineData where
  regs := { rsp := 0x20100008, rdi := 0x20002000, rsi := 0, rdx := 8, rcx := 4, r8 := 8, r9 := 8 }
  dmem := dT slotOf (startOf cellsAt) []
  fsBase := ProverAsm.Runtime.LibcWitness.modelTp

theorem mFg_stack [End] : StackAt mFg 144 0x200F0008 0x20100008 := ⟨rfl, by decide, by decide, by decide⟩

theorem mFg_pre [End] : FgPreAl (wrt 64) 144 8 sT mFg := by
  have hs := mFg_stack
  have ho : old 8 mFg = [] := rfl
  have hown : ∀ i < 24, ¬ sT.own (0x20002000#64 + BitVec.ofNat 64 i) := fun i hi h => by
    have h1 := rgN (A := 0x20002000) (n := 24) (ProverAsm.Runtime.inRange_add hi) (by decide)
    have h2 := (own_at h).1
    omega
  have e8 : reg mFg .r8 = 8#64 := rfl
  have e9 : reg mFg .r9 = 8#64 := rfl
  have ec : reg mFg .rcx = 4#64 := rfl
  have ed : reg mFg .rdi = 0x20002000#64 := rfl
  have er : rspOf mFg = 0x20100008#64 := rfl
  refine ⟨⟨by rw [er]; decide, rfl⟩, hs.rtPre factsS no_data rfl, ⟨by rw [e8]; decide, by rw [e8]; decide⟩, by rw [e9]; decide,
    by unfold nbOf; rw [ec, e8]; decide, ?_, by rw [ed]; exact dT_mapped no_data (A := 0x20002000) (n := 24) (by decide),
    by unfold NoWrap; rw [ed]; decide, by unfold Apart; rw [ed, er]; decide, by rw [ed]; exact hown, ?_, by rw [ed]; exact got_free factsS fun q hq => by have := rgN (A := 0x20002000) (n := 24) hq (by decide); omega⟩
  · rw [ho]
    nofun
  · rw [ho]
    nofun

/-- **C12.18: all premises of `rawVecNullFailureSource` hold together on the base state**, those of the entry of `finish_grow` included, and the row's conclusion follows there. -/
theorem rawVecNullFailureSource_base [End] : ∃ k, LibBase mFg ∧
    Placed (ProverX64V3Clmul.Runtime.FinishGrowCore.code.map (relabel id)) k ∧ MallocSpec (wrt 64) 64 ∧ ReallocSpec (wrt 64) 64 ∧
    64 + 80 ≤ 144 ∧ FgPreAl (wrt 64) 144 8 sT mFg ∧
    Eventually (step1 Host.exe) (fun st ↦ st.pc = retOf mFg ∧ rspOf st.data = rspOf mFg + 8#64 ∧
      (word st.data.dmem (reg mFg .rdi) = 1#64 →
        (∃ σ', RtPostRel (wrt 64) 144 sT σ' (fun a ↦ InRange (reg mFg .rdi) 24 a ∨ InRegions (old 8 mFg) a) (InRegions (old 8 mFg)) mFg st.data ∧
          σ'.live = sT.live ∧ HoleKept mFg st.data) ∧
        (nbOf 8 mFg + (reg mFg .r8).toNat ≤ 2 ^ 63 → word st.data.dmem (reg mFg .rdi + 8#64) ≠ 0#64))) ⟨mFg, Kraken.label! (id fgSym)⟩ := by
  obtain ⟨k, hk⟩ := placedS (f := Place.Runtime1.fFinishGrowCore) (Place.Lists.in_Runtime1 (by simp [Place.Runtime1.fns])) (by decide +kernel)
  obtain ⟨⟨_, h1⟩, ⟨_, h2⟩, ⟨_, h3⟩, -, -⟩ := stand_placed
  have C := cContracts (B := 64) (S := 64) h1 flagsS h2 h3
  have hk' : Placed (ProverX64V3Clmul.Runtime.FinishGrowCore.code.map (relabel id)) k := by rw [map_relabel_id]; exact hk
  exact ⟨k, libBase_of no_data rfl, hk', C.malloc, C.realloc, by decide, mFg_pre,
    Deployment.C12.Target.rawVecNullFailureSource_holds id hk' C.malloc C.realloc (by decide) sT mFg mFg_pre⟩

#guard_axioms mFg_pre
#guard_axioms rawVecNullFailureSource_base

end ProverX64V3Clmul.Runtime.Witness.C12
