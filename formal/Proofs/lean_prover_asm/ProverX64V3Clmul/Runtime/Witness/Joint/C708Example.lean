import ProverX64V3Clmul.Runtime.Witness.Joint.CommittedWriter
import ProverX64V3Clmul.Runtime.Witness.Joint.JointC5
import ProverAsm.Witness.X64.Tramp.Slice.TransposeTarget

/-!
# C7.08 (transpose): a state that meets the slice transpose's start

The row's text speaks of a stage of the trampoline's transpose and of what it reads and writes: a frame of 1312 bytes and five constants. No thread and no library call enters it. So the example needs a state for
the row's own premises: `c708_transpose_joint` gives one state `mT` on the host `hostS`, in the memory of the joint call state, where the trampoline `run` is placed, the stage's start `StageOk runT mT` holds, the
frame and the constants are what the run may read, the frame what it may write, and the run from directive 161 reaches 484 with the frame transposed (or the conclusion of `c708_transpose` holds there).
-/

namespace ProverX64V3Clmul.Runtime.Witness.Joint

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Runtime.LibcWitness ProverAsm.Witness ProverAsm.Witness.Place.Stand
open ProverAsm.Witness.TwoState ProverAsm.Witness.Place.All ProverAsm.Witness.PlaceCells ProverAsm.Witness.SeqHost
open ProverAsm.Runtime.LibcWitness.Two (End)
open ProverAsm.Witness.X64.Lanes (InTables TablesIn tableAddr)
open ProverAsm.Witness.X64.Transpose (StageOk ConstsIn FrameRange)
open ProverAsm.Witness.X64.Tramp (runTables runCode frameBytes)
open ProverAsm.Witness.X64.Tramp.Slice (runT)

attribute [local instance] hostS
attribute [local instance high] instLabelsOfHost

theorem placed_runTramp : ∃ k, Placed ProverAsm.Witness.X64.Tramp.runCode k :=
  placedS (f := Place.KeccakGkr4.fRunClosure1Closure0) (Place.Lists.in_KeccakGkr4 (List.mem_of_getElem? (show Place.KeccakGkr4.fns[8]? = some Place.KeccakGkr4.fRunClosure1Closure0 from rfl))) (by decide +kernel)

/-- The trampoline's constants are tables of the image. -/
theorem runTramp_mem : ∀ t ∈ runTables, (t.1, t.2.1) ∈ ProverAsm.Contract.Prove.EntryImage.proveImageAll.tables := by decide +kernel

theorem runTramp_align : ∀ t ∈ runTables, ProverAsm.Statement.tableAlign t.1 = t.2.2 := by decide +kernel

section
variable [End]

/-- The constants of the trampoline's transpose are in memory at their labels, off everything in `Area`. -/
theorem tables_runTramp {es : List ProverAsm.Witness.Commit.Ent} (hD : Data es) : TablesIn (dT slotOf (startOf cellsAt) es) runTables ∧
    ∀ t ∈ runTables, (tableAddr t).toNat + t.2.1.length ≤ 0x5000000 := by
  have hb : ∀ t ∈ runTables, ∃ A, tableAddr t = BitVec.ofNat 64 A ∧ A + t.2.1.length ≤ 0x5000000 := fun t ht => by
    obtain ⟨A, e, h1⟩ := ProverAsm.Witness.EntryProve.region_at factsS
      (List.mem_append_left _ (ProverAsm.Contract.Prove.EntryImage.table_fixed (runTramp_mem t ht)))
    exact ⟨A, e, h1⟩
  have hn : ∀ t ∈ runTables, (tableAddr t).toNat + t.2.1.length ≤ 0x5000000 := fun t ht => by
    obtain ⟨A, e, h1⟩ := hb t ht
    rw [e, ProverAsm.Witness.EntryLoaded.nat_ofNat (by omega)]
    exact h1
  refine ⟨fun t ht => ?_, hn⟩
  obtain ⟨hbytes, hal⟩ := (file_at factsS hD).table (t.1, t.2.1) (runTramp_mem t ht)
  refine ⟨hbytes, by unfold NoWrap; have := hn t ht; omega, ?_⟩
  rw [← runTramp_align t ht]
  exact hal

end

/-- The frame's address: 32-aligned, in `Area`. -/
abbrev fT : BitVec 64 := 0x20100000#64

section
variable [End]

/-- **A state at the stage's start**: RSP the frame. -/
def mT : MachineData where
  regs := { rsp := 0x20100000 }
  dmem := dT slotOf (startOf cellsAt) []
  fsBase := ProverAsm.Runtime.LibcWitness.modelTp

theorem mT_dmem : mT.dmem = dT slotOf (startOf cellsAt) [] := by dsimp only [mT]

/-- **`StageOk runT mT`**: the frame is mapped and aligned, the constants are in memory apart from it. -/
theorem stage_T : StageOk runT mT where
  align := by show (0x20100000#64).toNat % 32 = 0; decide
  frame := by
    rw [mT_dmem]
    exact dT_mapped data_nil (A := 0x20100000) (n := frameBytes) (by decide)
  noWrap := by show (0x20100000#64).toNat + frameBytes ≤ 2 ^ 64; decide
  consts := by
    obtain ⟨h1, h2⟩ := tables_runTramp (es := []) data_nil
    refine ⟨mT_dmem ▸ h1, fun t ht => ?_⟩
    have := h2 t ht
    show Apart (0x20100000#64) frameBytes _ _
    unfold Apart
    show (0x20100000#64).toNat + frameBytes ≤ (tableAddr t).toNat ∨ (tableAddr t).toNat + t.2.1.length ≤ (0x20100000#64).toNat
    right
    have : (0x20100000#64).toNat = 0x20100000 := by decide
    omega
  regs := fun _ h => by cases h
  vregs := fun _ h => by cases h

end

/-- **C7.08 (transpose) on the joint host**: the trampoline `run` is placed, a state `mT` meets the stage's start `StageOk runT`, the run may read the frame and the constants and write the frame, and from
directive 161 the run reaches 484 with the frame's 64 words transposed, the stage's start facts kept (`c708_transpose`). -/
theorem c708_transpose_joint : ∃ (k : Nat) (m : MachineData) (Rd Wr : BitVec 64 → Prop), Placed ProverAsm.Witness.X64.Tramp.runCode k ∧ StageOk runT m ∧ runT.In Rd Wr (rspOf m) ∧
    Eventually (step1Acc Rd Wr Host.exe) (fun st ↦ st.pc = Host.addrOf (k + 484) ∧
      rspOf st.data = rspOf m ∧
      (∀ z < 64, ∀ c < 64, (word st.data.dmem (rspOf m + BitVec.ofNat 64 (256 + 8 * z))).getLsbD c =
        (word m.dmem (rspOf m + BitVec.ofNat 64 (256 + 8 * c))).getLsbD z) ∧
      (∀ r ∈ ProverAsm.Witness.X64.Tramp.Slice.keptRegs, st.data.regs.get64 r = m.regs.get64 r) ∧
      st.data.regs.get64 .r9 = m.regs.get64 .r9 + 1#64 ∧ st.data.df = m.df ∧
      Kept m.dmem st.data.dmem ∧
      SameOutside m.dmem st.data.dmem (FrameRange (rspOf m) 160 1280) ∧ StageOk runT st.data)
      ⟨m, Host.addrOf (k + 161)⟩ := by
  obtain ⟨E⟩ := ProverAsm.Witness.WarmProve.end_exists
  obtain ⟨k, hk⟩ := placed_runTramp
  refine ⟨k, mT, fun q => InRange fT frameBytes q ∨ InTables runTables q, fun q => InRange fT frameBytes q, hk, stage_T, ⟨fun i hi => ?_, fun q hq => .inr hq⟩, ?_⟩
  · exact ⟨.inl (ProverAsm.Runtime.inRange_add hi), ProverAsm.Runtime.inRange_add hi⟩
  · exact Deployment.C7.Target.c708_transpose hk stage_T ⟨fun i hi => ⟨.inl (ProverAsm.Runtime.inRange_add hi), ProverAsm.Runtime.inRange_add hi⟩, fun q hq => .inr hq⟩

#guard_axioms c708_transpose_joint

end ProverX64V3Clmul.Runtime.Witness.Joint
