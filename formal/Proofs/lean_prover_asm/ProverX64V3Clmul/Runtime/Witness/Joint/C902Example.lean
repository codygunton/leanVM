import ProverX64V3Clmul.Runtime.Witness.Joint.C708Example
import ProverAsm.Witness.X64.Tramp.Slice.RoundZeroTarget

/-!
# C9.02: states that meet the two transposes' preconditions

`c902_joint`: on the host `hostS`, with the runtime `wrt 64` (two threads, a live block of the library's: the state `sT`), `run`'s trampoline and `block_lanes_into` are placed, and there are

- a state `mS` at directive 98 of the trampoline, with a frame, a state of 102400 bytes, two input states of 25 words each and the transpose's constants, that meets `SlicePre`;
- a state `mZ` at directive 62 of `block_lanes_into`, with a frame, a zero state of 102400 bytes and the slice's constants, that meets `BlSlicePre`.

Both meet `RtPre (wrt 64)` for the runtime `sT`. `RoundZeroTranspose` holds, and its two contracts are applied: from `mS` the run reaches 507 with the state sliced (`SlicePost`), from `mZ` it
reaches 372 with the state zero (`BlSlicePost`).
-/

namespace ProverX64V3Clmul.Runtime.Witness.Joint

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Runtime.LibcWitness ProverAsm.Witness ProverAsm.Witness.Place.Stand
open ProverAsm.Witness.TwoState ProverAsm.Witness.Place.All ProverAsm.Witness.PlaceCells ProverAsm.Witness.SeqHost
open ProverAsm.Runtime.LibcWitness.Two (End)
open ProverAsm.Witness.Commit (Ent w storeAll)
open ProverAsm.Witness.X64.Lanes (InTables TablesIn tableAddr)
open ProverAsm.Witness.X64.Tramp (SlicePre SliceIn SlicePost SliceSpec sliceInputs stateBytes BufIs TableOff runTables frameBytes)
open ProverAsm.Witness.X64.BlockLanes.Into (BlSlicePre BlSlicePost BlSliceSpec sliceTables BlFrameOk blFrameBytes)

attribute [local instance] hostS
attribute [local instance high] instLabelsOfHost

theorem placed_blLanes : ∃ k, Placed ProverX64V3Clmul.KeccakGkr.WitnessBlockLanesInto.code k :=
  placedS (f := Place.KeccakGkr4.fWitnessBlockLanesInto) (Place.Lists.in_KeccakGkr4 (List.mem_of_getElem? (show Place.KeccakGkr4.fns[19]? = some Place.KeccakGkr4.fWitnessBlockLanesInto from rfl))) (by decide +kernel)

theorem sliceTables_mem : ∀ t ∈ sliceTables, t ∈ ProverAsm.Contract.Prove.EntryImage.proveImageAll.tables := by decide +kernel

theorem wordAt_zero {d : DataMem} {a : BitVec 64} (h : ∀ i < 8, d.get? (a + BitVec.ofNat 64 i) = some 0) : WordAt d a 8 0 := by
  refine ⟨fun i hi => by rw [h i hi]; rfl, ?_⟩
  unfold wordOf
  rw [List.map_congr_left (g := fun _ => 0) (fun i hi => by rw [h i (List.mem_range.mp hi)]; simp)]
  simp

/-! ## The slice of `run` -/

/-- The frame, the state and the inputs. -/
abbrev stS : BitVec 64 := 0x20200000#64
abbrev inS : BitVec 64 := 0x20300000#64

/-- The frame's word `104` is `0`: the block's inputs are R14 plus nothing. -/
def esS : List Ent := [(0x20100068#64, 8, w 0)]

theorem data_S : Data esS where
  len := by unfold esS; decide +kernel
  lay := by unfold esS; decide +kernel
  area := by unfold esS; decide +kernel

section
variable [End]

/-- **A state at directive 98 of `run`'s trampoline**: the frame at RSP, the state at R13, two inputs at R14, RBX the count. -/
def mS : MachineData where
  regs := { rsp := 0x20100000, r13 := 0x20200000, r14 := 0x20300000, rbx := 2 }
  dmem := dT slotOf (startOf cellsAt) esS
  fsBase := ProverAsm.Runtime.LibcWitness.modelTp

theorem mS_dmem : mS.dmem = dT slotOf (startOf cellsAt) esS := by dsimp only [mS]

theorem frameWord_S : ProverAsm.Witness.X64.Tramp.frameWord mS 104 = 0 := by
  have h := dT_holds (G := slotOf) (C := startOf cellsAt) data_S _ List.mem_cons_self
  have := (ProverAsm.Witness.TranscriptTier.wordAt8 h).2
  exact this

theorem inputs_S : sliceInputs mS = inS := by
  unfold sliceInputs
  rw [frameWord_S]
  show (0x20300000#64) + BitVec.ofNat 64 0 = _
  simp

/-- **`SlicePre mS`.** -/
theorem slicePre_S : SlicePre mS := by
  have hD := data_S
  have hr : rspOf mS = 0x20100000#64 := rfl
  have h13 : reg mS .r13 = stS := rfl
  have hb : (reg mS .rbx).toNat = 2 := rfl
  have hT := tables_runTramp hD
  have e1 : stS.toNat = 0x20200000 := by decide
  have e2 : (0x20100000#64).toNat = 0x20100000 := by decide
  have e3 : inS.toNat = 0x20300000 := by decide
  unfold SlicePre
  simp only [hr, h13, hb, inputs_S]
  refine ⟨⟨by rw [hr, e2], ?_, by unfold NoWrap ProverAsm.Witness.X64.Tramp.frameBytes; rw [hr, e2]; omega⟩, by omega, ?_, by unfold NoWrap stateBytes; omega, ?_,
    by unfold NoWrap; omega, by unfold Apart stateBytes ProverAsm.Witness.X64.Tramp.frameBytes; omega, by unfold Apart stateBytes; omega,
    by unfold Apart ProverAsm.Witness.X64.Tramp.frameBytes; omega, mS_dmem ▸ hT.1, fun p ⟨t, ht, hp⟩ => ?_⟩
  · rw [mS_dmem]
    exact dT_mapped hD (A := 0x20100000) (n := 1312) (by decide)
  · rw [mS_dmem]
    exact dT_mapped hD (A := 0x20200000) (n := 102400) (by decide)
  · rw [mS_dmem]
    exact dT_mapped hD (A := 0x20300000) (n := 400) (by decide)
  · have h1 := hT.2 t ht
    have h2 := (Sym.inRange_iff (by omega)).mp hp
    constructor <;> intro h
    · have := (Sym.inRange_iff (by unfold stateBytes; omega)).mp h
      unfold stateBytes at this
      omega
    · have := (Sym.inRange_iff (by unfold ProverAsm.Witness.X64.Tramp.frameBytes; omega)).mp h
      unfold ProverAsm.Witness.X64.Tramp.frameBytes at this
      omega

theorem rtPre_S : RtPre (wrt 64) 64 sT mS :=
  (show StackAt mS 64 0x200F0000 0x20100000 from ⟨rfl, by decide, by decide, by decide⟩).rtPre factsS data_S mS_dmem


/-- What the slice writes: the frame and the state. -/
def sWr (q : BitVec 64) : Prop := InRange 0x20100000#64 1312 q ∨ InRange stS 102400 q

/-- What it reads: these, the inputs and the constants. -/
def sRd (q : BitVec 64) : Prop := sWr q ∨ InRange inS 400 q ∨ InTables runTables q

/-- The slice's accesses. -/
theorem sliceIn_S : SliceIn sRd sWr mS where
  frame i hi := ⟨Or.inl (Or.inl (ProverAsm.Runtime.inRange_add hi)), Or.inl (ProverAsm.Runtime.inRange_add hi)⟩
  state i hi := ⟨Or.inl (Or.inr (ProverAsm.Runtime.inRange_add hi)), Or.inr (ProverAsm.Runtime.inRange_add hi)⟩
  inputs i hi := by
    have hb : (reg mS .rbx).toNat = 2 := rfl
    rw [hb] at hi
    rw [inputs_S]
    exact Or.inr (Or.inl (ProverAsm.Runtime.inRange_add (by omega)))
  tables q hq := Or.inr (Or.inr hq)

end

/-! ## The slice of block_lanes_into -/

/-- The zero state. -/
def esZ : List Ent := [(stS, 102400, List.replicate 102400 0)]

theorem data_Z : Data esZ where
  len := fun e he => by
    unfold esZ at he
    obtain rfl := List.mem_singleton.mp he
    exact List.length_replicate ..
  lay := by unfold esZ; decide +kernel
  area := by unfold esZ; decide +kernel

/-- A table of the image is in its window: below `0x5000000`. -/
theorem table_bound {t : Label × List UInt8} (ht : t ∈ ProverAsm.Contract.Prove.EntryImage.proveImageAll.tables) :
    (Kraken.label! t.1).toBitVec.toNat + t.2.length ≤ 0x5000000 := by
  obtain ⟨A, e, h1⟩ := ProverAsm.Witness.EntryProve.region_at factsS
    (List.mem_append_left _ (ProverAsm.Contract.Prove.EntryImage.table_fixed ht))
  have e : (Kraken.label! t.1).toBitVec = BitVec.ofNat 64 A := e
  have h1 : A + t.2.length ≤ 0x5000000 := h1
  rw [e, ProverAsm.Witness.EntryLoaded.nat_ofNat (by omega)]
  exact h1

section
variable [End]

/-- **A state at directive 62 of block_lanes_into**: the frame at RSP, RBX the zero state. -/
def mZ : MachineData where
  regs := { rsp := 0x20100000, rbx := 0x20200000 }
  dmem := dT slotOf (startOf cellsAt) esZ
  fsBase := ProverAsm.Runtime.LibcWitness.modelTp

theorem mZ_dmem : mZ.dmem = dT slotOf (startOf cellsAt) esZ := by dsimp only [mZ]

/-- **BlSlicePre holds at mZ.** -/
theorem blSlicePre_Z : BlSlicePre stS mZ := by
  have hD := data_Z
  have hr : rspOf mZ = 0x20100000#64 := rfl
  have e1 : stS.toNat = 0x20200000 := by decide
  have e2 : (0x20100000#64).toNat = 0x20100000 := by decide
  have hz := dT_holds (G := slotOf) (C := startOf cellsAt) hD _ List.mem_cons_self
  unfold BlSlicePre
  refine ⟨⟨by rw [hr, e2], ?_, by unfold NoWrap blFrameBytes; rw [hr, e2]; omega⟩, rfl, ?_, by unfold NoWrap stateBytes; omega,
    by rw [hr]; unfold Apart stateBytes blFrameBytes; omega, fun k hk => ?_, fun t ht => ?_, rfl⟩
  · rw [mZ_dmem, hr]
    exact dT_mapped hD (A := 0x20100000) (n := 1248) (by decide)
  · rw [mZ_dmem]
    exact dT_mapped hD (A := 0x20200000) (n := 102400) (by decide)
  · rw [mZ_dmem]
    refine wordAt_zero fun i hi => ?_
    rw [ProverAsm.Runtime.add_ofNat_add]
    have := hz (8 * k + i) (by rw [List.length_replicate]; omega)
    rw [List.getElem_replicate] at this
    exact this
  · have hm := sliceTables_mem t ht
    have hb := table_bound hm
    obtain ⟨hbytes, hal⟩ := (file_at factsS hD).table t hm
    refine ⟨mZ_dmem ▸ hbytes, by unfold NoWrap; omega, hal, fun i hi hw => ?_⟩
    have h2 := (Sym.inRange_iff (by omega)).mp (ProverAsm.Runtime.inRange_add (a := (Kraken.label! t.1).toBitVec) hi)
    rcases hw with hw | hw
    · have := (Sym.inRange_iff (by unfold stateBytes; omega)).mp hw
      unfold stateBytes at this
      omega
    · have := (Sym.inRange_iff (by rw [hr, e2]; unfold blFrameBytes; omega)).mp hw
      rw [hr, e2] at this
      unfold blFrameBytes at this
      omega

theorem rtPre_Z : RtPre (wrt 64) 64 sT mZ :=
  (show StackAt mZ 64 0x200F0000 0x20100000 from ⟨rfl, by decide, by decide, by decide⟩).rtPre factsS data_Z mZ_dmem

end

/-- **C9.02 on the joint host**: `run`'s trampoline and `block_lanes_into` are placed, a state `m1` meets `SlicePre` and a state `m2` meets `BlSlicePre`, both with the runtime `sT` (two threads, a live block of
the library's: `RtPre (wrt 64)`), and `RoundZeroTranspose` holds for `wrt 64`. From `m1` the run reaches 507 with the state sliced; from `m2` it reaches 372 with the state zero. -/
theorem c902_joint : ∃ (kRun kPad : Nat) (m1 m2 : MachineData), Placed ProverAsm.Witness.X64.Tramp.runCode kRun ∧
    Placed ProverX64V3Clmul.KeccakGkr.WitnessBlockLanesInto.code kPad ∧ SlicePre m1 ∧ RtPre (wrt 64) 64 sT m1 ∧ BlSlicePre stS m2 ∧ RtPre (wrt 64) 64 sT m2 ∧
    Deployment.C9.Target.RoundZeroTranspose (wrt 64) kRun kPad ∧
    (∃ Rd Wr, SliceIn Rd Wr m1 ∧ Eventually (RunStepIn Host.exe (wrt 64).loose Rd Wr)
      (fun st ↦ st.pc = Host.addrOf (kRun + 507) ∧ SlicePost m1 st.data) ⟨m1, Host.addrOf (kRun + 98)⟩) ∧
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (kPad + 372) ∧ BlSlicePost stS m2 st.data) ⟨m2, Host.addrOf (kPad + 62)⟩ := by
  obtain ⟨E⟩ := ProverAsm.Witness.WarmProve.end_exists
  obtain ⟨kRun, hk⟩ := placed_runTramp
  obtain ⟨kPad, hp⟩ := placed_blLanes
  have hR := Deployment.C9.Target.RoundZeroTranspose_holds (rt := wrt 64) (kRun := kRun) (kPad := kPad)
  exact ⟨kRun, kPad, mS, mZ, hk, hp, slicePre_S, rtPre_S, blSlicePre_Z, rtPre_Z, hR, ⟨sRd, sWr, sliceIn_S, hR.1 hk sRd sWr mS sliceIn_S slicePre_S⟩,
    hR.2 hp stS mZ blSlicePre_Z⟩

#guard_axioms c902_joint

end ProverX64V3Clmul.Runtime.Witness.Joint
