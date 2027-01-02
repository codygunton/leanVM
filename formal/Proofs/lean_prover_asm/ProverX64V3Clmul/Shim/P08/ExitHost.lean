import ProverAsm.Contract.Prove.RunCode
import ProverAsm.Runtime.X64.MaskedCall
import ProverAsm.Runtime.X64.EnvLookup.Env
import ProverX64V3Clmul.Shim.OwnLegs
import ProverX64V3Clmul.Runtime.BodyOff
import ProverX64V3Clmul.Runtime.BodyStep
import ProverAsm.Heavy

/-!
# `layout_of` runs no code at given addresses (x86-64)

`exitHost A`: the host with data in place of the code at the addresses `A` (`Host.mask`). A run there is a run of the host itself that steps from no address of `A` (`eventually_shut`).

**`layoutOf_first`**: the contract of `layout_of` with this fact. Its premises: the placed code of `layout_of` and of its callees has no instruction at an address of `A` (`Clear`), and the seven library functions have their contracts at `exitHost A` too. In
words: the library, while `layout_of` calls it, executes no instruction at `A`. Our own code is not a premise.

`Clear.of_exits`: the first premise for the exits of `cpu::prove` and `cpu::prove_execution`, for the stop entries, and for a return address that is in none of these functions.
-/

namespace Frozen.P08

open ProverX64V3Clmul
open NativeRustcX64 NativeRustc.ElfWitness ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Contract.Bus.Callees (LayoutOfPost layoutOfLabel)
open ProverX64V3Clmul.DispKit (InBody siteOk noStops off_stops offOk off_site stopLabels apart_comm offOk_mk)

/-- **The host with the code at the addresses `A` replaced by data.** No step starts there. -/
@[reducible] noncomputable def exitHost [H : Host] (A : List Int64) : Host := H.mask (AtBad (· ∈ A))

/-- **No function of `Fs` has an instruction at an address of `A`.** -/
def Clear [Host] (Fs : List (List Directive)) (A : List Int64) : Prop := ∀ F ∈ Fs, ∀ k, Placed F k → ∀ a ∈ A, ¬ InBody k F.length a

/-- **A step of the thread of `Host.tp` from no address of `A`.** From a state with another FS base it says nothing, as `step1` does. -/
def OffStep [Host] (A : List Int64) (st : MachineState) (next : MachineState → Prop) : Prop := st.data.fsBase = Host.tp → st.pc ∉ A ∧ Host.step st next

/-- **Where an address of `A` is the C library's, the library does not come back from it**: the state there is one of its answers, as for `abort`. -/
def QuietAt [Host] (A : List Int64) : Prop := ∀ s : MachineState, s.pc ∈ A → Host.library.entry s.pc → Host.library.ans s s

/-- `layout_of` and the functions that it runs, but the library's. -/
def layoutBodies : List (List Directive) :=
  [Witness.LayoutLayoutOf.code, Bus.LeafBlockGrowOne.code, Runtime.ReserveCore.code, Runtime.FinishGrowCore.code, Runtime.ReserveVerifier.code, Isa.RawVecInnerFinishGrow2.code, Witness.LayoutOfClosure2.code,
    Witness.LayoutOffsetCoords.code, Bus.LeafCoordMap.code, Bus.LeafBlockMap.code, Witness.TableCountColumns5.code, Witness.TableCountColumns.code, Witness.TableCountColumns2.code, Witness.TableCountColumns3.code,
    Witness.TableCountColumns4.code, Bus.LeafCoordVec22.code, Verifier.LayoutTableTable2.code, Verifier.LayoutFormVec4.code, Verifier.MapBTreeMap.code, Verifier.PairDriftsortMain.code, Verifier.SortByClosure03.code,
    Verifier.LayoutTableTable3.code, Verifier.LayoutFlushesFlushes.code, Verifier.LayoutFormForm2.code, Bus.LeafCoordFromIter.code, Bus.LeafCoordVec3.code, Verifier.MultilinearStackOffsets.code,
    Verifier.StackOffsetsClosure0Closure04.code, Verifier.StackOffsetsClosure0Vec.code, Verifier.StackOffsetsClosure0Closure06.code, Verifier.StackOffsetsClosure0Closure05.code, Verifier.StackOffsetsClosure0Closure0.code,
    Verifier.StackOffsetsClosure0Closure02.code, Verifier.StackOffsetsClosure0Closure03.code, Verifier.LayoutTables.code, Verifier.HashKeccakF.code, Verifier.LayoutFlushesArith.code, Verifier.LayoutCol.code,
    Verifier.FlushesStateDerived.code, Verifier.TablesClosure1.code, Verifier.FormAddScaled.code, Verifier.AddAdd.code, Verifier.FieldEDyingNext.code, Verifier.MulMul.code, Verifier.FieldClmul.code, Verifier.ESquare.code,
    Verifier.LayoutProd.code, Verifier.FlushesPair.code, Verifier.FieldEGlobal.code, Verifier.LayoutFormConcat.code, Verifier.LayoutFormSpecExtend.code, Verifier.LayoutColsClosure04.code, Verifier.LayoutColsClosure03.code,
    Verifier.LayoutColsClosure02.code, Verifier.LayoutColsClosure0.code, Verifier.FlushesKeccakClosure8.code, Verifier.FlushesKeccakClosure6.code, Verifier.LayoutLayoutLimb.code, Verifier.LayoutFormIntoIter2.code,
    Verifier.LayoutValueColumn.code, Verifier.FlushesMemory.code, Verifier.FlushesMemoryIfAny.code, Verifier.FlushesBytecode.code, Verifier.FlushesMemoryCols.code, Verifier.KeccakColumnsClosure2SizeHint.code,
    Verifier.KeccakColumnsClosure2SizeHint2.code, Verifier.CountedClosure0.code, Verifier.LayoutFormGrowOne.code, Runtime.FormatInner.code, Runtime.FmtWrite.code, Runtime.StringWriteStr.code, Runtime.ReserveAlloc.code,
    Isa.RawVecInnerFinishGrow.code, Runtime.FmtPad.code, Runtime.FmtPadIntegral.code, Runtime.FmtWritePrefix.code, Runtime.FmtStrVerifier.code, Runtime.FmtStrCore.code, Runtime.FmtString.code, Runtime.FmtUsize.code,
    Runtime.FmtU32.code]

section
variable [H : Host] {A : List Int64} {Fs : List (List Directive)} {P : MachineState → Prop} {s : MachineState}

/-- **A run at `exitHost A` steps from no address of `A`.** -/
theorem run_of_exitHost (hE : QuietAt A) (h : Eventually (@NativeRustcX64.step1 (exitHost A) (@Host.exe (exitHost A))) P s) : Eventually (OffStep A) P s := by
  have h1 := eventually_unmask h
  clear h
  induction h1 with
  | done s hp => exact .done _ hp
  | step s mid hs _ ih =>
    by_cases hb : s.data.fsBase = Host.tp
    · rcases hs hb with h | h
      · by_cases ha : s.pc ∈ A
        · exact ih s (h.2 s (hE s ha h.1))
        · exact .step _ mid (fun _ ↦ ⟨ha, .inl h⟩) ih
      · refine .step _ mid (fun _ ↦ ⟨fun ha ↦ h.2.1 fun k _ e _ ↦ ?_, .inr ⟨h.1, h.2.2⟩⟩) ih
        unfold AtBad
        rwa [e]
    · exact .step _ (fun _ ↦ False) (fun h ↦ absurd h hb) fun _ h ↦ h.elim

/-- A failed allocation there is one here. -/
theorem allocAbort_exitHost : @AllocAbort (exitHost A) = AllocAbort := by
  funext st
  unfold AllocAbort
  rw [mask_inst]
  rfl

theorem Clear.placed (h : Clear Fs A) {F : List Directive} {k : Nat} (hF : F ∈ Fs) (hp : Placed F k) : @Placed (exitHost A) F k :=
  hp.mask fun j hj hz hc ↦ h F hF k hp _ hc ⟨j, hj, hz, rfl⟩

/-- `layout_of`'s code is placed there. -/
theorem layoutCode_exitHost (h : Clear layoutBodies A) (C : LayoutCode) : @LayoutCode (exitHost A) := by
  have op : ∀ (i : Nat) {F : List Directive} {k : Nat}, layoutBodies[i]? = some F → Placed F k → @Placed (exitHost A) F k := fun _ _ _ hi ↦ h.placed (List.mem_of_getElem? hi)
  exact @LayoutCode.mk (exitHost A) (C.code.imp fun _ ↦ op 0 rfl)
    (@ProverAsm.Bus.X64.LayoutOf.Tail.End.PlacedL.mk (exitHost A) (C.callees.grow.imp fun _ ↦ op 1 rfl) (C.callees.reserve.imp fun _ ↦ op 2 rfl) (C.callees.finish.imp fun _ ↦ op 3 rfl) (C.callees.reserveV.imp fun _ ↦ op 4 rfl) (C.callees.finishV.imp fun _ ↦ op 5 rfl) (C.callees.bytecode.imp fun _ ↦ op 6 rfl) (C.callees.offset.imp fun _ ↦ op 7 rfl) (C.callees.coordMap.imp fun _ ↦ op 8 rfl) (C.callees.extend.imp fun _ ↦ op 9 rfl) (C.callees.count1.imp fun _ ↦ op 10 rfl) (C.callees.count2.imp fun _ ↦ op 11 rfl) (C.callees.count3.imp fun _ ↦ op 12 rfl) (C.callees.count4.imp fun _ ↦ op 13 rfl) (C.callees.count5.imp fun _ ↦ op 14 rfl) (C.callees.dropPairs.imp fun _ ↦ op 15 rfl) (C.callees.dropTable.imp fun _ ↦ op 16 rfl) (C.callees.dropForms.imp fun _ ↦ op 17 rfl) (C.callees.dropMap.imp fun _ ↦ op 18 rfl) (C.callees.driftMain.imp fun _ ↦ op 19 rfl) (C.callees.drift.imp fun _ ↦ op 20 rfl) (C.callees.dropTables.imp fun _ ↦ op 21 rfl) (C.callees.dropFlushes.imp fun _ ↦ op 22 rfl) (C.callees.dropForm2.imp fun _ ↦ op 23 rfl) (C.callees.fromIter.imp fun _ ↦ op 24 rfl) (C.callees.coordVec.imp fun _ ↦ op 25 rfl) (C.callees.offsets.imp fun _ ↦ op 26 rfl) (C.callees.insertion.imp fun _ ↦ op 27 rfl) (C.callees.sortMain.imp fun _ ↦ op 28 rfl) (C.callees.quick.imp fun _ ↦ op 29 rfl) (C.callees.driftSort.imp fun _ ↦ op 30 rfl) (C.callees.sort0.imp fun _ ↦ op 31 rfl) (C.callees.sort2.imp fun _ ↦ op 32 rfl) (C.callees.sort3.imp fun _ ↦ op 33 rfl))
    (@ProverAsm.Bus.X64.LayoutTables.PlacedT.mk (exitHost A) (C.tables.tables.imp fun _ ↦ op 34 rfl) (C.tables.keccakF.imp fun _ ↦ op 35 rfl) (C.tables.arith.imp fun _ ↦ op 36 rfl) (C.tables.col.imp fun _ ↦ op 37 rfl) (C.tables.stateDerived.imp fun _ ↦ op 38 rfl) (C.tables.named.imp fun _ ↦ op 39 rfl) (C.tables.addScaled.imp fun _ ↦ op 40 rfl) (C.tables.formAdd.imp fun _ ↦ op 41 rfl) (C.tables.dyingNext.imp fun _ ↦ op 42 rfl) (C.tables.dropForms.imp fun _ ↦ op 23 rfl) (C.tables.mul.imp fun _ ↦ op 43 rfl) (C.tables.clmul.imp fun _ ↦ op 44 rfl) (C.tables.square.imp fun _ ↦ op 45 rfl) (C.tables.prod.imp fun _ ↦ op 46 rfl) (C.tables.pair.imp fun _ ↦ op 47 rfl) (C.tables.clone.imp fun _ ↦ op 48 rfl) (C.tables.concat.imp fun _ ↦ op 49 rfl) (C.tables.extend.imp fun _ ↦ op 50 rfl) (C.tables.cols9.imp fun _ ↦ op 51 rfl) (C.tables.cols5.imp fun _ ↦ op 52 rfl) (C.tables.cols4.imp fun _ ↦ op 53 rfl) (C.tables.cols3.imp fun _ ↦ op 54 rfl) (C.tables.slot.imp fun _ ↦ op 55 rfl) (C.tables.limb.imp fun _ ↦ op 56 rfl) (C.tables.layoutLimb.imp fun _ ↦ op 57 rfl) (C.tables.iterDrop.imp fun _ ↦ op 58 rfl) (C.tables.valueColumn.imp fun _ ↦ op 59 rfl) (C.tables.memory.imp fun _ ↦ op 60 rfl) (C.tables.memoryIfAny.imp fun _ ↦ op 61 rfl) (C.tables.bytecode.imp fun _ ↦ op 62 rfl) (C.tables.memoryCols.imp fun _ ↦ op 63 rfl) (C.tables.hint.imp fun _ ↦ op 64 rfl) (C.tables.hintInner.imp fun _ ↦ op 65 rfl) (C.tables.counted.imp fun _ ↦ op 66 rfl) (C.tables.reserve.imp fun _ ↦ op 4 rfl) (C.tables.finish.imp fun _ ↦ op 5 rfl) (C.tables.formsGrow.imp fun _ ↦ op 67 rfl)
      (@ProverAsm.Runtime.X64.Fmt.FmtPlaced.mk (exitHost A) (C.tables.format.inner.imp fun _ ↦ op 68 rfl) (C.tables.format.write.imp fun _ ↦ op 69 rfl) (C.tables.format.writeStr.imp fun _ ↦ op 70 rfl) (C.tables.format.reserve.imp fun _ ↦ op 71 rfl) (C.tables.format.grow.imp fun _ ↦ op 72 rfl) (C.tables.format.pad.imp fun _ ↦ op 73 rfl) (C.tables.format.padIntegral.imp fun _ ↦ op 74 rfl) (C.tables.format.writePrefix.imp fun _ ↦ op 75 rfl) (C.tables.format.strVerifier.imp fun _ ↦ op 76 rfl) (C.tables.format.strCore.imp fun _ ↦ op 77 rfl) (C.tables.format.string.imp fun _ ↦ op 78 rfl) (C.tables.format.usize.imp fun _ ↦ op 79 rfl) (C.tables.format.u32.imp fun _ ↦ op 80 rfl)))

variable {rt : Runtime} {S Sr : Nat} {l : Sizes} {secs : List (FlatSec Instr ConstExpr)} {p q v : FlatSec Instr ConstExpr}

/-- **`layout_of` returns with its contract, or stops at a failed allocation, and it steps from no address of `A` before.** `hL`: the library's contracts at the host with no code at `A`. `h0` to `h3`: the stacks, as in `LayoutCall`. -/
theorem layoutOf_first (C : LayoutCode) (E : LayoutSecs l secs p q v) (hA : Clear layoutBodies A) (hE : QuietAt A) (hL : @LayoutLib (exitHost A) rt Sr) (h0 : 176 ≤ Sr) (h1 : 2 * Sr + 5616 ≤ S) (h2 : Sr + 23040 ≤ S) (h3 : 24320 ≤ S)
    {σ : RtState} {logBc logMem : Nat} {rows : Vector Nat 6} {m : MachineData} (hm : LayoutOfFormatPre rt S σ logBc logMem rows m) :
    Eventually (OffStep A)
      (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ LayoutOfPost rt S σ logBc logMem rows m st.data) ∨ AllocAbort st) ⟨m, Kraken.label! layoutOfLabel⟩ := by
  have hS : @LayoutSecs (@instLabelsOfHost (exitHost A)) l secs p q v := by
    rw [mask_inst]
    exact E
  have h := @layoutOf_placed_alloc (exitHost A) rt S Sr l secs p q v (@LayoutCall.mk (exitHost A) _ _ _ _ _ _ _ _ (layoutCode_exitHost hA C) hL hS h0 h1 h2 h3) σ logBc logMem rows m (by
    rw [mask_inst]
    exact hm)
  refine run_of_exitHost hE ?_
  rw [allocAbort_exitHost, mask_inst] at h
  exact h

end

/-! ## The exits -/

private theorem layout_apart : (layoutBodies.all fun F ↦ noStops F && apart F Prove.CpuProve.code && apart F Prove.CpuProveExecution.code) = true := by heavy_decide

private theorem exit_sites : (siteOk Prove.CpuProve.code 23 && siteOk Prove.CpuProve.code 67 && siteOk Prove.CpuProveExecution.code 69 && siteOk Prove.CpuProveExecution.code 112 && siteOk Prove.CpuProveExecution.code 118) = true := by heavy_decide

section
variable [Host] {kp ke : Nat} {r : Int64} {Fs : List (List Directive)}

/-- The five places of the text in `cpu::prove` and `cpu::prove_execution`, the return address `r` of the call, and the stop entries. -/
def exitAddrs (kp ke : Nat) (r : Int64) : List Int64 :=
  [r, Host.addrOf (kp + 23), Host.addrOf (kp + 67), Host.addrOf (ke + 69), Host.addrOf (ke + 112), Host.addrOf (ke + 118)] ++ stopLabels.map fun l ↦ Kraken.label! l

/-- **Functions beside the two are clear of the exits**, if they have no label in common with them and with the stop entries, and the return address is in none of them. -/
theorem Clear.of_exits (hs : LabelsAlone stopLabels) (hp : Placed Prove.CpuProve.code kp) (he : Placed Prove.CpuProveExecution.code ke) (hr : Clear Fs [r])
    (hF : (Fs.all fun F ↦ noStops F && apart F Prove.CpuProve.code && apart F Prove.CpuProveExecution.code) = true) : Clear Fs (exitAddrs kp ke r) := fun F hin k hk a ha hb ↦ by
  have h := List.all_eq_true.1 hF F hin
  have S := exit_sites
  simp only [Bool.and_eq_true] at h S
  obtain ⟨⟨n0, a1⟩, a2⟩ := h
  obtain ⟨⟨⟨⟨s23, s67⟩, s69⟩, s112⟩, s118⟩ := S
  rcases List.mem_append.1 ha with ha | ha
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hr F hin k hk _ List.mem_cons_self hb
    · exact off_site (offOk_mk a1 s23 (Nat.le_refl _)) hk hp hb
    · exact off_site (offOk_mk a1 s67 (Nat.le_refl _)) hk hp hb
    · exact off_site (offOk_mk a2 s69 (Nat.le_refl _)) hk he hb
    · exact off_site (offOk_mk a2 s112 (Nat.le_refl _)) hk he hb
    · exact off_site (offOk_mk a2 s118 (Nat.le_refl _)) hk he hb
  · obtain ⟨l, hl, rfl⟩ := List.mem_map.1 ha
    exact off_stops hs n0 (Nat.le_refl _) hk hb l hl rfl

/-- **`layout_of`'s functions are clear of the exits.** -/
theorem layout_clear (hs : LabelsAlone stopLabels) (hp : Placed Prove.CpuProve.code kp) (he : Placed Prove.CpuProveExecution.code ke) (hr : Clear layoutBodies [r]) : Clear layoutBodies (exitAddrs kp ke r) := .of_exits hs hp he hr layout_apart

end

end Frozen.P08

#guard_axioms Frozen.P08.layoutOf_first
#guard_axioms Frozen.P08.layout_clear
