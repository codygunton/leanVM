import ProverX64V3Clmul.Runtime.Witness.Joint.Host
import ProverX64V3Clmul.Shim.PoolEntry.FrozenFixed
import ProverAsm.Witness.BuildLacks
import ProverAsm.Contract.Prove.ProgressTaus
import ProverAsm.Layout.TableFill.OfPre
import ProverAsm.Layout.FillJob.Inv
import ProverAsm.Heavy

/-!
# The premises of the new P.05 can hold (x86-64)

`Frozen.P05.P05Fixed` has other premises than the frozen `P05`. Here is what shows that they are not empty, each at one instance:

- **`code_all`**: on the host of all pinned functions, each list of code is placed, the two new ones too;
- **`code_and_contracts`**: on the host with stand-ins for `drain` and the two setups, `RuntimeContracts` and each list but `RuntimeBodies` hold together, for each stack `S` and `Sw`;
- **`sizes_hold`**: the bounds of the clause on the build hold together, with `S` the least stack of the library;
- **`build_state`**: one state has the frozen `BuildPre`, so `BuildPreHeld` too, with the pool's placement and `TausFit`. `TausFit` says something: `bareLayout_shape` has a layout without it.

**For the clause on the fills** all premises hold together at one state of one host: `fill_together` (`FixedTogether.lean`), with one thread.

**Not shown**: one host with all premises of the clause on the build at once. The host of `code_and_contracts` has stand-ins in place of three functions of `RuntimeBodies`, and the labels of `build_state` have no code. The host of
`FixedTogether.lean` has the code and the contracts (`library_together`), and no state at the build's start is shown on it.
-/

namespace ProverX64V3Clmul.Runtime.Witness.Joint

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.LibcWitness ProverAsm.Witness
open ProverAsm.Contract.Prove.EntryImage ProverAsm.Witness.SeqHost ProverAsm.Witness.PlaceCells
open ProverAsm.Witness.Place.All ProverAsm.Witness.Place.Stand
open Wave0.Runtime Frozen.P05

/-! ## The code and the contracts -/

/-- Each function of the four lists is a pinned function of the host, and none of its stand-ins. -/
private theorem lists_named : ∀ c ∈ BuildBodies ++ FillBodies ++ FillBodiesMore ++ BuildBodiesMore, ∃ f ∈ functions, f.code = c ∧ f.sym ∉ standLabels := by
  intro c hc
  simp only [BuildBodies, FillBodies, FillBodiesMore, BuildBodiesMore, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨Place.Runtime1.fReserveCore, Place.Lists.in_Runtime1 (List.mem_of_getElem? (show Place.Runtime1.fns[49]? = some Place.Runtime1.fReserveCore from rfl)), rfl, by decide +kernel⟩
  · exact ⟨Place.Pool1.fClosure0Closure0, Place.Lists.in_Pool1 (List.mem_of_getElem? (show Place.Pool1.fns[3]? = some Place.Pool1.fClosure0Closure0 from rfl)), rfl, by decide +kernel⟩
  · exact ⟨Place.Witness1.fSplitStackClosure3Closure0, Place.Lists.in_Witness1 (List.mem_of_getElem? (show Place.Witness1.fns[23]? = some Place.Witness1.fSplitStackClosure3Closure0 from rfl)), rfl, by decide +kernel⟩
  · exact ⟨Place.KeccakGkr4.fRunClosure1Closure0, Place.Lists.in_KeccakGkr4 (List.mem_of_getElem? (show Place.KeccakGkr4.fns[8]? = some Place.KeccakGkr4.fRunClosure1Closure0 from rfl)), rfl, by decide +kernel⟩
  · exact ⟨Place.Witness1.fClosure5Closure2, Place.Lists.in_Witness1 (List.mem_of_getElem? (show Place.Witness1.fns[11]? = some Place.Witness1.fClosure5Closure2 from rfl)), rfl, by decide +kernel⟩
  · exact ⟨Place.Witness1.fClosure5Closure3Closure0, Place.Lists.in_Witness1 (List.mem_of_getElem? (show Place.Witness1.fns[12]? = some Place.Witness1.fClosure5Closure3Closure0 from rfl)), rfl, by decide +kernel⟩
  · exact ⟨Place.Witness2.fTableFill, Place.Lists.in_Witness2 (List.mem_of_getElem? (show Place.Witness2.fns[0]? = some Place.Witness2.fTableFill from rfl)), rfl, by decide +kernel⟩
  · exact ⟨Place.Witness2.fTableFill2, Place.Lists.in_Witness2 (List.mem_of_getElem? (show Place.Witness2.fns[1]? = some Place.Witness2.fTableFill2 from rfl)), rfl, by decide +kernel⟩
  · exact ⟨Place.Witness2.fTableFill3, Place.Lists.in_Witness2 (List.mem_of_getElem? (show Place.Witness2.fns[2]? = some Place.Witness2.fTableFill3 from rfl)), rfl, by decide +kernel⟩
  · exact ⟨Place.Witness2.fTableFill4, Place.Lists.in_Witness2 (List.mem_of_getElem? (show Place.Witness2.fns[3]? = some Place.Witness2.fTableFill4 from rfl)), rfl, by decide +kernel⟩
  · exact ⟨Place.Witness2.fTableFill5, Place.Lists.in_Witness2 (List.mem_of_getElem? (show Place.Witness2.fns[4]? = some Place.Witness2.fTableFill5 from rfl)), rfl, by decide +kernel⟩
  · exact ⟨Place.Witness1.fClosure0Closure22, Place.Lists.in_Witness1 (List.mem_of_getElem? (show Place.Witness1.fns[7]? = some Place.Witness1.fClosure0Closure22 from rfl)), rfl, by decide +kernel⟩
  · exact ⟨Place.Witness1.fClosure0Closure23, Place.Lists.in_Witness1 (List.mem_of_getElem? (show Place.Witness1.fns[8]? = some Place.Witness1.fClosure0Closure23 from rfl)), rfl, by decide +kernel⟩
  · exact ⟨Place.Witness1.fClosure2Closure2, Place.Lists.in_Witness1 (List.mem_of_getElem? (show Place.Witness1.fns[10]? = some Place.Witness1.fClosure2Closure2 from rfl)), rfl, by decide +kernel⟩
  · exact ⟨Place.Witness1.fClosure0Closure24, Place.Lists.in_Witness1 (List.mem_of_getElem? (show Place.Witness1.fns[9]? = some Place.Witness1.fClosure0Closure24 from rfl)), rfl, by decide +kernel⟩
  · exact ⟨Place.Witness1.fClosure0Closure2, Place.Lists.in_Witness1 (List.mem_of_getElem? (show Place.Witness1.fns[6]? = some Place.Witness1.fClosure0Closure2 from rfl)), rfl, by decide +kernel⟩
  · exact ⟨Place.Verifier1.fFieldClmul, Place.Lists.in_Verifier1 (List.mem_of_getElem? (show Place.Verifier1.fns[3]? = some Place.Verifier1.fFieldClmul from rfl)), rfl, by decide +kernel⟩
  · exact ⟨Place.Field1.fF64Inv, Place.Lists.in_Field1 (List.mem_of_getElem? (show Place.Field1.fns[3]? = some Place.Field1.fF64Inv from rfl)), rfl, by decide +kernel⟩
  · exact ⟨Place.Field1.fGf264Frobenius, Place.Lists.in_Field1 (List.mem_of_getElem? (show Place.Field1.fns[8]? = some Place.Field1.fGf264Frobenius from rfl)), rfl, by decide +kernel⟩
  · exact ⟨Place.Keccak1.fKeccak256KeccakF, Place.Lists.in_Keccak1 (List.mem_of_getElem? (show Place.Keccak1.fns[0]? = some Place.Keccak1.fKeccak256KeccakF from rfl)), rfl, by decide +kernel⟩
  · exact ⟨Place.KeccakGkr1.fClosure1Closure1, Place.Lists.in_KeccakGkr1 (List.mem_of_getElem? (show Place.KeccakGkr1.fns[3]? = some Place.KeccakGkr1.fClosure1Closure1 from rfl)), rfl, by decide +kernel⟩
  · exact ⟨Place.Keccak1.fWitnessXor, Place.Lists.in_Keccak1 (List.mem_of_getElem? (show Place.Keccak1.fns[3]? = some Place.Keccak1.fWitnessXor from rfl)), rfl, by decide +kernel⟩
  · exact ⟨Place.Witness2.fTablePadding, Place.Lists.in_Witness2 (List.mem_of_getElem? (show Place.Witness2.fns[10]? = some Place.Witness2.fTablePadding from rfl)), rfl, by decide +kernel⟩
  · exact ⟨Place.Witness2.fTablePadding2, Place.Lists.in_Witness2 (List.mem_of_getElem? (show Place.Witness2.fns[11]? = some Place.Witness2.fTablePadding2 from rfl)), rfl, by decide +kernel⟩
  · exact ⟨Place.Witness2.fTablePadding3, Place.Lists.in_Witness2 (List.mem_of_getElem? (show Place.Witness2.fns[12]? = some Place.Witness2.fTablePadding3 from rfl)), rfl, by decide +kernel⟩
  · exact ⟨Place.Witness2.fTablePadding4, Place.Lists.in_Witness2 (List.mem_of_getElem? (show Place.Witness2.fns[13]? = some Place.Witness2.fTablePadding4 from rfl)), rfl, by decide +kernel⟩
  · exact ⟨Place.Witness2.fTablePadding5, Place.Lists.in_Witness2 (List.mem_of_getElem? (show Place.Witness2.fns[14]? = some Place.Witness2.fTablePadding5 from rfl)), rfl, by decide +kernel⟩
  · exact ⟨Place.Witness1.fSplitStackClosure1Closure0, Place.Lists.in_Witness1 (List.mem_of_getElem? (show Place.Witness1.fns[18]? = some Place.Witness1.fSplitStackClosure1Closure0 from rfl)), rfl, by decide +kernel⟩
  · exact ⟨Place.Witness1.fSplitStackClosure1Closure05, Place.Lists.in_Witness1 (List.mem_of_getElem? (show Place.Witness1.fns[22]? = some Place.Witness1.fSplitStackClosure1Closure05 from rfl)), rfl, by decide +kernel⟩
  · exact ⟨Place.Witness1.fSplitStackClosure1Closure03, Place.Lists.in_Witness1 (List.mem_of_getElem? (show Place.Witness1.fns[20]? = some Place.Witness1.fSplitStackClosure1Closure03 from rfl)), rfl, by decide +kernel⟩
  · exact ⟨Place.Witness1.fSplitStackClosure1Closure04, Place.Lists.in_Witness1 (List.mem_of_getElem? (show Place.Witness1.fns[21]? = some Place.Witness1.fSplitStackClosure1Closure04 from rfl)), rfl, by decide +kernel⟩
  · exact ⟨Place.Witness1.fSplitStackClosure1Closure02, Place.Lists.in_Witness1 (List.mem_of_getElem? (show Place.Witness1.fns[19]? = some Place.Witness1.fSplitStackClosure1Closure02 from rfl)), rfl, by decide +kernel⟩

/-- The functions of the pool and of the setups are pinned functions of the host. -/
private theorem runtime_named : ∀ c ∈ RuntimeBodies, ∃ f ∈ functions, f.code = c := by
  intro c hc
  simp only [RuntimeBodies, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact ⟨Place.Pool1.fParallelDrain, Place.Lists.in_Pool1 (List.mem_of_getElem? (show Place.Pool1.fns[10]? = some Place.Pool1.fParallelDrain from rfl)), rfl⟩
  · exact ⟨Place.Pool1.fParallelPoolClosure0, Place.Lists.in_Pool1 (List.mem_of_getElem? (show Place.Pool1.fns[11]? = some Place.Pool1.fParallelPoolClosure0 from rfl)), rfl⟩
  · exact ⟨Place.Pool1.fTopologyTopologyClosure0, Place.Lists.in_Pool1 (List.mem_of_getElem? (show Place.Pool1.fns[17]? = some Place.Pool1.fTopologyTopologyClosure0 from rfl)), rfl⟩
  · exact ⟨Place.Isa1.fOnceCall, Place.Lists.in_Isa1 (List.mem_of_getElem? (show Place.Isa1.fns[27]? = some Place.Isa1.fOnceCall from rfl)), rfl⟩
  · exact ⟨Place.Execute3.fExecuteRunClosure0, Place.Lists.in_Execute3 (List.mem_of_getElem? (show Place.Execute3.fns[0]? = some Place.Execute3.fExecuteRunClosure0 from rfl)), rfl⟩

/-- **All lists of code are placed together**, on the host of all pinned functions. -/
theorem code_all : @BodiesPlaced Place.All.host (RuntimeBodies ++ BuildBodies ++ FillBodies ++ FillBodiesMore ++ BuildBodiesMore) := fun c hc ↦ by
  have h : ∃ f ∈ functions, f.code = c := by
    simp only [List.append_assoc, List.mem_append] at hc
    rcases hc with hc | hc
    · exact runtime_named c hc
    · obtain ⟨f, h1, h2, -⟩ := lists_named c (by simpa only [List.append_assoc, List.mem_append] using hc)
      exact ⟨f, h1, h2⟩
  obtain ⟨f, h1, rfl⟩ := h
  exact all_placed h1

/-- **The runtime's contracts and the code of the build and of the fills hold together**, on the host with stand-ins for `drain` and the two setups. -/
theorem code_and_contracts {B S : Nat} (hB : B ≤ S) (Sw : Nat) :
    @RuntimeContracts hostS (wrt B) S Sw EntryProve.tbP (@WarmProve.cellW (@instLabelsOfHost hostS)) (startOf cellsAt scratchDtpoffLabel) ∧ @BodiesPlaced hostS (BuildBodies ++ FillBodies ++ FillBodiesMore ++ BuildBodiesMore) :=
  ⟨stand_contracts hB Sw, fun c hc ↦ by
    obtain ⟨f, h1, rfl, h2⟩ := lists_named c hc
    exact placedS h1 h2⟩

/-! ## The sizes -/

/-- **The bounds of `P05BuildProgressFixed` hold together**, for each runtime, with `S = rt.budget`. -/
theorem sizes_hold (rt : ProverAsm.Runtime.Runtime) : ∃ Sw Sbuild Sj Sl Sb Sp Sf SdFill Ss Si S2 Sm, BuildFullBudget rt Sbuild rt.budget Sj Si Ss S2 Sm ∧ rt.budget ≤ Sj ∧ Sj ≤ Sw ∧ rt.budget ≤ Si ∧
    Sb + 8 ≤ Sbuild ∧ Sl + 8 ≤ Sbuild ∧ Sp + 8 ≤ Sbuild ∧ Sf + 8 ≤ Sbuild ∧ Ss + 8 ≤ Sbuild ∧ rt.budget ≤ SdFill ∧ SdFill ≤ Sw ∧ rt.budget + 4312 ≤ SdFill ∧
    rt.budget + 72464 ≤ Sf ∧ Si + 72464 ≤ Sf ∧ 72464 + SdFill + drainFrame ≤ Sf ∧ rt.budget + 2728 ≤ Sw ∧ ClaimStack rt SdFill ∧ 13696 ≤ Ss ∧ rt.budget + 512 ≤ Sp := by
  have e1 : ProverAsm.Statement.Keccak.linearStack = 40984 := rfl
  have e2 : drainFrame = 128 := rfl
  refine ⟨rt.budget + 51888, rt.budget + 200000, rt.budget + 51888, 0, 42392, rt.budget + 512, rt.budget + 130000, rt.budget + 51888, 13696, rt.budget, rt.budget + 40984, rt.budget, ?_⟩
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_⟩, ?_, ?_⟩ <;> omega

/-! ## A state at the build's entry -/

section
open ProverAsm.Contract.Layout (BuildLoc BuildArgs proveBuildLoc TausFit)
open ProverAsm.Statement.Commit (UsizeAt off)
open ProverAsm.Layout.FillJob.Block (restrictTo restrictTo_get?)
open ProverAsm.Statement.Commit.X64 (Scratches)

/-- `TraceAt` of today with the buffer of `bytecode_count` at a multiple of 8 is the frozen one. -/
theorem traceAt_of_today {d : DataMem} {b : BitVec 64} {tr : ProverAsm.Model.Witness.Tables.Trace} {bc : Array Nat} {n : Nat} (h : ProverAsm.Contract.Layout.TraceAt d b tr bc n)
    (h8 : ∀ p, UsizeAt d (off (off b 192) 8) p → p % 8 = 0) : Frozen.P05.TraceAt d b tr bc n :=
  let ⟨h1, h2, h3, h4, h5, h6, ⟨p, ⟨cap, a1, a2, a3, a4, a5, a6, _⟩, h7⟩, h9⟩ := h
  ⟨h1, h2, h3, h4, h5, h6, ⟨p, ⟨cap, a1, a2, a3, a4, a5, a6, h8 _ a2⟩, h7⟩, h9⟩

/-- **The frozen `BuildPre` is the one of today with the buffer of `bytecode_count` at a multiple of 8.** -/
theorem buildPre_of_today [Kraken.Labels] {rt : ProverAsm.Runtime.Runtime} {S T : Nat} {σ : RtState} {p wp cell tb : BitVec 64} {sc : Scratches} {loc : BuildLoc} {a : BuildArgs} {m : MachineData}
    (h : ProverAsm.Contract.Layout.BuildPre rt S σ T p wp cell tb sc loc a m)
    (h8 : ∀ p, UsizeAt m.dmem (off (off (off (loc.exec m) 56) 192) 8) p → p % 8 = 0) : Frozen.P05.BuildPre rt S σ T p wp cell tb sc loc a m := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h7', h9, h10, h11, h12⟩ := h
  have up : ∀ {d}, a.At loc m d → (∀ p, UsizeAt d (off (off (off (loc.exec m) 56) 192) 8) p → p % 8 = 0) → Frozen.P05.BuildArgs.At a loc m d := fun ⟨⟨b1, b2, b3, b4, b5, b6, b7⟩, b8⟩ hp ↦
    ⟨⟨b1, b2, b3, b4, b5, traceAt_of_today b6 hp, b7⟩, b8⟩
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h7', h9, up h10 h8, fun d hd ↦ up (h11 d hd) fun q hq ↦ h8 q ?_, h12⟩
  obtain ⟨⟨-, -, -, -, -, ⟨-, -, -, -, -, -, ⟨_, ⟨_, -, hw, -⟩, -⟩, -⟩, -⟩, -⟩ := h11 (restrictTo m.dmem a.inputs) fun _ hp ↦ restrictTo_get? hp
  exact ProverAsm.Contract.Layout.usizeAt_agree hq fun i hi ↦ (hd _ ((ProverAsm.Layout.FillJob.Block.UsizeAt.of_restrictTo hw).2 i hi)).symm

open ProverAsm.Witness.LayoutBuild in
/-- **One state meets what the clause on the build asks of the state at 118**, in the frozen words and in the new ones. -/
theorem build_state : @Frozen.P05.BuildPre labelsB ProverAsm.Witness.Commit.rt stackBytes σB 1 0x4000 0x5000 0x6000 0x37000 ProverAsm.Witness.Commit.scr proveBuildLoc argsB sB ∧
    @ProverAsm.Contract.Layout.BuildPreHeld labelsB ProverAsm.Witness.Commit.rt stackBytes σB 1 0x4000 0x5000 0x6000 0x37000 ProverAsm.Witness.Commit.scr proveBuildLoc argsB sB ∧
    @PoolPlacement labelsB σB 1 0x4000 0x5000 0x6000 ProverAsm.Witness.Commit.scr sB.dmem ∧ TausFit argsB.layout := by
  refine ⟨@buildPre_of_today labelsB _ _ _ _ _ _ _ _ _ _ _ _ build_pre fun q hq ↦ ?_, (letI := labelsB; build_pre.held), placementB, by unfold TausFit; decide +kernel⟩
  have h : UsizeAt sB.dmem (off (off (off (proveBuildLoc.exec sB) 56) 192) 8) bc.toNat := by
    rw [exec_sB]
    exact usz_ws h_ex 32 _ (by decide) (by decide) (by decide) (by decide)
  rw [ProverAsm.Layout.TableFill.usize_unique hq h]
  decide

end

end ProverX64V3Clmul.Runtime.Witness.Joint

#guard_axioms ProverX64V3Clmul.Runtime.Witness.Joint.code_all
#guard_axioms ProverX64V3Clmul.Runtime.Witness.Joint.code_and_contracts
#guard_axioms ProverX64V3Clmul.Runtime.Witness.Joint.sizes_hold
#guard_axioms ProverX64V3Clmul.Runtime.Witness.Joint.build_state
