import ProverX64V3Clmul.Execute.SegWalk.Worker
import ProverX64V3Clmul.Execute.WalkMem.OfContractsAll

/-!
# The premises of the two walks, and their handlers, for C6.11 to C6.16

`WalkLib` and `OnClaims` are what `walk::<Mem>` and `walk::<Segment>` need of the host. `BothWalks`, `HintHandlers` and `OpHandlers` are the parts that the rows share, each with its proof.
-/

namespace Deployment.C6.Target

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.TranscriptTier
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover
open ProverAsm.Model.Execute ProverAsm.Model.Segments
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverX64V3Clmul.Execute
open ProverX64V3Clmul.Execute.SegRun.Top
open ProverX64V3Clmul.Runtime (AllocAbort)

/-- **The library and the code that `walk::<Mem>` runs**, for a call with `S` bytes of stack below it. -/
structure WalkLib [Host] (rt : Runtime) (S : Nat) : Prop where
  code : WalkMem.WalkMemPlaced
  placeValue : ∃ k, Placed KeccakPlaceValue.code k
  align : (addrOf ".LCPI195_0").toNat % 32 = 0
  lib : ∃ (Sw : Nat) (tls cell : BitVec 64) (off : Nat), RuntimeContracts rt rt.budget Sw tls cell off
  room : rt.budget + 3344 ≤ S

/-- **The run of one claim** of the segments' dispatch, which shares `TABLE` with the other claims. It stops only at a failed allocation. -/
def claimRun [Host] (F : List Region) (rt : Runtime) (S0 : Nat) (tb : BitVec 64) (R W Z : BitVec 64 → Prop) (m0 : MachineData) : RunCfg :=
  { onceCfg (ProverX64V3Clmul.Hints.tableCellZ Z) F rt S0 tb R W m0 with Stp := AllocAbort }

/-- **`P` holds of the run of each claim**, with the code that `walk::<Segment>` runs placed, and `T` bytes of stack. -/
def OnClaims [Host] (rt : Runtime) (T : Nat) (P : RunCfg → Prop) : Prop :=
  ∀ (F : List Region) (S0 : Nat) (tb : BitVec 64) (R W Z : BitVec 64 → Prop) (m0 : MachineData) (d0 : DataMem),
    ProverX64V3Clmul.Hints.ClaimTable F S0 R W Z m0 d0 → (∃ k, Placed SegmentsSegment.code k) → (∃ k, Placed TraceRowSetRowSet.code k) →
    SegWalk.CalleeCode → ProverX64V3Clmul.Hints.DlogPlaced → rt.budget + 6128 ≤ T → P (claimRun F rt S0 tb R W Z m0)

/-- **Both walks.** The serial one from the states that `WalkMem.WalkIn` permits: a `Stop::At` names one of the run's streams, and the run's lists are
within its steps. The other one in the run of a claim, from the states that the worker has (`SegWalkE`). Without the code, the library or these bounds both
are false: of a host with other code there, or of a state where the code's own bounds check panics. -/
def BothWalks [Host] (K : WalkMem.MemWalkKit) (rt : Runtime) (S T : Nat) : Prop :=
  (WalkLib rt S → WalkMem.WalkMemSpecIn K rt S) ∧
  ∀ (reads : BitVec 64 → Prop) (Ent : DataMem → BitVec 64 × Nat → Option (Array (List E)) → Prop),
    OnClaims rt T fun E ↦ SegRun.SegWalkE E (SegWalk.Kit.workerKit reads Ent) E.rt T

/-- **The handlers of the hints with the tags `ts` in both walks**, each from its entry to the next hint (serial 242, segment 250) with the model's step, or to the
error exit with the model's fault. A serial one may stop at a capacity overflow only where the model's hint fails. -/
def HintHandlers [Host] (K : WalkMem.MemWalkKit) (rt : Runtime) (S T : Nat) (ts : List (Fin 16)) : Prop :=
  (WalkLib rt S → ∀ t ∈ ts, WalkMem.HintOk K rt S t) ∧
  ∀ (reads : BitVec 64 → Prop) (Ent : DataMem → BitVec 64 × Nat → Option (Array (List E)) → Prop),
    OnClaims rt T fun E ↦ ∀ t ∈ ts, SegWalk.Loop.HintOk E (SegWalk.Kit.workerKit reads Ent) SegWalk.Kit.loopKit E.rt T t

/-- **The handlers of the opcodes with the tags `ts` in both walks**, each from its entry to the back edge with the model's step and its row, or to the error exit
with the model's fault. -/
def OpHandlers [Host] (K : WalkMem.MemWalkKit) (rt : Runtime) (S T : Nat) (ts : List (Fin 6)) : Prop :=
  (WalkLib rt S → ∀ t ∈ ts, WalkMem.OpOk K rt S t) ∧
  ∀ (reads : BitVec 64 → Prop) (Ent : DataMem → BitVec 64 × Nat → Option (Array (List E)) → Prop),
    OnClaims rt T fun E ↦ ∀ t ∈ ts, SegWalk.Loop.OpOk E (SegWalk.Kit.workerKit reads Ent) SegWalk.Kit.loopKit E.rt T t

open ProverX64V3Clmul.Execute.SegWalk.Loop (walkFrame)

theorem WalkLib.callees [Host] {rt : Runtime} {S : Nat} (h : WalkLib rt S) : WalkMem.WalkMemCallees rt S := by
  obtain ⟨Sw, tls, cell, off, hRC⟩ := h.lib
  have hr := h.room
  have hc := ProverX64V3Clmul.Hints.HeapCalls.of_contracts hRC rfl
  obtain ⟨_, hv⟩ := h.placeValue
  refine WalkMem.walkMemCallees_of_calls h.code hc (by omega) ?_
  have := PlaceValue.placeValue_of_align h.align hv hc.ok.toOk (show rt.budget ≤ S - 192 by omega)
  rwa [show S - 192 + PlaceValue.fsz = S from Nat.sub_add_cancel (by omega)] at this

theorem bothWalks [Host] (K : WalkMem.MemWalkKit) (rt : Runtime) (S T : Nat) : BothWalks K rt S T :=
  ⟨fun h ↦ h.lib.elim fun _ ⟨_, _, _, hRC⟩ ↦ WalkMem.walkMem_of_contracts h.code h.placeValue h.align hRC h.room,
    fun _ _ _ _ _ _ _ _ _ _ h ⟨_, h1⟩ ⟨_, h2⟩ h3 h4 h5 ↦ SegWalk.walk_claim_at h h1 h2 h3 h4 h5 fun _ h ↦ h⟩

/-- **The callees of the segment walk's handlers** have their contracts in the run of each claim. -/
theorem claimCallees [Host] {rt : Runtime} {T : Nat} :
    OnClaims rt T fun E ↦ E.Ok ∧ E.Full ∧ SegWalk.HandlerCallees E E.rt (T - (walkFrame + 8)) := by
  intro F S0 tb R W Z m0 d0 h _ _ C P hT
  have hw : walkFrame + 8 = 2800 := rfl
  have hF : (claimRun F rt S0 tb R W Z m0).Full := ⟨(ProverAsm.Runtime.once_full : (onceCfg (ProverX64V3Clmul.Hints.tableCellZ Z) F rt S0 tb R W m0).Full).kept⟩
  have hE : (claimRun F rt S0 tb R W Z m0).Ok := h.okAt fun _ h ↦ h
  exact ⟨hE, hF, SegWalk.handlerCallees (E := claimRun F rt S0 tb R W Z m0) (S := rt.budget + 720) (D := rt.budget + 3168) (T := T - (walkFrame + 8))
    hE hF C (fun _ hD ↦ ProverX64V3Clmul.Execute.SegWalk.once_dlog_at P h hD fun _ h ↦ h) (Nat.le_refl _) (by omega) (by omega)⟩

theorem segHandlers [Host] {rt : Runtime} {T : Nat} (reads : BitVec 64 → Prop) (Ent : DataMem → BitVec 64 × Nat → Option (Array (List E)) → Prop) :
    OnClaims rt T fun E ↦ ∀ h, SegWalk.Loop.HandlerOk E (SegWalk.Kit.workerKit reads Ent) SegWalk.Kit.loopKit E.rt T h := by
  intro F S0 tb R W Z m0 d0 h a b C P hT
  obtain ⟨hE, hF, H⟩ := claimCallees F S0 tb R W Z m0 d0 h a b C P hT
  exact H.handlers hE hF (SegWalk.Kit.planLenLaw_workerKit reads Ent)

theorem hintHandlers [Host] (K : WalkMem.MemWalkKit) (rt : Runtime) (S T : Nat) (ts : List (Fin 16)) : HintHandlers K rt S T ts :=
  ⟨fun h t _ ↦ WalkMem.handlersOk h.callees (.hint t), fun r e F S0 tb R W Z m0 d0 h a b c d f t _ ↦ segHandlers r e F S0 tb R W Z m0 d0 h a b c d f (.hint t)⟩

theorem opHandlers [Host] (K : WalkMem.MemWalkKit) (rt : Runtime) (S T : Nat) (ts : List (Fin 6)) : OpHandlers K rt S T ts :=
  ⟨fun h t _ ↦ WalkMem.handlersOk h.callees (.op t), fun r e F S0 tb R W Z m0 d0 h a b c d f t _ ↦ segHandlers r e F S0 tb R W Z m0 d0 h a b c d f (.op t)⟩



end Deployment.C6.Target
