module

public import ProverX64V3Clmul.Execute.ExecOnce.OnceTotal
public import ProverX64V3Clmul.Execute.WalkMem.LanesForm
import ProverAsm.Heavy

/-!
# The interpreters' contracts for `execute_once`, with the steps' `Vec` after an error (x86-64)

After an error `execute_once` drops the `Vec` of the `KECCAK` steps, so its pointer must be one of a `Vec`. `SegRunPostShared` and `WalkMemPost` do not say that. Here are both contracts with it
(`WalkMem.LanesOnErr`), each with the projection to the one without:

- `SegRunPostLanes`, `SegRunInLanes`: `segments::run`; `SegRunInLanes.plain : SegRunIn`;
- `WalkMemInLanes`: `walk::<Mem>`; `WalkMemInLanes.plain : WalkMemIn`; `walkIn_lanes`: from `WalkMemSpecLanes`, for a walk that may fail;
- `SegRunInAnd`, `WalkMemInAnd`: with any one fact of the return's memory in the place of this clause.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement.TranscriptTier (Region)
open ProverAsm.Model.Execute (Plan WalkState)
open ProverAsm.Model.Trace (Emit)
open ProverAsm.Model.Hints (GPow)
open LeanVM.Semantics (LeanIsaProgram)
open ProverX64V3Clmul.Execute.WalkMem (MemWalkKit WalkW fixedKit rowsHeld LanesOnErr)

@[expose] public section

/-- **`SegRunPostShared`, after an error with the steps' `Vec` whole.** -/
def SegRunPostLanes [Kraken.Labels] (K : MemWalkKit) (V : ExecVocab) (rt : Runtime) (S : Nat) (σ : RtState) (H : BitVec 64 → Prop) (plan : Plan) (prog : LeanIsaProgram) (threads : Nat)
    (x : WalkState GPow) (es : List Emit) (bl : List Region) (m m' : MachineData) : Prop :=
  SegRunPostShared K V rt S σ H plan prog threads x es bl m m' ∧ LanesOnErr m'.dmem (reg m .rdi) (reg m .r8)

/-- **`SegRunIn` with `SegRunPostLanes`.** -/
def SegRunInLanes [Host] (Stp : MachineState → Prop) (V : ExecVocab) (rt : Runtime) (S : Nat) (G : BitVec 64 → Prop)
    (D : Plan → Nat → WalkState GPow → RtState → Option Hints.GPowHdr → MachineData → (BitVec 64 → Prop) → List Region → Prop) : Prop :=
  ∀ (R : BitVec 64 → Prop) (r : RtState) (H : BitVec 64 → Prop) (plan : Plan) (prog : LeanIsaProgram) (T : Nat) (s : WalkState GPow) (bl : List Region)
    (t : Option Hints.GPowHdr), EntryImage.SpecOrStop Stp (Kraken.label! segRunLabel)
      (fun m ↦ (∀ W : BitVec 64 → Prop, (∀ q, W q → G q) → SegRunPre (fixedKit R rowsHeld) (topoEnv W) rt S r plan prog T s [] bl t m) ∧ D plan T s r t m R bl ∧ V.Sh.At r m.dmem H ∧
        ∀ q, HeldMem r H q → ¬ scratchRet m (S + segRunFrame) q ∧ ¬ WalkW m bl q)
      (SegRunPostLanes (fixedKit R rowsHeld) V rt S r H plan prog T s [] bl)

/-- **`WalkMemIn`, after an error with the steps' `Vec` whole.** -/
def WalkMemInLanes [Host] (Stp : MachineState → Prop) (K : MemWalkKit) (rt : Runtime) (S : Nat) (plan : Plan) (x : WalkState GPow) : Prop :=
  ∀ σ prog es bl tb, EntryImage.SpecOrStop Stp (Kraken.label! ProverX64V3Clmul.Execute.ExecuteMem.entryLabel)
    (WalkMem.WalkMemPre K rt S σ plan prog x es .never bl tb)
    (fun m m' ↦ WalkMem.WalkMemPost K rt S σ plan prog x es .never bl m m' ∧ LanesOnErr m'.dmem (reg m .rdi) (reg m .r8))

/-- **`SegRunIn` with the fact `Y` of the return's memory**, the result's place and the steps' `Vec`. -/
def SegRunInAnd [Host] (Y : DataMem → BitVec 64 → BitVec 64 → Prop) (Stp : MachineState → Prop) (V : ExecVocab) (rt : Runtime) (S : Nat) (G : BitVec 64 → Prop)
    (D : Plan → Nat → WalkState GPow → RtState → Option Hints.GPowHdr → MachineData → (BitVec 64 → Prop) → List Region → Prop) : Prop :=
  ∀ (R : BitVec 64 → Prop) (r : RtState) (H : BitVec 64 → Prop) (plan : Plan) (prog : LeanIsaProgram) (T : Nat) (s : WalkState GPow) (bl : List Region)
    (t : Option Hints.GPowHdr), EntryImage.SpecOrStop Stp (Kraken.label! segRunLabel)
      (fun m ↦ (∀ W : BitVec 64 → Prop, (∀ q, W q → G q) → SegRunPre (fixedKit R rowsHeld) (topoEnv W) rt S r plan prog T s [] bl t m) ∧ D plan T s r t m R bl ∧ V.Sh.At r m.dmem H ∧
        ∀ q, HeldMem r H q → ¬ scratchRet m (S + segRunFrame) q ∧ ¬ WalkW m bl q)
      (fun m m' ↦ SegRunPostShared (fixedKit R rowsHeld) V rt S r H plan prog T s [] bl m m' ∧ Y m'.dmem (reg m .rdi) (reg m .r8))

/-- **`WalkMemIn` with the fact `Y` of the return's memory**, the result's place and the steps' `Vec`. -/
def WalkMemInAnd [Host] (Y : DataMem → BitVec 64 → BitVec 64 → Prop) (Stp : MachineState → Prop) (K : MemWalkKit) (rt : Runtime) (S : Nat) (plan : Plan) (x : WalkState GPow) : Prop :=
  ∀ σ prog es bl tb, EntryImage.SpecOrStop Stp (Kraken.label! ProverX64V3Clmul.Execute.ExecuteMem.entryLabel)
    (WalkMem.WalkMemPre K rt S σ plan prog x es .never bl tb)
    (fun m m' ↦ WalkMem.WalkMemPost K rt S σ plan prog x es .never bl m m' ∧ Y m'.dmem (reg m .rdi) (reg m .r8))

/-- **`WalkMemInAnd` with the shared reads `R`, for the calls where few of them are enough** (`TightAt`). -/
def WalkMemInFew [WalkMem.SitesLaw] [Host] (Y : DataMem → BitVec 64 → BitVec 64 → Prop) (Stp : MachineState → Prop) (R : BitVec 64 → Prop) (rt : Runtime) (S : Nat) (plan : Plan) (x : WalkState GPow) : Prop :=
  ∀ σ prog es bl tb, EntryImage.SpecOrStop Stp (Kraken.label! ProverX64V3Clmul.Execute.ExecuteMem.entryLabel)
    (fun m ↦ WalkMem.WalkMemPre (fixedKit R rowsHeld) rt S σ plan prog x es .never bl tb m ∧ TightAt R plan prog x.2.1.streams m)
    (fun m m' ↦ WalkMem.WalkMemPost (fixedKit R rowsHeld) rt S σ plan prog x es .never bl m m' ∧ Y m'.dmem (reg m .rdi) (reg m .r8))

end

public section

variable [Host] {Stp : MachineState → Prop} {V : ExecVocab} {rt : Runtime} {S : Nat} {G : BitVec 64 → Prop} {K : MemWalkKit} {plan : Plan} {s : WalkState GPow}
  {D : Plan → Nat → WalkState GPow → RtState → Option Hints.GPowHdr → MachineData → (BitVec 64 → Prop) → List Region → Prop}

/-- The contract without the clause. -/
theorem SegRunInLanes.plain (h : SegRunInLanes Stp V rt S G D) : SegRunIn Stp V rt S G D :=
  fun R r H plan prog T s bl t m hm ↦ (h R r H plan prog T s bl t m hm).mono fun _ h ↦ h.imp_left fun h ↦ ⟨h.1, h.2.1, h.2.2.1⟩

/-- The contract without the clause. -/
theorem WalkMemInLanes.plain (h : WalkMemInLanes Stp K rt S plan s) : WalkMemIn Stp K rt S plan s :=
  fun σ prog es bl tb m hm ↦ (h σ prog es bl tb m hm).mono fun _ h ↦ h.imp_left fun h ↦ ⟨h.1, h.2.1, h.2.2.1⟩

/-- The contract without the fact. -/
theorem SegRunInAnd.plain {Y : DataMem → BitVec 64 → BitVec 64 → Prop} (h : SegRunInAnd Y Stp V rt S G D) : SegRunIn Stp V rt S G D :=
  fun R r H plan prog T s bl t m hm ↦ (h R r H plan prog T s bl t m hm).mono fun _ h ↦ h.imp_left fun h ↦ ⟨h.1, h.2.1, h.2.2.1⟩

/-- **For fewer calls.** -/
theorem WalkMemInAnd.few [WalkMem.SitesLaw] {Y : DataMem → BitVec 64 → BitVec 64 → Prop} {R : BitVec 64 → Prop} (h : WalkMemInAnd Y Stp (fixedKit R rowsHeld) rt S plan s) : WalkMemInFew Y Stp R rt S plan s :=
  fun σ prog es bl tb m hm ↦ h σ prog es bl tb m hm.1

/-- **A walk without a stop that may fail, for the calls where few reads are enough**: its stops are failed allocations. `W`: the contract of `walkMem_placed_few`. -/
theorem walkIn_few [WalkMem.SitesLaw] {R : BitVec 64 → Prop} (W : ∀ K, WalkMem.WalkMemSpecLanesIf (¬ SegWalk.NoLong K.reads) K rt S) (hStp : ∀ st, ProverX64V3Clmul.Runtime.AllocAbort st → Stp st)
    (hs : ProverAsm.Model.Segments.SizesBy s) : WalkMemInFew WalkMem.LanesOnErr Stp R rt S plan s := fun σ prog es bl tb m ⟨hm, R', hT⟩ ↦
  (W (tightKit R') σ plan prog s es .never bl tb ⟨nofun, hs⟩ m (hm.tight hT)).mono fun _ h ↦ h.imp (fun h ↦ ⟨h.1, h.2.1, h.2.2.1.wide hT.sub, h.2.2.2⟩)
    fun h ↦ hStp _ (h.abort fun hw ↦ hw.2 hT.few)

/-- **A walk without a stop that may fail**, as `execute_once` takes it: its stops are failed allocations, and allocation failures' entries. -/
theorem walkIn_lanes (W : WalkMem.WalkMemSpecLanes K rt S) (hStp : ∀ st, ProverAsm.Statement.AtAllocFailure st → Stp st) (hs : ProverAsm.Model.Segments.SizesBy s) :
    WalkMemInLanes Stp K rt S plan s :=
  fun σ prog es bl tb m hm ↦ (W σ plan prog s es .never bl tb ⟨nofun, hs⟩ m hm).mono fun _ h ↦ h.imp_right fun h ↦ hStp _ h.atAlloc

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.SegRunInLanes.plain
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.WalkMemInLanes.plain
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.SegRunInAnd.plain
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.walkIn_lanes
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.walkIn_few
