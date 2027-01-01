module

public import ProverX64V3Clmul.Shim.StartK.Inv
public import ProverX64V3Clmul.Shim.StartK.RandomStateDef
public import ProverAsm.Runtime.X64.OnceState

/-!
# `start` with its exact stops

The definitions of `start`'s contract whose stops are a failed allocation (`AllocAbort`: no capacity overflow) and a set `E`. `StartSpecK` has `AtAllocFailure`, which does not tell a failed
allocation from an overflow. Only `Program::new` can stop at a failed allocation, and only one of `start`'s calls has another stop, `RandomState::new`'s in phase D: `E` is for that one.

- `RandomStateSpecOr E`: `RandomStateSpec`, or a stop in `E`. `RandomStateFrom E .. d0`: the same for the calls from memory that agrees with `d0` on what
  `hashmap_random_keys` only reads, so that a fact of these bytes at `start`'s entry serves the call.
- `EntryWalkOr E`: phases A to E end as `EntryWalk` says, or in `E`. The other walks have no text here: they come after the stop.
- `StartSpecOr E`: `start` returns, or it stops at a failed allocation or in `E`. `StartCallOr E`: the same for one call. `StartSpecAlloc`: with no `E`.

With no `E` the first two are `RandomStateSpec` and `EntryWalk` (`randomStateSpecOr_never`, `entryWalkOr_never`), and `StartSpecOr` gives `StartSpecK` (`StartSpecOr.startSpecK`).
-/

namespace ProverX64V3Clmul.Shim.StartK

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Model.End
open ProverAsm.Statement.TranscriptTier (InRegions)
open ProverX64V3Clmul.Shim.Start

@[expose] public section

variable [Host]

/-- `RandomStateSpec`'s precondition. -/
def KeysCallPre (rt : Runtime) (S : Nat) (SM : BitVec 64 → Prop) (tb : BitVec 64) (σ : RtState) (m : MachineData) : Prop :=
  m.df = false ∧ RtPre rt S σ m ∧ KeysPre SM tb σ m S

/-- `RandomStateSpec`'s postcondition. -/
def KeysCallPost (rt : Runtime) (S : Nat) (SM : BitVec 64 → Prop) (tb : BitVec 64) (σ : RtState) (m m' : MachineData) : Prop :=
  m'.df = false ∧ ∃ σ', RtPost rt S σ σ' (fun a ↦ SM a ∧ InRegions (keysRegions tb) a) m m' ∧ NoGift σ σ' m ∧ σ'.live = σ.live ∧
    HoleKept m m' ∧ RandomStatics m'.dmem ∧ (KeysDrawn tb m.dmem → KeysDrawn tb m'.dmem ∧ AgreeOn m.dmem m'.dmem hrkWrites) ∧
    ∀ σs stk objs, StartStatics σs m.dmem stk objs → StartStatics σs m'.dmem stk objs

/-- **`RandomStateSpec`, or a stop in `E`.** -/
def RandomStateSpecOr (E : MachineState → Prop) (rt : Runtime) (S : Nat) (SM : BitVec 64 → Prop) (tb : BitVec 64) : Prop :=
  ∀ σ, SpecOr E (Kraken.label! ProverX64V3Clmul.Isa.RandomRandomState.entryLabel) (KeysCallPre rt S SM tb σ) (KeysCallPost rt S SM tb σ)

/-- **`RandomStateSpecOr` for the calls from memory that agrees with `d0` on what `hashmap_random_keys` only reads.** -/
def RandomStateFrom (E : MachineState → Prop) (rt : Runtime) (S : Nat) (SM : BitVec 64 → Prop) (tb : BitVec 64) (d0 : DataMem) : Prop :=
  ∀ σ, SpecOr E (Kraken.label! ProverX64V3Clmul.Isa.RandomRandomState.entryLabel) (fun m ↦ KeysCallPre rt S SM tb σ m ∧ AgreeOn d0 m.dmem hrkReads)
    (KeysCallPost rt S SM tb σ)

/-- **Phases A to E**: `EntryWalk`, or a stop in `E`. -/
def EntryWalkOr (E : MachineState → Prop) (c : SC) : Prop :=
  Ends c group (PGroup c) → Ends c errMap (PErrMap c) → Ends c errOps (PErrOps c) → Ends c errNames (PErrNames c) →
    Eventually (step1 Host.exe) (fun st ↦ Final c st ∨ E st) ⟨c.m0, Kraken.label! startLabel⟩

/-- **One call of `start` from `m`** returns as `StartSpecK` says, or stops at a failed allocation or in `E`. -/
def StartCallOr (E : MachineState → Prop) (PR : ProgramRepr) (rt : Runtime) (S : Nat) (SM : BitVec 64 → Prop) (tb : BitVec 64) (σ : RtState)
    (x : Input) (m : MachineData) : Prop :=
  Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧
    StartPostK PR rt S SM tb σ x m st.data) ∨ ProverX64V3Clmul.Runtime.AllocAbort st ∨ E st) ⟨m, Kraken.label! startLabel⟩

/-- **`start`'s contract with its exact stops**: the return of `StartSpecK`, or a failed allocation, or a stop in `E`. -/
def StartSpecOr (E : MachineState → Prop) (PR : ProgramRepr) (rt : Runtime) (S : Nat) (SM : BitVec 64 → Prop) (tb : BitVec 64) : Prop :=
  ∀ σ x R buf cap, SpecOr (fun st ↦ ProverX64V3Clmul.Runtime.AllocAbort st ∨ E st) (Kraken.label! startLabel) (StartPreK rt S SM tb σ x R buf cap)
    (StartPostK PR rt S SM tb σ x)

/-- **`start`'s contract with a failed allocation as its only stop.** -/
abbrev StartSpecAlloc (PR : ProgramRepr) (rt : Runtime) (S : Nat) (SM : BitVec 64 → Prop) (tb : BitVec 64) : Prop := StartSpecOr (fun _ ↦ False) PR rt S SM tb

end

public section

variable [Host] {E : MachineState → Prop} {rt : Runtime} {S : Nat} {SM : BitVec 64 → Prop} {tb : BitVec 64}

theorem RandomStateSpecOr.at (h : RandomStateSpecOr E rt S SM tb) {d0 : DataMem} : RandomStateFrom E rt S SM tb d0 :=
  fun σ m hm ↦ h σ m hm.1

/-- With no stop, `RandomStateSpecOr` is `RandomStateSpec`. -/
theorem randomStateSpecOr_never : RandomStateSpecOr (fun _ ↦ False) rt S SM tb ↔ RandomStateSpec rt S SM tb :=
  ⟨fun h σ m hm ↦ (h σ m hm).mono fun _ h ↦ h.resolve_right id, fun h σ m hm ↦ (h σ m hm).mono fun _ h ↦ .inl h⟩

/-- With no stop, `EntryWalkOr` is `EntryWalk`. -/
theorem entryWalkOr_never {c : SC} : EntryWalkOr (fun _ ↦ False) c ↔ EntryWalk c :=
  ⟨fun h a b d e ↦ (h a b d e).mono fun _ h ↦ h.resolve_right id, fun h a b d e ↦ (h a b d e).mono fun _ h ↦ .inl h⟩

/-- With no stop in `E` it gives `StartSpecK`. -/
theorem StartSpecOr.startSpecK {PR : ProgramRepr} (h : StartSpecOr E PR rt S SM tb) (hE : ∀ st, ¬ E st) : StartSpecK PR rt S SM tb :=
  fun σ x R buf cap m hm ↦ (h σ x R buf cap m hm).mono fun _ h ↦ h.imp_right fun h ↦ (h.resolve_right (hE _)).1

end

#guard_axioms randomStateSpecOr_never
#guard_axioms entryWalkOr_never
#guard_axioms StartSpecOr.startSpecK

end ProverX64V3Clmul.Shim.StartK
