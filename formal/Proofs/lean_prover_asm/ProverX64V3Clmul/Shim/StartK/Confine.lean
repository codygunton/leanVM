module

import ProverAsm.Heavy
public import ProverX64V3Clmul.Shim.Start.Callees
public import ProverX64V3Clmul.Shim.StartK.Contract
public import ProverX64V3Clmul.Shim.ProgramNew.Stops

/-!
# Narrower contracts beside the existing ones

`RandomStateConfined` says that `RandomState::new` writes the keys' regions (`InRegions (keysRegions tb)`) and nothing else besides the runtime's and the stack's. `RandomStateConfined.spec` derives `Start.RandomStateSpec rt S SM` from it for every `SM` that contains the keys' regions, from one extra premise: a memory that differs only there keeps `StartStatics`. The confined form is what the `TABLES` part of `start` needs, since the existing contract lets the call write the whole statics memory, which contains `TABLES`.

`ProgramNewAllocSpec.spec` derives `ProgramNewSpec` from the allocation-only contract of `Program::new`.

No existing definition changes. Not shown here: that `RandomState::new` is confined, and that `TABLES` is not at address `0`, which `ProgramNewTo.alloc` assumes.
-/

namespace ProverX64V3Clmul.Shim.StartK

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Model.End
open ProverAsm.Statement.TranscriptTier (InRegions)

@[expose] public section

/-- `RtPost` with a larger gift. -/
theorem rtPost_monoG [Kraken.Labels] {rt : Runtime} {S : Nat} {σ σ' : RtState} {G G' : BitVec 64 → Prop}
    {m m' : MachineData} (h : RtPost rt S σ σ' G m m') (hG : ∀ p, G p → G' p) : RtPost rt S σ σ' G' m m' :=
  ⟨h.1, h.2.1, h.2.2.1, fun p hp ↦ h.2.2.2.1 p fun hx ↦ hp (hx.imp_right (Or.imp_right (Or.imp_left (hG p)))),
    fun p hp ↦ (h.2.2.2.2.1 p hp).imp_right (Or.imp_right (hG p)), h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩

/-- `RandomState::new` confined: the keys' regions are the only bytes it writes besides the runtime's, the stack's and the unmapped ones; the runtime gives nothing and its live blocks are unchanged. The entropy contract adds `RandomStatics` and the `KeysDrawn` clause to this; they are not asked here. -/
def RandomStateConfined [Host] (rt : Runtime) (S : Nat) (tb : BitVec 64) : Prop :=
  ∀ σ, Spec (Kraken.label! ProverX64V3Clmul.Isa.RandomRandomState.entryLabel)
    (fun m ↦ m.df = false ∧ RtPre rt S σ m)
    (fun m m' ↦ m'.df = false ∧ ∃ σ', RtPost rt S σ σ' (InRegions (keysRegions tb)) m m' ∧ NoGift σ σ' m ∧
      σ'.live = σ.live)

/-- Confinement gives the existing contract for every write set `SM` that contains the keys' regions. The premise `hframe` says that a memory that differs from `m` only in the keys' regions, the runtime's memory, the stack and unmapped bytes keeps `StartStatics`; `KeysPre` states this for `StartK.StartStatics`, and the form here is `Shim.StartStatics`. -/
theorem RandomStateConfined.spec [Host] {rt : Runtime} {S : Nat} {tb : BitVec 64} {SM : BitVec 64 → Prop}
    (h : RandomStateConfined rt S tb) (hSM : ∀ p, InRegions (keysRegions tb) p → SM p)
    (hframe : ∀ (σ : RtState) (m : MachineData) σs stk objs, Shim.StartStatics σs m.dmem stk objs → ∀ d' : DataMem,
      (∀ p, ¬ (InRegions (keysRegions tb) p ∨ σ.own p ∨ scratch m S p ∨ (m.dmem.get? p).isNone) →
        d'.get? p = m.dmem.get? p) → Shim.StartStatics σs d' stk objs) :
    Start.RandomStateSpec rt S SM := fun σ m hm ↦
  (h σ m hm).mono fun _ ⟨hpc, hsp, hdf, σ', hp, hng, hl⟩ ↦
    ⟨hpc, hsp, hdf, σ', rtPost_monoG hp hSM, hng, hl, fun σs stk objs hs ↦ hframe σ m σs stk objs hs _ fun p hn ↦
      hp.2.2.2.1 p fun hx ↦ hn (by rcases hx with a | b | c | d <;> tauto)⟩

/-- The allocation-only contract of `Program::new` gives `ProgramNewSpec`: an allocation stop is a stop, and `ProgramNewPostTab` gives `ProgramNewPost`. -/
theorem ProgramNewAllocSpec.spec [Host] {rt : Runtime} {S : Nat} (h : ProgramNew.ProgramNewAllocSpec rt S) :
    ProgramNew.ProgramNewSpec rt S := fun σ cbs prog hints cbl m hm ↦
  (h σ cbs prog hints cbl m hm).mono fun _ h ↦ h.imp (fun h ↦ ⟨h.1, h.2.1, h.2.2.post⟩) AllocStop.atStop

end

end ProverX64V3Clmul.Shim.StartK

#guard_axioms ProverX64V3Clmul.Shim.StartK.rtPost_monoG
#guard_axioms ProverX64V3Clmul.Shim.StartK.RandomStateConfined.spec
#guard_axioms ProverX64V3Clmul.Shim.StartK.ProgramNewAllocSpec.spec
