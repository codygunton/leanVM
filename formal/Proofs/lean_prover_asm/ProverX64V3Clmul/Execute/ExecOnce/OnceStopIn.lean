module

public import ProverX64V3Clmul.Execute.ExecOnce.OnceClosed

/-!
# The stops of `execute_once` in the runs from a state, each inside a call (x86-64)

`once_tied` gives the contract of `execute_once` with its stops. A failed allocation (`AllocAbort`) has no place in the run there.

- `InOnce`: the state is inside such a call: a run from `s0` reaches the call's entry with its precondition, and from there the state, and on this way the call has not returned with its postcondition. The
  stack `S` is an argument, and the contract holds at it, so the call does return or stop;
- `InOnceOf W`: the same where the contract's ends are in the set `W`;
- **`once_inside`**, `once_inside_of`: the contract with the same stops, each of them `InOnce`.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement (Input)
open ProverX64V3Clmul.DispKit (Runs RunsBy Returned eventually_runsBy)
open ProverX64V3Clmul.Shim

section
variable [Host] {Trace Block : Type}

/-- **A run from `s0` reaches the state `st` inside a call of `execute_once`**: at the call's entry `mc` its precondition holds, and on the way to `st` it has not returned with its
postcondition. The two are those of `execute_once`'s contract at the stack `S`, which holds in this run
with its ends in `W`. -/
@[expose] public def InOnceOf (W : MachineState → Prop) (V : ExecVocab) (PR : ProverAsm.Model.End.ProgramRepr) (R : OnceRel Trace Block) (XR : ExecRepr Trace Block) (rt : Runtime) (S : Nat) (x : Input) (Z : BitVec 64 → Prop) (σ0 : RtState)
    (m0 : MachineData) (s0 st : MachineState) : Prop :=
  ExecuteOnceSharedIn (fun st ↦ W st ∨ ¬ Runs Host.exe s0 st) V PR R XR rt S x Z σ0 m0 ∧ ∃ σ H program bl seg mc, ExecuteOncePre V Z σ0 m0 PR rt S σ H x program bl seg mc ∧ Runs Host.exe s0 ⟨mc, Kraken.label! executeOnceLabel⟩ ∧
    RunsBy Host.exe (Returned (ExecuteOncePost V R XR rt S σ H program seg) mc) ⟨mc, Kraken.label! executeOnceLabel⟩ st

/-- **`InOnceOf` where the contract's ends are the stop entries.** -/
public abbrev InOnce (V : ExecVocab) (PR : ProverAsm.Model.End.ProgramRepr) (R : OnceRel Trace Block) (XR : ExecRepr Trace Block) (rt : Runtime) (S : Nat) (x : Input)
    (Z : BitVec 64 → Prop) (σ0 : RtState) (m0 : MachineData) (s0 st : MachineState) : Prop := InOnceOf AtStop V PR R XR rt S x Z σ0 m0 s0 st

variable {V : ExecVocab} {PR : ProverAsm.Model.End.ProgramRepr} {R : OnceRel Trace Block} {XR : ExecRepr Trace Block} {rt : Runtime} {S : Nat} {x : Input} {Z : BitVec 64 → Prop}
  {σ0 : RtState} {m0 : MachineData} {s0 : MachineState} {G : MachineState → Prop}

/-- **The stops of the run from `s0`, each inside a call of `execute_once`.** `W`: any set that has them (`hG`). -/
public theorem once_inside_of {W : MachineState → Prop} (hG : ∀ st, G st → W st) (h : ExecuteOnceSharedIn (fun st ↦ G st ∨ ¬ Runs Host.exe s0 st) V PR R XR rt S x Z σ0 m0) :
    ExecuteOnceSharedIn (fun st ↦ (G st ∧ InOnceOf W V PR R XR rt S x Z σ0 m0 s0 st) ∨ ¬ Runs Host.exe s0 st) V PR R XR rt S x Z σ0 m0 := fun σ H program bl seg m hm ↦ by
  by_cases hr : Runs Host.exe s0 ⟨m, Kraken.label! executeOnceLabel⟩
  · exact (eventually_runsBy (R := Returned (ExecuteOncePost V R XR rt S σ H program seg) m) (fun _ h ↦ .inl h) (h σ H program bl seg m hm)).mono fun st h1 ↦
      h1.1.imp_right fun hs ↦ hs.imp_left fun hg ↦ ⟨hg, fun σ H program bl seg m hm ↦ (h σ H program bl seg m hm).mono fun _ h ↦ h.imp_right (·.imp_left (hG _)), σ, H, program, bl, seg, m, hm, hr, h1.2⟩
  · exact .done _ (.inr (.inr hr))

/-- **The stops of the run from `s0`, each inside a call of `execute_once`.** `hG`: they are stops. -/
public theorem once_inside (hG : ∀ st, G st → AtStop st) (h : ExecuteOnceSharedIn (fun st ↦ G st ∨ ¬ Runs Host.exe s0 st) V PR R XR rt S x Z σ0 m0) :
    ExecuteOnceSharedIn (fun st ↦ (G st ∧ InOnce V PR R XR rt S x Z σ0 m0 s0 st) ∨ ¬ Runs Host.exe s0 st) V PR R XR rt S x Z σ0 m0 :=
  once_inside_of hG h

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.once_inside
