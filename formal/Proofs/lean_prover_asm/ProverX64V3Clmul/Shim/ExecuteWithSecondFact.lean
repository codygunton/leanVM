module

public import ProverX64V3Clmul.Shim.ExecuteWithSecond
import all ProverX64V3Clmul.Shim.ExecuteWith
import ProverAsm.Heavy

/-!
# `execute_with` from its calls of `execute_once` on, with a fact of the shared bytes (x86-64)

`second_called` and `AtSecondOnce.rest` with a fact `Q` that depends on the shared bytes only (`ExecVocab.Keeps`): if the return of `execute_once` has it, `execute_with`'s return has it.

- `OnceFactPost.left`, `OnceFactPost.fact`: `execute_once`'s return with a fact, with the runtime and the heap that it leaves; after a result that is not `None` the fact holds;
- **`second_called_fact`**, **`AtSecondOnce.rest_fact`**.
-/

namespace ProverX64V3Clmul.Shim.ExecuteWith

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Model.End
open ProverAsm.Statement LeanVM LeanVM.Prover ProverAsm.Model.Orch ProverAsm.Contract.Prove
open ProverAsm.Contract.Prove.EntryImage
open ProverX64V3Clmul.Execute.ExecuteExecuteWith (code)

public section

section
variable {Trace Block : Type} [Kraken.Labels] {V : ExecVocab} {Q : DataMem → Prop} {R : OnceRel Trace Block} {XR : ExecRepr Trace Block} {rt : Runtime} {S : Nat} {σ : RtState} {H : BitVec 64 → Prop}
  {program : ProverAsm.Model.Shim.Program} {seg : Bool} {m m' : MachineData}

/-- **What `execute_once` left, with the fact `Q` where the result is not `None`.** -/
theorem _root_.ProverAsm.Contract.Prove.EntryImage.OnceFactPost.left (h : OnceFactPost V Q R XR rt S σ H program seg m m') :
    ∃ σ1 H1, OnceLeft V R XR rt S σ H program seg m m' σ1 H1 ∧ (fieldOf m'.dmem (reg m .rdi) 0 ≠ 2 ^ 64 - 1 → Q m'.dmem) := by
  rcases h with ⟨⟨σ1, H1, h⟩, q⟩ | ⟨σ1, H1, hS, o, ks, ebl, kbl, ⟨hR, rfl⟩, hv, hh, hs, ht⟩
  · exact ⟨σ1, H1, h, fun _ ↦ q⟩
  · exact ⟨σ1, H1, ⟨hS, _, ks, ebl, kbl, hR, hv, hh, hs, ht⟩, fun hn ↦ absurd hs.1 hn⟩

/-- For a call that never gives `None` the fact holds. -/
theorem _root_.ProverAsm.Contract.Prove.EntryImage.OnceFactPost.fact (h : OnceFactPost V Q R XR rt S σ H program seg m m') (hR : ∀ ks, ¬ R program seg (.ok none) ks) : Q m'.dmem := by
  rcases h with ⟨-, q⟩ | ⟨_, _, _, o, ks, _, _, ⟨h, rfl⟩, -⟩
  · exact q
  · exact absurd h (hR ks)

end

section
variable {Trace Block : Type}
variable [Host] {V : ExecVocab} {Z : BitVec 64 → Prop} {σz : RtState} {mz : MachineData} {PR : ProgramRepr}
  {C : Callees (EntryTypes Trace Block)} {R : OnceRel Trace Block} {XR : ExecRepr Trace Block} {rt : Runtime}
  {S Sc : Nat} {σ0 : RtState} {H0 : BitVec 64 → Prop} {x : Input} {program : ProverAsm.Model.Shim.Program}
  {bl : List HeapBlock} {m0 : MachineData} {k : Nat}

/-- **`second_called` with a fact `Q` of the shared bytes** that the first call leaves where its result is not `None`. -/
theorem second_called_fact (hp : Placed code k) (hrun : OnceRuns C R x program) (hS : Sc + frameSize ≤ S) (H : In V Z σz mz PR rt S σ0 H0 x program bl m0)
    {g : Nat → BitVec 64} {st : MachineState} {σ1 : RtState} {H1 : BitVec 64 → Prop}
    (hA1 : At2 k m0 frameSize (Out V H0 σ0 S m0) NoH after1 (OnceAt V Z σz mz XR rt σ0 H0 m0 (R program true) 328 σ1 H1) g st (rtRel (Rl V H0 σ0 m0)))
    {Q : DataMem → Prop} (hQ : V.Keeps Q) (hq : fieldOf st.data.dmem (base m0 + BitVec.ofNat 64 328) 0 ≠ 2 ^ 64 - 1 → Q st.data.dmem) :
    Eventually (step1 Host.exe) (fun st' ↦ (fieldOf st.data.dmem (base m0 + BitVec.ofNat 64 328) 0 ≠ 2 ^ 64 - 1 ∧ Done V C XR rt S σ0 H0 x program m0 st' ∧ Q st'.data.dmem) ∨
      fieldOf st.data.dmem (base m0 + BitVec.ofNat 64 328) 0 = 2 ^ 64 - 1 ∧ AtSecondOnce V Z σz mz PR R XR rt S Sc σ0 H0 x program bl m0 k σ1 H1 st') st := by
  by_cases hn : fieldOf st.data.dmem (base m0 + BitVec.ofNat 64 328) 0 = 2 ^ 64 - 1
  · exact (second_called hp hrun hS H hA1).mono fun _ h ↦ .inr (h.resolve_left fun h ↦ h.1 hn)
  · have hA : At2 k m0 frameSize (Out V H0 σ0 S m0) NoH after1 (OnceP V Z σz mz XR rt σ0 H0 m0 (R program true) 328) g st (rtRel (Rl V H0 σ0 m0)) := { hA1 with p := ⟨σ1, H1, hA1.p⟩ }
    exact (first_fact hp hrun (by omega) H hA hn hQ (hq hn)).mono fun _ h ↦ .inl ⟨hn, h⟩

/-- **`AtSecondOnce.rest` with a fact `Q` of the shared bytes** that the second call leaves. -/
theorem AtSecondOnce.rest_fact {σ1 : RtState} {H1 : BitVec 64 → Prop} {st1 : MachineState} (h : AtSecondOnce V Z σz mz PR R XR rt S Sc σ0 H0 x program bl m0 k σ1 H1 st1) (hp : Placed code k) (hrun : OnceRuns C R x program)
    (hS : frameSize ≤ S) (H : In V Z σz mz PR rt S σ0 H0 x program bl m0) {Q : DataMem → Prop} (hQ : V.Keeps Q) :
    ∃ ks, R program true (.ok none) ks ∧ ExecuteOncePre V Z σz mz PR rt Sc σ1 H1 x program bl false st1.data ∧
      ∀ st2 : MachineState, st2.pc = retOf st1.data → rspOf st2.data = rspOf st1.data + 8#64 → ExecuteOncePost V R XR rt Sc σ1 H1 program false st1.data st2.data → Q st2.data.dmem →
        Eventually (step1 Host.exe) (fun st ↦ Done V C XR rt S σ0 H0 x program m0 st ∧ Q st.data.dmem) st2 := by
  obtain ⟨ks, h1, -, -, h2, h3⟩ := h
  exact ⟨ks, h1, h2, fun st2 a b c q ↦ (h3 st2 a b c).elim fun _ hA ↦ after2_fact hp hrun hS H hA hQ q⟩

end

end

end ProverX64V3Clmul.Shim.ExecuteWith

#guard_axioms ProverAsm.Contract.Prove.EntryImage.OnceFactPost.left
#guard_axioms ProverX64V3Clmul.Shim.ExecuteWith.second_called_fact
#guard_axioms ProverX64V3Clmul.Shim.ExecuteWith.AtSecondOnce.rest_fact
