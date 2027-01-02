module

public import ProverX64V3Clmul.Execute.ExecOnce.SeedOwn
public import ProverAsm.Contract.Prove.HoldStarted
import ProverAsm.Heavy

/-!
# The entry restarted at `start`'s return, for the program with its own blocks (x86-64)

`owned L` is `shimRepr` with more: the blocks of the witness' elements are in the list `L`. The first call of `execute_once` needs `owned L`, and Prove's return with an input error needs `shimRepr`.
**`CallRestart.of_owned`**: so what `start`'s return gives for `owned L` at `cpu::prove`'s call, it gives for `shimRepr`, and both can start at one state.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open ProverAsm.Model.End.Repr (CallShape callRepr)
open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Prove
open ProverAsm.Model.End (HeapBlock StartPost)
open ProverAsm.Model.End.Repr (shimRepr)
open ProverX64V3Clmul.Shim (Run RunOk)

public section

variable [Host] {L : List HeapBlock} {x : ProverAsm.Statement.Input}

omit [Host] in
theorem startPost_of_owned {outp res : BitVec 64} {σ σ' : RtState} {m : MachineData} {d : DataMem} (h : StartPost (owned L) x outp res σ m σ' d) : StartPost shimRepr x outp res σ m σ' d := by
  obtain ⟨A, pI, pH, pA, pNB, pNL, pS, pE, pV, o, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, h⟩ := h
  refine ⟨A, pI, pH, pA, pNB, pNL, pS, pE, pV, o, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, ?_⟩
  rcases hs : ProverAsm.Model.Shim.start (ProverAsm.Model.Shim.Header.ofInput x A pI pH pA pNB pNL pS pE pV) (ProverAsm.Model.Shim.Contents.ofAreas A) o with s | ⟨q, o'⟩
  · simp only [hs] at h ⊢
    exact h
  · simp only [hs] at h ⊢
    obtain ⟨e1, p', bl, e2, e3, e4, e5, e6⟩ := h
    exact ⟨e1, p', bl, e2, e3, ⟨e4.1, e4.2.1, e4.2.2.1, fun i hi ↦ (e4.2.2.2 i hi).1⟩, e5, e6⟩

theorem runOk_of_owned [CallShape] {b : ProverX64V3Clmul.Shim.Ctx} {r : Run} (h : RunOk (owned L) b x r) : RunOk callRepr b x r :=
  { h with witness := ⟨h.witness.1, h.witness.2.1, h.witness.2.2.1, fun i hi ↦ (h.witness.2.2.2 i hi).1⟩ }

/-- **`CallRestart` for `callRepr`**, from the one for `owned L`. -/
theorem _root_.ProverAsm.Contract.Prove.CallRestart.of_owned {b : ProverX64V3Clmul.Shim.Ctx} {tb cell : BitVec 64} {off : Nat} {R M : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr} {σ : RtState}
    {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {st : MachineState} (h : CallRestart (owned L) b tb cell off x R M t σ program bl st) :
    CallRestart shimRepr b tb cell off x R M t σ program bl st := by
  obtain ⟨σ', m1, m, L', d, Z, h1, h2, h3, h8, r, g, s, h4, h5, h6, h7⟩ := h
  exact ⟨σ', m1, m, L', d, { Z with post := fun σ1 m2 hn ↦ startPost_of_owned (Z.post σ1 m2 hn) }, h1, h2, h3, h8, r, g, s, h4, h5, runOk_of_owned h6, h7⟩

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverAsm.Contract.Prove.CallRestart.of_owned
