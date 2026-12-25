module

public import ProverEnd.Honest
public import ProverEnd.Choice
public import Bridge.ProverAsm.Statement.Prove
import LeanVM.Prover.Witness

/-!
# The end statement's bytes on the machine's own inputs

`ProveCorrect` (`Bridge/ProverAsm/StatementX64/Prove.lean`, its outcome `ProveOutcome` in
`Bridge/ProverAsm/Statement/Prove.lean`) is stated per input `x` (a program, an
advice, a public input and a rate), the bytes of its `OK` status being `Input.proof`: the
statement's prover over Keccak-f[1600] in `Id`, a fixed permutation. This module reads that
statement on the execution `Exec.execute` gives the input, without a total map from arbitrary
completeness choices to machine inputs (an execution need not come from any advice,
`ProverEnd/NoInverse.lean`):

* `choiceOf x t`: the completeness choice of `x`'s program, public input and rate at the execution
  `t` that `Exec.execute` gives `x`;
* `inputProof_eq_prove`, `inputProof_eq_honestRun`: `Input.proof` is the statement's prover on that
  execution, and, on a valid choice, the run of the statement's honest script `honestScriptOf`
  (the specification's script, not the model's transcript);
* `inputProof_eq_honestRun_of_fits`: the same where the stack fits, the choice's validity from
  `validChoice_of_execute`;
* `valid_of_proof`: an input with a proof has an execution whose choice is valid;
* `proveOutcome_ok`: **relational `OK`**: status `0` means the buffer holds `Input.proof`'s bytes,
  of a valid choice, the run of its honest script;
* `proveOutcome_of_proof`: **success under the existing resources**: where the statement makes a
  proof that fits the buffer, the status is `OK` with those bytes, or `ALLOC_FAILED`;
* `proveCorrect_bytes`: both, read through the `Returns` that `ProveCorrect` gives on a valid input
  (which also allows a stop at an allocation failure). It takes that `Returns` as a function of the
  input's validity, not `ProveCorrect` itself, so that this package does not import the ingested
  code that `ProveCorrect`'s module (`AllPlaced`) imports.

None of this says the proof is accepted: the binary's permutation is fixed, and `modelCompleteness`
bounds the rejection of the random-permutation experiment only.
-/

namespace ProverEnd

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash LeanVM.Prover

@[expose] public section

/-- The completeness choice of the input `x` at the execution `t` (the one `Exec.execute` gives
`x`): `x`'s program, public input and rate. -/
def choiceOf (x : ProverAsm.Statement.Input) (t : Execution x.prog) : CompletenessChoice :=
  ⟨x.prog, x.input, t, x.rho⟩

/-- `Input.proof` on the execution `Exec.execute` gives: the statement's prover over Keccak-f[1600]
in `Id`. -/
theorem inputProof_eq_prove {x : ProverAsm.Statement.Input} {t : Execution x.prog}
    (he : x.execution = .ok t) :
    x.proof = Id.run (Prover.prove (m := Id) keccakF1600 x.prog x.input t x.rho) := by
  simp only [ProverAsm.Statement.Input.proof, he]

/-- An input with a proof has an execution. -/
theorem execution_ok_of_proof {x : ProverAsm.Statement.Input} {bytes : Proof}
    (hp : x.proof = some bytes) : ∃ t, x.execution = .ok t := by
  unfold ProverAsm.Statement.Input.proof at hp
  split at hp
  · exact ⟨_, by assumption⟩
  · cases hp

/-- **An input with a proof is a valid choice** at its execution: the statement's prover makes a
proof only of an execution with a witness (a valid execution within the cap) at a rate in
`1..=4`. -/
theorem valid_of_proof {x : ProverAsm.Statement.Input} {t : Execution x.prog}
    (he : x.execution = .ok t) {bytes : Proof} (hp : x.proof = some bytes) :
    (choiceOf x t).Valid := by
  rw [inputProof_eq_prove he] at hp
  unfold Prover.prove at hp
  cases hW : witness? x.prog x.input t with
  | none =>
    rw [hW] at hp
    simp at hp
  | some W =>
    by_cases hρ : 1 ≤ x.rho ∧ x.rho ≤ 4
    · obtain ⟨hv, hcap⟩ := (isSome_witness?_iff x.prog x.input t).1 (by rw [hW]; rfl)
      exact ⟨hv, hcap, hρ⟩
    · rw [hW] at hp
      dsimp only at hp
      rw [ite_eq_right hρ] at hp
      simp at hp

/-- **`Input.proof` is the run of the statement's honest script** on a valid choice of the
execution `Exec.execute` gives (`honestScriptOf` is the specification's script; the model's
transcript is related to it by `modelProve_eq_specProve_all`, not here). -/
theorem inputProof_eq_honestRun {x : ProverAsm.Statement.Input} {t : Execution x.prog}
    (he : x.execution = .ok t) (hc : (choiceOf x t).Valid) :
    x.proof = Id.run (runModel (m := Id) keccakF1600 x.prog x.input
      (honestScriptOf (choiceOf x t))) := by
  rw [inputProof_eq_prove he]
  exact congrArg Id.run (prove_eq_runModel_honest (m := Id) hc keccakF1600)

/-- `inputProof_eq_honestRun` on a valid input at a rate in `1..=4` where the stack of the
execution's sizes fits, the choice valid by `validChoice_of_execute`. -/
theorem inputProof_eq_honestRun_of_fits {x : ProverAsm.Statement.Input} {t : Execution x.prog}
    (hv : ProverAsm.Statement.ValidInput x) (he : x.execution = .ok t) (hρ : x.RateOk)
    (hfit : ProverAsm.Model.End.StackFits x.prog t) :
    x.proof = Id.run (runModel (m := Id) keccakF1600 x.prog x.input
      (honestScriptOf (choiceOf x t))) := by
  obtain ⟨hlog, -⟩ := hv
  exact inputProof_eq_honestRun he
    (validChoice_of_execute (adv := x.adv) hlog he hρ hfit)

open NativeRustcX64 in
/-- **The `OK` status, relationally**: status `0` means `Exec.execute` gives the input an execution
whose choice is valid, and the buffer holds `Input.proof`'s bytes, the run of the choice's honest
script over Keccak-f[1600] in `Id`. -/
theorem proveOutcome_ok {x : ProverAsm.Statement.Input} {outp buf : BitVec 64} {cap : Nat}
    {d : DataMem} (h : ProverAsm.Statement.ProveOutcome x outp buf cap d 0) :
    ∃ (t : Execution x.prog) (bytes : Proof), x.execution = .ok t ∧ (choiceOf x t).Valid ∧
      BytesAt d buf bytes ∧ ProverAsm.Statement.OutputWritten d outp bytes.length 0 ∧
      x.proof = some bytes ∧
      some bytes = Id.run (runModel (m := Id) keccakF1600 x.prog x.input
        (honestScriptOf (choiceOf x t))) := by
  have h0 : ∃ bytes, x.proof = some bytes ∧
      ProverAsm.Statement.OutputWritten d outp bytes.length 0 ∧ BytesAt d buf bytes := by
    rcases h with ⟨_, h⟩ | ⟨h, _⟩ | h | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, ⟨h, _⟩, _⟩
    · exact h
    all_goals omega
  obtain ⟨bytes, hp, hw, hb⟩ := h0
  obtain ⟨t, he⟩ := execution_ok_of_proof hp
  have hc := valid_of_proof he hp
  exact ⟨t, bytes, he, hc, hb, hw, hp, hp.symm.trans (inputProof_eq_honestRun he hc)⟩

open NativeRustcX64 in
/-- **Success under the existing resources**: where the statement makes a proof that fits the
buffer, `prove`'s status is `OK` with those bytes in the buffer, or `ALLOC_FAILED`. -/
theorem proveOutcome_of_proof {x : ProverAsm.Statement.Input} {outp buf : BitVec 64} {cap : Nat}
    {d : DataMem} {s : Nat} (h : ProverAsm.Statement.ProveOutcome x outp buf cap d s)
    {bytes : Proof} (hp : x.proof = some bytes) (hcap : bytes.length ≤ cap) :
    (s = 0 ∧ ProverAsm.Statement.OutputWritten d outp bytes.length 0 ∧ BytesAt d buf bytes) ∨
      s = 4 := by
  obtain ⟨t, he⟩ := execution_ok_of_proof hp
  obtain ⟨_, _, hρ⟩ := valid_of_proof he hp
  rcases h with ⟨hs, b, hb, hw, hbuf⟩ | ⟨_, b, hb, hlt, _⟩ | h4 | ⟨_, hr, _⟩ | ⟨_, _, hu, _⟩ |
      ⟨_, _, _, hn, _⟩ | ⟨_, _, hF, _⟩
  · rw [hp, Option.some.injEq] at hb
    subst hb
    exact .inl ⟨hs, hw, hbuf⟩
  · rw [hp, Option.some.injEq] at hb
    subst hb
    omega
  · exact .inr h4
  · exact absurd hρ hr
  · obtain ⟨_, _, hu⟩ := hu
    rw [he] at hu
    cases hu
  · rw [hp] at hn
    cases hn
  · obtain ⟨_, _, ⟨_, _, hf, _⟩ | ⟨_, _, hu⟩⟩ := hF
    · rw [he] at hf
      cases hf
    · rw [he] at hu
      cases hu

open NativeRustcX64 in
/-- `Returns` keeps its run and weakens its postcondition. -/
theorem returns_mono [Host] {entry : Label} {stackSize unit : Nat} {own W : BitVec 64 → Prop}
    {buf : BitVec 64} {cap : Nat} {initState : MachineData} {retAddr : Int64}
    {post post' : MachineData → Prop}
    (h : ProverAsm.Statement.Returns entry stackSize unit own W buf cap initState retAddr post)
    (k : ∀ m, post m → post' m) :
    ProverAsm.Statement.Returns entry stackSize unit own W buf cap initState retAddr post' := by
  unfold ProverAsm.Statement.Returns at h ⊢
  refine NativeRustcX64.Eventually.mono h fun st hs ↦ ?_
  rcases hs with ⟨h1, h2, h3, h4, h5, h6⟩ | h7
  · exact .inl ⟨h1, h2, k _ h3, h4, h5, h6⟩
  · exact .inr h7

open NativeRustcX64 in
/-- **`prove`'s bytes through `ProveCorrect`**: on a valid input, `leanvm_prover_prove` stops at an
allocation failure or returns in a state where status `OK` means the buffer holds the run of the
honest script of the input's valid choice (`proveOutcome_ok`), and where the statement's proof fits
the buffer, the status is `OK` or `ALLOC_FAILED` (`proveOutcome_of_proof`). It does not give
`OK`: the run may fail to allocate, and the statement's prover may make no proof (a failed grind of
Keccak-f[1600]). `hP` is `ProverAsm.Statement.X64.ProveCorrectOn` at the entry state, applied to
everything but the input's validity and rate; its postcondition `post` gives `ProveOutcome` (`hpost`;
`ProveCorrectOn`'s also gives `LeftForNext`), its write set `W` is `StaticsMem M`. -/
theorem proveCorrect_bytes [Host] {stackSize : Nat}
    {x : ProverAsm.Statement.Input} {own W : BitVec 64 → Prop} {buf : BitVec 64} {cap : Nat}
    {initState : MachineData} {retAddr : Int64} {post : MachineData → Prop}
    (hP : ProverAsm.Statement.ValidInput x → x.rho < 2 ^ 32 →
      ProverAsm.Statement.Returns ProverAsm.Statement.proveLabel stackSize 1 own W buf cap initState
        retAddr post)
    (hpost : ∀ m, post m → ProverAsm.Statement.ProveOutcome x (reg initState .rsi) buf cap m.dmem
      (ProverAsm.Statement.status m))
    (hv : ProverAsm.Statement.ValidInput x) (hr : x.rho < 2 ^ 32) :
    ProverAsm.Statement.Returns ProverAsm.Statement.proveLabel stackSize 1 own W buf cap
      initState retAddr fun m ↦
        (ProverAsm.Statement.status m = 0 →
          ∃ (t : Execution x.prog) (bytes : Proof), x.execution = .ok t ∧ (choiceOf x t).Valid ∧
            BytesAt m.dmem buf bytes ∧ x.proof = some bytes ∧
            some bytes = Id.run (runModel (m := Id) keccakF1600 x.prog x.input
              (honestScriptOf (choiceOf x t)))) ∧
        ∀ bytes : Proof, x.proof = some bytes → bytes.length ≤ cap →
          ProverAsm.Statement.status m = 0 ∨ ProverAsm.Statement.status m = 4 := by
  refine returns_mono (hP hv hr) fun m hm' ↦
    have hm := hpost m hm'
    ⟨fun h0 ↦ ?_, fun bytes hp hcap ↦ ?_⟩
  · rw [h0] at hm
    obtain ⟨t, bytes, he, hc, hb, -, hp, heq⟩ := proveOutcome_ok hm
    exact ⟨t, bytes, he, hc, hb, hp, heq⟩
  · rcases proveOutcome_of_proof hm hp hcap with ⟨h0, -⟩ | h4
    · exact .inl h0
    · exact .inr h4

end

end ProverEnd
