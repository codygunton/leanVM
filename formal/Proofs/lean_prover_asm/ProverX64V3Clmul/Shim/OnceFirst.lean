module

public import ProverX64V3Clmul.Runtime.BodyOff
public import ProverX64V3Clmul.Shim.CpuProveCalls
public import ProverX64V3Clmul.Shim.ExecuteWith
public import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteExecuteOnce
public meta import ProverX64V3Clmul.Runtime.BodyOff
public meta import ProverX64V3Clmul.Runtime.BodyStep
public meta import Bridge.ProverX64V3Clmul.Code.Prove.CpuProve
public meta import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteExecuteWith
public meta import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteExecuteOnce
public meta import ProverX64V3Clmul.Shim.CpuProve
public meta import ProverX64V3Clmul.Shim.CpuProveCuts
public meta import ProverX64V3Clmul.Shim.ExecuteWithCuts
import all ProverX64V3Clmul.Shim.CpuProve
import ProverAsm.Heavy

/-!
# From `cpu::prove`'s entry to the first call of `execute_once`, with each state on the way (x86-64)

`cpu::prove` makes no call before that of `execute_with`, and `execute_with` makes none before that of `execute_once`. So each state on the way is at an instruction of one of these two functions, and none is inside a call.

- `with_called_on`: from `cpu::prove`'s entry to its call of `execute_with`, by steps from directives 0 to 22;
- `once_called_on`: from `execute_with`'s entry to its first call of `execute_once`, by steps from directives 0 to 18;
- `walks_on`: `walks_body` with no call as a step;
- `once_off`: `execute_once`'s first address is that of no instruction on the way.
-/

namespace ProverX64V3Clmul.DispKit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Model.End ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Statement
open ProverX64V3Clmul.Shim

public section

section
variable [Host] {k n : Nat}

/-- **The walks of a placed function that stay in its first `n` directives**, by machine steps from these alone: `walks_body` with no call as a step. -/
theorem walks_on {code : List Directive} {jt : List (Nat × Nat)} {cuts : List Nat} {A : Cut2} {out : List (SBool × Bool)} {C : Env → Prop} (h : bodyOk code n jt cuts A out = true)
    (hC : ∀ env, C env → ∀ c ∈ out, c.1.eval env ≠ c.2) (hp : Placed code k) : WalksAt (stepOn (InBody k n)) C code k jt cuts A := fun env lv st hc hw hwf hret hpc hm ↦ by
  unfold bodyOk at h
  split at h
  · next lv' lv₀ h' h₀ =>
    obtain rfl := Option.some.inj (h₀.symm.trans hw)
    have key : ∀ lf ∈ lv'.map (·.back code), lf ∈ lv₀ ∨ (∃ c ∈ lf.conds, c ∈ out) ∧ lf.stop.RetOk env k := fun lf hlf ↦ by
      have h1 := List.all_eq_true.1 h lf hlf
      rw [Bool.or_eq_true, Bool.and_eq_true] at h1
      refine h1.imp (fun h ↦ by simpa using h) fun ⟨h1, h2⟩ ↦ ⟨by simpa using h1, ?_⟩
      revert h2
      cases lf.stop <;> simp [Stop.RetOk]
    refine Eventually.monoR (run_body hp h' rfl hwf (fun lf hlf ↦ (key lf hlf).elim (hret lf) (·.2)) hpc hm) fun st' ⟨lf, hlf, hh⟩ ↦ (key lf hlf).elim (fun h ↦ ⟨lf, h, hh⟩) fun ⟨⟨c, h1, h2⟩, _⟩ ↦ ?_
    exact absurd (mem_of_allOf hh.2.1 h1) (hC env hc c h2)
  · cases h

end

/-- The condition on which `cpu::prove`'s entry goes to `InvalidRate`. -/
private def badRate : SBool × Bool := (.not (.cmp .ult .W64 (.bin .add .W64 (.var 9) (.lit 18446744073709551615)) (.lit 4)), true)

private theorem with_ok : bodyOk Prove.CpuProve.code 23 (jumpTable Prove.CpuProve.code) CpuProve.cuts CpuProve.entry [badRate] = true := by heavy_decide

private theorem once_ok : bodyOk Execute.ExecuteExecuteWith.code 19 (jumpTable Execute.ExecuteExecuteWith.code) ExecuteWith.cuts ExecuteWith.entry [] = true := by heavy_decide

private theorem off_prove : offOk Prove.CpuProve.code 23 Execute.ExecuteExecuteOnce.code 0 = true := by heavy_decide

private theorem off_with : offOk Execute.ExecuteExecuteWith.code 19 Execute.ExecuteExecuteOnce.code 0 = true := by heavy_decide

private theorem off_both : offOk Prove.CpuProve.code 23 Execute.ExecuteExecuteWith.code 0 = true := by heavy_decide

private theorem first_ok : siteOk Prove.CpuProve.code 0 = true ∧ siteOk Execute.ExecuteExecuteWith.code 0 = true := ⟨by heavy_decide, by heavy_decide⟩

variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {m0 : MachineData} {PR : ProgramRepr} {x : Input} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {k : Nat}

/-- **From `cpu::prove`'s entry to its call of `execute_with`** each step is from one of its directives 0 to 22, for a rate in `1..=4`. The premises are those of `with_called`. -/
theorem with_called_on (hp : Placed Prove.CpuProve.code k) (hS : CpuProve.frameSize ≤ S) (hρ : 1 ≤ (reg m0 .r9).toNat ∧ (reg m0 .r9).toNat ≤ 4)
    (hpre : CpuProvePreGot PR rt S σ0 x program bl (reg m0 .r9).toNat m0) : Eventually (stepOn (InBody k 23)) (CpuProve.AtWith k m0) ⟨m0, Host.addrOf k⟩ := by
  have hw : WalksAt (stepOn (InBody k 23)) (fun env ↦ env.vars 9 = reg m0 .r9) Prove.CpuProve.code k (jumpTable Prove.CpuProve.code) CpuProve.cuts CpuProve.entry := by
    refine walks_on with_ok (fun env hc c h ↦ ?_) hp
    obtain rfl := List.mem_singleton.1 h
    show SBool.eval env (.not _) ≠ true
    rw [SBool.eval, CpuProve.rate_spec, hc, decide_eq_true hρ]
    decide
  have h9 : (CpuProve.entry.envAt k (CpuProve.g0 m0) m0).vars 9 = reg m0 .r9 := CpuProve.g0_reg .r9
  refine At2.walkAt hw ((CpuProve.entry_at (k := k) hpre hS).toRel (rel := rtRel σ0.own)) h9 CpuProve.wEntry ⟨trivial, rfl, trivial⟩ ⟨?_, ?_, trivial⟩
  · intro st' ⟨_, hc, _⟩
    have hc1 : (SBool.not _).eval (CpuProve.entry.envAt k (CpuProve.g0 m0) m0) = true := hc.1
    have hs := CpuProve.rate_spec (env := CpuProve.entry.envAt k (CpuProve.g0 m0) m0)
    rw [h9] at hs
    simp only [SBool.eval, Bool.not_eq_true'] at hc1
    exact absurd hρ (of_decide_eq_false (hs.symm.trans hc1))
  · intro st1 ⟨hm, _, hpc⟩
    exact .done _ ⟨hm, hpc⟩

/-- **From `execute_with`'s entry to its first call of `execute_once`** each step is from one of its directives 0 to 18. The premises are those of `once_called`. -/
theorem once_called_on {V : ExecVocab} {Z : BitVec 64 → Prop} {σz : RtState} {mz : MachineData} {H0 : BitVec 64 → Prop} (hp : Placed Execute.ExecuteExecuteWith.code k) (hS : ExecuteWith.frameSize ≤ S)
    (H : ExecuteWith.In V Z σz mz PR rt S σ0 H0 x program bl m0) : Eventually (stepOn (InBody k 19)) (ExecuteWith.AtFirstOnce k m0) ⟨m0, Host.addrOf k⟩ := by
  refine At2.walkW (walks_on once_ok (fun _ _ _ h ↦ absurd h List.not_mem_nil) hp) (ExecuteWith.entry_at (k := k) H hS) ExecuteWith.wEntry ⟨rfl, trivial⟩ ⟨?_, trivial⟩
  rintro st1 ⟨hm, -, hpc⟩
  exact .done _ ⟨hm, hpc⟩

/-- **`execute_once`'s first address** is that of no instruction on the way. -/
theorem once_off {kp kw kn : Nat} (hp : Placed Prove.CpuProve.code kp) (hw : Placed Execute.ExecuteExecuteWith.code kw) (hn : Placed Execute.ExecuteExecuteOnce.code kn) :
    ¬ InBody kp 23 (Kraken.label! executeOnceLabel) ∧ ¬ InBody kw 19 (Kraken.label! executeOnceLabel) := by
  rw [show Kraken.label! executeOnceLabel = Host.addrOf kn from hn.label (j := 0) rfl]
  exact ⟨off_first off_prove hp hn, off_first off_with hw hn⟩

/-- The two calls are at other addresses than the functions that make them. -/
theorem calls_ne {kp kw kn : Nat} (hp : Placed Prove.CpuProve.code kp) (hw : Placed Execute.ExecuteExecuteWith.code kw) (hn : Placed Execute.ExecuteExecuteOnce.code kn) :
    Host.addrOf kp ≠ Host.addrOf kw ∧ Host.addrOf kw ≠ Kraken.label! executeOnceLabel :=
  ⟨fun e ↦ off_first off_both hp hw (e ▸ first_in first_ok.1 hp (by decide)), fun e ↦ (once_off hp hw hn).2 (e ▸ first_in first_ok.2 hw (by decide))⟩

end

end ProverX64V3Clmul.DispKit

#guard_axioms ProverX64V3Clmul.DispKit.with_called_on
#guard_axioms ProverX64V3Clmul.DispKit.once_called_on
#guard_axioms ProverX64V3Clmul.DispKit.once_off
