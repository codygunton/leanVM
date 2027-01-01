module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.ValueInl
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.ValueCut
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.ValueAllocStep
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.ValueXor
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.Compose

/-!
# `Witness::prove` from the `AtInstance` stored to the value (x86-64)

- `value_1406_1529`: the value's dispatch from its head, by either path;
- `ValueH`: what the stretch needs of the host and of its callees; `value_1239_1590`: the stretch `Value1590Stmt`.

`Runtime/Witness/Joint/KeccakStretch.lean` shows `ValueH` for a call with two threads. **The conditions are not shown together**: it does not show `Entry` of that call.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region)

@[expose] public section

/-- **What the stretch `1239 → 1590` needs**: the trampoline in the host; the dispatching thread's `WORKER_ID` found by its `tls_index`; the
pool's `drain`, with room for the claim's call of `__tls_get_addr`; `posix_memalign`. -/
def ValueH [Host] (c : Call) : Prop :=
  (∃ kT, Placed OpenAtInstanceClosure1.code kT) ∧ WorkerIdx c ∧
    (∃ Sd, DrainSpecMachine c.rt Sd c.X.cell c.X.off ∧ c.rt.budget + 80 ≤ Sd ∧ Sd + drainFrame + 8 ≤ c.S) ∧
    PosixMemalignSpec c.rt c.S

end

public section

variable [Host] {k : Nat} {c : Call} {g : Nat → BitVec 64}

/-- **The value's dispatch** (`c1406` to `c1529`), by either path. -/
theorem value_1406_1529 (hp : Placed WitnessProve.code k) (he : Entry c) (hH : ValueH c) {st : MachineState}
    (hA : At2 k c.m0 2008 (Out c) NoH c1406 (P1394 c) g st (rtRel (RelC c))) :
    Eventually (step1 Host.exe) (At2 k c.m0 2008 (Out c) NoH c1529 (P1529 c) g · (rtRel (RelC c))) st := by
  obtain ⟨⟨kT, hpT⟩, hI, ⟨Sd, hd, hS, hSd⟩, -⟩ := hH
  obtain ⟨⟨lines, σc, hr⟩, -, -⟩ := id hA.p.1.run
  have hk := (valueHeadK he hA hr).kit he (valueVt_kit he)
  refine ((ProverX64V3Clmul.DispKit.head_step kitH3 hp hk).bind fun s1 h1 ↦ h1.elim
    (fun h ↦ (ValueInl.value_inl ⟨he, hI, hA, hr⟩ hp h).mono fun s E ↦ ⟨lines, σc, E⟩) fun h ↦
      value_pool hp he hI hA hr h.T2 hSd hS hpT hd h).mono fun st' ⟨lines', σ', E⟩ ↦ E.cut he hA hr

/-- **From the `AtInstance` stored to the value** (`1239 → 1590`). -/
theorem value_1239_1590 : Value1590Stmt ValueH := fun hp he hH hA ↦ by
  refine (to1272 hp he hA).bind fun _ h ↦ h.elim (fun h ↦ .done _ (.inl h)) fun ⟨_, h⟩ ↦ ?_
  refine (c1272T_walk hp he hH.2.2.2 (c1272T_step he h)).bind fun _ h ↦ h.elim (fun h ↦ .done _ (.inl h)) fun ⟨_, h⟩ ↦ ?_
  refine (zero_steps hp he h).bind fun _ h ↦ h.elim (fun h ↦ .done _ (.inl h)) fun ⟨_, h⟩ ↦ ?_
  exact (c1394_step hp he h).bind fun _ h ↦ (value_1406_1529 hp he hH h).bind fun _ h ↦ (xor_steps hp he h).mono fun _ h ↦ .inr h

end

#guard_axioms value_1239_1590

end ProverX64V3Clmul.KeccakGkr.Prove
