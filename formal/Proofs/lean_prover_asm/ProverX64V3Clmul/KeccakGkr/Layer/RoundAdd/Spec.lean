module

public import ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd.Tail

/-!
# `Round::add` meets its contract (x86-64)

**`add_specIn`**: placed in the program, `Round::add` meets `AddSpecR` under every step relation that takes the confined
steps, from `memset`'s contract there. **`add_spec`**: the plain contract `AddSpec` from `MemsetSpec`, on the
machine's own steps.
-/

namespace ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.KeccakGkr.RoundAdd
open ProverX64V3Clmul.KeccakGkr.FoldGroup (Lift MemsetR)

public section
variable [Host] {k S : Nat}

omit [Host] in
theorem add_at0 : ProverX64V3Clmul.KeccakGkr.RoundAdd.code[0]? = some (.label roundAddLabel) := by decide +kernel

/-- **`Round::add`'s contract in a confined run.** -/
theorem add_specIn (hp : Placed code k) : AddSpecIn S := by
  intro tr Rd Wr hl hset A F tb a c t sums eq m0 ⟨hP, h1, h2, h3, h4⟩
  have P := AP.of hP h1 h2 h3 h4
  rw [show Kraken.label! roundAddLabel = Host.addrOf (k + 0) from hp.label add_at0]
  refine stepEn hp hl P fun st1 e1 ↦ stepSr hp hl hset P e1 fun st2 e2 ↦ stepBc hp hl P e2 fun st3 e3 ↦ ?_
  exact runs_loop hp hl P (fun st' acc' h ↦ stepCb hp hl P h fun st4 h4 ↦ stepMl hp hl P h4) 25 0 _ st3 rfl
    ⟨e3.pc, e3.base, by decide, e3.rax, e3.rcx, e3.r12, .zero e3.zero⟩

/-- **`Round::add`'s contract.** -/
theorem add_spec {rt : Runtime} (hp : Placed code k) (hset : MemsetSpec rt S) : AddSpec rt S := fun A F tb a c t sums eq m0 ⟨hP, hd⟩ ↦ by
  have hw : ∀ q, (X64.Conf.fix rt).Wr q → ∀ b, ¬ rt.Fixes q b := fun _ h ↦ h
  have h := add_specIn hp (X64.Conf.fix rt).tr (fun _ ↦ True) (X64.Conf.fix rt).Wr (Lift.fix hw) (.of_spec hset hw) A F tb a c t sums eq m0
    ⟨hP, fun _ _ _ _ ↦ trivial, fun q hq b hb ↦ (hd q b hb).2 (.inl hq), fun q hq ↦ ⟨trivial, fun b hb ↦ (hd q b hb).2 (.inr hq)⟩, fun _ _ ↦ trivial⟩
  exact (X64.Conf.fix_run h fun p b hb ↦ ⟨(hd p b hb).1, id⟩).mono fun _ h ↦ h.1

end

#guard_axioms ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd.add_specIn
#guard_axioms ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd.add_spec

end ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd
