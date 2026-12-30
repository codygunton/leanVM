module

public import ProverAsm.Runtime.X64.OnceCall
public import ProverX64V3Clmul.Runtime.SetupStopIn
import ProverAsm.Heavy

/-!
# `Once::call`, with what follows its closure's return and its own

`OnceCallStateSpec` relates the memory at the closure's return to the memory at `Once::call`'s. What the walk of the closure knew at its return is lost there. `OnceCallContSpec` takes `Once::call` with what follows its return, and the closure's walk may use
that from its own return on. `onceCallCont_spec` proves it from the pinned code.
-/

namespace ProverAsm.Runtime

open NativeRustcX64

/-- **`Once::call` with what follows it**, for any set `E` of ends. From the entry the run comes to `E`, if it does so from each return where the closure had run before (`done`), and from the closure's entry. There `back` says what the walk
of the closure may use: from the closure's return at `u` the run comes to ANY `E'` to which it comes from the return of `Once::call`. So the walk of the closure can go on past its own return, with what it knows by then. -/
@[expose] public def OnceCallContSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ (E : MachineState → Prop) (σ : RtState) (f : Int64) (m : MachineData), OncePre rt S σ f m →
    (∀ v, v.pc = retOf m → rspOf v.data = rspOf m + 8#64 → OnceStatePost rt S σ (fun _ _ _ ↦ False) m v.data → Eventually (step1 Host.exe) E v) →
    (∀ m1, OnceStateCallback rt S σ m m1 →
      (∀ u : MachineState, u.pc = retOf m1 → rspOf u.data = rspOf m1 + 8#64 → (∃ w, OnceStateReturn σ w m m1 u.data) → ∀ E' : MachineState → Prop,
        (∀ v, v.pc = retOf m → rspOf v.data = rspOf m + 8#64 → OnceStatePost rt S σ (fun _ a c ↦ a = m1 ∧ c = u.data) m v.data → Eventually (step1 Host.exe) E' v) → Eventually (step1 Host.exe) E' u) →
      Eventually (step1 Host.exe) E ⟨m1, f⟩) →
    Eventually (step1 Host.exe) E ⟨m, Kraken.label! onceCallLabel⟩

namespace OnceWalk

open NativeRustcX64.Sym ProverX64V3Clmul.Isa

/-- **`Once::call` meets `OnceCallContSpec`** on a host that places its pinned code. -/
public theorem onceCallCont_spec [Host] {rt : Runtime} {S k : Nat} (hp : NativeRustcX64.Placed OnceCall.code k) : OnceCallContSpec rt S := by
  intro E σ f m hpre done hcl
  rcases hpre.2.2.2.1 with h3 | h0
  · refine Eventually.bind (entry3_reaches hp hpre h3) fun t ht ↦ ?_
    obtain ⟨hmt, -, hpc, hra⟩ := ht
    have hs : t = ⟨t.data, f⟩ := by rw [← hpc.trans (Int64.ofBitVec_toBitVec f)]
    rw [hs]
    exact hcl t.data (callback hpre h3 hmt) fun u hupc hursp ⟨w, hret⟩ E' hv ↦
      (return_run (Q := fun _ b c ↦ b = t.data ∧ c = u.data) hp hpre h3 hmt (hupc.trans hra) hursp hret ⟨rfl, rfl⟩).bind fun v h ↦ hv v h.1 h.2.1 h.2.2
  · exact (zero_run (Q := fun _ _ _ ↦ False) hp hpre h0).bind fun v h ↦ done v h.1 h.2.1 h.2.2

end OnceWalk

end ProverAsm.Runtime

#guard_axioms ProverAsm.Runtime.OnceWalk.onceCallCont_spec
