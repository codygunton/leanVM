module

public import ProverX64V3Clmul.Runtime.BodyOff
public import Bridge.ProverX64V3Clmul.Code.Prove.CpuProve
public import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution
public import Bridge.ProverX64V3Clmul.Code.Prove.LeanvmProverProve
import ProverAsm.Heavy

/-!
# The exits of the way to 23, 69 and 118 are not on it (x86-64)

`cpu::prove` is placed at `kp` and `prove_execution` at `ke`; `a` is the return address of `cpu::prove`'s call, at no instruction of the three stretches (`RetOff`). For the call that Prove makes `a` is directive 75 of Prove, and `retOff_prove` gives this. The three stretches in their functions' own instructions, with the exits that the text of the publication lists for each:

- `clear23`: the first 23 directives of `cpu::prove`; exits: `a` and directive 23;
- `clear69`: the first 67 directives of `cpu::prove` and the first 69 of `prove_execution`; exits: directive 69 of `prove_execution`, `a`, and directive 67 of `cpu::prove`, where `prove_execution` returns to;
- `clear118`: the first 112 directives of `prove_execution`; exits: its directives 118 and 112, `a`, and directive 67 of `cpu::prove`.

`stops23`, `stops69`, `stops118`: nor is a stop entry, by the premise `LabelsAlone stopLabels` on the loaded program.
-/

namespace ProverX64V3Clmul.DispKit

open NativeRustcX64

/-- **The address `a` is that of no instruction of `cpu::prove` before 67 and of none of `prove_execution` before 112.** -/
@[expose] public def RetOff [Host] (kp ke : Nat) (a : Int64) : Prop := ¬ InBody kp 67 a ∧ ¬ InBody ke 112 a

public section

private theorem prove_ret : offOk Prove.CpuProve.code 67 Prove.LeanvmProverProve.code 75 = true := by heavy_decide

private theorem exec_ret : offOk Prove.CpuProveExecution.code 112 Prove.LeanvmProverProve.code 75 = true := by heavy_decide

private theorem two_apart : apart Prove.CpuProve.code Prove.CpuProveExecution.code = true := by heavy_decide

private theorem prove_69 : offOk Prove.CpuProve.code 67 Prove.CpuProveExecution.code 69 = true := offOk_mk two_apart (by heavy_decide) (by heavy_decide)

private theorem exec_67 : offOk Prove.CpuProveExecution.code 112 Prove.CpuProve.code 67 = true := offOk_mk (apart_comm two_apart) (by heavy_decide) (by heavy_decide)

private theorem no_stops : noStops Prove.CpuProve.code = true ∧ noStops Prove.CpuProveExecution.code = true := ⟨by heavy_decide, by heavy_decide⟩

/-- The first directives of a longer stretch. -/
theorem InBody.mono [Host] {k n m : Nat} {a : Int64} (h : InBody k n a) (hn : n ≤ m) : InBody k m a := h.imp fun _ h ↦ ⟨by omega, h.2⟩

private theorem le_of_off {F G : List Directive} {n i : Nat} (h : offOk F n G i = true) : n ≤ F.length := by
  simp only [offOk, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.2

/-- **The return address of the call of `cpu::prove` that Prove makes.** -/
theorem retOff_prove [Host] {k kp ke : Nat} (hp : Placed Prove.CpuProve.code kp) (he : Placed Prove.CpuProveExecution.code ke) (hk : Placed Prove.LeanvmProverProve.code k) : RetOff kp ke (Host.addrOf (k + 75)) :=
  ⟨off_site prove_ret hp hk, off_site exec_ret he hk⟩

variable [Host] {kp ke : Nat} {a : Int64}

theorem clear23 (ha : RetOff kp ke a) : ∀ q ∈ [a, Host.addrOf (kp + 23)], ¬ InBody kp 23 q := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨fun h ↦ ha.1 (h.mono (by decide)), not_inBody (Nat.le_refl _)⟩

variable (hp : Placed Prove.CpuProve.code kp) (he : Placed Prove.CpuProveExecution.code ke)
include hp he

theorem clear69 (ha : RetOff kp ke a) : ∀ q ∈ [Host.addrOf (ke + 69), a, Host.addrOf (kp + 67)], ¬ (InBody kp 67 q ∨ InBody ke 69 q) := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, not_or]
  exact ⟨⟨off_site prove_69 hp he, not_inBody (Nat.le_refl _)⟩, ⟨ha.1, fun h ↦ ha.2 (h.mono (by decide))⟩, not_inBody (Nat.le_refl _), fun h ↦ off_site exec_67 he hp (h.mono (by decide))⟩

theorem clear118 (ha : RetOff kp ke a) : ∀ q ∈ [Host.addrOf (ke + 118), Host.addrOf (ke + 112), a, Host.addrOf (kp + 67)], ¬ InBody ke 112 q := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨not_inBody (by decide), not_inBody (Nat.le_refl _), ha.2, off_site exec_67 he hp⟩

omit he

theorem stops23 (hs : LabelsAlone stopLabels) (q : Int64) (h : InBody kp 23 q) : ∀ l ∈ stopLabels, q ≠ Kraken.label! l :=
  off_stops hs no_stops.1 (le_of_off prove_ret) hp (h.mono (by decide))

include he

theorem stops69 (hs : LabelsAlone stopLabels) (q : Int64) (h : InBody kp 67 q ∨ InBody ke 69 q) : ∀ l ∈ stopLabels, q ≠ Kraken.label! l :=
  h.elim (off_stops hs no_stops.1 (le_of_off prove_ret) hp) fun h ↦ off_stops hs no_stops.2 (le_of_off exec_ret) he (h.mono (by decide))

omit hp

theorem stops118 (hs : LabelsAlone stopLabels) (q : Int64) (h : InBody ke 112 q) : ∀ l ∈ stopLabels, q ≠ Kraken.label! l :=
  off_stops hs no_stops.2 (le_of_off exec_ret) he h

end

end ProverX64V3Clmul.DispKit

#guard_axioms ProverX64V3Clmul.DispKit.retOff_prove
#guard_axioms ProverX64V3Clmul.DispKit.clear69
#guard_axioms ProverX64V3Clmul.DispKit.clear118
#guard_axioms ProverX64V3Clmul.DispKit.stops69
