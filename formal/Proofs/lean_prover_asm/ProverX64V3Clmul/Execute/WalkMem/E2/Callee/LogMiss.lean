module

public import ProverX64V3Clmul.Execute.WalkMem.E2.Callee.Bridge
public import ProverAsm.Heavy

/-!
# `GPow::log_miss` as a call on the `Mem` (x86-64)

`memLogMiss_spec`: `GPow::log_miss`'s contract (`Hints.LogMissSpec`) on the `Mem`'s g-power table
gives `MemLogMissSpec`, with `logMissFrame` bytes more of stack.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E2.Callee

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Hints
open ProverAsm.Model.Execute (Mem)
open ProverAsm.Model.Hints (GPow)

public section

/-- **`GPow::log_miss` keeps the table sound.** -/
theorem _root_.ProverAsm.Model.Hints.GPow.Inv.logMiss {t : GPow} (ht : t.Inv) (y : LeanVM.Parameters.K) {bound : Nat}
    (hb : bound ≤ ProverAsm.Model.Hints.maxIndex) : (t.logMiss y bound).2.Inv := by
  rw [GPow.logMiss.eq_1]
  have hf := ht.findBelow y hb
  generalize t.findBelow y bound = r at hf ⊢
  cases r with
  | none =>
    -- `rw`, so that the kernel compares no unfolded `note` with `Option.elim`.
    rw [Option.elim_none]
    exact ht
  | some k =>
    obtain ⟨hk, -⟩ := (hf k).mp rfl
    rw [Option.elim_some]
    exact (ht.note (k := k) (by omega)).1

variable [Host] {rt : Runtime} {S : Nat}

/-- **`GPow::log_miss` as a call on the `Mem`.** -/
theorem memLogMiss_spec (hlm : LogMissSpec rt S) : MemLogMissSpec rt (S + logMissFrame) := by
  intro σ hm x tb ma m ⟨P, hdi, hdx⟩
  refine ((hlm σ hm.gh x.g tb).orStop m (P.logMissPre hdi hdx)).mono fun st hs ↦
    hs.imp_left fun ⟨h1, h2, hQ⟩ ↦ ⟨h1, h2, ?_⟩
  obtain ⟨σ', h', tb', hP, htab, hstep, hoff, hopt⟩ := hQ
  rw [hdi] at hP hoff
  have hown := own_of_rt hP.2.1 hP.2.2.1 (tableMem_not_own htab hP.2.1.2.2.1)
  exact MemCallPost.of_gpow P (GPowStep.of_post (Wo := fun _ ↦ False) hP (fun _ h ↦ .inr h)
    (P.held.full.inv.logMiss _ hdx) htab hstep hoff hown) (fun _ h ↦ h.elim) hopt

#guard_axioms memLogMiss_spec

end

end ProverX64V3Clmul.Execute.WalkMem.E2.Callee
