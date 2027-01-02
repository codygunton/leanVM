import ProverX64V3Clmul.Runtime.Threads.Lift

/-!
# A thread's buffer at its first moment (threads, a thread's start)

No step but a spawn makes a thread, and `Step.spawn` gives the new thread an empty buffer; a flush makes no thread.
So at a thread's first moment (none at `k`, a thread at `k + 1`) its buffer is empty (`buf_new`). Shared by the
start's record facts (`Start/OnceMem.lean`, `Start/OnceTrace.lean`) and the pool invariant's start slot
(`Inv/ClassifyStart.lean`).
-/

namespace ProverAsm.Threads.Start

section
variable {Lx Mx Bx Gx : Type} {A : Arch Lx Mx Bx Gx}

/-- **A thread that a step makes has an empty buffer**: no step but a spawn makes a thread, and the spawn gives it an
empty buffer (`Step.spawn`). -/
theorem step_new {j i : Nat} {S S' : Sys Lx Mx Bx Gx} (h : Step A j S S') (h0 : S.thr i = none) {t : Thr Lx}
    (h1 : S'.thr i = some t) : S'.buf i = [] := by
  cases h <;> simp only [Sys.set] at h1 ⊢ <;> (try split at h1) <;> (try split at h1) <;> simp_all

/-- **A thread's buffer is empty at its first moment**: none at `k`, a thread at `k + 1`. -/
theorem buf_new (r : Run A) {i k : Nat} (h0 : (r.s k).thr i = none) {t : Thr Lx}
    (h1 : (r.s (k + 1)).thr i = some t) : (r.s (k + 1)).buf i = [] := by
  rcases r.next k with h | h | ⟨-, -, h⟩
  · exact step_new h h0 h1
  · rw [Lift.flush_thr h, h0] at h1
    cases h1
  · rw [h, h0] at h1
    cases h1

end

end ProverAsm.Threads.Start
