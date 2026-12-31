import ProverX64V3Clmul.Shim.C12.PowersSafe
import ProverAsm.Heavy

/-!
# C12.12: the claims of `g_powers`' job are safe

`powersClaimsSafe` is the corrected text. It is `ProverFVDraft.Runtime.powersClaimsSafeAt` by definition (`powersClaimsSafe_eq`), so the landed theorem proves it (`powersClaimsSafe_holds`).
-/

namespace Deployment.C12.Target

section

open Kraken.X64 NativeRustcX64 ProverAsm.Runtime
open ProverX64V3Clmul.Pool.GPowers (gWord GPowersR)

/-- **C12.12: the claims of `g_powers`' published job are safe on all schedules of the workers, and at the end the buffer holds the powers `gWord`.** The words are fixed by the model, not by the scheduler. The job allocates nothing and has no stop.

A corrected text. Approved on 31 December 2026 by the project's coordinator, on delegation from Cody Gunton.

**Reason.** The first text puts no condition on `slot` and `priv`, and concludes that the slots are right. With the job's own counter `WORKER_ID` as a slot that is false (`powersClaimsSafe_slots`). It also does not place the job's code.

**Weaker**: the job's trampoline is placed at `k` and has `40` bytes of stack; the word of `WORKER_ID` is apart from the job's bytes; and for each stack view the facts of the entry of `drain` (`EntryAt`), of the pool's bytes (`BarFix`) and of the job's bytes (`JobOk`) are premises.
The real call has them. That the slots are right (`SlotsOk`) is no longer concluded: it is a fact of the site.

**Stronger**: nothing. -/
def powersClaimsSafe [Host] (k : Nat) (rt : Runtime) (S T off n cap : Nat) (σ : RtState)
    (lines : Nat → BitVec 64 × Nat) (tbs : Nat → BitVec 64) (m : MachineData)
    (cell data vt e v base : BitVec 64) (slot priv : BitVec 64 → Prop) : Prop :=
  let job := gPowersJob data vt n
  NativeRustcX64.Placed ProverX64V3Clmul.Pool.Closure0Closure0.code k → 40 ≤ S →
  0 < T → 0 < n → 8 * n ≤ cap → (base, cap) ∈ σ.live →
  JobAt (reg m .rdi) job m.dmem → GPowersInv data e v base n m.dmem →
  WorkerIdsOk S T tbs off cell σ lines m →
  (∀ i < 8, ¬ InRange base (8 * n) (cell + BitVec.ofNat 64 i) ∧ ¬ GPowersR data e v (cell + BitVec.ofNat 64 i)) →
  ∀ stk mem, ProverAsm.Runtime.Placed S T stk σ m mem →
    let D : Disp := ⟨rt, S, T, tbs, off, job, cell, σ, lines, 0, m, stk, mem,
      fun w ↦ tbs w + addrOf workerIdDtpoffLabel,
      WorkerIdsOk S T tbs off cell σ lines m, slot, priv, fun _ ↦ False⟩
    EntryAt D → BarFix D → JobOk D (GPowersJ data e v base n) (fun _ ↦ GPowersR data e v) (gPowersW base n) →
    ∃ (X : Type) (I : X → Conf → Prop) (fp : X → Conf → Nat → Foot),
      Safe D (fun γ d ↦ RtAt rt γ.rt d ∧ (base, cap) ∈ γ.rt.live ∧
        ∀ j < n, WordAt d (base + BitVec.ofNat 64 (8 * j)) 8 (gWord j).toNat) I fp

theorem powersClaimsSafe_eq : @Deployment.C12.Target.powersClaimsSafe = @ProverFVDraft.Runtime.powersClaimsSafeAt := rfl

theorem powersClaimsSafe_holds [Host] (k : Nat) (rt : Runtime) (S T off n cap : Nat) (σ : RtState)
    (lines : Nat → BitVec 64 × Nat) (tbs : Nat → BitVec 64) (m : MachineData)
    (cell data vt e v base : BitVec 64) (slot priv : BitVec 64 → Prop) :
    Deployment.C12.Target.powersClaimsSafe k rt S T off n cap σ lines tbs m cell data vt e v base slot priv :=
  ProverFVDraft.Runtime.powersClaimsSafeAt_holds k rt S T off n cap σ lines tbs m cell data vt e v base slot priv

end

#guard_axioms powersClaimsSafe_eq
#guard_axioms powersClaimsSafe_holds

end Deployment.C12.Target
