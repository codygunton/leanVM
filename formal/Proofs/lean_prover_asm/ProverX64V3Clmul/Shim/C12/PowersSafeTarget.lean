import ProverX64V3Clmul.Shim.C12.PowersSafe
import ProverAsm.Heavy

/-!
# C12.12: the statement and the theorem that proves it

`Deployment.C12.Target.powersClaimsSafe` is the statement that `powersClaimsSafeAt_holds` proves; it is `ProverFVDraft.Runtime.powersClaimsSafeAt` by definition (`powersClaimsSafe_eq`).
-/

namespace Deployment.C12.Target
open Kraken.X64 NativeRustcX64 ProverAsm.Runtime
open ProverX64V3Clmul.Pool.GPowers (gWord GPowersR)

/-- C12.12 · The claims of a `g_powers` dispatch are safe on each schedule, and at their end each word `j < n` of the buffer is `gWord j`.

**Premises.** The trampoline is placed at `k`, as `Safe` runs its code; the stack has at least its frame, 40 bytes; `WORKER_ID`'s word is apart from the buffer and from what the trampoline reads. For each stack view the site gives
`drain`'s entry (`EntryAt`), the pool's bytes (`BarFix`) and the job's bytes (`JobOk`).

**Not said:** `D.SlotsOk`. Nothing here constrains `slot`, and for `WORKER_ID`'s word as a slot it fails (`powersClaimsSafe_slots`). The site has to give it. -/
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

theorem powersClaimsSafe_eq [Host] : Deployment.C12.Target.powersClaimsSafe = ProverFVDraft.Runtime.powersClaimsSafeAt := rfl

theorem powersClaimsSafe_holds [Host] (k : Nat) (rt : Runtime) (S T off n cap : Nat) (σ : RtState)
    (lines : Nat → BitVec 64 × Nat) (tbs : Nat → BitVec 64) (m : MachineData)
    (cell data vt e v base : BitVec 64) (slot priv : BitVec 64 → Prop) :
    Deployment.C12.Target.powersClaimsSafe k rt S T off n cap σ lines tbs m cell data vt e v base slot priv :=
  ProverFVDraft.Runtime.powersClaimsSafeAt_holds k rt S T off n cap σ lines tbs m cell data vt e v base slot priv

#guard_axioms powersClaimsSafe_eq
#guard_axioms powersClaimsSafe_holds

end Deployment.C12.Target
