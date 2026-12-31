module

public import Bridge.ProverAsm.Statement.Runtime
public import ProverAsm.Runtime.GPowersSite
public import ProverAsm.Runtime.Placed
public import ProverX64V3Clmul.Pool.GPowers.Model
public import ProverX64V3Clmul.Pool.GPowers.Trampoline

/-!
# C12.12: `g_powers`'s claims are safe on the machine, the statement

`powersClaimsSafe` is the target text. Its conclusion `D.SlotsOk` does not follow from its hypotheses, which say nothing of
`slot` and `priv` (`powersClaimsSafe_slots`), and its `Safe` needs the trampoline's code at the job's entry, which no
hypothesis places.

`powersClaimsSafeAt` is the recommended form: the trampoline placed at `k` with a stack of at least its frame (`40 ≤ S`),
`WORKER_ID`'s word apart from the job's bytes, and for each legal stack view the facts of `drain`'s entry
(`EntryAt`), the pool's bytes (`BarFix`) and the job's bytes (`JobOk`) that `ClaimRunIn.dispatch` and
`gPowers_dispatch` take from the site. The slots' facts (`DispatchAt.slots`) are the site's, as in `gPowers_dispatch`.
-/

namespace ProverFVDraft.Runtime

open Kraken.X64 NativeRustcX64 ProverAsm.Runtime
open ProverX64V3Clmul.Pool.GPowers (gWord GPowersR)

@[expose] public section

/-- C12.12 · Concrete instance for the published g_powers job, whose actual closure
and capacity are read by GPowersInv. Every legal stack view needs a Safe certificate
on all schedules. The result is gWord, not bytes chosen by the scheduler. This job
allocates nothing within the claim; no process stop is admitted for it. The destination
belongs to a live allocation, the worker slot and private regions originate at the
site, and the input environment survives the claims. Sources: Runtime/Machine.lean,
Runtime/GPowersSite.lean, Pool/GPowers/{Model,Trampoline}.lean.
Conditional machinery: ProverAsm.Runtime.CodeSteps.safe (Runtime/Realize.lean) and
ProverAsm.Runtime.OnceJob.safe (Runtime/OnceJob.lean, eb503720c4). Open: all other
selected site instances, full live identity through allocation/free/reuse, fence cuts,
real-thread reduction and correspondence of physical stacks to abstract views. No D21 widening.
-/
def powersClaimsSafe [Host] (rt : Runtime) (S T off n cap : Nat) (σ : RtState)
    (lines : Nat → BitVec 64 × Nat) (tbs : Nat → BitVec 64) (m : MachineData)
    (cell data vt e v base : BitVec 64) (slot priv : BitVec 64 → Prop) : Prop :=
  let job := gPowersJob data vt n
  0 < T → 0 < n → 8 * n ≤ cap → (base, cap) ∈ σ.live →
  JobAt (reg m .rdi) job m.dmem → GPowersInv data e v base n m.dmem →
  WorkerIdsOk S T tbs off cell σ lines m →
  ∀ stk mem, ProverAsm.Runtime.Placed S T stk σ m mem →
    let D : Disp := ⟨rt, S, T, tbs, off, job, cell, σ, lines, 0, m, stk, mem,
      fun w ↦ tbs w + addrOf workerIdDtpoffLabel,
      WorkerIdsOk S T tbs off cell σ lines m, slot, priv, fun _ ↦ False⟩
    D.SlotsOk ∧ ∃ (X : Type) (I : X → Conf → Prop) (fp : X → Conf → Nat → Foot),
      Safe D (fun γ d ↦ RtAt rt γ.rt d ∧ (base, cap) ∈ γ.rt.live ∧
        ∀ j < n, WordAt d (base + BitVec.ofNat 64 (8 * j)) 8 (gWord j).toNat) I fp

/-- C12.12, recommended form of `powersClaimsSafe`: its hypotheses, and the trampoline placed at `k` with a stack of
`S ≥ 40` bytes, `WORKER_ID`'s word apart from the buffer and from what the trampoline reads (`GPowersR`), and for the
stack view the facts of `drain`'s entry (`EntryAt`), the pool's bytes (`BarFix`) and the job's bytes (`JobOk`), as
`gPowers_dispatch` takes them from the site. The conclusion is the target's `Safe`; the target's `D.SlotsOk`
concerns only the site's `slot` and `priv` (`DispatchAt.slots`). -/
def powersClaimsSafeAt [Host] (k : Nat) (rt : Runtime) (S T off n cap : Nat) (σ : RtState)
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

end

end ProverFVDraft.Runtime
