module

public import ProverX64V3Clmul.Runtime.DispKit.Join
public import ProverX64V3Clmul.Runtime.Join

/-!
# The kit's calls' contracts from the pool's and a job's

A site the kit runs (`DispSpecK`) takes `drain`'s contract on its job and the trampoline's, each in
`DispPost`'s shape with the site's facts `Val`. `kit_drain` gives `drain`'s from the pool's contract for
race-free jobs (`DrainSpecRaceFree`) and the job's (`JobSpec`, with the race-free side conditions),
`kit_tramp` the trampoline's from the job's claims keeping the live blocks (`KeepsLiveJob`), both with
the same facts `JobVal`: on the output's bytes `Bf` (but the job's thread-local memory `Free` and the
memory the runtime could change) memory is the claims in index order up to `Same`, the job's heap is in
place, and a block new and kept is a scratch line once the job's claims keep the live blocks.

What the call is handed beyond `DrainPre` (`DrainIn`, `TrampIn`) is the pool's precondition on the job,
with the call's stack (and `drain`'s counter) off the output's bytes.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.DispKit

@[expose] public section

section
variable [Kraken.Labels]

/-- **What a job's dispatch did, for its site** (`DispPost`'s `Val`), from `m` (the runtime at `σ`, the
scratches at `lines`) to `m'` (at `σ'`, `lines'`): on the output's bytes `Bf` but the job's thread-local
memory `Free` and the memory the runtime could change at `m`, memory is the claims of a tiling of the `n`
tasks among `T` workers in index order, up to `Same`; the job's heap `H` in place; if the job's claims
keep the live blocks (`Keep`), each block new and kept is a scratch line (`NewLiveIn` with none). -/
def JobVal (T n : Nat) (eff : Claim → DataMem → DataMem) (Same : DataMem → DataMem → Prop)
    (Bf Free : BitVec 64 → Prop) (tbs : Nat → BitVec 64) (off : Nat) (H : DataMem → List (BitVec 64 × Nat))
    (Keep : Prop) (σ : RtState) (lines : Nat → BitVec 64 × Nat) (σ' : RtState)
    (lines' : Nat → BitVec 64 × Nat) (m m' : MachineData) : Prop :=
  (∃ cs d, Tiles T 0 n cs ∧ Same d (runClaims eff cs m.dmem) ∧
    ∀ q, Bf q → ¬ Free q → ¬ RtMem σ T lines m.dmem q → m'.dmem.get? q = d.get? q) ∧
  JobHeap σ' T tbs off lines' H m'.dmem ∧ (Keep → NewLiveIn σ σ' T lines lines' [])

/-- **`drain`'s precondition beyond `DrainPre`**, with `Sd` bytes of stack for the claims, the runtime at
`σ` and the scratches at `lines`: the pool's race-free contract's on the job (from its counter at `0`),
and `drain`'s stack and the pool's counter off the output's bytes `Bf`. -/
def DrainIn (rt : Runtime) (Sd T : Nat) (tbs : Nat → BitVec 64) (off : Nat) (job : Job)
    (Inv : DataMem → Prop) (J : BitVec 64 → Prop) (Ready : Claim → DataMem → Prop)
    (H : DataMem → List (BitVec 64 × Nat)) (Bf : BitVec 64 → Prop) (σ : RtState)
    (lines : Nat → BitVec 64 × Nat) (m : MachineData) : Prop :=
  Inv m.dmem ∧ AllReady T job 0 Ready m.dmem ∧ HeapPre (Sd + drainFrame) σ T tbs off lines H m ∧
    RtAt rt σ m.dmem ∧ TlsScratch σ T tbs off lines m.dmem ∧
    (∀ p, J p ∨ scratchRet m (Sd + drainFrame) p → OffRt σ T tbs off lines p) ∧
    (∀ p, scratchRet m (Sd + drainFrame) p → ¬ J p) ∧ (∀ q, scratch m (Sd + drainFrame) q → ¬ Bf q) ∧
    ∀ q, InRange (reg m .rdi + BitVec.ofNat 64 poolCounter) 8 q → ¬ Bf q

/-- **The trampoline's precondition beyond its registers and stack**, with `Si` bytes of stack, the
runtime at `σ` and the scratches at `lines`: the job's contract's on the claim of all the tasks by the
worker in the `WORKER_ID` cell, and the stack off the output's bytes `Bf`. -/
def TrampIn (rt : Runtime) (Si T : Nat) (tbs : Nat → BitVec 64) (off : Nat) (job : Job) (cell : BitVec 64)
    (Inv : DataMem → Prop) (J : BitVec 64 → Prop) (Ready : Claim → DataMem → Prop)
    (H : DataMem → List (BitVec 64 × Nat)) (Bf : BitVec 64 → Prop) (σ : RtState)
    (lines : Nat → BitVec 64 × Nat) (m : MachineData) : Prop :=
  Inv m.dmem ∧ (∀ w, WordAt m.dmem cell 8 w → Ready ⟨0, job.tasks, w⟩ m.dmem) ∧
    (∀ p, scratchRet m Si p → ¬ J p) ∧ HeapPre Si σ T tbs off lines H m ∧ RtAt rt σ m.dmem ∧
    TlsScratch σ T tbs off lines m.dmem ∧ (∀ p, J p ∨ scratchRet m Si p → OffRt σ T tbs off lines p) ∧
    ∀ q, scratch m Si q → ¬ Bf q

end

section
variable [Host] {rt : Runtime} {T : Nat} {cell : BitVec 64} {tbs : Nat → BitVec 64} {off : Nat}
  {job : Job} {w0 : Nat} {eff : Claim → DataMem → DataMem} {Same : DataMem → DataMem → Prop}
  {B : DataMem → BitVec 64 → Prop} {P : BitVec 64 → Prop} {W R : Claim → BitVec 64 → Prop}
  {Inv : DataMem → Prop} {J : BitVec 64 → Prop} {Ready : Claim → DataMem → Prop}
  {Free : BitVec 64 → Prop} {H : DataMem → List (BitVec 64 × Nat)} {Bf : BitVec 64 → Prop}
  {σ : RtState} {lines : Nat → BitVec 64 × Nat}

end

end

end ProverX64V3Clmul.Ntt.Transform
