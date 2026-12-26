module

public import ProverX64V3Clmul.Ntt.Transform.ValKit
public import ProverX64V3Clmul.Ntt.Transform.ValPre

/-!
# The kit's calls' contracts for a linearizable job

`kit_drain` (`ValKit`) gives `drain`'s contract in the kit's `DispPost` shape for a race-free job. A job whose claims
call the sink (the deep pass's, the hand-over's) takes the pool's other route: `drain`'s contract for linearizable
jobs (`DrainSpecLinearizable`), with the trampoline's code realizing the claims' steps (`StepsRealized`) among
`drain`'s premises. `kit_drain_lin` gives `drain`'s contract from it, `kit_tramp_lin` the trampoline's from the job's
(`JobSpecInLive` at `LiveInHeap`), both with the facts `JobValLin`: on the output's bytes `Bf` (but the job's
thread-local memory `Free` and the memory the runtime could change) memory is the claims of a tiling in some order
up to `Same`, the job's heap is in place, and a block new and kept is in the heap or a scratch line.

What the call is handed beyond `DrainPre` (`DrainInLin`, `TrampInLin`) is the pool's precondition on the job, with
the call's stack (and `drain`'s counter) off the output's bytes.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.DispKit

@[expose] public section

section
variable [Kraken.Labels]

/-- **What a linearizable job's dispatch did, for its site** (`DispPost`'s `Val`), from `m` (the runtime at `σ`, the
scratches at `lines`) to `m'` (at `σ'`, `lines'`): memory is the claims of a tiling of the `n` tasks among `T` workers in
some order, up to `Same`, but for the call's own bytes `Stk m` (its stack, `drain`'s counter), the job's thread-local
memory `Free` and the memory the runtime could change at `m` outside the blocks new and kept (`NewLive`, whose
contents are the claims'); the job's heap `H` in place; each block new and kept in the heap or a scratch line
(`NewLiveIn` with the heap). -/
def JobValLin (T n : Nat) (eff : Claim → DataMem → DataMem) (Same : DataMem → DataMem → Prop)
    (Stk : MachineData → BitVec 64 → Prop) (Free : BitVec 64 → Prop) (tbs : Nat → BitVec 64) (off : Nat)
    (H : DataMem → List (BitVec 64 × Nat)) (σ : RtState) (lines : Nat → BitVec 64 × Nat) (σ' : RtState)
    (lines' : Nat → BitVec 64 × Nat) (m m' : MachineData) : Prop :=
  (∃ cs π d, Tiles T 0 n cs ∧ π.Perm cs ∧ Same d (runClaims eff π m.dmem) ∧
    SameOutside d m'.dmem (fun q ↦ Stk m q ∨ Free q ∨ (RtMem σ T lines m.dmem q ∧ ¬ NewLive σ σ' T lines lines' q))) ∧
  JobHeap σ' T tbs off lines' H m'.dmem ∧ NewLiveIn σ σ' T lines lines' (H m'.dmem)

/-- `JobValLin` with more of the call's own bytes. -/
theorem JobValLin.mono_stk {T n : Nat} {eff : Claim → DataMem → DataMem} {Same : DataMem → DataMem → Prop}
    {Stk Stk' : MachineData → BitVec 64 → Prop} {Free : BitVec 64 → Prop} {tbs : Nat → BitVec 64} {off : Nat}
    {H : DataMem → List (BitVec 64 × Nat)} {σ σ' : RtState} {lines lines' : Nat → BitVec 64 × Nat}
    {m m' : MachineData} (h : JobValLin T n eff Same Stk Free tbs off H σ lines σ' lines' m m')
    (hS : ∀ q, Stk m q → Stk' m q) : JobValLin T n eff Same Stk' Free tbs off H σ lines σ' lines' m m' :=
  let ⟨⟨cs, π, d, ht, hp, hs, hso⟩, hjh, hnl⟩ := h
  ⟨⟨cs, π, d, ht, hp, hs, fun q hq ↦ hso q fun h' ↦ hq (h'.imp_left (hS q))⟩, hjh, hnl⟩

/-- `drain`'s own bytes at its entry `m`, with `Sd` bytes of stack for the claims: its stack and the pool's counter. -/
def drainStk (Sd : Nat) (m : MachineData) (q : BitVec 64) : Prop :=
  scratch m (Sd + drainFrame) q ∨ InRange (reg m .rdi + BitVec.ofNat 64 poolCounter) 8 q

end

section
variable [Host] {rt : Runtime} {T : Nat} {cell : BitVec 64} {tbs : Nat → BitVec 64} {off : Nat}
  {job : Job} {w0 : Nat} {eff : Claim → DataMem → DataMem} {Same : DataMem → DataMem → Prop}
  {B : DataMem → BitVec 64 → Prop} {P : BitVec 64 → Prop} {W R : Claim → BitVec 64 → Prop}
  {Inv : DataMem → Prop} {J : BitVec 64 → Prop} {Ready : Claim → DataMem → Prop}
  {Free : BitVec 64 → Prop} {H : DataMem → List (BitVec 64 × Nat)} {Fresh Bf : BitVec 64 → Prop}
  {σ : RtState} {lines : Nat → BitVec 64 × Nat}

end


section
variable [Host] {K : DispSite} {k : Nat} {c : DispCtx} {σc : RtState} {lines : Nat → BitVec 64 × Nat}
  {d0 : MachineData} {n Sd : Nat} {st : MachineState} {job : Job} {cell : BitVec 64}
  {L : DataMem → List (BitVec 64 × Nat)} {O : List (BitVec 64 × Nat)} {Loc : Type}
  {steps : Claim → List (DataMem × Loc → DataMem × Loc)} {l0 : Claim → Loc} {Same : DataMem → DataMem → Prop}
  {Pre Inv : DataMem → Prop} {J : BitVec 64 → Prop} {Ready : Claim → DataMem → Prop}
  {Free Fresh Bf : BitVec 64 → Prop} {H : DataMem → List (BitVec 64 × Nat)}

end

end

end ProverX64V3Clmul.Ntt.Transform
