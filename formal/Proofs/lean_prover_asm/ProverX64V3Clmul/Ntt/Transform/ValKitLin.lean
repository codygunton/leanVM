module

public import ProverX64V3Clmul.Ntt.Transform.ValKit
public import ProverX64V3Clmul.Ntt.Transform.ValPre

/-!
# The kit's calls' contracts for a linearizable job

`kit_drain` (`ValKitDrain`) gives `drain`'s contract in the kit's `DispPost` shape for a race-free job. A job whose claims
call the sink (the deep pass's, the hand-over's) takes the pool's other route: `drain`'s contract for linearizable
jobs (`DrainSpecLinearizable`), with the trampoline's code realizing the claims' steps (`StepsRealized`) among
`drain`'s premises. `kit_drain_lin` (`ValKitLinDrain`) gives `drain`'s contract from it, `kit_tramp_lin` the trampoline's from the job's
(`JobSpecInLive` at `LiveInHeap`), both with the facts `JobValLin`: on the output's bytes `Bf` (but the job's
thread-local memory `Free` and the memory the runtime could change) memory is the claims of a tiling in some order
up to `Same`, the job's heap is in place, and a block new and kept is in the heap or a scratch line.

What the call is handed beyond `DrainPre` (`DrainInLin` in `ValKitLinDrain`, `TrampInLin`) is the pool's precondition on the job, with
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

/-- **The trampoline's precondition beyond its registers and stack** for a linearizable job, with `Si` bytes of
stack: `TrampIn`, and the memory the runtime could hand out among the job's `Fresh`. -/
def TrampInLin (rt : Runtime) (Si T : Nat) (tbs : Nat → BitVec 64) (off : Nat) (job : Job) (cell : BitVec 64)
    (Inv : DataMem → Prop) (J : BitVec 64 → Prop) (Ready : Claim → DataMem → Prop)
    (H : DataMem → List (BitVec 64 × Nat)) (Fresh Bf : BitVec 64 → Prop) (σ : RtState)
    (lines : Nat → BitVec 64 × Nat) (m : MachineData) : Prop :=
  TrampIn rt Si T tbs off job cell Inv J Ready H Bf σ lines m ∧ ∀ p, RtMem σ T lines m.dmem p → Fresh p

end

section
variable [Host] {rt : Runtime} {T : Nat} {cell : BitVec 64} {tbs : Nat → BitVec 64} {off : Nat}
  {job : Job} {w0 : Nat} {eff : Claim → DataMem → DataMem} {Same : DataMem → DataMem → Prop}
  {B : DataMem → BitVec 64 → Prop} {P : BitVec 64 → Prop} {W R : Claim → BitVec 64 → Prop}
  {Inv : DataMem → Prop} {J : BitVec 64 → Prop} {Ready : Claim → DataMem → Prop}
  {Free : BitVec 64 → Prop} {H : DataMem → List (BitVec 64 × Nat)} {Fresh Bf : BitVec 64 → Prop}
  {σ : RtState} {lines : Nat → BitVec 64 × Nat}

/-- **The trampoline's contract for a linearizable job's site**, from the job's (`JobSpecInLive` at
`LiveInHeap`), with `Si` bytes of stack: called on the claim of the `n > 0` tasks, for claims that write, outside
the output's bytes `Bf`, nothing (no footprint, no block the renaming moves, no pointer word it renames), it meets
`DispPost` with `JobValLin`. -/
theorem kit_tramp_lin {Si : Nat}
    (hjob : JobSpecInLive rt Si T tbs off job cell Inv J Ready eff Same H Fresh (LiveInHeap T H))
    (hu : UpToBlocks eff Same B P) (hw : ∀ c d, SameOutside d (eff c d) (W c)) (hnlt : job.tasks < 2 ^ 64)
    (hBf : ∀ q, ¬ Bf q → (∀ c, ¬ W c q) ∧ (∀ d, ¬ B d q) ∧ ¬ P q)
    (hcg : CellsGot T tbs off) :
    SpecOrStop job.entry
      (fun m ↦ reg m .rdi = job.data ∧ reg m .rsi = 0#64 ∧ reg m .rdx = BitVec.ofNat 64 job.tasks ∧
        0 < job.tasks ∧ StackOk m Si ∧ (rspOf m).toNat % 16 = 8 ∧ m.df = false ∧
        WordAt m.dmem cell 8 w0 ∧ w0 < T ∧ TrampInLin rt Si T tbs off job cell Inv J Ready H Fresh Bf σ lines m)
      (DispPost Si (fun _ ↦ False) Bf rt σ T tbs off lines
        (JobValLin T job.tasks eff Same (fun m q ↦ scratch m Si q) Free tbs off H)) := by
  rintro m ⟨hdi, hsi, hdx, hn, hsk, hal, hdf, hcw, hw0, ⟨hinv, hrdy, hsJ, hhp, hrt, htls, hoff, -⟩, hfr⟩
  have hc : ClaimOf T job.tasks ⟨0, job.tasks, w0⟩ := ⟨hn, Nat.le_refl _, hw0⟩
  have hcp : ClaimPre Si job cell Inv J Ready ⟨0, job.tasks, w0⟩ m :=
    ⟨hdi, by rw [hsi]; rfl, by rw [hdx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnlt], hsk, hal, hsJ, hcw, hinv,
      hrdy w0 hcw, hdf⟩
  refine (hjob hcg _ hc σ lines m ⟨⟨hcp, hhp, hrt, htls, hoff⟩, hfr⟩).mono fun _ hpo ↦ hpo.imp_left ?_
  rintro ⟨hpc, hsp, σ', lines', ⟨⟨d, hs, hso⟩, hsv, hdf', -⟩, hst, hjh, -, hnl, -⟩
  refine ⟨hpc, hsp, hsv, hdf', σ', lines', hst, fun q hq ↦ ?_,
    ⟨[⟨0, job.tasks, w0⟩], [⟨0, job.tasks, w0⟩], d, ⟨rfl, hn, Nat.le_refl _, hw0, Nat.le_refl _⟩,
      List.Perm.refl _, hs, fun q hq ↦ hso q fun h ↦ hq (h.elim .inl fun h ↦ .inr (.inr h))⟩, hjh, hnl⟩
  · obtain ⟨hW, hB, hP⟩ := hBf q fun h ↦ hq (.inr (.inr (.inl h)))
    rw [hso q ?_, hu.agree _ _ hs q (hB _) (hB _) hP]
    · exact hw _ _ q (hW _)
    · rintro (h | ⟨h, -⟩)
      · exact hq (.inl h)
      · exact hq (.inr (.inr (.inr h)))

end

end

end ProverX64V3Clmul.Ntt.Transform
