module

public import ProverAsm.Runtime.ClaimIn
import ProverAsm.Heavy

/-!
# A dispatch's post from its claims' runs in this memory

`drainPost_of_local` and `drainEnd_late` ask for `Confined`, which speaks of the effect in every memory. An effect
that writes a whole region back is not confined where the region is not data memory. `drainEnd_of_runs` asks only for
what the post uses: from this dispatch's memory, claims on ranges apart, run one after the other, each write what they
write alone, and nothing else changes (`RunsLocal`). The claims may use their workers' scratches.
-/

namespace ProverAsm.Runtime

open NativeRustcX64

@[expose] public section

/-- **From the memory `d`, the claims of `n` tasks on ranges apart, run in turn, each write what they write alone**. -/
def RunsLocal (eff : Claim → DataMem → DataMem) (W : Claim → BitVec 64 → Prop) (T n : Nat) (d : DataMem) : Prop :=
  ∀ cs : List Claim, (∀ c ∈ cs, ClaimOf T n c) → cs.Pairwise RangesApart →
    (∀ q, (∀ c ∈ cs, ¬ W c q) → (runClaims eff cs d).get? q = d.get? q) ∧
      ∀ c ∈ cs, ∀ q, W c q → (runClaims eff cs d).get? q = (eff c d).get? q

/-- The bytes that a dispatch leaves unstated beside `drain`'s and the runtime's, for claims that use their workers'
scratches: the `SCRATCH` cells, and what the pool's threads write. -/
def CellsLate [Kraken.Labels] (σ : RtState) (wp : BitVec 64) (T : Nat) (tbs : Nat → BitVec 64) (off : Nat) (q : BitVec
64) : Prop := (∃ w < T, InRange (scratchCell (tbs w) off) scratchCellBytes q) ∨ LateFree σ wp T tbs q

end

public section

/-- **What a dispatch leaves**, for a job whose claims keep no block and whose effect runs locally from its memory. -/
theorem drainEnd_of_runs [Kraken.Labels] {D : Disp} {U : Prop} {W : Claim → BitVec 64 → Prop}
    {eff : Claim → DataMem → DataMem} {γ : Ghost} {m' : MachineData}
    (hr : RunsLocal eff W D.T D.job.tasks D.m.dmem)
    (h : LocalReal D U W (fun c bs M ↦ bs = [] ∧ ∀ q, W c q → M.get? q = (eff c D.m.dmem).get? q) γ m'.dmem)
    (hregs : ∀ r, calleeSaved r = true → m'.regs.get64 r = D.m.regs.get64 r) (hdf : m'.df = false)
    (hwp : WordAt D.m.dmem (reg D.m .rdi + BitVec.ofNat 64 poolWorkers) 8 D.wp.toNat) :
    ∃ lines', DrainEnd D.S D.T D.job D.first eff (CellsLate D.σ D.wp D.T D.tbs D.off) D.rt D.σ D.tbs D.off D.lines
      D.m m' γ.rt lines' := by
  obtain ⟨⟨cs, gs, lines', h1, h2, -, -, h3, h4, h5, h6, -, h7⟩, -, hid⟩ := h
  have hgs : cs.flatMap gs = [] := by
    rw [List.flatMap_eq_nil_iff]
    exact fun c hc ↦ (h2 c hc).1.1
  rw [hgs] at h4
  obtain ⟨r1, r2⟩ := hr cs h1.claimOf h1.pairwise
  refine ⟨lines', ⟨cs, h1, fun q hq ↦ ?_⟩, h3, fun _ h ↦ absurd h List.not_mem_nil, h4, h5, ⟨hregs, h6⟩, hdf,
    DrainEnd.ids_of hwp hid⟩
  by_cases hw : ∃ c ∈ cs, W c q
  · obtain ⟨c, hcs, hw⟩ := hw
    rw [r2 c hcs q hw]
    exact (h2 c hcs).1.2 q hw
  · rw [r1 q fun c hcs h ↦ hw ⟨c, hcs, h⟩]
    refine h7 q ?_
    rintro ((h | h | h | h) | h | h | h)
    · exact hq (.inl h)
    · exact hq (.inr (.inl (.inl h)))
    · exact hq (.inr (.inl (.inr h)))
    · exact hq (.inr (.inr (.inl (.inr h))))
    · -- a new live block is a scratch line
      refine hq (.inr (.inr (.inr ⟨h, ?_⟩)))
      rintro ⟨b, hb, hb', hn, -⟩
      rcases h4 b hb hb' with h | ⟨i, hi, e⟩
      · exact absurd h List.not_mem_nil
      · exact hn i hi e
    · exact hq (.inr (.inr (.inl (.inl h))))
    · exact hw h

end

#guard_axioms drainEnd_of_runs

end ProverAsm.Runtime
