module

public import ProverX64V3Clmul.Pool.FinishCounts.Trampoline
public import ProverAsm.Runtime.RegsIn
public import ProverAsm.Heavy

/-!
# `finish`'s count pass is a dispatch of confined walks (x86-64)

- `counts_claimRun`: a claim of the count pass runs within its bytes: it reads the environment's words
  (`CountsLayout.Reads`), its own pcs' counts (`countsW`) and its stack, and writes its counts and its stack; it never
  stops;
- `counts_confined`, `counts_apart`: a claim's effect depends on these bytes alone, and claims apart share no count;
- `counts_mapped`, `counts_jobOk`: the job's bytes at the call of `drain`.
-/

namespace ProverX64V3Clmul.Pool.FinishCounts

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverX64V3Clmul.Execute.FinishClosure2Closure0

public section

section
variable {C : CountsLayout} {cell : BitVec 64}

/-- The tasks' regions: each task the counts of its chunk's pcs. -/
theorem counts_regions (hc : CountsApart C.tot C.seg C.K C.P cell) :
    TaskRegions (countsTask C.tot C.seg C.K C.P)
      (rangeReg (slotReg C.tot C.seg C.K) C.P (chunkLo 4096) (chunkHi 4096 C.P)) ((C.P + 4096 - 1) / 4096) cell :=
  (slots_taskRegions hc).ranges (chunks_disjoint 4096 C.P) _

/-- **A claim's effect depends on its own bytes and the words read alone.** -/
theorem counts_confined (hc : CountsApart C.tot C.seg C.K C.P cell)
    (hcell : ∀ i < 8, ¬ C.Reads (cell + BitVec.ofNat 64 i)) :
    Confined (regionsEff (countsTask C.tot C.seg C.K C.P) ((C.P + 4096 - 1) / 4096)) (countsW C.tot C.seg C.K C.P)
      (fun _ ↦ C.Reads) cell :=
  regions_confinedR (counts_regions hc) fun _ ↦ hcell

/-- **Claims apart share no count**, and no claim reads a count that another writes. -/
theorem counts_apart (hc : CountsApart C.tot C.seg C.K C.P cell) {d : DataMem} (h : CountsInv C d) {c c' : Claim}
    (hcc : RangesApart c c') (p : BitVec 64) (hw : countsW C.tot C.seg C.K C.P c p) :
    ¬ countsW C.tot C.seg C.K C.P c' p ∧ ¬ C.Reads p :=
  regions_apartR (R := fun _ ↦ C.Reads) (counts_regions hc)
    (fun _ _ _ p ⟨e, _, _, he, hr⟩ hp ↦ h.apart p hp e he hr) hcc p hw

/-- The job's bytes are data memory. -/
theorem counts_mapped {d : DataMem} (h : CountsInv C d) {q : BitVec 64} (hq : C.J q) : (d.get? q).isSome := by
  have word : ∀ {a : BitVec 64} {v : Nat}, WordAt d a 8 v → InRange a 8 q → (d.get? q).isSome :=
    fun hw hq ↦ Mapped.isSome_of_inRange hw.1 hq
  rcases hq with ⟨a, ha, hq⟩ | ⟨j, hj, e, _, _, he, hq⟩
  · rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | ⟨k, hk, rfl⟩ | rfl | rfl | rfl | rfl
    · exact word h.env.data hq
    · exact word h.env.ref hq
    · exact word h.env.ref2 hq
    · exact word h.env.vec hq
    · exact word h.env.buf hq
    · exact word h.env.len hq
    · exact word (h.env.seg k hk) hq
    · exact word h.env.view hq
    · exact word h.env.tot hq
    · exact word h.env.width hq
    · exact word h.env.count hq
  · exact Mapped.isSome_of_inRange (h.mapped j hj e he) hq

/-- **The job's bytes at the call of `drain`** (`JobOk`), from the site: they are off `drain`'s stack, the
workers' numbers, the pool's bytes and the runtime's state, and no count is a byte that the pool's code reads. -/
theorem counts_jobOk [Kraken.Labels] {D : Disp} (h : CountsInv C D.m.dmem)
    (hoff : ∀ q, C.J q → ¬ scratch D.m (D.S + drainFrame) q ∧ ¬ D.Id q ∧ ¬ D.Barred q ∧
      OffRt D.σ D.T D.tbs D.off D.lines q)
    (hfree : ∀ j < C.P, ∀ q, slotReg C.tot C.seg C.K j q → ¬ D.Fixed q) :
    JobOk D C.J (fun _ ↦ C.Reads) (countsW C.tot C.seg C.K C.P) where
  mapped _ hq := counts_mapped h hq
  off := hoff
  reads _ _ _ hq := .inl (.inl hq)
  writes := fun _ q _ ⟨_, _, _, _, e, _, _, he, hr⟩ ↦ ⟨.inr ⟨e, he, hr⟩, hfree e he q hr⟩

end

/-- **The count pass's claim is a confined walk**: placed at `k`, with `S ≥ 56` bytes of stack, the counts apart and no
word wrapping around, each step of a claim reads only the environment's words, the claim's counts and its stack, and
writes only the counts and the stack; it returns with the claim's effect. It does not stop. -/
theorem counts_claimRun [Host] {k : Nat} (hp : NativeRustcX64.Placed code k) (rt : ProverAsm.Runtime.Runtime)
    {S T : Nat}
    (hS : 56 ≤ S) (C : CountsLayout) {cell : BitVec 64} (hc : CountsApart C.tot C.seg C.K C.P cell)
    (hnw : CountsNoWrap C)
    (vt : BitVec 64) :
    ClaimRunIn rt S T (finishCountsJob C.data vt C.P) cell (CountsInv C) C.J
      (regionsEff (countsTask C.tot C.seg C.K C.P) ((C.P + 4096 - 1) / 4096)) (countsW C.tot C.seg C.K C.P)
      (fun _ ↦ C.Reads) (fun _ ↦ False) := by
  intro c ⟨hcs, hcn, _⟩ m ⟨hrdi, hrsi, hrdx, hst, _, hJ, _, hinv, _, hdf⟩ _
  have h := trampoline_run (Rd := fun q ↦ C.Reads q ∨ countsW C.tot C.seg C.K C.P c q ∨ scratchRet m S q)
    (Wr := fun q ↦ countsW C.tot C.seg C.K C.P c q ∨ scratchRet m S q) hp hc hnw hS hcs hcn hrdi hrsi hrdx hst hJ hinv
    (fun _ h ↦ .inl h) (fun t h1 h2 p hp ↦ ⟨.inr (.inl ⟨t, h1, h2, hp⟩), .inl ⟨t, h1, h2, hp⟩⟩) fun i hi ↦
      have h := ProverAsm.Runtime.frame_scratchRet hst hS (by decide) i hi
      ⟨.inr (.inr h), .inr h⟩
  exact (Eventually.of_imp (fun _ _ h ↦ Or.inl (step1Acc_iff.mp h)) h).monoR
    fun st ⟨hpc, hrsp, hso, hsv, hdf'⟩ ↦ .inl ⟨hpc, hrsp, hso, hsv, hdf'.trans hdf⟩

end

#guard_axioms ProverX64V3Clmul.Pool.FinishCounts.counts_claimRun

end ProverX64V3Clmul.Pool.FinishCounts
