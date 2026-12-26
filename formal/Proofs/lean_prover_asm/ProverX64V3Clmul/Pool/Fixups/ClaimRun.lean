module

public import ProverX64V3Clmul.Pool.Fixups.Trampoline
public import ProverAsm.Runtime.RegsIn
public import ProverAsm.Heavy

/-!
# `finish`'s fixups are a dispatch of confined walks (x86-64)

- `fixups_claimRun`: a claim of the fixups runs within its bytes: it reads what the trampoline reads
  (`FixupsLayout.Reads`: the environment, the outputs, the overlays, the jump table), its own segments' counts
  (`fixupsW`) and its stack, and writes these counts and its stack; it returns, or it panics (`AtStop`);
- `fixups_confined`, `fixups_apart`: a claim's effect depends on these bytes alone, and claims apart share no count;
- `fixups_jobOk`: the job's bytes at the call of `drain`; `stopsOk_atStop`: a dispatch whose claims may panic.
-/

namespace ProverX64V3Clmul.Pool.Fixups

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverX64V3Clmul.Execute.ExecuteRunClosure02

public section

/-- **A dispatch's claims may reach every stop**: the entry at which the dispatcher raises a claim's panic again is one.
-/
theorem stopsOk_atStop [Kraken.Labels] : StopsOk AtStop :=
  ⟨fun _ h ↦ h, .inr fun _ h ↦ ⟨resumeUnwindLabel, by simp [stopEntries, resumeUnwindLabel], h⟩⟩

section
variable {fx : Nat → List (BitVec 64 × Nat)} {cell : BitVec 64}

/-- The tasks' regions: each task the counts of its chunk's segments. -/
theorem fixups_regions {w L : Nat} (hf : FixupsApart fx L cell) :
    TaskRegions (fixupsTask fx w L) (rangeReg (segReg fx) L (chunkLo w) (chunkHi w L)) ((L + w - 1) / w) cell :=
  (segs_taskRegions hf).ranges (chunks_disjoint w L) _

variable [Kraken.Labels] {F : FixupsLayout}

/-- **A claim's effect depends on its own bytes and the bytes read alone.** -/
theorem fixups_confined (hf : FixupsApart fx F.L cell) (hcell : ∀ i < 8, ¬ F.Reads (cell + BitVec.ofNat 64 i)) :
    Confined (regionsEff (fixupsTask fx F.w F.L) ((F.L + F.w - 1) / F.w)) (fixupsW fx F.w F.L) (fun _ ↦ F.Reads) cell :=
  regions_confinedR (fixups_regions hf) fun _ ↦ hcell

/-- **Claims apart share no count**, and no claim reads a count that another writes. -/
theorem fixups_apart (hf : FixupsApart fx F.L cell) {d : DataMem} (h : FixupsInv fx F d) {c c' : Claim}
    (hcc : RangesApart c c') (p : BitVec 64) (hw : fixupsW fx F.w F.L c p) :
    ¬ fixupsW fx F.w F.L c' p ∧ ¬ F.Reads p :=
  regions_apartR (R := fun _ ↦ F.Reads) (fixups_regions hf)
    (fun _ _ _ p ⟨e, _, _, he, hr⟩ hp ↦ h.apart p hp e he hr) hcc p hw

/-- **The job's bytes at the call of `drain`** (`JobOk`), from the site: they are mapped, off `drain`'s stack, the
workers' numbers, the pool's bytes and the runtime's state, and no segment's count is a byte that the
pool's code reads. -/
theorem fixups_jobOk {D : Disp} (hm : ∀ q, F.J fx q → (D.m.dmem.get? q).isSome)
    (hoff : ∀ q, F.J fx q → ¬ scratch D.m (D.S + drainFrame) q ∧ ¬ D.Id q ∧ ¬ D.Barred q ∧
      OffRt D.σ D.T D.tbs D.off D.lines q)
    (hfree : ∀ j < F.L, ∀ q, segReg fx j q → ¬ D.Fixed q) :
    JobOk D (F.J fx) (fun _ ↦ F.Reads) (fixupsW fx F.w F.L) where
  mapped := hm
  off := hoff
  reads _ _ _ hq := .inl (.inl hq)
  writes := fun _ q _ ⟨_, _, _, _, e, _, _, he, hr⟩ ↦ ⟨.inr ⟨e, he, hr⟩, hfree e he q hr⟩

end

/-- **The fixups' claim is a confined walk**: placed at `k`, with `S ≥ 208` bytes of stack, each step of a claim reads
only what the trampoline reads, the claim's segments' counts and its stack, and writes only the counts and the stack; it
returns with the claim's effect, or it panics. -/
theorem fixups_claimRun [Host] {k : Nat} (hp : NativeRustcX64.Placed code k) (rt : ProverAsm.Runtime.Runtime)
    {S T : Nat}
    (hS : 208 ≤ S) (F : FixupsLayout) (vt : BitVec 64) (fx : Nat → List (BitVec 64 × Nat)) (cell : BitVec 64) :
    ClaimRunIn rt S T (finishFixupsJob F.data vt F.w F.L) cell (FixupsInv fx F) (F.J fx)
      (regionsEff (fixupsTask fx F.w F.L) ((F.L + F.w - 1) / F.w)) (fixupsW fx F.w F.L) (fun _ ↦ F.Reads) AtStop := by
  intro c ⟨hcs, hcn, _⟩ m ⟨hrdi, hrsi, hrdx, hst, _, hJ, _, hinv, _, hdf⟩ _
  have hW : ∀ t, c.start ≤ t → t < c.stop → ∀ p, rangeReg (segReg fx) F.L (chunkLo F.w) (chunkHi F.w F.L) t p →
      fixupsW fx F.w F.L c p := fun t h1 h2 _ hp ↦ ⟨t, h1, h2, Nat.lt_of_lt_of_le h2 hcn, hp⟩
  have h := trampoline_run (Rd := fun q ↦ F.Reads q ∨ fixupsW fx F.w F.L c q ∨ scratchRet m S q)
    (Wr := fun q ↦ fixupsW fx F.w F.L c q ∨ scratchRet m S q) hp hS hcs hcn hrdi hrsi hrdx hst hJ hinv
    (fun i hi ↦
      have h := ProverAsm.Runtime.frame_scratchRet hst hS (by decide) i hi
      ⟨.inr (.inr h), .inr h⟩)
    (fun _ h ↦ .inl h) fun t h1 h2 p hp ↦ ⟨.inr (.inl (hW t h1 h2 p hp)), .inl (hW t h1 h2 p hp)⟩
  refine (Eventually.of_imp (fun _ _ h ↦ Or.inl (step1Acc_iff.mp h)) h).monoR fun st h ↦ ?_
  rcases h with h | ⟨hpc, hrsp, hso, hsv, hdf'⟩
  · exact .inr h
  · exact .inl ⟨hpc, hrsp, hso, hsv, hdf'.trans hdf⟩

end

#guard_axioms ProverX64V3Clmul.Pool.Fixups.fixups_claimRun

end ProverX64V3Clmul.Pool.Fixups
