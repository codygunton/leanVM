module

public import ProverX64V3Clmul.Ntt.Transform.ValKitRF
public import ProverX64V3Clmul.Ntt.Transform.ValPre

/-!
# The kit's inline path for a job that calls the sink

With one thread the deep pass's site calls its trampoline once, on all the tasks. `kit_tramp_lin` (`ValKitLin`) gives
that call's contract for claims that allocate no block, and drops `HeapOld`. The deep pass's claims call the sink, which
may allocate, and the segment's end needs `HeapOld`.

- `kit_tramp_linOld`: the trampoline's contract in the kit's form for claims that write their footprints and the blocks
  of their results, with `JobValOld`;
- `trampInH_of_head`: the trampoline's precondition at its entry, from the head's facts (the counterpart of
  `drainInLin_of_head`).
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.DispKit

@[expose] public section

section
variable [Host] {rt : Runtime} {T : Nat} {cell : BitVec 64} {tbs : Nat → BitVec 64} {off : Nat}
  {job : Job} {w0 : Nat} {eff : Claim → DataMem → DataMem} {Same : DataMem → DataMem → Prop}
  {B : DataMem → BitVec 64 → Prop} {P : BitVec 64 → Prop} {W : Claim → BitVec 64 → Prop}
  {Inv : DataMem → Prop} {J : BitVec 64 → Prop} {Ready : Claim → DataMem → Prop}
  {Free : BitVec 64 → Prop} {H : DataMem → List (BitVec 64 × Nat)} {Fresh Bf : BitVec 64 → Prop}
  {σ : RtState} {lines : Nat → BitVec 64 × Nat}

/-- **The trampoline's contract for a linearizable job's site, with blocks allocated**: from the job's
(`JobSpecInLive` at `LiveInHeap`), with `Si` bytes of stack, called on the claim of the `n > 0` tasks, for claims that
write, outside the output's bytes `Bf` and the memory the runtime could change, nothing (no footprint `W`, no block `B`
of the result, no pointer word the renaming changes): `DispPost` with `JobValOld`. -/
theorem kit_tramp_linOld {Si : Nat}
    (hjob : JobSpecInLive rt Si T tbs off job cell Inv J Ready eff Same H Fresh (LiveInHeap T H))
    (hu : UpToBlocks eff Same B P) (hw : ∀ c d, SameOutside d (eff c d) (fun p ↦ W c p ∨ B (eff c d) p))
    (hnlt : job.tasks < 2 ^ 64)
    (hBf : ∀ q, ¬ Bf q → ¬ σ.own q → (∀ i < T, ¬ InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 q) →
      (∀ c, ¬ W c q) ∧ (∀ d, ¬ B d q) ∧ ¬ P q)
    (hcg : CellsGot T tbs off) :
    SpecOrStop job.entry
      (fun m ↦ reg m .rdi = job.data ∧ reg m .rsi = 0#64 ∧ reg m .rdx = BitVec.ofNat 64 job.tasks ∧
        0 < job.tasks ∧ StackOk m Si ∧ (rspOf m).toNat % 16 = 8 ∧ m.df = false ∧
        WordAt m.dmem cell 8 w0 ∧ w0 < T ∧ TrampInLin rt Si T tbs off job cell Inv J Ready H Fresh Bf σ lines m)
      (DispPost Si (fun _ ↦ False) Bf rt σ T tbs off lines
        (JobValOld T job.tasks eff Same (fun m q ↦ scratch m Si q) Free tbs off H)) := by
  rintro m ⟨hdi, hsi, hdx, hn, hsk, hal, hdf, hcw, hw0, ⟨hinv, hrdy, hsJ, hhp, hrt, htls, hoff, -⟩, hfr⟩
  have hc : ClaimOf T job.tasks ⟨0, job.tasks, w0⟩ := ⟨hn, Nat.le_refl _, hw0⟩
  have hcp : ClaimPre Si job cell Inv J Ready ⟨0, job.tasks, w0⟩ m :=
    ⟨hdi, by rw [hsi]; rfl, by rw [hdx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnlt], hsk, hal, hsJ, hcw, hinv,
      hrdy w0 hcw, hdf⟩
  refine (hjob hcg _ hc σ lines m ⟨⟨hcp, hhp, hrt, htls, hoff⟩, hfr⟩).mono fun _ hpo ↦ hpo.imp_left ?_
  rintro ⟨hpc, hsp, σ', lines', ⟨⟨d, hs, hso⟩, hsv, hdf', -⟩, hst, hjh, hold, -⟩
  refine ⟨hpc, hsp, hsv, hdf', σ', lines', hst, fun q hq ↦ ?_,
    ⟨[⟨0, job.tasks, w0⟩], [⟨0, job.tasks, w0⟩], d, ⟨rfl, hn, Nat.le_refl _, hw0, Nat.le_refl _⟩,
      List.Perm.refl _, hs, fun q hq ↦ hso q fun h ↦ hq (h.elim .inl fun h ↦ .inr (.inr h))⟩, hjh, hold⟩
  obtain ⟨hW, hB, hP⟩ := hBf q (fun h ↦ hq (.inr (.inr (.inl h)))) (fun h ↦ hq (.inr (.inr (.inr (.inl h)))))
    fun i hi h ↦ hq (.inr (.inr (.inr (.inr (.inr ⟨i, hi, h⟩)))))
  rw [hso q ?_, hu.agree _ _ hs q (hB _) (hB _) hP]
  · exact hw _ _ q fun h ↦ h.elim (hW _) (hB _)
  · rintro (h | ⟨h, -⟩)
    · exact hq (.inl h)
    · exact hq (.inr (.inr (.inr h)))

end

section
variable [Host] {K : DispSite} {k : Nat} {c : DispCtx} {σc : RtState} {lines : Nat → BitVec 64 × Nat}
  {d0 : MachineData} {n : Nat} {st : MachineState} {job : Job}
  {Inv : DataMem → Prop} {J : BitVec 64 → Prop} {Ready : Claim → DataMem → Prop}
  {Fresh Bf : BitVec 64 → Prop} {H : DataMem → List (BitVec 64 × Nat)}

-- dedup: `trampInLin_of_head` on lane A's `a-valho-gen` (`ValKitLin`), not on this line
/-- **The trampoline's precondition beyond its registers and stack at its entry** (`TrampInLin`), from the head's
facts (`HeadInv`): for a job whose invariant, readiness on its one claim and heap (in place, its blocks off the call's
stack) hold in every memory that keeps the head's bytes off the call's stack and the shared bytes and the frame's
bytes the dispatch does not write; whose bytes `J` are off the call's stack and the runtime's state or in the frame
from its `16`; the workers' `SCRATCH` cells and the output's bytes off the call's stack and the shared bytes; and the
memory the runtime could hand out at the head among `Fresh`. -/
theorem trampInH_of_head {Si : Nat} (hI : HeadInv K c σc lines d0) (hA : AtTramp K k c n d0 st)
    (hSi : Si + 8 ≤ c.S)
    (hInv : ∀ d, (∀ q, (¬ K.Stk c q ∧ ¬ c.X.Shared lines d0.dmem q) ∨ (InRange c.base K.fsz q ∧ ¬ DispW K c d0 q) →
      d.get? q = d0.dmem.get? q) → Kept d0.dmem d →
      Inv d ∧ (∀ w, WordAt d c.X.cell 8 w → Ready ⟨0, job.tasks, w⟩ d) ∧
        JobHeap σc c.X.T c.X.tbs c.X.off lines H d ∧ ∀ b ∈ H d, ∀ p, InRange b.1 b.2 p → ¬ K.Stk c p)
    (hJ : ∀ p, J p → (¬ K.Stk c p ∧ OffRt σc c.X.T c.X.tbs c.X.off lines p) ∨
      ∃ o, 16 ≤ o ∧ o < K.fsz ∧ p = c.base + BitVec.ofNat 64 o)
    (hcell : ∀ i < c.X.T, ∀ q, InRange (scratchCell (c.X.tbs i) c.X.off) scratchCellBytes q →
      ¬ K.Stk c q ∧ ¬ c.X.Shared lines d0.dmem q)
    (hBf : ∀ q, Bf q → ¬ K.Stk c q ∧ ¬ c.X.Shared lines d0.dmem q)
    (hFr : ∀ p, RtMem σc c.X.T lines d0.dmem p → Fresh p) :
    TrampInLin c.rt Si c.X.T c.X.tbs c.X.off job c.X.cell Inv J Ready H Fresh Bf σc lines st.data := by
  have hk := hA.keep
  have stk : ∀ q, scratchRet st.data Si q → K.Stk c q := fun q hq ↦ scratchRet_stk hI.fr hA.rsp hSi hq
  obtain ⟨hinv, hrdy, hjh, hHs⟩ :=
    hInv _ (fun q hq ↦ hq.elim (fun h ↦ hk.keepOff hI h.1 h.2) fun h ↦ hk.frame q h.2 h.1) hk.kept
  obtain ⟨hrt, htls⟩ := rt_tls_of_pubKeep hI hk hcell
  refine ⟨⟨hinv, hrdy, fun p hp hj ↦ ?_, ⟨hjh, fun b hb p hp hs ↦ hHs b hb p hp (stk p hs)⟩, hrt, htls,
    fun p hp ↦ ?_, fun q hq hb ↦ (hBf q hb).1 (stk q ?_)⟩, fun p hp ↦ hFr p ?_⟩
  · rcases hJ p hj with h | ⟨o, h16, ho, rfl⟩
    · exact h.1 (stk p hp)
    · exact scratchRet_frame hI.fr hA.rsp hSi h16 ho hp
  · rcases hp with hp | hp
    · rcases hJ p hp with h | ⟨o, -, ho, rfl⟩
      · exact h.2
      · exact offRt_of_stk hI hcell (hI.fr.frame_stack ho)
    · exact offRt_of_stk hI hcell (stk p hp)
  · unfold scratch at hq
    unfold scratchRet InRange
    unfold InRange at hq
    omega
  · rcases hp with h1 | h1 | h1
    · exact .inl h1
    · exact .inr (.inl (isNone_of_kept hk.kept h1))
    · exact .inr (.inr h1)

end

end

end ProverX64V3Clmul.Ntt.Transform
