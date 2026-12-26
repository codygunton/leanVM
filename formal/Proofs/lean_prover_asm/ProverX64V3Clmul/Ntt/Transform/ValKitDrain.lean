module

public import ProverX64V3Clmul.Ntt.Transform.ValKit

/-!
# `drain`'s contract in the kit's form, from the pool's for race-free jobs

`kit_drain`: `drain`'s contract for a site the kit runs, with the facts `JobVal` (`ValKit`), from `DrainSpecRaceFree` and the
job's contract.
The pool's contract is only here, so that the definitions and the job's lemmas in `ValKit` do not depend on its form.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.DispKit

@[expose] public section

section
variable [Host] {rt : Runtime} {T : Nat} {cell : BitVec 64} {tbs : Nat → BitVec 64} {off : Nat}
  {job : Job} {w0 : Nat} {eff : Claim → DataMem → DataMem} {Same : DataMem → DataMem → Prop}
  {B : DataMem → BitVec 64 → Prop} {P : BitVec 64 → Prop} {W R : Claim → BitVec 64 → Prop}
  {Inv : DataMem → Prop} {J : BitVec 64 → Prop} {Ready : Claim → DataMem → Prop}
  {Free : BitVec 64 → Prop} {H : DataMem → List (BitVec 64 × Nat)} {Bf : BitVec 64 → Prop}
  {σ : RtState} {lines : Nat → BitVec 64 × Nat}

/-- **`drain`'s contract for a site**, from the pool's for race-free jobs: for a job that meets the
trampoline's contract with `Sd` bytes of stack and the race-free side conditions, whose claims write,
outside the output's bytes `Bf`, nothing (no footprint, no thread-local memory, no block the renaming
moves, no pointer word it renames), `drain` from the counter at `0` meets `DispPost` with `JobVal`. -/
theorem kit_drain {Sd : Nat} {A : BitVec 64 → Prop} (hd : DrainSpecRaceFree rt Sd cell off)
    (hu : UpToBlocks eff Same B P) (hjob : JobSpec rt Sd T tbs off job cell Inv J Ready eff Same H)
    (hH : ∀ d, H d = [])
    (hHR : HeapReads J H) (hcf : Confined eff W R cell) (hif : InvFrame Inv W) (hrf : ReadyFrame Ready W)
    (his : InvSame Same Inv) (hrs : ReadySame Same Ready) (hff : FreeFrame eff Inv Ready Free)
    (hrace : RaceFree W R A) (hat : AtomicWords A) (hcom : CommuteUpTo Same eff)
    (hBf : ∀ q, ¬ Bf q → (∀ c, ¬ W c q) ∧ ¬ Free q ∧ (∀ d, ¬ B d q) ∧ ¬ P q)
    (hcg : CellsGot T tbs off) :
    SpecOrStop (Kraken.label! drainLabel)
      (fun m ↦ DrainPre Sd T job cell 0 w0 m ∧ DrainIn rt Sd T tbs off job Inv J Ready H Bf σ lines m)
      (fun m m' ↦ DispPost (Sd + drainFrame) (InRange (reg m .rdi + BitVec.ofNat 64 poolCounter) 8) Bf rt σ
        T tbs off lines
        (JobVal T job.tasks eff Same Bf Free tbs off H (KeepsLiveJob rt Sd T tbs off job cell Inv J Ready eff Same H))
        m m') := by
  rintro m ⟨hpre, hinv, hall, hhp, hrt, htls, hoff, hsJ, hstk, hcnt⟩
  refine (hd T job 0 w0 eff Same B P W R A Inv J Ready Free σ tbs lines H (fun _ ↦ True) hu (hjob.in hH _) hHR hcf
    hif hrf his hrs hff hrace hat hcom hcg m ⟨hpre, hinv, hall, hhp, hrt, htls, hoff, hsJ, fun _ _ ↦ trivial⟩).mono
    fun _ hpo ↦ hpo.imp_left ?_
  rintro ⟨hpc, hsp, hpost⟩
  have hran := (ProverX64V3Clmul.Runtime.DrainPost.ranInOrder hu hcom hpost).1
  have hget := fun {q : BitVec 64} ↦ ProverX64V3Clmul.Runtime.DrainPost.get?_eq (q := q) hu hcf.1 hpost
  obtain ⟨⟨-, -, -, σ', lines', -, -, -, -, hst, hjh, hkeep, -⟩, hsv, hdf⟩ := hpost
  obtain ⟨cs, d, ht, hs, hso⟩ := hran
  refine ⟨hpc, hsp, hsv, hdf, σ', lines', hst, fun q hq ↦ ?_,
    ⟨cs, d, ht, hs, fun q hb hF hR ↦ hso q ?_⟩, hjh, hkeep⟩
  · obtain ⟨hW, hF, hB, hP⟩ := hBf q fun h ↦ hq (.inr (.inr (.inl h)))
    refine hget ?_ hF hW hB hP
    rintro (h | h | h)
    · exact hq (.inl h)
    · exact hq (.inr (.inl h))
    · exact hq (.inr (.inr (.inr h)))
  · rintro ((h | h | h) | h)
    · exact hstk q h hb
    · exact hcnt q h hb
    · exact hR h
    · exact hF h

end

end

end ProverX64V3Clmul.Ntt.Transform
