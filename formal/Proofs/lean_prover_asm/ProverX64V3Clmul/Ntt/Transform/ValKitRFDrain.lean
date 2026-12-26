module

public import ProverX64V3Clmul.Ntt.Transform.ValKitRF
public import ProverX64V3Clmul.Ntt.Transform.ValKitDrain
public import ProverX64V3Clmul.Ntt.Transform.ValKitLinDrain
public import ProverAsm.Runtime.HeapGhost
public import ProverAsm.Runtime.Order

/-!
# The kit's `drain` for a job with a heap, on both routes

`kit_drain_lin_ok` (from `DrainSpecLinearizable`) and `kit_drain_rf` (from `DrainSpecRaceFree`), with the facts `JobValOld`
(`ValKitRF`).
The pool's contract is only here, so that the definitions and the job's lemmas in `ValKitRF` do not depend on its form.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.DispKit

@[expose] public section

section
variable [Host] {rt : Runtime} {T : Nat} {cell : BitVec 64} {tbs : Nat → BitVec 64} {off : Nat}
  {job : Job} {w0 : Nat} {eff : Claim → DataMem → DataMem} {Same : DataMem → DataMem → Prop}
  {B : DataMem → BitVec 64 → Prop} {P : BitVec 64 → Prop} {W R : Claim → BitVec 64 → Prop}
  {Inv : DataMem → Prop} {J : BitVec 64 → Prop} {Ready : Claim → DataMem → Prop}
  {Free : BitVec 64 → Prop} {H : DataMem → List (BitVec 64 × Nat)} {Fresh Bf : BitVec 64 → Prop}
  {σ : RtState} {lines : Nat → BitVec 64 × Nat}

/-- **`kit_drain_lin` with `HeapOld` of the same run**, for a trampoline whose code keeps the machine's heap `HeapOk`
(`hok`): `kit_drain_lin` for the guarded heap. -/
theorem kit_drain_lin_ok {Sd : Nat} {L : DataMem → List (BitVec 64 × Nat)} {O : List (BitVec 64 × Nat)} {Loc : Type}
    {steps : Claim → List (DataMem × Loc → DataMem × Loc)} {l0 : Claim → Loc} {Pre : DataMem → Prop}
    (hd : DrainSpecLinearizable rt Sd cell off) (hu : UpToBlocks eff Same B P)
    (hjob : JobSpecInLive rt Sd T tbs off job cell Inv J Ready eff Same H Fresh (LiveInHeap T H))
    (hHR : HeapReads J H) (hcf : ConfinedB eff W R B cell) (hif : InvFrameB Inv W B)
    (hrs : ReadySteps Pre Inv l0 Ready steps job.tasks) (his : InvSame Same Inv) (hrsm : ReadySame Same Ready)
    (hff : FreeFrame eff Inv Ready Free) (hL : ∀ d, AlignedWords (L d)) (hO : AlignedWords O)
    (hlin : Linearizable Pre Same steps l0 eff T)
    (hBf : ∀ q, ¬ Bf q → ¬ σ.own q → (∀ i < T, ¬ InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 q) →
      (∀ c, ¬ W c q) ∧ ¬ Free q ∧ (∀ d, ¬ B d q) ∧ ¬ P q)
    (hcg : CellsGot T tbs off) :
    SpecOrStop (Kraken.label! drainLabel)
      (fun m ↦ DrainPre Sd T job cell 0 w0 m ∧
        DrainInLin rt Sd T tbs off job cell L O steps l0 Same Pre Inv J Ready Free H Fresh Bf σ lines m ∧
        StepsRealizedOk rt Sd T tbs off job cell L O steps l0 Same Inv J Ready Free σ lines H m)
      (fun m m' ↦ DispPost (Sd + drainFrame) (InRange (reg m .rdi + BitVec.ofNat 64 poolCounter) 8) Bf rt σ
        T tbs off lines (JobValOld T job.tasks eff Same (drainStk Sd) Free tbs off H) m m') := by
  rintro m ⟨hpre, ⟨hP, hinv, hall, hhp, hrt, htls, hoff, hsJ, hcJ, -, hfr, hb1, hb2⟩, hok⟩
  refine (kit_drain_lin hd hu (hjob.guardHeap (G := H m.dmem) hrt.2.1 htls hfr) hHR.guard hcf hif hrs his hrsm hff hL
    hO hlin hBf hcg m ⟨hpre, hP, hinv, hall, ?_, hrt, htls, hoff, hsJ, hcJ, hok.guard, fun _ h ↦ h, hb1, hb2⟩).mono
    fun _ hpo ↦ hpo.imp_left ?_
  · unfold HeapPre JobHeap HeapOffStack
    rw [guardHeap_entry]
    exact hhp
  · rintro ⟨hpc, hsp, hsv, hdf, σ', lines', hst, h1, hv, hjh, -⟩
    exact ⟨hpc, hsp, hsv, hdf, σ', lines', hst, h1, hv, (heapOld_of_guard hst.1.2.1 hjh).2⟩

/-- **`drain`'s contract for a race-free job with a heap**, in the kit's form, from `DrainSpecRaceFree` for the guarded
heap: the claims of a tiling in an order that keeps each worker's claims (`Reorder`, so a permutation), up to `Same`,
with the heap in place and `HeapOld`: `JobValOld`. `kit_drain` asks `H d = []`; this one takes any heap. -/
theorem kit_drain_rf {Sd : Nat} {A : BitVec 64 → Prop} (hd : DrainSpecRaceFree rt Sd cell off)
    (hu : UpToBlocks eff Same B P)
    (hjob : JobSpecInLive rt Sd T tbs off job cell Inv J Ready eff Same H Fresh (LiveInHeap T H))
    (hHR : HeapReads J H) (hcf : Confined eff W R cell) (hif : InvFrame Inv W) (hrf : ReadyFrame Ready W)
    (his : InvSame Same Inv) (hrs : ReadySame Same Ready) (hff : FreeFrame eff Inv Ready Free)
    (hrace : RaceFree W R A) (hat : AtomicWords A) (hcom : CommuteUpTo Same eff)
    (hBf : ∀ q, ¬ Bf q → ¬ σ.own q → (∀ i < T, ¬ InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 q) →
      (∀ c, ¬ W c q) ∧ ¬ Free q ∧ (∀ d, ¬ B d q) ∧ ¬ P q)
    (hcg : CellsGot T tbs off) :
    SpecOrStop (Kraken.label! drainLabel)
      (fun m ↦ DrainPre Sd T job cell 0 w0 m ∧ DrainInRF rt Sd T tbs off job Inv J Ready H Fresh Bf σ lines m)
      (fun m m' ↦ DispPost (Sd + drainFrame) (InRange (reg m .rdi + BitVec.ofNat 64 poolCounter) 8) Bf rt σ
        T tbs off lines (JobValOld T job.tasks eff Same (drainStk Sd) Free tbs off H) m m') := by
  rintro m ⟨hpre, ⟨hinv, hall, hhp, hrt, htls, hoff, hsJ, -, -⟩, hfr⟩
  refine (hd T job 0 w0 eff Same B P W R A Inv J Ready Free σ tbs lines _ _ hu
    (hjob.guardHeap (G := H m.dmem) hrt.2.1 htls hfr).jobSpecIn hHR.guard hcf hif hrf his hrs hff hrace hat hcom hcg m
    ⟨hpre, hinv, hall, ?_, hrt, htls, hoff, hsJ, fun _ h ↦ h⟩).mono
    fun _ hpo ↦ hpo.imp_left ?_
  · unfold HeapPre JobHeap HeapOffStack
    rw [guardHeap_entry]
    exact hhp
  · rintro ⟨hpc, hsp, ⟨cs, π, d, σ', lines', ht, hp, hs, hso, hst, hjh, -⟩, hsv, hdf⟩
    obtain ⟨h1, h2⟩ := drain_frame hu (fun cl d q hq ↦ hcf.1 cl d q fun h ↦ hq (.inl h)) hBf hs hso
    exact ⟨hpc, hsp, hsv, hdf, σ', lines', hst, h1, ⟨cs, π, d, ht, hp.perm.symm, hs, h2⟩,
      (heapOld_of_guard hst.1.2.1 hjh).2⟩

end

end

end ProverX64V3Clmul.Ntt.Transform
