module

public import ProverX64V3Clmul.Ntt.Transform.ValKitLin
public import ProverAsm.Runtime.HeapGhost
public import ProverAsm.Runtime.Order

/-!
# The kit's `drain` for a job with a heap, on both routes, with `HeapOld`

The hand-over's end needs, of `drain`'s one run, the claims' memory, the job's heap in place and the heap's gain
(`HeapOld`): `JobValOld`. Both routes give it from the runtime's contracts as they are.

- `kit_drain_lin_ok`: the linearizable route (`DrainSpecLinearizable`). `HeapOld` comes from the guarded heap
  (`Runtime/HeapGhost`), for a trampoline whose code keeps the machine's heap `HeapOk` (`StepsRealizedOk`, a fact of
  the prover's own code, not of `drain`).
- `kit_drain_rf`: the race-free route (`DrainSpecRaceFree`), `HeapOld` from the guarded heap too.

`JobValOld` does not bound the new live blocks by the heap (`NewLiveIn` with `H m'`): `DrainSpecRaceFree` gives that
only for a job that keeps the live blocks (`KeepsLiveJob`). So `transform`'s post states contents only for the new
blocks of the final heap (`TransformPostAt`).
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.DispKit

@[expose] public section

/-! ## The kit's facts with `HeapOld` of the same run -/

section
variable [Kraken.Labels]

/-- **What a job's dispatch did, with its heap's gain** (`DispPost`'s `Val`): the claims' memory as `JobValLin` states
it, the job's heap in place, and `HeapOld`, all of the same run (`σ'`, `lines'`, `m'`). -/
def JobValOld (T n : Nat) (eff : Claim → DataMem → DataMem) (Same : DataMem → DataMem → Prop)
    (Stk : MachineData → BitVec 64 → Prop) (Free : BitVec 64 → Prop) (tbs : Nat → BitVec 64) (off : Nat)
    (H : DataMem → List (BitVec 64 × Nat)) (σ : RtState) (lines : Nat → BitVec 64 × Nat) (σ' : RtState)
    (lines' : Nat → BitVec 64 × Nat) (m m' : MachineData) : Prop :=
  (∃ cs π d, Tiles T 0 n cs ∧ π.Perm cs ∧ Same d (runClaims eff π m.dmem) ∧
    SameOutside d m'.dmem (fun q ↦ Stk m q ∨ Free q ∨ (RtMem σ T lines m.dmem q ∧ ¬ NewLive σ σ' T lines lines' q))) ∧
  JobHeap σ' T tbs off lines' H m'.dmem ∧ HeapOld H σ T lines lines' m m'

/-- `JobValOld` with more of the call's own bytes. -/
theorem JobValOld.mono_stk {T n : Nat} {eff : Claim → DataMem → DataMem} {Same : DataMem → DataMem → Prop}
    {Stk Stk' : MachineData → BitVec 64 → Prop} {Free : BitVec 64 → Prop} {tbs : Nat → BitVec 64} {off : Nat}
    {H : DataMem → List (BitVec 64 × Nat)} {σ σ' : RtState} {lines lines' : Nat → BitVec 64 × Nat}
    {m m' : MachineData} (h : JobValOld T n eff Same Stk Free tbs off H σ lines σ' lines' m m')
    (hS : ∀ q, Stk m q → Stk' m q) : JobValOld T n eff Same Stk' Free tbs off H σ lines σ' lines' m m' :=
  let ⟨⟨cs, π, d, ht, hp, hs, hso⟩, h2⟩ := h
  ⟨⟨cs, π, d, ht, hp, hs, fun q hq ↦ hso q fun h' ↦ hq (h'.imp_left (hS q))⟩, h2⟩

omit [Kraken.Labels] in
/-- **`drain`'s memory frame in the kit's form**: from a post's run (`Same d (runClaims eff π m)`, `d` the end's
memory off `drain`'s own bytes, `Free` and the runtime's memory but for blocks new and kept), for claims that
write, outside the output's bytes `Bf` and the memory the runtime could change, nothing: the end's memory is the
start's off `drain`'s stack, the counter, `Bf` and `RtMem` (`DispPost`'s frame), and `d` off `drainStk` (the
frame `JobValLin` states). -/
theorem drain_frame {Sd T : Nat} {eff : Claim → DataMem → DataMem} {Same : DataMem → DataMem → Prop}
    {B : DataMem → BitVec 64 → Prop} {P : BitVec 64 → Prop} {W : Claim → BitVec 64 → Prop}
    {Free Bf : BitVec 64 → Prop} {σ σ' : RtState} {lines lines' : Nat → BitVec 64 × Nat}
    {m m' : MachineData} {π : List Claim} {d : DataMem}
    (hu : UpToBlocks eff Same B P) (hw : ∀ cl d, SameOutside d (eff cl d) (fun p ↦ W cl p ∨ B (eff cl d) p))
    (hBf : ∀ q, ¬ Bf q → ¬ σ.own q → (∀ i < T, ¬ InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 q) →
      (∀ c, ¬ W c q) ∧ ¬ Free q ∧ (∀ d, ¬ B d q) ∧ ¬ P q)
    (hs : Same d (runClaims eff π m.dmem))
    (hso : SameOutside d m'.dmem (fun q ↦ scratch m (Sd + drainFrame) q ∨
      InRange (reg m .rdi + BitVec.ofNat 64 poolCounter) 8 q ∨ Free q ∨
      (RtMem σ T lines m.dmem q ∧ ¬ NewLive σ σ' T lines lines' q))) :
    SameOutside m.dmem m'.dmem (fun q ↦ scratch m (Sd + drainFrame) q ∨
      InRange (reg m .rdi + BitVec.ofNat 64 poolCounter) 8 q ∨ Bf q ∨ RtMem σ T lines m.dmem q) ∧
    SameOutside d m'.dmem (fun q ↦ drainStk Sd m q ∨ Free q ∨
      (RtMem σ T lines m.dmem q ∧ ¬ NewLive σ σ' T lines lines' q)) := by
  refine ⟨fun q hq ↦ ?_, fun q hq ↦ hso q fun h ↦ hq ?_⟩
  · obtain ⟨hW, hF, hB, hP'⟩ := hBf q (fun h ↦ hq (.inr (.inr (.inl h)))) (fun h ↦ hq (.inr (.inr (.inr (.inl h)))))
      fun i hi h ↦ hq (.inr (.inr (.inr (.inr (.inr ⟨i, hi, h⟩)))))
    rw [hso q fun h ↦ ?_, hu.agree _ _ hs q (hB _) (hB _) hP']
    · exact ProverX64V3Clmul.Runtime.runClaims_get?_of (W := fun c p ↦ W c p ∨ ∃ d, B d p)
        (fun c d p hp ↦ hw c d p fun h ↦ hp (h.imp_right fun h ↦ ⟨_, h⟩))
        (fun c h ↦ h.elim (hW c) fun ⟨d, h⟩ ↦ hB d h) π m.dmem
    · rcases h with h | h | h | h
      · exact hq (.inl h)
      · exact hq (.inr (.inl h))
      · exact hF h
      · exact hq (.inr (.inr (.inr h.1)))
  · rcases h with h | h | h | h
    · exact .inl (.inl h)
    · exact .inl (.inr h)
    · exact .inr (.inl h)
    · exact .inr (.inr h)

end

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

/-- **`drain`'s precondition beyond `DrainPre` for a race-free job with a heap**: `DrainIn` (the job's heap in
place and off `drain`'s stack) and the memory the runtime could hand out among `Fresh`. -/
def DrainInRF (rt : Runtime) (Sd T : Nat) (tbs : Nat → BitVec 64) (off : Nat) (job : Job)
    (Inv : DataMem → Prop) (J : BitVec 64 → Prop) (Ready : Claim → DataMem → Prop)
    (H : DataMem → List (BitVec 64 × Nat)) (Fresh Bf : BitVec 64 → Prop) (σ : RtState)
    (lines : Nat → BitVec 64 × Nat) (m : MachineData) : Prop :=
  DrainIn rt Sd T tbs off job Inv J Ready H Bf σ lines m ∧ ∀ p, RtMem σ T lines m.dmem p → Fresh p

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
