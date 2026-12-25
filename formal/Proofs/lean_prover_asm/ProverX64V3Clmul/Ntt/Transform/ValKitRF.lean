module

public import ProverX64V3Clmul.Ntt.Transform.ValKitLin
public import ProverAsm.Runtime.Order

/-!
# Lane B's held race-free family as named premises, and the kit's `drain` for a job with a heap

CONDITIONAL. Lane B's race-free family (`drafts/racefree-family/`, drafts 01 to 03) proposes changes to the
trusted contracts of `drain` (`Statement/Runtime/Pool.lean`). The drafts are HELD: not approved. This file does
not change the statement. It restates the drafts proof-side, on lane A's line (no `Stp`, no `CounterSep`), as
definitions that the hand-over's results take as OPEN premises. No result discharges them by assumption, and they
get no closure or milestone credit until the actual runtime contract and a witness discharge them. They must not
become hypotheses of `Statement/Theorems.lean` or of an end theorem.

- `RaceFreeLive01` (draft 01, with draft 02's clause): `DrainSpecRaceFree` with ONE bound `Live` on each claim's
  live blocks, fixed by the caller before `drain` runs (the job's contract `JobSpecInLive … Live`), and the post
  `DrainPost01`. In it the claims hand out no block they keep but scratch lines if `Live` says so (`KeepsBound01`),
  each new block is in the heap or a scratch line if `Live` bounds the claims by the heap (`HeapBound01`), and the
  heap gains only blocks that were not live or old scratch lines from `drain`'s entry to its return (`HeapOld02`,
  draft 02).
- `DrainSpecLinearizable03` (draft 03): `DrainSpecLinearizable` with the post `DrainPostAnyOrder03`, which adds
  `HeapOldAny03`.

ONE SHARED EXECUTION: each post states its clauses inside the single `∃ cs π d σ' lines'` of the one run that
`drain`'s contract describes, never as a separate premise quantified over another run. The single-witness issue
of the family (the README's "Witness choice") stays OPEN: these premises state it, they do not solve it.

The kit's form: `kit_drain_rf` (`drain` for a race-free job with a heap, which `kit_drain` cannot take since it
asks `H d = []`) and `kit_drain_lin03`, both with the facts `JobValLinOld`: `JobValLin` and `HeapOld` of the same
run.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.DispKit

@[expose] public section

/-! ## The held family, restated proof-side (open premises) -/

/-- Draft 01 (HELD): every claim that meets the bound `Live` hands out no block it keeps but scratch lines. A fact
about `Live` alone. -/
def KeepsBound01 (T : Nat) (Live : LiveBound) : Prop :=
  ∀ σ lines σ' lines' m m', Live σ lines σ' lines' m m' → NewLiveIn σ σ' T lines lines' []

/-- Draft 01 (HELD): every claim that meets the bound `Live` leaves live, among the blocks it allocated or the old
scratch lines, only blocks of the heap `H` or scratch lines, and drops no block of the heap (`LiveInHeap`). -/
def HeapBound01 (T : Nat) (H : DataMem → List (BitVec 64 × Nat)) (Live : LiveBound) : Prop :=
  ∀ σ lines σ' lines' m m', Live σ lines σ' lines' m m' → LiveInHeap T H σ lines σ' lines' m m'

/-- Draft 02's clause (HELD), `HeapOld` from `drain`'s entry to its return on the race-free route. Named so the
ledger can track it; it is a conjunct of `DrainPost01`'s one run. -/
abbrev HeapOld02 (H : DataMem → List (BitVec 64 × Nat)) (σ : RtState) (T : Nat)
    (lines lines' : Nat → BitVec 64 × Nat) (m m' : MachineData) : Prop :=
  HeapOld H σ T lines lines' m m'

/-- Draft 03's clause (HELD), `HeapOld` from `drain`'s entry to its return on the linearizable route. Named so the
ledger can track it; it is a conjunct of `DrainPostAnyOrder03`'s one run. -/
abbrev HeapOldAny03 (H : DataMem → List (BitVec 64 × Nat)) (σ : RtState) (T : Nat)
    (lines lines' : Nat → BitVec 64 × Nat) (m m' : MachineData) : Prop :=
  HeapOld H σ T lines lines' m m'

section
variable [Kraken.Labels]

/-- **`DrainPost` as drafts 01 and 02 propose it** (HELD), on lane A's line: `Keep` replaced by the two clauses on
`Live` (`KeepsBound01`, `HeapBound01`) and `HeapOld02` added, all in the one run's `∃`. -/
def DrainPost01 (S T : Nat) (job : Job) (c : Nat) (eff : Claim → DataMem → DataMem)
    (Same : DataMem → DataMem → Prop) (Free : BitVec 64 → Prop) (rt : Runtime) (σ : RtState)
    (tbs : Nat → BitVec 64) (off : Nat) (lines : Nat → BitVec 64 × Nat)
    (H : DataMem → List (BitVec 64 × Nat)) (Live : LiveBound) (m m' : MachineData) : Prop :=
  let p := reg m .rdi
  (∃ cs π d σ' lines', Tiles T c job.tasks cs ∧ Reorder cs π ∧ Same d (runClaims eff π m.dmem) ∧
    SameOutside d m'.dmem (fun q ↦ scratch m (S + drainFrame) q ∨
      InRange (p + BitVec.ofNat 64 poolCounter) 8 q ∨ Free q ∨
      (RtMem σ T lines m.dmem q ∧ ¬ NewLive σ σ' T lines lines' q)) ∧
    RtStep rt T tbs off σ lines σ' lines' m m' ∧ JobHeap σ' T tbs off lines' H m'.dmem ∧
    HeapOld02 H σ T lines lines' m m' ∧
    (KeepsBound01 T Live → NewLiveIn σ σ' T lines lines' []) ∧
    (HeapBound01 T H Live → NewLiveIn σ σ' T lines lines' (H m'.dmem)) ∧ HoleKept m m') ∧
    Saved m m' ∧ m'.df = false

/-- **`DrainPostAnyOrder` as draft 03 proposes it** (HELD): `HeapOldAny03` added in the one run's `∃`. -/
def DrainPostAnyOrder03 (S T : Nat) (job : Job) (c : Nat)
    (eff : Claim → DataMem → DataMem) (Same : DataMem → DataMem → Prop) (Free : BitVec 64 → Prop)
    (rt : Runtime) (σ : RtState) (tbs : Nat → BitVec 64) (off : Nat)
    (lines : Nat → BitVec 64 × Nat) (H : DataMem → List (BitVec 64 × Nat)) (m m' : MachineData) : Prop :=
  let p := reg m .rdi
  (∃ cs π d σ' lines', Tiles T c job.tasks cs ∧ π.Perm cs ∧ Same d (runClaims eff π m.dmem) ∧
    SameOutside d m'.dmem (fun q ↦ scratch m (S + drainFrame) q ∨
      InRange (p + BitVec.ofNat 64 poolCounter) 8 q ∨ Free q ∨
      (RtMem σ T lines m.dmem q ∧ ¬ NewLive σ σ' T lines lines' q)) ∧
    RtStep rt T tbs off σ lines σ' lines' m m' ∧ JobHeap σ' T tbs off lines' H m'.dmem ∧
    HeapOldAny03 H σ T lines lines' m m' ∧
    NewLiveIn σ σ' T lines lines' (H m'.dmem) ∧ HoleKept m m') ∧
    Saved m m' ∧ m'.df = false

end

section
variable [Host]

/-- **`RaceFreeLive01`: `DrainSpecRaceFree` as drafts 01 and 02 propose it** (HELD, an OPEN premise; it changes
the guarantee `drain`'s race-free contract assumes). The job's contract bounds each claim's live blocks by one
`Live` that the caller fixes before `drain` runs (`JobSpecInLive … Fresh Live`); the post is `DrainPost01` at
that `Live`, so every clause (draft 02's `HeapOld02` included) is a fact of the one run. Restated on lane A's
line: lane A's `DrainSpecRaceFree` has no stops `Stp` and no counter clauses, so neither has this. The family's
single-witness issue stays open. -/
def RaceFreeLive01 (rt : Runtime) (S : Nat) (cell : BitVec 64) (off : Nat) : Prop :=
  ∀ (T : Nat) (job : Job) (c w0 : Nat) (eff : Claim → DataMem → DataMem)
    (Same : DataMem → DataMem → Prop) (B : DataMem → BitVec 64 → Prop) (P : BitVec 64 → Prop)
    (W R : Claim → BitVec 64 → Prop) (A : BitVec 64 → Prop) (Inv : DataMem → Prop)
    (J : BitVec 64 → Prop) (Ready : Claim → DataMem → Prop) (Free : BitVec 64 → Prop)
    (σ : RtState) (tbs : Nat → BitVec 64) (lines : Nat → BitVec 64 × Nat)
    (H : DataMem → List (BitVec 64 × Nat)) (Fresh : BitVec 64 → Prop) (Live : LiveBound),
    UpToBlocks eff Same B P → JobSpecInLive rt S T tbs off job cell Inv J Ready eff Same H Fresh Live →
      HeapReads J H →
      Confined eff W R cell → InvFrame Inv W → ReadyFrame Ready W → InvSame Same Inv →
      ReadySame Same Ready → FreeFrame eff Inv Ready Free → RaceFree W R A → AtomicWords A →
      CommuteUpTo Same eff →
      SpecOrStop (Kraken.label! drainLabel)
        (fun m ↦ DrainPre S T job cell c w0 m ∧ Inv m.dmem ∧ AllReady T job c Ready m.dmem ∧
          HeapPre (S + drainFrame) σ T tbs off lines H m ∧
          RtAt rt σ m.dmem ∧ TlsScratch σ T tbs off lines m.dmem ∧
          (∀ p, J p ∨ scratchRet m (S + drainFrame) p → OffRt σ T tbs off lines p) ∧
          (∀ p, scratchRet m (S + drainFrame) p → ¬ J p) ∧
          ∀ p, RtMem σ T lines m.dmem p → Fresh p)
        (DrainPost01 S T job c eff Same Free rt σ tbs off lines H Live)

/-- **`DrainSpecLinearizable03`: `DrainSpecLinearizable` as draft 03 proposes it** (HELD, an OPEN premise): the
post `DrainPostAnyOrder03`, whose `HeapOldAny03` is a fact of the one run. It replaces the hand-over's former
`HoHeapOld`, which asked `HeapOld` of every run with `drain`'s facts. The family's single-witness issue stays
open. -/
def DrainSpecLinearizable03 (rt : Runtime) (S : Nat) (cell : BitVec 64) (off : Nat) : Prop :=
  ∀ (T : Nat) (job : Job) (c w0 : Nat) (eff : Claim → DataMem → DataMem)
    (Same : DataMem → DataMem → Prop) (B : DataMem → BitVec 64 → Prop) (P : BitVec 64 → Prop)
    (W R : Claim → BitVec 64 → Prop) (L : DataMem → List (BitVec 64 × Nat)) (O : List (BitVec 64 × Nat))
    (Loc : Type) (steps : Claim → List (DataMem × Loc → DataMem × Loc)) (l0 : Claim → Loc)
    (Pre Inv : DataMem → Prop) (J : BitVec 64 → Prop) (Ready : Claim → DataMem → Prop)
    (Free : BitVec 64 → Prop) (σ : RtState) (tbs : Nat → BitVec 64)
    (lines : Nat → BitVec 64 × Nat) (H : DataMem → List (BitVec 64 × Nat)) (Fresh : BitVec 64 → Prop),
    UpToBlocks eff Same B P →
      JobSpecInLive rt S T tbs off job cell Inv J Ready eff Same H Fresh (LiveInHeap T H) →
      HeapReads J H →
      ConfinedB eff W R B cell → InvFrameB Inv W B → ReadySteps Pre Inv l0 Ready steps job.tasks → InvSame Same Inv →
      ReadySame Same Ready → FreeFrame eff Inv Ready Free →
      (∀ d, AlignedWords (L d)) → AlignedWords O → Linearizable Pre Same steps l0 eff T →
      SpecOrStop (Kraken.label! drainLabel)
        (fun m ↦ DrainPre S T job cell c w0 m ∧ Pre m.dmem ∧ Inv m.dmem ∧
          AllReady T job c Ready m.dmem ∧ HeapPre (S + drainFrame) σ T tbs off lines H m ∧
          RtAt rt σ m.dmem ∧ TlsScratch σ T tbs off lines m.dmem ∧
          (∀ p, J p ∨ scratchRet m (S + drainFrame) p → OffRt σ T tbs off lines p) ∧
          (∀ p, scratchRet m (S + drainFrame) p → ¬ J p) ∧
          (∀ p, InRange (reg m .rdi + BitVec.ofNat 64 poolCounter) 8 p → ¬ J p) ∧
          StepsRealized rt S T tbs off job cell L O steps l0 Same Inv J Ready Free σ lines H m ∧
          ∀ p, RtMem σ T lines m.dmem p → Fresh p)
        (DrainPostAnyOrder03 S T job c eff Same Free rt σ tbs off lines H)

end

/-! ## The kit's facts with `HeapOld` of the same run -/

section
variable [Kraken.Labels]

/-- **What a job's dispatch did, with its heap's gain**: `JobValLin` and `HeapOld` of the same run (`σ'`,
`lines'`, `m'`). -/
def JobValLinOld (T n : Nat) (eff : Claim → DataMem → DataMem) (Same : DataMem → DataMem → Prop)
    (Stk : MachineData → BitVec 64 → Prop) (Free : BitVec 64 → Prop) (tbs : Nat → BitVec 64) (off : Nat)
    (H : DataMem → List (BitVec 64 × Nat)) (σ : RtState) (lines : Nat → BitVec 64 × Nat) (σ' : RtState)
    (lines' : Nat → BitVec 64 × Nat) (m m' : MachineData) : Prop :=
  JobValLin T n eff Same Stk Free tbs off H σ lines σ' lines' m m' ∧ HeapOld H σ T lines lines' m m'

/-- `JobValLinOld` with more of the call's own bytes. -/
theorem JobValLinOld.mono_stk {T n : Nat} {eff : Claim → DataMem → DataMem} {Same : DataMem → DataMem → Prop}
    {Stk Stk' : MachineData → BitVec 64 → Prop} {Free : BitVec 64 → Prop} {tbs : Nat → BitVec 64} {off : Nat}
    {H : DataMem → List (BitVec 64 × Nat)} {σ σ' : RtState} {lines lines' : Nat → BitVec 64 × Nat}
    {m m' : MachineData} (h : JobValLinOld T n eff Same Stk Free tbs off H σ lines σ' lines' m m')
    (hS : ∀ q, Stk m q → Stk' m q) : JobValLinOld T n eff Same Stk' Free tbs off H σ lines σ' lines' m m' :=
  ⟨h.1.mono_stk hS, h.2⟩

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

/-- **`kit_drain_lin` with draft 03's clause**: from the OPEN premise `DrainSpecLinearizable03`, `drain`'s contract
in the kit's form with `JobValLinOld`, `HeapOld` of the same run as `JobValLin`. CONDITIONAL on draft 03. -/
theorem kit_drain_lin03 {Sd : Nat} {L : DataMem → List (BitVec 64 × Nat)} {O : List (BitVec 64 × Nat)} {Loc : Type}
    {steps : Claim → List (DataMem × Loc → DataMem × Loc)} {l0 : Claim → Loc} {Pre : DataMem → Prop}
    (hd : DrainSpecLinearizable03 rt Sd cell off) (hu : UpToBlocks eff Same B P)
    (hjob : JobSpecInLive rt Sd T tbs off job cell Inv J Ready eff Same H Fresh (LiveInHeap T H))
    (hHR : HeapReads J H) (hcf : ConfinedB eff W R B cell) (hif : InvFrameB Inv W B)
    (hrs : ReadySteps Pre Inv l0 Ready steps job.tasks) (his : InvSame Same Inv) (hrsm : ReadySame Same Ready)
    (hff : FreeFrame eff Inv Ready Free) (hL : ∀ d, AlignedWords (L d)) (hO : AlignedWords O)
    (hlin : Linearizable Pre Same steps l0 eff T)
    (hBf : ∀ q, ¬ Bf q → ¬ σ.own q → (∀ i < T, ¬ InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 q) →
      (∀ c, ¬ W c q) ∧ ¬ Free q ∧ (∀ d, ¬ B d q) ∧ ¬ P q) :
    SpecOrStop (Kraken.label! drainLabel)
      (fun m ↦ DrainPre Sd T job cell 0 w0 m ∧
        DrainInLin rt Sd T tbs off job cell L O steps l0 Same Pre Inv J Ready Free H Fresh Bf σ lines m)
      (fun m m' ↦ DispPost (Sd + drainFrame) (InRange (reg m .rdi + BitVec.ofNat 64 poolCounter) 8) Bf rt σ
        T tbs off lines (JobValLinOld T job.tasks eff Same (drainStk Sd) Free tbs off H) m m') := by
  rintro m ⟨hpre, hP, hinv, hall, hhp, hrt, htls, hoff, hsJ, hcJ, hreal, hfr, -, -⟩
  refine (hd T job 0 w0 eff Same B P W R L O Loc steps l0 Pre Inv J Ready Free σ tbs lines H Fresh hu hjob hHR hcf
    hif hrs his hrsm hff hL hO hlin m ⟨hpre, hP, hinv, hall, hhp, hrt, htls, hoff, hsJ, hcJ, hreal, hfr⟩).mono
    fun _ hpo ↦ hpo.imp_left ?_
  rintro ⟨hpc, hsp, ⟨cs, π, d, σ', lines', ht, hp, hs, hso, hst, hjh, hold, hnl, -⟩, hsv, hdf⟩
  obtain ⟨h1, h2⟩ := drain_frame hu hcf.1 hBf hs hso
  exact ⟨hpc, hsp, hsv, hdf, σ', lines', hst, h1, ⟨⟨cs, π, d, ht, hp, hs, h2⟩, hjh, hnl⟩, hold⟩

/-- **`drain`'s precondition beyond `DrainPre` for a race-free job with a heap**: `DrainIn` (the job's heap in
place and off `drain`'s stack) and the memory the runtime could hand out among `Fresh`. -/
def DrainInRF (rt : Runtime) (Sd T : Nat) (tbs : Nat → BitVec 64) (off : Nat) (job : Job)
    (Inv : DataMem → Prop) (J : BitVec 64 → Prop) (Ready : Claim → DataMem → Prop)
    (H : DataMem → List (BitVec 64 × Nat)) (Fresh Bf : BitVec 64 → Prop) (σ : RtState)
    (lines : Nat → BitVec 64 × Nat) (m : MachineData) : Prop :=
  DrainIn rt Sd T tbs off job Inv J Ready H Bf σ lines m ∧ ∀ p, RtMem σ T lines m.dmem p → Fresh p

/-- **`drain`'s contract for a race-free job with a heap**, in the kit's form, from the OPEN premise
`RaceFreeLive01` at the bound `LiveInHeap T H` (the job's contract `JobSpecInLive … (LiveInHeap T H)`, which the
hand-over's states): the claims of a tiling in an order that keeps each worker's claims (`Reorder`, so a
permutation), up to `Same`, with the heap in place, each block new and kept in the heap or a scratch line
(`HeapBound01` holds of `LiveInHeap` itself), and `HeapOld02`: `JobValLinOld`. `kit_drain` asks `H d = []`; this
one takes any heap. CONDITIONAL on drafts 01 and 02. -/
theorem kit_drain_rf {Sd : Nat} {A : BitVec 64 → Prop} (hd : RaceFreeLive01 rt Sd cell off)
    (hu : UpToBlocks eff Same B P)
    (hjob : JobSpecInLive rt Sd T tbs off job cell Inv J Ready eff Same H Fresh (LiveInHeap T H))
    (hHR : HeapReads J H) (hcf : Confined eff W R cell) (hif : InvFrame Inv W) (hrf : ReadyFrame Ready W)
    (his : InvSame Same Inv) (hrs : ReadySame Same Ready) (hff : FreeFrame eff Inv Ready Free)
    (hrace : RaceFree W R A) (hat : AtomicWords A) (hcom : CommuteUpTo Same eff)
    (hBf : ∀ q, ¬ Bf q → ¬ σ.own q → (∀ i < T, ¬ InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 q) →
      (∀ c, ¬ W c q) ∧ ¬ Free q ∧ (∀ d, ¬ B d q) ∧ ¬ P q) :
    SpecOrStop (Kraken.label! drainLabel)
      (fun m ↦ DrainPre Sd T job cell 0 w0 m ∧ DrainInRF rt Sd T tbs off job Inv J Ready H Fresh Bf σ lines m)
      (fun m m' ↦ DispPost (Sd + drainFrame) (InRange (reg m .rdi + BitVec.ofNat 64 poolCounter) 8) Bf rt σ
        T tbs off lines (JobValLinOld T job.tasks eff Same (drainStk Sd) Free tbs off H) m m') := by
  rintro m ⟨hpre, ⟨hinv, hall, hhp, hrt, htls, hoff, hsJ, -, -⟩, hfr⟩
  refine (hd T job 0 w0 eff Same B P W R A Inv J Ready Free σ tbs lines H Fresh (LiveInHeap T H) hu hjob hHR hcf
    hif hrf his hrs hff hrace hat hcom m ⟨hpre, hinv, hall, hhp, hrt, htls, hoff, hsJ, hfr⟩).mono
    fun _ hpo ↦ hpo.imp_left ?_
  rintro ⟨hpc, hsp, ⟨cs, π, d, σ', lines', ht, hp, hs, hso, hst, hjh, hold, -, hnl, -⟩, hsv, hdf⟩
  obtain ⟨h1, h2⟩ := drain_frame hu (fun cl d q hq ↦ hcf.1 cl d q fun h ↦ hq (.inl h)) hBf hs hso
  exact ⟨hpc, hsp, hsv, hdf, σ', lines', hst, h1,
    ⟨⟨cs, π, d, ht, hp.perm.symm, hs, h2⟩, hjh, hnl fun _ _ _ _ _ _ h ↦ h⟩, hold⟩

end

end

end ProverX64V3Clmul.Ntt.Transform
