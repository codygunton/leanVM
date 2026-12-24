module

public import Bridge.ProverAsm.Statement.Prove
public import ProverAsm.Runtime.Drain

/-!
# Dispatches that stop only on an allocation failure

The pool's contracts (`JobSpec`, `JobSpecIn`, `DrainSpecRaceFree`, `DrainSpecLinearizable`,
`Bridge/ProverAsm/Statement/Runtime/Pool.lean`) let a claim and `drain` reach any stop entry
(`SpecOrStop`). A contract that only an allocation failure may end (`SpecOrAlloc`, decision 14(c))
and that dispatches needs more: that a claim and `drain` stop only on an allocation failure
(`AtAllocFailure`).

`DrainStopsAlloc` is that, as a named hypothesis of the proofs that dispatch on the opening's path
(the WHIR opening's callees), until decision 14(c) restates the pool's contracts: the same contracts,
each `SpecOrStop` a `SpecOrAlloc`, and a job's contract (`JobSpecAlloc`, `JobSpecInAlloc`) a
`SpecOrAlloc` too. The claims' contracts are the jobs' proofs' own obligations; `drain`'s is the
hypothesis. It is pending in lane B's ledger ("DrainStopsAlloc, pending 14(c)").

`DrainSpecAllocatingAlloc` is the same for the third route, jobs whose claims allocate and keep
blocks (`step_sums`' `BitFold`s): `DrainSpecAllocating` with `SpecOrAlloc` for `SpecOrStop`, its
trampoline's contract `AllocJobSpecAlloc`. Both state one thing more than the trusted forms: the
blocks' shape `Bk c bs`, which the trampoline's post states of the blocks `bs` claim `c` keeps and
`drain` carries claim by claim (`∀ c ∈ π, Bk c (gs c)`). `DrainSpecAllocating` states the blocks `gs`
only existentially, pairwise apart and new, so a site cannot tell their count and sizes, which its
effect needs (an effect confined to the blocks writes only inside them). `Bk` is generic: a site
states its own (the folds site: two blocks a task, a `BitFold`'s two sizes). The trusted
`DrainSpecAllocating` is to gain the same `Bk` when decision 14(c) restates the pool's contracts.
Until then it is a named hypothesis, pending as `DrainStopsAlloc` is.
-/

namespace ProverAsm.Runtime

open NativeRustcX64
open ProverAsm.Statement (SpecOrAlloc)

@[expose] public section

/-- **The trampoline's contract, stopping only on an allocation failure**: `JobSpec` with
`SpecOrAlloc` for `SpecOrStop`. -/
def JobSpecAlloc [Host] (rt : Runtime) (S T : Nat) (tbs : Nat → BitVec 64) (off : Nat) (job : Job)
    (cell : BitVec 64) (Inv : DataMem → Prop) (J : BitVec 64 → Prop)
    (Ready : Claim → DataMem → Prop) (eff : Claim → DataMem → DataMem)
    (Same : DataMem → DataMem → Prop) (H : DataMem → List (BitVec 64 × Nat)) : Prop :=
  ∀ c, ClaimOf T job.tasks c → ∀ σ lines, SpecOrAlloc job.entry
    (JobPre rt S T tbs off job cell Inv J Ready H c σ lines)
    (fun m m' ↦ ∃ σ' lines', ClaimPost S eff Same σ σ' T lines lines' c m m' ∧
      RtStep rt T tbs off σ lines σ' lines' m m' ∧ JobHeap σ' T tbs off lines' H m'.dmem)

/-- `JobSpecIn` with `SpecOrAlloc` for `SpecOrStop`. -/
def JobSpecInAlloc [Host] (rt : Runtime) (S T : Nat) (tbs : Nat → BitVec 64) (off : Nat) (job : Job)
    (cell : BitVec 64) (Inv : DataMem → Prop) (J : BitVec 64 → Prop)
    (Ready : Claim → DataMem → Prop) (eff : Claim → DataMem → DataMem)
    (Same : DataMem → DataMem → Prop) (H : DataMem → List (BitVec 64 × Nat)) (Fresh : BitVec 64 → Prop) :
    Prop :=
  ∀ c, ClaimOf T job.tasks c → ∀ σ lines, SpecOrAlloc job.entry
    (fun m ↦ JobPre rt S T tbs off job cell Inv J Ready H c σ lines m ∧
      ∀ p, RtMem σ T lines m.dmem p → Fresh p)
    (fun m m' ↦ ∃ σ' lines', ClaimPost S eff Same σ σ' T lines lines' c m m' ∧
      RtStep rt T tbs off σ lines σ' lines' m m' ∧ JobHeap σ' T tbs off lines' H m'.dmem)

/-- `JobSpecAlloc` gives `JobSpecInAlloc` for every `Fresh`, as `JobSpec.in`. -/
theorem JobSpecAlloc.in [Host] {rt : Runtime} {S T : Nat} {tbs : Nat → BitVec 64} {off : Nat}
    {job : Job} {cell : BitVec 64} {Inv : DataMem → Prop} {J : BitVec 64 → Prop}
    {Ready : Claim → DataMem → Prop} {eff : Claim → DataMem → DataMem}
    {Same : DataMem → DataMem → Prop} {H : DataMem → List (BitVec 64 × Nat)}
    (h : JobSpecAlloc rt S T tbs off job cell Inv J Ready eff Same H) (Fresh : BitVec 64 → Prop) :
    JobSpecInAlloc rt S T tbs off job cell Inv J Ready eff Same H Fresh :=
  fun c hc σ lines m hm ↦ h c hc σ lines m hm.1

/-- `DrainSpecRaceFree`, its job's contract and its own stopping only on an allocation failure. -/
def DrainSpecRaceFreeAlloc [Host] (rt : Runtime) (S : Nat) (cell : BitVec 64) (off : Nat) : Prop :=
  ∀ (T : Nat) (job : Job) (c w0 : Nat) (eff : Claim → DataMem → DataMem)
    (Same : DataMem → DataMem → Prop) (B : DataMem → BitVec 64 → Prop) (P : BitVec 64 → Prop)
    (W R : Claim → BitVec 64 → Prop) (A : BitVec 64 → Prop) (Inv : DataMem → Prop)
    (J : BitVec 64 → Prop) (Ready : Claim → DataMem → Prop) (Free : BitVec 64 → Prop)
    (σ : RtState) (tbs : Nat → BitVec 64) (lines : Nat → BitVec 64 × Nat)
    (H : DataMem → List (BitVec 64 × Nat)) (Fresh : BitVec 64 → Prop),
    UpToBlocks eff Same B P → JobSpecInAlloc rt S T tbs off job cell Inv J Ready eff Same H Fresh →
      HeapReads J H →
      Confined eff W R cell → InvFrame Inv W → ReadyFrame Ready W → InvSame Same Inv →
      ReadySame Same Ready → FreeFrame eff Inv Ready Free → RaceFree W R A → AtomicWords A →
      CommuteUpTo Same eff →
      SpecOrAlloc (Kraken.label! drainLabel)
        (fun m ↦ DrainPre S T job cell c w0 m ∧ Inv m.dmem ∧ AllReady T job c Ready m.dmem ∧
          HeapPre (S + drainFrame) σ T tbs off lines H m ∧
          RtAt rt σ m.dmem ∧ TlsScratch σ T tbs off lines m.dmem ∧
          (∀ p, J p ∨ scratchRet m (S + drainFrame) p → OffRt σ T tbs off lines p) ∧
          (∀ p, scratchRet m (S + drainFrame) p → ¬ J p) ∧
          ∀ p, RtMem σ T lines m.dmem p → Fresh p)
        (DrainPost S T job c eff Same Free rt σ tbs off lines H
          (KeepsLiveJob rt S T tbs off job cell Inv J Ready eff Same H))

/-- `DrainSpecLinearizable`, its job's contract and its own stopping only on an allocation failure. -/
def DrainSpecLinearizableAlloc [Host] (rt : Runtime) (S : Nat) (cell : BitVec 64) (off : Nat) : Prop :=
  ∀ (T : Nat) (job : Job) (c w0 : Nat) (eff : Claim → DataMem → DataMem)
    (Same : DataMem → DataMem → Prop) (B : DataMem → BitVec 64 → Prop) (P : BitVec 64 → Prop)
    (W R : Claim → BitVec 64 → Prop) (L : DataMem → List (BitVec 64 × Nat)) (O : List (BitVec 64 × Nat))
    (Loc : Type) (steps : Claim → List (DataMem × Loc → DataMem × Loc)) (l0 : Claim → Loc)
    (Pre Inv : DataMem → Prop) (J : BitVec 64 → Prop) (Ready : Claim → DataMem → Prop)
    (Free : BitVec 64 → Prop) (σ : RtState) (tbs : Nat → BitVec 64)
    (lines : Nat → BitVec 64 × Nat) (H : DataMem → List (BitVec 64 × Nat)) (Fresh : BitVec 64 → Prop),
    UpToBlocks eff Same B P → JobSpecInAlloc rt S T tbs off job cell Inv J Ready eff Same H Fresh →
      HeapReads J H →
      Confined eff W R cell → InvFrame Inv W → ReadySteps Pre Inv l0 Ready steps job.tasks → InvSame Same Inv →
      ReadySame Same Ready → FreeFrame eff Inv Ready Free →
      (∀ d, AlignedWords (L d)) → AlignedWords O → Linearizable Pre Same steps l0 eff T →
      SpecOrAlloc (Kraken.label! drainLabel)
        (fun m ↦ DrainPre S T job cell c w0 m ∧ Pre m.dmem ∧ Inv m.dmem ∧
          AllReady T job c Ready m.dmem ∧ HeapPre (S + drainFrame) σ T tbs off lines H m ∧
          RtAt rt σ m.dmem ∧ TlsScratch σ T tbs off lines m.dmem ∧
          (∀ p, J p ∨ scratchRet m (S + drainFrame) p → OffRt σ T tbs off lines p) ∧
          (∀ p, scratchRet m (S + drainFrame) p → ¬ J p) ∧
          (∀ p, InRange (reg m .rdi + BitVec.ofNat 64 poolCounter) 8 p → ¬ J p) ∧
          StepsRealized rt S T tbs off job cell L O steps l0 Same Inv J Ready Free σ lines H m ∧
          ∀ p, RtMem σ T lines m.dmem p → Fresh p)
        (DrainPostAnyOrder S T job c eff Same Free rt σ tbs off lines H)

/-- **The trampoline's contract for a job whose claims allocate and keep blocks, stopping only on an
allocation failure**: `AllocJobSpec` with `SpecOrAlloc` for `SpecOrStop`, its post also stating the
blocks' shape `Bk c bs` of the blocks `bs` the claim keeps.

TEMPORARY untrusted mirror: it must equal the trusted `AllocJobSpecOr AtAllocFailure … Bk` of
decision 14(c) rev 2 with `drafts/pool-blockshape.diff`, and is deleted when that lands. Never edit
one without the other. -/
def AllocJobSpecAlloc [Host] (rt : Runtime) (S T : Nat) (tbs : Nat → BitVec 64) (off : Nat)
    (job : Job) (cell : BitVec 64) (Inv : DataMem → Prop) (J : BitVec 64 → Prop)
    (Ready : Claim → DataMem → Prop)
    (eff : Claim → List (BitVec 64 × Nat) → DataMem → DataMem)
    (H : DataMem → List (BitVec 64 × Nat)) (Bk : Claim → List (BitVec 64 × Nat) → Prop) : Prop :=
  ∀ c, ClaimOf T job.tasks c → ∀ σ lines, SpecOrAlloc job.entry
    (fun m ↦ ClaimPre S job cell Inv J Ready c m ∧ HeapPre S σ T tbs off lines H m ∧
      RtAt rt σ m.dmem ∧ TlsScratch σ T tbs off lines m.dmem ∧
      ∀ p, J p ∨ scratchRet m S p → OffRt σ T tbs off lines p)
    (fun m m' ↦ ∃ σ' lines' bs, ClaimPost S (fun c ↦ eff c bs) Eq σ σ' T lines lines' c m m' ∧
      RtStep rt T tbs off σ lines σ' lines' m m' ∧ JobHeap σ' T tbs off lines' H m'.dmem ∧
      JobHeap σ' T tbs off lines' (fun _ ↦ bs) m'.dmem ∧
      bs.Pairwise (fun a b ↦ Apart a.1 a.2 b.1 b.2) ∧ (∀ b ∈ bs, NewBlock σ σ' T lines lines' b) ∧
      Bk c bs)

/-- `DrainSpecAllocating`, its job's contract and its own stopping only on an allocation failure,
and the blocks' shape `Bk` carried claim by claim from the trampoline's post to `drain`'s.

TEMPORARY untrusted mirror: it must equal the trusted `DrainSpecAllocating` at
`Stp := AtAllocFailure` of decision 14(c) rev 2 with `drafts/pool-blockshape.diff`, and is deleted
when that lands. Never edit one without the other. -/
def DrainSpecAllocatingAlloc [Host] (rt : Runtime) (S : Nat) (cell : BitVec 64) (off : Nat) :
    Prop :=
  ∀ (T : Nat) (job : Job) (c w0 : Nat) (eff : Claim → List (BitVec 64 × Nat) → DataMem → DataMem)
    (W R : Claim → BitVec 64 → Prop) (A : BitVec 64 → Prop) (Inv : DataMem → Prop)
    (J : BitVec 64 → Prop) (Ready : Claim → DataMem → Prop) (Free : BitVec 64 → Prop)
    (σ : RtState) (tbs : Nat → BitVec 64) (lines : Nat → BitVec 64 × Nat)
    (H : DataMem → List (BitVec 64 × Nat)) (Bk : Claim → List (BitVec 64 × Nat) → Prop),
    AllocJobSpecAlloc rt S T tbs off job cell Inv J Ready eff H Bk → HeapReads J H →
      ConfinedG eff W R cell → InvFrameG Inv W J → ReadyFrameG Ready W J →
      (∀ bs, FreeFrame (fun c ↦ eff c bs) Inv Ready Free) → RaceFree W R A → AtomicWords A →
      CommuteG eff J →
      SpecOrAlloc (Kraken.label! drainLabel)
        (fun m ↦ DrainPre S T job cell c w0 m ∧ Inv m.dmem ∧ AllReady T job c Ready m.dmem ∧
          HeapPre (S + drainFrame) σ T tbs off lines H m ∧
          RtAt rt σ m.dmem ∧ TlsScratch σ T tbs off lines m.dmem ∧
          (∀ p, J p ∨ scratchRet m (S + drainFrame) p → OffRt σ T tbs off lines p) ∧
          ∀ p, scratchRet m (S + drainFrame) p → ¬ J p)
        (fun m m' ↦ let p := reg m .rdi
          (∃ cs π, ∃ gs : Claim → List (BitVec 64 × Nat), ∃ σ' lines', Tiles T c job.tasks cs ∧
            Reorder cs π ∧
            SameOutside (runClaims (fun c ↦ eff c (gs c)) π m.dmem) m'.dmem
              (fun q ↦ scratch m (S + drainFrame) q ∨
                InRange (p + BitVec.ofNat 64 poolCounter) 8 q ∨ Free q ∨
                (RtMem σ T lines m.dmem q ∧ ¬ NewLive σ σ' T lines lines' q)) ∧
            RtStep rt T tbs off σ lines σ' lines' m m' ∧ JobHeap σ' T tbs off lines' H m'.dmem ∧
            JobHeap σ' T tbs off lines' (fun _ ↦ π.flatMap gs) m'.dmem ∧
            (π.flatMap gs).Pairwise (fun a b ↦ Apart a.1 a.2 b.1 b.2) ∧
            (∀ b ∈ π.flatMap gs, NewBlock σ σ' T lines lines' b) ∧ HoleKept m m' ∧
            ∀ c ∈ π, Bk c (gs c)) ∧
          Saved m m' ∧ m'.df = false)

/-- **`drain` and its claims stop only on an allocation failure** (decision 14(c)): `DrainSpec`'s
two kinds of job, each `SpecOrStop` a `SpecOrAlloc`. A named hypothesis of the dispatching proofs
until decision 14(c) restates the pool's contracts. -/
def DrainStopsAlloc [Host] (rt : Runtime) (S : Nat) (cell : BitVec 64) (off : Nat) : Prop :=
  DrainSpecRaceFreeAlloc rt S cell off ∧ DrainSpecLinearizableAlloc rt S cell off

end

end ProverAsm.Runtime
