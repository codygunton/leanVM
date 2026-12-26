module

public import Bridge.ProverAsm.Statement.TranscriptTier.Layout
public import ProverAsm.Runtime.FirstDispatch
public import ProverAsm.Runtime.Mono
public import ProverAsm.Runtime.WriteSafe
public import ProverAsm.Runtime.Hole

/-!
# Dispatches whose claims keep the blocks they allocate: what `drain`'s contract lacks

`segments::run`, `Plan::new` and `step_sums` (the `BitFold`s) dispatch claims that allocate `Vec`s and leave
them in their slots of the output. Their sites need, after the dispatch, what each new block holds. The pool's
contract (`DrainSpec`, `Statement/Runtime/Pool.lean`) does not give it to a race-free job:

- `DrainSpecRaceFree` takes the memory a claim leaves as an effect `eff c` that writes only the fixed bytes
  `W c` (`Confined`), and leaves the new live blocks' bytes to `eff` (`DrainPost`'s frame excepts `NewLive`):
  no `eff` says what a block handed out during the run holds;
- it bounds the new live blocks only for a job that keeps none (`Keep`).

`DrainKeepsClaims` is **the missing clause**, a statement of its own: a job whose claims write only their own
bytes `W c` and the blocks they are handed, and whose claim `c` establishes a fact `Q c bs` of what it wrote and
of the blocks `bs` it kept, leaves every claim's fact true after the dispatch, the new live blocks exactly the
claims'. It is NOT a consequence of `DrainSpec`, and no proof gives it: it is an OPEN hypothesis wherever it
is used. Producer: a change of the pool's trusted contract, a decision of the reviewer and the user (decision 8
(a)'s allocating case, under conditions G1 and G2).

**A guarded heap does not replace it.** `drain`'s contract holds for every heap `H` a job names, and its post has
`H` live in the memory left (`JobHeap`), so an `H` with a block at address `0` where a fact of memory fails carries
that fact to the return (lane A's `guardHeap`). `H` reads memory alone. A slot of these jobs' output is garbage at
the entry; `H` can list a slot's blocks once the slot differs from the entry's, and state their contents. The method
fails in one case, which nothing excludes: the entry's garbage already spells a header of a block not live, the
allocator hands out that block again, and the claim writes the same header. Memory does not then tell the claim that
ran from the one that did not: `not_mem_heap_of_agree` says that no heap of the job lists the block after it, so
`JobHeap` says nothing of its bytes, `DrainPost` leaves them unstated, and a claim of the linearizable route cannot
meet `LiveInHeap`. A heap that also reads which tasks are done (`H : (Nat → Prop) → DataMem → List _`, none at the
entry, all at the return) would tell them apart: the smallest change of the contract known to suffice, with the
linearizable route's bound on the new live blocks (`NewLiveIn` with `H m'`), which the race-free route lacks.

`Q` is a relation, not an effect. The held `DrainSpecAllocating` asks an exact effect `eff c bs` for every byte
of the blocks kept; a `Vec` grown by `grow_one` keeps spare capacity, whose bytes no code writes, so a claim of
`Plan::new`'s meets no such contract. Nor does that draft say that the new live blocks are only the claims'.

What it asks of the job (`KeepJob`) is what the sequential view needs: the claims' bytes apart from each other
and from the bytes `Rd` they all read, no claim's fact about other bytes than its own; all of these data memory
at the entry, off the runtime's state, `drain`'s stack, the pool and the thread's `WORKER_ID`. Like
`DrainSpecRaceFree`, it does not ask that the job's vtable is off them.

- `AllocRet`: what a call that keeps the blocks `bs` leaves;
- `not_mem_heap_of_agree`: the case a guarded heap cannot see;
- `AllocRet.rtStep`: the runtime's step (`RtStep`), the scratches' lines kept.
-/

namespace ProverX64V3Clmul.Pool

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region InRegions Disjoint LiveSwap)

@[expose] public section

/-- **The return of a call that keeps the blocks `bs`**, from `m` (the runtime at `σ`, `S` bytes of stack) to
`m'` (at `σ'`): the runtime owns only what it owned or was unmapped; memory changed only on the stack, in `X`
and in that memory; the live blocks those of `σ` and `bs`, each handed out by the call, pairwise apart;
the threads the same. -/
structure AllocRet [Kraken.Labels] (rt : Runtime) (S : Nat) (σ σ' : RtState) (X : BitVec 64 → Prop)
    (bs : List Region) (m m' : MachineData) : Prop where
  saved : Saved m m'
  df : m'.df = false
  hole : HoleKept m m'
  rt : RtAt rt σ' m'.dmem
  gift : NoGift σ σ' m
  same : SameOutside m.dmem m'.dmem
    (fun p ↦ scratch m S p ∨ X p ∨ σ.own p ∨ (m.dmem.get? p).isNone)
  live : LiveSwap σ σ' [] bs
  handed : ∀ b ∈ bs, Handed S σ σ' (fun _ ↦ False) m m' b.1 b.2
  disj : Disjoint bs
  threads : SameThreads σ σ'

/-- **The memory a claim starts from**, `d0` the dispatch's entry: the entry's data memory kept, the bytes
`Rd` the claims read as they were. -/
def EntryInv (Rd : BitVec 64 → Prop) (d0 d : DataMem) : Prop :=
  Kept d0 d ∧ ∀ p, Rd p → d.get? p = d0.get? p

/-- The job's bytes: what every claim reads, and what the dispatch's claims write. -/
def KeepJ (T n : Nat) (Rd : BitVec 64 → Prop) (W : Claim → BitVec 64 → Prop) (p : BitVec 64) : Prop :=
  Rd p ∨ ∃ c, ClaimOf T n c ∧ W c p

/-- **A job whose claims write only their own bytes `W c` and the blocks they keep**, claim `c`'s fact of the
blocks `bs` it kept and of memory `Q c bs`: two claims on ranges apart share no byte of `W`, none is read by
all (`Rd`), and `Q c bs` reads only `Rd`, `W c` and `bs`. -/
structure KeepJob (T n : Nat) (Rd : BitVec 64 → Prop) (W : Claim → BitVec 64 → Prop)
    (Q : Claim → List Region → DataMem → Prop) : Prop where
  apart : ∀ c c', ClaimOf T n c → ClaimOf T n c' → RangesApart c c' → ∀ p, W c p → ¬ W c' p
  reads : ∀ c, ClaimOf T n c → ∀ p, W c p → ¬ Rd p
  frame : ∀ c bs d d', ClaimOf T n c →
    (∀ p, Rd p ∨ W c p ∨ InRegions bs p → d'.get? p = d.get? p) → Q c bs d → Q c bs d'

section
variable [Host]

/-- **The trampoline's contract for such a job**, in a dispatch entered with memory `d0`: from a claim's entry
(`JobPre`, memory as `EntryInv` says) it stops, or returns having kept some blocks `bs` (`AllocRet`) and
established `Q c bs`. -/
def KeepJobSpec (rt : Runtime) (S T : Nat) (tbs : Nat → BitVec 64) (off : Nat) (job : Job)
    (cell : BitVec 64) (Rd : BitVec 64 → Prop) (W : Claim → BitVec 64 → Prop)
    (Q : Claim → List Region → DataMem → Prop) (lines : Nat → BitVec 64 × Nat) (d0 : DataMem) : Prop :=
  ∀ c, ClaimOf T job.tasks c → ∀ σ, SpecOrStop job.entry
    (JobPre rt S T tbs off job cell (EntryInv Rd d0) (KeepJ T job.tasks Rd W) (fun _ _ ↦ True)
      (fun _ ↦ []) c σ lines)
    (fun m m' ↦ ∃ σ' bs, AllocRet rt S σ σ' (W c) bs m m' ∧ Q c bs m'.dmem)

/-- **THE MISSING CLAUSE of `drain`'s contract** (OPEN; the module's docstring): `drain(pool)` on the published
job, from the counter `0`, with `S` bytes of stack for the claims and `drainFrame` for itself, stops, or
returns with, for some tiling `cs` of the tasks and some blocks `gs c` kept by each claim, every claim's fact
`Q c (gs c)` true of the memory left, the call's kept blocks the claims' (`AllocRet`). -/
def DrainKeepsClaims (rt : Runtime) (S : Nat) (cell : BitVec 64) (off : Nat) : Prop :=
  ∀ (T : Nat) (job : Job) (w0 : Nat) (tbs : Nat → BitVec 64) (lines : Nat → BitVec 64 × Nat) (σ : RtState)
    (Rd : BitVec 64 → Prop) (W : Claim → BitVec 64 → Prop) (Q : Claim → List Region → DataMem → Prop),
    KeepJob T job.tasks Rd W Q →
      SpecOrStop (Kraken.label! drainLabel)
        (fun m ↦ KeepJobSpec rt S T tbs off job cell Rd W Q lines m.dmem ∧
          DrainPre S T job cell 0 w0 m ∧ RtAt rt σ m.dmem ∧ TlsScratch σ T tbs off lines m.dmem ∧
          (∀ p, KeepJ T job.tasks Rd W p → (m.dmem.get? p).isSome) ∧
          (∀ p, KeepJ T job.tasks Rd W p ∨ scratchRet m (S + drainFrame) p →
            OffRt σ T tbs off lines p) ∧
          (∀ p, scratchRet m (S + drainFrame) p → ¬ KeepJ T job.tasks Rd W p) ∧
          ∀ p, InRange (reg m .rdi) poolBytes p ∨ InRange cell 8 p →
            OffRt σ T tbs off lines p ∧ ¬ KeepJ T job.tasks Rd W p ∧
              ¬ scratchRet m (S + drainFrame) p)
        (fun m m' ↦ ∃ (cs : List Claim) (σ' : RtState) (gs : Claim → List Region),
          Tiles T 0 job.tasks cs ∧
            AllocRet rt (S + drainFrame) σ σ'
              (fun p ↦ InRange (reg m .rdi + BitVec.ofNat 64 poolCounter) 8 p ∨ ∃ c ∈ cs, W c p)
              (cs.flatMap gs) m m' ∧
            ∀ c ∈ cs, Q c (gs c) m'.dmem)

end

end

public section

/-- **No heap of a job lists a block that was not live, where memory reads as it did.** `H` live in `d` at the
runtime's `σ` (a dispatch's entry), and memory `d'` that agrees with `d` on what `H` reads: a block not live in `σ`
is not in `H d'`, even if a claim was handed it since. So a heap names a slot's new block only where the claim
changed what the entry's memory held. -/
theorem not_mem_heap_of_agree [Kraken.Labels] {J : BitVec 64 → Prop} {H : DataMem → List Region} {σ : RtState}
    {T : Nat} {tbs : Nat → BitVec 64} {off : Nat} {lines : Nat → BitVec 64 × Nat} {d d' : DataMem}
    (hH : HeapReads J H) (hj : JobHeap σ T tbs off lines H d)
    (hag : ∀ p, (J p ∨ ∃ b ∈ H d, InRange b.1 b.2 p) → d.get? p = d'.get? p) {b : Region}
    (hb : b ∉ σ.live) : b ∉ H d' := fun h ↦ hb (hj b (hH d d' hag ▸ h)).1

/-- **The runtime's step of such a call**, the scratches' lines kept: their cells off the call's stack and
the bytes it writes. -/
theorem AllocRet.rtStep [Kraken.Labels] {rt : Runtime} {S : Nat} {σ σ' : RtState} {X : BitVec 64 → Prop}
    {bs : List Region} {m m' : MachineData} (h : AllocRet rt S σ σ' X bs m m') {T : Nat}
    {tbs : Nat → BitVec 64} {off : Nat} {lines : Nat → BitVec 64 × Nat}
    (ht : TlsScratch σ T tbs off lines m.dmem)
    (hc : ∀ i < T, ∀ q, InRange (scratchCell (tbs i) off) scratchCellBytes q → ¬ scratch m S q ∧ ¬ X q) :
    RtStep rt T tbs off σ lines σ' lines m m' := by
  have hsome : ∀ {q : BitVec 64}, (m.dmem.get? q).isSome → ¬ (m.dmem.get? q).isNone := fun h1 h2 ↦ by
    rw [Option.isNone_iff_eq_none.mp h2] at h1
    exact absurd h1 (by decide)
  refine ⟨h.rt, fun i hi ↦ ?_, fun i hi q hq ↦ .inr (.inr ⟨i, hi, hq⟩),
    fun b hb _ ↦ (h.live b).2 (.inl ⟨hb, List.not_mem_nil⟩),
    fun q hq ↦ (h.gift q hq).imp_right .inl, fun b hb hn q hq ↦ ?_, h.threads⟩
  · obtain ⟨hsc, hl, hdis, hcell, htb, hword, hlv⟩ := ht i hi
    have hmap : Mapped m.dmem (scratchCell (tbs i) off) scratchCellBytes := hsc.2.2.2.2.2.2.2.2.1
    have hnot : ∀ q, (m.dmem.get? q).isSome → ¬ σ.own q → ¬ σ'.own q := fun q hs hn ho ↦
      (h.gift q ho).elim hn (hsome hs)
    refine ⟨hsc.of_sameOutside h.saved.2 h.same fun j hj _ hW ↦ ?_,
      fun h0 ↦ (h.live _).2 (.inl ⟨hl h0, List.not_mem_nil⟩), hdis, fun q hq ↦
        ⟨fun ho ↦ hnot q (hmap.isSome_of_inRange hq) (hcell q hq).1 ho, (hcell q hq).2⟩, h.threads.1 ▸ htb,
      fun q hq ↦ ⟨h.saved.2 q (hword q hq).1, hnot q (hword q hq).1 (hword q hq).2.1, (hword q hq).2.2⟩,
      fun q hq b hb hin ↦ ?_⟩
    · have hq := ProverAsm.Runtime.inRange_of_lt (scratchCell (tbs i) off) hj
      rcases hW with hW | hW | hW | hW
      · exact (hc i hi _ hq).1 hW
      · exact (hc i hi _ hq).2 hW
      · exact (hcell _ hq).1 hW
      · exact hsome (hmap j hj) hW
    · -- A block live after the call was live before it, or was handed out from what the runtime could give.
      have hmo : (m.dmem.get? q).isSome ∧ ¬ σ.own q := hq.elim
        (fun hq ↦ ⟨hmap.isSome_of_inRange hq, (hcell q hq).1⟩) fun hq ↦ ⟨(hword q hq).1, (hword q hq).2.1⟩
      rcases (h.live b).1 hb with hb | hb
      · exact hlv q hq b hb.1 hin
      obtain ⟨j, hj, rfl⟩ := ProverAsm.Runtime.InRange.offset hin
      rcases ((h.handed b hb).2.2 j hj).1 with h' | h' | h'
      · exact hmo.2 h'
      · exact hsome hmo.1 h'
      · exact h'
  · have hbn : b ∈ bs := ((h.live b).1 hb).resolve_left fun h' ↦ hn h'.1
    obtain ⟨i, hi, rfl⟩ := ProverAsm.Runtime.InRange.offset hq
    rcases ((h.handed b hbn).2.2 i hi).1 with h' | h' | h'
    · exact .inl h'
    · exact .inr (.inl h')
    · exact h'.elim

end

end ProverX64V3Clmul.Pool
