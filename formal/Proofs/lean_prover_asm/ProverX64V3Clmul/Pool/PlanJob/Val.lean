module

public import ProverX64V3Clmul.Execute.ExecOnce.Callees
public import ProverX64V3Clmul.Runtime.DispKit.Spec

/-!
# `Plan::new`'s dispatched job (x86-64): the site's facts and the trampoline

`execute_once`'s dispatch of `Plan::new`'s job (`ExecOnce.eo_disp`) runs the dispatch kit
(`DispKit.disp_specK`), which takes `drain`'s contract on the job and the trampoline's, each in
`DispPost`'s shape. Here, for the claims of `Plan::new::{closure#0}` (`ExecOnce.PlanClaimSpec`):

- `PlanVal`: the site's facts of either call (`DispPost`'s `Val`): the workers' lines kept, the hole
  left alone, every task's slot its part (`PartAt`, `numberTask` of its hints; its names' bytes the
  hints' names', `PartNamesIn`), the parts' blocks
  handed out and live, the only new live blocks, pairwise apart;
- `PlanMem`: what either call takes of memory and the runtime, with `S` bytes of stack (the
  closure's precondition `PlanClaimPre` without its registers, the workers' scratches in place and
  off what the claims write);
- `plan_tramp`: the trampoline's contract in `DispPost`'s shape, from `PlanClaimSpec`. The output's
  bytes are the tasks' slots alone: a part's new blocks come from the memory the runtime could
  change at the call (`RtMem`), which `DispPost` lets change besides. The claims allocate, so
  `Ntt.Transform.kit_tramp` (`KeepsLiveJob`: no new live block) does not apply;
- `PlanDrainSpec`: `drain`'s contract on the job (`Pool.PlanJob.Drain`).

`PlanDrainSpec` states no more than what a site lemma for a job whose claims allocate would give.
What that lemma needs (`KeccakGkr.Prove.FoldsDrainSpec`, the `BitFold`s' job, needs the same):

- the memory effect: `DrainSpecRaceFree` asks `Confined`, a claim's effect `eff` writing only fixed
  bytes `W c`, while its post leaves the blocks handed out and still live to `eff` (`NewLive`), so
  `eff` must say what those blocks hold. `DrainSpecLinearizable`'s `ConfinedB` lets `eff` write the
  blocks `B` it allocates;
- the live blocks: `DrainSpecRaceFree`'s post bounds the new live blocks only for a job that keeps
  the live blocks (`NewLiveIn` under `KeepsLiveJob`), so `PlanVal`'s equivalence does not follow from
  it. `DrainSpecLinearizable`'s bounds them by the job's heap (`LiveInHeap`), for `H d` the blocks
  the finished tasks' slots name; then `H` reads the slots (`HeapReads`), which a claim writes, and
  the job needs a record of which slots are written (a slot's bytes before its task are arbitrary);
- on that route also `Linearizable` and `StepsRealized`: one step a claim (the claims share no
  atomic word), its code confined to its slots, its reads and the runtime's memory (`SegStepIn`);
- `Same`, the renaming of the blocks (`UpToBlocks`), its pointer words `P` the slots' two pointers;
  `CommuteUpTo Same`; and that `PartAt` is kept by `Same`.
-/

namespace ProverX64V3Clmul.Pool.PlanJob

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.DispKit
open ProverAsm.Statement.TranscriptTier (Region InRegions Disjoint NotOwned LiveSwap)
open ProverAsm.Model.Execute (RHint numberTask)
open ProverX64V3Clmul.Execute.ExecOnce

@[expose] public section

/-- The blocks of the parts `hs` of the first `n` tasks. -/
def planBlocks (hs : Nat → PartHdr) (n : Nat) : List Region :=
  (List.range' 0 n).flatMap fun t ↦ (hs t).blocks

/-- **What `Plan::new`'s dispatch did, for its site** (`DispPost`'s `Val`), from `m` (the runtime at
`σ`, the scratches at `lines`) to `m'` (at `σ'`, `lines'`), over `n` tasks: the scratches' lines kept;
the hole left alone; some parts `hs`, task `t < n`'s slot holding `numberTask` of its hints in
`hs t`, its names' bytes among `Nm`; the live blocks those of `σ` and the parts' blocks, each handed out by the call, pairwise apart; the
slots none of the runtime's. -/
def PlanVal (Nm : BitVec 64 → Prop) (e : PlanEnv) (ls : List (List RHint × Nat)) (n : Nat)
    (σ : RtState) (lines : Nat → BitVec 64 × Nat) (σ' : RtState) (lines' : Nat → BitVec 64 × Nat)
    (m m' : MachineData) : Prop :=
  lines' = lines ∧ HoleKept m m' ∧ NotOwned σ' [(e.slot 0, 56 * n)] ∧
    ∃ hs : Nat → PartHdr,
      (∀ t < n, PartAt m'.dmem (e.slot t) (hs t) (numberTask (taskHints ls t)) ∧
          PartNamesIn Nm m'.dmem (hs t) (numberTask (taskHints ls t)).1) ∧
        (∀ b, b ∈ σ'.live ↔ b ∈ σ.live ∨ b ∈ planBlocks hs n) ∧
        (∀ b ∈ planBlocks hs n, Handed 0 σ σ' (fun _ ↦ False) m m' b.1 b.2) ∧
        Disjoint (planBlocks hs n)

/-- What the job reads or writes: the slots, the lists and hints, the captures' words, the closure's
constants. -/
def PlanBytes [Kraken.Labels] (e : PlanEnv) (ls : List (List RHint × Nat)) (hp : Nat → BitVec 64)
    (n : Nat) (d : DataMem) (q : BitVec 64) : Prop :=
  e.Slots 0 n q ∨ PlanReads d e ls hp q ∨ InRegions planConstRegions q ∨
    ∃ w ∈ e.words, InRange w.1 8 q

/-- **What either call of the dispatch takes of memory and the runtime** at `m`, with `S` bytes of
stack, the runtime at `σ` and the scratches at `lines`: the closure's precondition on all `n` tasks
but its registers; the hints' names' bytes among `Nm`; the scratches in place, their cells off the
call's stack and the slots. -/
structure PlanMem [Kraken.Labels] (rt : Runtime) (S T : Nat) (tbs : Nat → BitVec 64) (off : Nat)
    (Nm : BitVec 64 → Prop) (e : PlanEnv) (ls : List (List RHint × Nat)) (hp : Nat → BitVec 64)
    (n : Nat) (σ : RtState) (lines : Nat → BitVec 64 × Nat) (m : MachineData) : Prop where
  rt : RtPre rt S σ m
  nLt : n < 2 ^ 64
  tasks : n ≤ e.tasks
  words : ∀ w ∈ e.words, WordAt m.dmem w.1 8 w.2 ∧ NoWrap w.1 8
  lists : ListsAt m.dmem e ls hp
  count : (ls.flatMap (·.1)).length < 2 ^ 32
  consts : PlanConsts m.dmem
  constsDisj : Disjoint planConstRegions
  slots : Mapped m.dmem (e.slot 0) (56 * n) ∧ NoWrap (e.slot 0) (56 * n) ∧
    GotApart (e.slot 0) (56 * n)
  reads : ∀ q, PlanReads m.dmem e ls hp q → (m.dmem.get? q).isSome
  names : ∀ q, HintNames m.dmem ls hp q → Nm q
  apart : ∀ q, PlanBytes e ls hp n m.dmem q → ¬ σ.own q ∧ ¬ scratchRet m S q
  slotsApart : ∀ q, e.Slots 0 n q → ¬ PlanReads m.dmem e ls hp q ∧
    ¬ InRegions planConstRegions q ∧ ¬ ∃ w ∈ e.words, InRange w.1 8 q
  tls : TlsScratch σ T tbs off lines m.dmem
  cells : ∀ i < T, ∀ q, InRange (scratchCell (tbs i) off) scratchCellBytes q →
    ¬ scratchRet m S q ∧ ¬ e.Slots 0 n q

/-- **What `drain` takes beyond `DrainPre`**, with `Sd` bytes of stack for the claims: `PlanMem` with
`drain`'s stack; the job's bytes and `drain`'s stack off the runtime's state (`OffRt`); the pool's bytes
and the thread's `WORKER_ID` (at `cell`) off the runtime's state, `drain`'s stack and the job's bytes. -/
structure PlanDrainIn [Kraken.Labels] (rt : Runtime) (Sd T : Nat) (tbs : Nat → BitVec 64)
    (off : Nat) (cell : BitVec 64) (Nm : BitVec 64 → Prop) (e : PlanEnv) (ls : List (List RHint × Nat))
    (hp : Nat → BitVec 64) (n : Nat) (σ : RtState) (lines : Nat → BitVec 64 × Nat)
    (m : MachineData) : Prop where
  mem : PlanMem rt (Sd + drainFrame) T tbs off Nm e ls hp n σ lines m
  offRt : ∀ q, PlanBytes e ls hp n m.dmem q ∨ scratchRet m (Sd + drainFrame) q →
    OffRt σ T tbs off lines q
  pool : ∀ q, InRange (reg m .rdi) poolBytes q ∨ InRange cell 8 q →
    OffRt σ T tbs off lines q ∧ ¬ PlanBytes e ls hp n m.dmem q ∧ ¬ scratchRet m (Sd + drainFrame) q

end

@[expose] public section
variable [Host]

/-- **`drain(pool)` on `Plan::new`'s published job** (its trampoline the closure's body, `DrainPre`
from the counter `0`), with `Sd` bytes of stack for the claims and `drainFrame` for itself, in
`DispPost`'s shape: the output's bytes the slots, the facts `PlanVal`. Producer:
`Pool.PlanJob.plan_drain`, from `PlanClaimSpec` and `Pool.DrainKeepsClaims`, the clause that the pool's
`DrainSpec` lacks (OPEN; the module's docstring; `KeccakGkr.Prove.FoldsDrainSpec` needs it too). -/
def PlanDrainSpec (rt : Runtime) (Sd T : Nat) (tbs : Nat → BitVec 64) (off : Nat)
    (cell : BitVec 64) : Prop :=
  ∀ σ lines Nm e ls hp n w0 (job : Job), job.data = e.env → job.tasks = n →
    job.entry = Kraken.label! ProverX64V3Clmul.Execute.ExecutePlanClosure0.entryLabel →
    SpecOrStop (Kraken.label! drainLabel)
      (fun m ↦ DrainPre Sd T job cell 0 w0 m ∧ PlanDrainIn rt Sd T tbs off cell Nm e ls hp n σ lines m)
      (fun m m' ↦ DispPost (Sd + drainFrame) (InRange (reg m .rdi + BitVec.ofNat 64 poolCounter) 8)
        (e.Slots 0 n) rt σ T tbs off lines (PlanVal Nm e ls n) m m')

end

public section

/-! ## The trampoline -/

/-- Names among `R` are among any bytes that hold `R`. -/
theorem _root_.ProverX64V3Clmul.Execute.ExecOnce.PartNamesIn.mono {R R' : BitVec 64 → Prop}
    {d : DataMem} {h : PartHdr} {names : List (String × Nat)} (hn : PartNamesIn R d h names)
    (hR : ∀ q, R q → R' q) : PartNamesIn R' d h names := fun i hi ↦ by
  obtain ⟨p, hp, hr⟩ := hn i hi
  exact ⟨p, hp, fun j hj ↦ hR _ (hr j hj)⟩

/-- The return address and the bytes above are the call's stack whatever its size. -/
theorem scratchRet_zero {m : MachineData} {S : Nat} {q : BitVec 64} (h : scratchRet m 0 q) :
    scratchRet m S q := by
  unfold scratchRet InRange at *
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.sub_zero] at h
  have e : q - (rspOf m - BitVec.ofNat 64 S) = q - rspOf m + BitVec.ofNat 64 S := by
    rw [BitVec.sub_eq_add_neg, BitVec.neg_sub, BitVec.sub_eq_add_neg q, BitVec.add_assoc]
  rw [e, BitVec.toNat_add, BitVec.toNat_ofNat]
  have h1 := Nat.mod_le ((q - rspOf m).toNat + S % 2 ^ 64) (2 ^ 64)
  have h2 := Nat.mod_le S (2 ^ 64)
  omega

/-- A block handed out off a stack of `S` bytes is off the stack of none. -/
theorem handed_zero {S : Nat} {σ σ' : RtState} {G : BitVec 64 → Prop} {m m' : MachineData}
    {p : BitVec 64} {n : Nat} (h : Handed S σ σ' G m m' p n) : Handed 0 σ σ' G m m' p n :=
  ⟨h.1, h.2.1, fun i hi ↦ ⟨(h.2.2 i hi).1, (h.2.2 i hi).2.1, fun h0 ↦
    (h.2.2 i hi).2.2 (scratchRet_zero h0)⟩⟩

variable [Host] {rt : Runtime} {S T : Nat} {tbs : Nat → BitVec 64} {off : Nat}
  {Nm : BitVec 64 → Prop} {e : PlanEnv}
  {ls : List (List RHint × Nat)} {hp : Nat → BitVec 64} {n : Nat} {σ : RtState}
  {lines : Nat → BitVec 64 × Nat} {m : MachineData}

omit [Host] in
/-- **The closure's precondition** on all the tasks, from `PlanMem` and its registers. -/
theorem PlanMem.claimPre [Kraken.Labels] (h : PlanMem rt S T tbs off Nm e ls hp n σ lines m)
    (hdi : reg m .rdi = e.env) (hsi : reg m .rsi = 0#64) (hdx : reg m .rdx = BitVec.ofNat 64 n)
    (hal : (rspOf m).toNat % 16 = 8) (hdf : m.df = false) :
    PlanClaimPre rt S σ e ls hp 0 n m := by
  refine ⟨h.rt, hdf, hal, hdi, by rw [hsi]; rfl, by
      rw [hdx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h.nLt], h.tasks, h.words, h.lists, h.count,
    h.consts, h.constsDisj, fun q hq ↦ (h.apart q (.inr (.inr (.inl hq)))).1,
    fun q hq ↦ ⟨fun hs ↦ (h.slotsApart q hs).2.1 hq, (h.apart q (.inr (.inr (.inl hq)))).2⟩,
    h.slots.1, h.slots.2.1, h.slots.2.2, h.reads, fun q hq ↦ ?_⟩
  have ha : ¬ σ.own q ∧ ¬ scratchRet m S q := by
    rcases hq with hq | hq | hq
    · exact h.apart q (.inl hq)
    · exact h.apart q (.inr (.inl hq))
    · exact h.apart q (.inr (.inr (.inr hq)))
  exact ⟨ha.1, ha.2, fun hs ↦ ⟨(h.slotsApart q hs).1, (h.slotsApart q hs).2.2⟩⟩

omit [Host] in
/-- **The runtime's step of a claim that keeps the scratches' lines**: from the claim's return
(`RtPost` with the slots given), no live block taken back, the new ones `nb` handed out, the slots
not the runtime's. -/
theorem PlanMem.rtStep [Kraken.Labels] {σ' : RtState} {m' : MachineData} {nb : List Region}
    (h : PlanMem rt S T tbs off Nm e ls hp n σ lines m)
    (hpost : RtPost rt S σ σ' (e.Slots 0 n) m m') (hno : NotOwned σ' [(e.slot 0, 56 * n)])
    (hlive : LiveSwap σ σ' [] nb) (hhand : ∀ b ∈ nb, Handed S σ σ' (fun _ ↦ False) m m' b.1 b.2) :
    RtStep rt T tbs off σ lines σ' lines m m' := by
  obtain ⟨hsv, hinv, hla, hso, hown, hgot, hthr⟩ := hpost
  have hown' : ∀ q, σ'.own q → σ.own q ∨ (m.dmem.get? q).isNone := fun q hq ↦ by
    rcases hown q hq with h' | h' | h'
    · exact .inl h'
    · exact .inr h'
    · exact absurd hq (hno q ⟨_, List.mem_singleton_self _, h'⟩)
  refine ⟨⟨hinv, hla, hgot⟩, fun i hi ↦ ?_, fun i hi q hq ↦ .inr (.inr ⟨i, hi, hq⟩),
    fun b hb _ ↦ (hlive b).2 (.inl ⟨hb, List.not_mem_nil⟩),
    fun q hq ↦ (hown' q hq).imp_right .inl, fun b hb hn q hq ↦ ?_, hthr⟩
  · obtain ⟨hsc, hl, hdis, hcell, htb, htw, hoff⟩ := h.tls i hi
    have hmap : Mapped m.dmem (scratchCell (tbs i) off) scratchCellBytes := hsc.2.2.2.2.2.2.2.2.1
    refine ⟨hsc.of_sameOutside hsv.2 hso fun j hj _ hW ↦ ?_,
      fun h0 ↦ (hlive _).2 (.inl ⟨hl h0, List.not_mem_nil⟩), hdis, fun q hq ↦
        ⟨fun ho ↦ ?_, (hcell q hq).2⟩, (congrFun hthr.1 i).trans htb, fun p hp ↦ ?_, fun p hp b hb hin ↦ ?_⟩
    · have hq := inRange_of_lt (scratchCell (tbs i) off) hj
      rcases hW with hW | hW | hW | hW
      · exact (hcell _ hq).1 hW
      · refine (h.cells i hi _ hq).1 ?_
        unfold scratch at hW
        unfold scratchRet
        unfold InRange at *
        omega
      · exact (h.cells i hi _ hq).2 hW
      · exact not_isNone_of_isSome (hmap j hj) hW
    · rcases hown' q ho with h' | h'
      · exact (hcell q hq).1 h'
      · exact not_isNone_of_isSome (hmap.isSome_of_inRange hq) h'
    · obtain ⟨h1, h2, h3⟩ := htw p hp
      exact ⟨hsv.2 p h1, fun ho ↦ (hown' p ho).elim h2 (not_isNone_of_isSome h1), h3⟩
    · -- a new block is made of memory the runtime owned or that was unmapped
      rcases (hlive b).1 hb with h' | h'
      · exact hoff p hp b h'.1 hin
      · have hpm : (m.dmem.get? p).isSome ∧ ¬ σ.own p := hp.elim
          (fun h1 ↦ ⟨hmap.isSome_of_inRange h1, (hcell p h1).1⟩) fun h1 ↦ ⟨(htw p h1).1, (htw p h1).2.1⟩
        obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hin
        rcases ((hhand b h').2.2 j hj).1 with h1 | h1 | h1
        · exact hpm.2 h1
        · exact not_isNone_of_isSome hpm.1 h1
        · exact h1
  · have hbn : b ∈ nb := ((hlive b).1 hb).resolve_left fun h' ↦ hn h'.1
    obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hq
    rcases ((hhand b hbn).2.2 i hi).1 with h' | h' | h'
    · exact .inl h'
    · exact .inr (.inl h')
    · exact h'.elim

/-- **The trampoline's contract at the dispatch's inline call** (`eo_disp`'s `htr`): the closure on
`[0, n)`, from `PlanMem`, meets `DispPost` with the slots as the output's bytes and `PlanVal`. -/
theorem plan_tramp (hcl : PlanClaimSpec rt S) (σ : RtState) (lines : Nat → BitVec 64 × Nat)
    {ed cell : BitVec 64} {w0 : Nat} (hed : ed = e.env) :
    CallOrStop AtStop (Kraken.label! ProverX64V3Clmul.Execute.ExecutePlanClosure0.entryLabel)
      (fun m ↦ reg m .rdi = ed ∧ reg m .rsi = 0#64 ∧ reg m .rdx = BitVec.ofNat 64 n ∧ 0 < n ∧
        StackOk m S ∧ (rspOf m).toNat % 16 = 8 ∧ m.df = false ∧ WordAt m.dmem cell 8 w0 ∧ w0 < T ∧
        PlanMem rt S T tbs off Nm e ls hp n σ lines m)
      (DispPost S (fun _ ↦ False) (e.Slots 0 n) rt σ T tbs off lines (PlanVal Nm e ls n)) := by
  rintro m ⟨hdi, hsi, hdx, -, -, hal, hdf, -, -, hin⟩
  refine ((hcl σ e ls hp 0 n).orStop m (hin.claimPre (hdi.trans hed) hsi hdx hal hdf)).mono
    fun st hst ↦ hst.imp_left ?_
  rintro ⟨hpc, hsp, σ', hs, hpost, hdf', hhole, hno, hpart, hlive, hhand, hdis⟩
  refine ⟨hpc, hsp, hpost.1, hdf', σ', lines, hin.rtStep hpost hno hlive hhand, fun q hq ↦
    hpost.2.2.2.1 q ?_, rfl, hhole, hno, hs, fun t ht ↦
    ⟨(hpart t (Nat.zero_le t) ht).1, (hpart t (Nat.zero_le t) ht).2.mono hin.names⟩, fun b ↦ ?_,
    fun b hb ↦ handed_zero (hhand b hb), hdis⟩
  · rintro (h | h | h | h)
    · exact hq (.inr (.inr (.inr (.inl h))))
    · exact hq (.inl h)
    · exact hq (.inr (.inr (.inl h)))
    · exact hq (.inr (.inr (.inr (.inr (.inl h)))))
  · refine (hlive b).trans ⟨fun h ↦ h.imp_left (·.1), fun h ↦ h.imp_left fun h' ↦
      ⟨h', List.not_mem_nil⟩⟩

omit [Host] in
/-- **With no task the facts hold of the call's memory itself** (`eo_disp`'s `hempty`). -/
theorem planVal_empty (d : MachineData) : PlanVal Nm e ls 0 σ lines σ lines d d := by
  refine ⟨rfl, fun _ _ h ↦ h, ?_, fun _ ↦ ⟨⟨0#64, 0#64⟩, ⟨0#64, 0#64⟩⟩,
    fun t ht ↦ absurd ht (Nat.not_lt_zero t), fun b ↦ ?_, fun b hb ↦ ?_, ?_⟩
  · rintro q ⟨r, hr, hq⟩
    rw [List.mem_singleton] at hr
    subst hr
    exact absurd hq (Nat.not_lt_zero _)
  · simp [planBlocks]
  · simp [planBlocks] at hb
  · exact ⟨fun r hr ↦ by simp [planBlocks] at hr, by simp [planBlocks]⟩

#guard_axioms plan_tramp

end

end ProverX64V3Clmul.Pool.PlanJob
