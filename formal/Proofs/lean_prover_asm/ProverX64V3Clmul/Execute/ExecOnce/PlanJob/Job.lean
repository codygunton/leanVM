module

public import ProverAsm.Runtime.ClaimAlloc
public import ProverX64V3Clmul.Execute.ExecOnce.PlanJob.KitPart
public import ProverX64V3Clmul.Execute.ExecOnce.PlanJob.PlanCalleesPart
public import ProverX64V3Clmul.Execute.ExecOnce.PlanJob.StatePart
public import ProverX64V3Clmul.Shim.Start.Statics
public import ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Closure.ContractPart
public import ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Next.StatePart
public import ProverAsm.Runtime.ClaimAllocMore
import ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Closure.FactsPart
import ProverAsm.Heavy

/-!
# `Plan::new`'s job: its claims, and what they leave together

- `JobRd`: the bytes that every claim reads. `PlanMem`: the memory at the dispatch. `PartsOf`: what a claim leaves
in its slots and blocks.
- `lists_agree`, `names_eq`, `consts_agree`: the lists, their names' bytes and the constants in a memory that agrees
on `JobRd`.
- `plan_claims`: **the job's claims** (`ClaimRunSlots`, no worker's slot), from the closure's contract. `plan_use`:
what the pool asks of their bytes.
- `parts_all`: the claims of a tiling together leave every task's part.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce.PlanJob

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region)
open ProverAsm.Model.Execute (RHint numberTask listsPerTask)
open ProverAsm.Model.End (StrRefAt ReadsIn)
open ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Next (word_agree nameIn_agree inRange_sub)

@[expose] public section

/-- **The bytes that every claim reads**: the captures' words, the lists, their hints and names (as `d` has them),
the constants. -/
def JobRd [Kraken.Labels] (d : DataMem) (e : PlanEnv) (ls : List (List RHint × Nat)) (hp : Nat → BitVec 64)
    (q : BitVec 64) : Prop :=
  (∃ w ∈ e.words, InRange w.1 8 q) ∨ PlanReads d e ls hp q ∨ InWords planConstRegions q

/-- **The memory `d` at the dispatch**: the captures' words, the lists, the constants; the slots off all of these. -/
structure PlanMem [Kraken.Labels] (d : DataMem) (e : PlanEnv) (ls : List (List RHint × Nat)) (hp : Nat →
    BitVec 64) : Prop where
  words : ∀ w ∈ e.words, WordAt d w.1 8 w.2 ∧ NoWrap w.1 8
  lists : ListsAt d e ls hp
  few : (ls.flatMap (·.1)).length < 2 ^ 32
  consts : PlanConsts d
  constsNW : ∀ b ∈ planConstRegions, NoWrap b.1 b.2
  slotsNW : NoWrap e.slots (56 * e.tasks)
  sep : ∀ q, e.Slots 0 e.tasks q → ¬ JobRd d e ls hp q ∧ GotApart q 1

/-- **What a claim leaves**: each of its tasks' parts in its slot; the claim's blocks `bs` are the parts'. -/
def PartsOf (d0 : DataMem) (e : PlanEnv) (ls : List (List RHint × Nat)) (hp : Nat → BitVec 64) (c : Claim)
    (bs : List Region) (d : DataMem) :
    Prop :=
  ∃ hs, bs.Perm (prevBlocks hs c.start c.stop) ∧ BlocksIn d bs ∧ bs.Pairwise (fun b b' ↦ Apart b.1 b.2 b'.1 b'.2) ∧
    ∀ t, c.start ≤ t → t < c.stop → PartIn (HintNames d0 ls hp) d (e.slot t) (hs t) (numberTask (taskHints ls t))

/-- The closure's call by claim `c`. -/
abbrev claimArgs (e : PlanEnv) (ls : List (List RHint × Nat)) (hp : Nat → BitVec 64) (c : Claim) : ClosArgs := ⟨e,
    ls, hp, c.start, c.stop⟩

end

public section

/-! ## The lists in a memory that agrees -/

section
variable {d d' : DataMem} {e : PlanEnv} {ls : List (List RHint × Nat)} {hp : Nat → BitVec 64}

/-- A hint's bytes are among those read. -/
theorem hint_rd (h : ListsAt d e ls hp) {i j o n : Nat} (hi : i < ls.length) (hj : j < ls[i].1.length)
    (ho : o + n ≤ 40) {q : BitVec 64}
    (hq : InRange (hp i + BitVec.ofNat 64 (40 * j) + BitVec.ofNat 64 o) n q) : PlanReads d e ls hp q := by
  have hnw := (h.2.2.2 i hi).2.2.2.1
  unfold NoWrap at hnw
  rw [addr_add] at hq
  exact .inr ⟨i, hi, .inl (inRange_sub hq (by omega) (by omega))⟩

/-- A name's bytes are among those read. -/
theorem name_rd {i j : Nat} (hi : i < ls.length) (hj : j < ls[i].1.length) {s : String} (hs :
    (ls[i].1[j]).streamName = some s) {p : BitVec 64}
    (h1 : WordAt d (hp i + BitVec.ofNat 64 (40 * j) + 24#64) 8 p.toNat) (h2 : WordAt d (hp i + BitVec.ofNat 64
        (40 * j) + 24#64 + 8#64) 8 s.utf8ByteSize)
    {q : BitVec 64} (hq : InRange p s.utf8ByteSize q) : HintNames d ls hp q := by
  rw [BitVec.add_assoc] at h2
  exact ⟨i, hi, j, hj, p.toNat, s.utf8ByteSize, h1, h2, by rw [hs]; rfl, by rwa [BitVec.ofNat_toNat,
      BitVec.setWidth_eq]⟩

/-- **The names' bytes** are the same. -/
theorem names_sub (h : ListsAt d e ls hp) (hd : ∀ q, PlanReads d e ls hp q → d'.get? q = d.get? q) {q : BitVec 64} :
    HintNames d' ls hp q ↔ HintNames d ls hp q := by
  have key : ∀ i (hi : i < ls.length), ∀ j < ls[i].1.length, ∀ o v, o + 8 ≤ 40 →
      (WordAt d' (hp i + BitVec.ofNat 64 (40 * j) + BitVec.ofNat 64 o) 8 v ↔ WordAt d (hp i + BitVec.ofNat 64
          (40 * j) + BitVec.ofNat 64 o) 8 v) :=
    fun i hi j hj o v ho ↦ ⟨fun hw ↦ word_agree hw fun q hq ↦ (hd q (hint_rd h hi hj ho hq)).symm,
      fun hw ↦ word_agree hw fun q hq ↦ hd q (hint_rd h hi hj ho hq)⟩
  constructor
  · rintro ⟨i, hi, j, hj, q, len, h1, h2, h3⟩
    exact ⟨i, hi, j, hj, q, len, (key i hi j hj 24 q (by decide)).mp h1, (key i hi j hj 32 len (by decide)).mp h2, h3⟩
  · rintro ⟨i, hi, j, hj, q, len, h1, h2, h3⟩
    exact ⟨i, hi, j, hj, q, len, (key i hi j hj 24 q (by decide)).mpr h1, (key i hi j hj 32 len (by decide)).mpr h2, h3⟩

theorem names_eq (h : ListsAt d e ls hp) (hd : ∀ q, PlanReads d e ls hp q →
    d'.get? q = d.get? q) : HintNames d' ls hp = HintNames d ls hp :=
  funext fun _ ↦ propext (names_sub h hd)

/-- **The lists stay.** -/
theorem lists_agree (h : ListsAt d e ls hp) (hd : ∀ q, PlanReads d e ls hp q →
    d'.get? q = d.get? q) : ListsAt d' e ls hp := by
  obtain ⟨h1, h2, h3, h4⟩ := id h
  refine ⟨h1, h2, h3, fun i hi ↦ ?_⟩
  obtain ⟨w1, h5, w2, h6, h7⟩ := h4 i hi
  unfold NoWrap at h2
  have hl : ∀ {o v}, o + 8 ≤ 32 → WordAt d (e.lists + BitVec.ofNat 64 (32 * i) + BitVec.ofNat 64 o) 8 v →
      WordAt d' (e.lists + BitVec.ofNat 64 (32 * i) + BitVec.ofNat 64 o) 8 v := fun {o v} ho hw ↦ by
    rw [addr_add] at hw ⊢
    exact word_agree hw fun q hq ↦ hd q (.inl (inRange_sub hq (by omega) (by omega)))
  refine ⟨?_, h5, hl (o := 8) (by decide) w2, h6, fun j hj ↦ ⟨?_, fun s hs ↦ ?_⟩⟩
  · have := hl (o := 0) (by decide) (by rw [BitVec.add_zero]; exact w1)
    rwa [BitVec.add_zero] at this
  · exact word_agree (h7 j hj).1 fun q hq ↦ hd q (hint_rd h hi hj (o := 0) (n := 4)
      (by decide) (by rw [BitVec.add_zero]; exact hq))
  · have hN := (h7 j hj).2 s hs
    obtain ⟨p, p1, p2, -, -⟩ := id hN
    refine (nameIn_agree (N := InRange p s.utf8ByteSize) ⟨hN, p, p1, fun i hi ↦ ?_⟩ (fun q hq ↦ hd q
        (hint_rd h hi hj (o := 24) (n := 16) (by decide) hq))
      fun q hq ↦ hd q (name_rd hi hj hs p1 p2 hq).reads).1
    exact inRange_base_add hi

end

/-- **The constants stay** while their bytes do. -/
theorem consts_agree [Kraken.Labels] {d d' : DataMem} (h : PlanConsts d)
    (hd : ∀ b ∈ planConstRegions, ∀ i < b.2, d'.get? (b.1 + BitVec.ofNat 64 i) = d.get?
        (b.1 + BitVec.ofNat 64 i)) : PlanConsts d' := by
  obtain ⟨c1, c2, c3, c4, c5⟩ := h
  have m1 : ((Kraken.label! ProverX64V3Clmul.Shim.emptyTableLabel).toBitVec, 32) ∈ planConstRegions := by simp
      [planConstRegions]
  have m2 : ((Kraken.label! ProverX64V3Clmul.Shim.emptyGroupLabel).toBitVec, 16) ∈ planConstRegions := by simp
      [planConstRegions]
  refine ⟨c1.of_agree fun i hi ↦ hd _ m1 i (Nat.lt_of_lt_of_le hi (show 8 ≤ 32 by decide)), fun i hi ↦ ?_,
      fun i hi ↦ (hd _ m2 i (by simpa using hi)).trans (c3 i hi),
    c4, fun p hp ↦ ⟨fun i hi ↦ ?_, (c5 p hp).2⟩⟩
  · refine Eq.trans ?_ (c2 i hi)
    have := hd _ m1 (8 + i) (by simp only [List.length_replicate] at hi; show 8 + i < 32; omega)
    rw [← addr_add] at this
    exact this
  · refine Eq.trans ?_ ((c5 p hp).1 i hi)
    simp only [strPools, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact hd ((Kraken.label! nextPoolLabel).toBitVec, 16) (by simp [planConstRegions]) i (by simpa using hi)
    · exact hd ((Kraken.label! ".LCPI273_0").toBitVec, 16) (by simp [planConstRegions]) i (by simpa using hi)

/-! ## The slots -/

/-- The slots of some tasks are among all. -/
theorem slots_sub {e : PlanEnv} (h : NoWrap e.slots (56 * e.tasks)) {a b : Nat} (hab : a ≤ b) (hb : b ≤ e.tasks)
    {q : BitVec 64} (hq : e.Slots a b q) :
    e.Slots 0 e.tasks q := by
  unfold NoWrap at h
  show InRange (e.slots + BitVec.ofNat 64 (56 * 0)) (56 * (e.tasks - 0)) q
  rw [Nat.mul_zero, BitVec.add_zero, Nat.sub_zero]
  exact inRange_sub hq (by omega) (by omega)

/-- Two ranges of tasks have no common byte in their slots. -/
theorem slots_off {e : PlanEnv} (h : NoWrap e.slots (56 * e.tasks)) {a b a' b' : Nat} (hab : a ≤ b) (hb : b ≤ a')
    (hab' : a' ≤ b') (hb' : b' ≤ e.tasks)
    {q : BitVec 64} (hq : e.Slots a b q) : ¬ e.Slots a' b' q := fun hq' ↦ by
  unfold NoWrap at h
  have ht : ∀ t, t ≤ e.tasks → 56 * t < 2 ^ 64 → (e.slot t).toNat = e.slots.toNat + 56 * t ∨
      e.slots.toNat + 56 * t = 2 ^ 64 := fun t h1 h2 ↦ by
    by_cases h3 : e.slots.toNat + 56 * t < 2 ^ 64
    · exact .inl (toNat_add_ofNat _ _ h3)
    · exact .inr (by omega)
  obtain ⟨i, hi, rfl⟩ := at_off hq
  obtain ⟨i', hi', he⟩ := at_off hq'
  have e1 := congrArg BitVec.toNat he
  have e2 : ∀ t i, e.slot t + BitVec.ofNat 64 i = e.slots + BitVec.ofNat 64 (56 * t + i) := fun t i ↦ addr_add _ _ _
  rw [e2, e2, toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)] at e1
  omega

/-! ## The job's claims -/

section
variable [Host] {rt : Runtime} {S T : Nat} {tbs : Nat → BitVec 64} {job : Job} {cell : BitVec 64} {J : BitVec 64 →
    Prop} {stop : MachineState → Prop}
  {d : DataMem} {e : PlanEnv} {ls : List (List RHint × Nat)} {hp : Nat → BitVec 64}

/-- **`Plan::new`'s claims**: each numbers its tasks' hints and keeps its parts' blocks. -/
theorem plan_claims (hM : PlanMem d e ls hp) (hcl : ∀ w < T, ClosFn rt S (tbs w) stop)
    (hent : job.entry = Kraken.label! ProverX64V3Clmul.Execute.ExecutePlanClosure0.entryLabel)
        (hdata : job.data = e.env) (hn : job.tasks = e.tasks)
    (hJ : ∀ q, JobRd d e ls hp q ∨ e.Slots 0 e.tasks q → J q) :
    ClaimRunSlots rt S T tbs False job cell J .none (fun _ ↦ JobRd d e ls hp) (fun c ↦ e.Slots c.start c.stop)
        (PartsOf d e ls hp)
      (fun c ↦ closEnds (claimArgs e ls hp c)) stop d := by
  intro c hc m _ hP hgs _ hJm ho _ _
  obtain ⟨hc1, hc2, hw⟩ := hc
  rw [hn] at hc2
  obtain ⟨p1, p2, p3, p4, p5, p6, -, -, -, p10⟩ := hP
  have hR : RdNum False (tbs c.worker) (JobRd d e ls hp) = JobRd d e ls hp := funext fun q ↦ propext ⟨fun h ↦
      h.resolve_right fun h ↦ h.1, .inl⟩
  have hsl : ∀ q, e.Slots c.start c.stop q → e.Slots 0 e.tasks q := fun q ↦ slots_sub hM.slotsNW (Nat.le_of_lt hc1) hc2
  have ag : ∀ q, JobRd d e ls hp q → m.dmem.get? q = d.get? q := fun q hq ↦ ho q ⟨.inl hq, id⟩
  have agP : ∀ q, PlanReads d e ls hp q → m.dmem.get? q = d.get? q := fun q hq ↦ ag q (.inr (.inl hq))
  have hnames := names_eq hM.lists agP
  have hown : ∀ q, JobRd d e ls hp q ∨ e.Slots c.start c.stop q → J q := fun q hq ↦ hJ q (hq.imp_right (hsl q))
  have byt : ∀ b ∈ planConstRegions, ∀ i < b.2, m.dmem.get? (b.1 + BitVec.ofNat 64 i) = d.get?
      (b.1 + BitVec.ofNat 64 i) :=
    fun b hb i hi ↦ ag _ (.inr (.inr ⟨b, hb, inRange_base_add hi⟩))
  have stk : StackOk m S := p4
  have hlt : c.stop < 2 ^ 64 := by
    have h1 := hM.lists.2.1
    have h2 : e.tasks = (e.n + 1024 - 1) / 1024 := rfl
    unfold NoWrap at h1
    omega
  have reg64 : ∀ {x : BitVec 64} {n : Nat}, x.toNat = n → x = BitVec.ofNat 64 n := fun {x n} h ↦ by rw [← h,
      BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have pre : ClosPre S (claimArgs e ls hp c) (JobRd d e ls hp) (e.Slots c.start c.stop) [] m := by
    refine ⟨⟨stk, p5, p10, fun l hl _ ↦ ⟨(hgs.1 l hl).1, (hgs.1 l hl).2, fun q hq hs ↦ ?_⟩, fun q hq ↦ ⟨hJm q
        (hown q hq), fun hs ↦ p6 q hs (hown q hq)⟩,
      fun q hq ↦ hM.sep q (hsl q hq), ⟨fun _ h ↦ (nomatch h), fun _ h ↦ (nomatch h)⟩⟩, hgs.2, rfl, p1.trans hdata,
          reg64 p2, reg64 p3, hc2,
      Nat.lt_trans hc1 hlt, fun w hw ↦ ?_, lists_agree hM.lists agP, fun i hi ↦ ⟨fun o ho ↦ .inr (.inl (.inr ⟨i, hi,
          .inl (inRange_base_add ho)⟩)),
        fun o ho ↦ ?_⟩, fun q hq ↦ ?_, hM.few, ?_, fun b hb ↦ ⟨hM.constsNW b hb, fun q hq ↦ .inr (.inr ⟨b, hb,
            hq⟩)⟩, ?_, fun q hq ↦ hq⟩
    · obtain ⟨i, hi, rfl⟩ := at_off hq
      exact hgs.2 _ hs l hl i hi (BarFix.self _)
    · obtain ⟨h1, h2⟩ := hM.words w hw
      exact ⟨word_agree h1 fun q hq ↦ ag q (.inl ⟨w, hw, hq⟩), h2, fun i hi ↦ .inl ⟨w, hw, inRange_base_add hi⟩⟩
    · have h1 := hM.lists.2.1
      have h2 : e.n = ls.length := hM.lists.1
      have h3 : i < ls.length := hi
      unfold NoWrap at h1
      exact .inr (.inl (.inl (inRange_sub (o := 32 * i) (inRange_base_add ho) (by omega) (by omega))))
    · rw [show HintNames m.dmem (claimArgs e ls hp c).ls (claimArgs e ls hp c).hp = _ from hnames] at hq
      exact .inr (.inl hq.reads)
    · exact consts_agree hM.consts byt
    · have h1 := hM.slotsNW
      unfold NoWrap at h1 ⊢
      have h2 : (e.slot c.start).toNat = e.slots.toNat + 56 * c.start := toNat_add_ofNat _ _ (by omega)
      show (e.slot c.start).toNat + 56 * (c.stop - c.start) ≤ 2 ^ 64
      omega
  rw [Slots.wr_none]
  show AllocGo rt S (tbs c.worker) (RdNum False (tbs c.worker) (JobRd d e ls hp)) _ _ _ _ _ _ _ _
  rw [hR, hent]
  refine AllocGo.mono (fun _ _ _ ↦ ⟨fun _ h ↦ (nomatch h), fun _ h ↦ (nomatch h)⟩) (fun bs st h ↦ ?_) _ _ _
      (hcl c.worker hw _ _ _ _ m pre)
  obtain ⟨h1, h2, h3, hdf, hs, h4, h5, h6, h7⟩ := h
  refine ⟨h1, h2, h3, hdf, ?_, fun _ h ↦ (nomatch h)⟩
  rw [Slots.done_none]
  exact ⟨hs, h4, h5, h6, fun t a b ↦ hnames ▸ h7 t a b⟩

/-- **What the pool asks of the claims' bytes.** -/
theorem plan_use (hM : PlanMem d e ls hp) (hn : job.tasks = e.tasks) (d' : DataMem) :
    SlotUse T job.tasks J .none (fun _ ↦ JobRd d e ls hp) (fun c ↦ e.Slots c.start c.stop) (PartsOf d e ls hp) d' where
  apart c c' h h' ha q hq hq' := by
    obtain ⟨a1, a2, -⟩ := h
    obtain ⟨b1, b2, -⟩ := h'
    rw [hn] at a2 b2
    refine (hq'.elim (fun hq' ↦ ?_) fun hq' ↦ (hM.sep q (slots_sub hM.slotsNW (Nat.le_of_lt a1) a2 hq)).1 hq').elim
    exact ha.elim (fun ha ↦ slots_off hM.slotsNW (Nat.le_of_lt a1) ha (Nat.le_of_lt b1) b2 hq hq') fun ha ↦
      slots_off hM.slotsNW (Nat.le_of_lt b1) ha (Nat.le_of_lt a1) a2 hq' hq
  mine _ _ _ _ _ _ h := h.elim
  sub _ _ _ h := h.elim
  slot _ _ _ h := h.elim
  frame c bs d1 d2 h hQ hag := by
    obtain ⟨hs, h1, h2, h3, h4⟩ := hQ
    have hbl : ∀ q, InWords bs q → d2.get? q = d1.get? q := fun q ⟨b, hb, hq⟩ ↦ hag q (.inr ⟨b, hb, fun h ↦
        (nomatch h), hq⟩)
    have hin : ∀ t, c.start ≤ t → t < c.stop → ∀ b ∈ (hs t).blocks, b ∈ bs := fun t a b b' hb' ↦ h1.mem_iff.mpr
        (mem_prevBlocks.mpr ⟨t, a, b, hb'⟩)
    have h56 := hM.slotsNW
    have hc2 := h.2.1
    rw [hn] at hc2
    unfold NoWrap at h56
    refine ⟨hs, h1, fun b hb ↦ ?_, h3, fun t a b ↦ Closure.PartIn.agree (h4 t a b) (fun b' hb' ↦ (h2 b'
        (hin t a b b' hb')).2.2.2.1) (fun q hq ↦ ?_)
      (fun q hq ↦ hag q (.inl ⟨.inl (.inr (.inl hq.reads)), id⟩)) fun q ⟨b', hb', hq⟩ ↦ hbl q ⟨b', hin t a b b' hb',
          hq⟩⟩
    · obtain ⟨b1, b2, b3, b4⟩ := h2 b hb
      exact ⟨b1, b2, fun i hi ↦ by rw [hbl _ ⟨b, hb, inRange_base_add hi⟩]; exact b3 i hi, b4⟩
    · refine hag q (.inl ⟨.inr ?_, id⟩)
      show InRange (e.slot c.start) _ q
      have e1 : e.slot t = e.slot c.start + BitVec.ofNat 64 (56 * (t - c.start)) := by
        simp only [PlanEnv.slot]
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        congr 2
        omega
      rw [e1] at hq
      exact inRange_sub hq (by omega) (by omega)
  blocks _ _ _ _ := rfl
  keep _ _ _ _ _ _ := trivial
  init _ _ := ⟨rfl, trivial⟩

end

/-! ## All the claims -/

theorem prevBlocks_append (hs : Nat → PartHdr) {a b c : Nat} (hab : a ≤ b)
    (hbc : b ≤ c) : prevBlocks hs a c = prevBlocks hs a b ++ prevBlocks hs b c := by
  unfold prevBlocks
  rw [← List.flatMap_append, show List.range' b (c - b) = List.range' (a + (b - a)) (c - b) by rw [show a +
      (b - a) = b by omega],
    List.range'_append_1, show b - a + (c - b) = c - a by omega]

theorem prevBlocks_congr {hs hs' : Nat → PartHdr} {a b : Nat} (h : ∀ t, a ≤ t → t < b →
    hs t = hs' t) : prevBlocks hs a b = prevBlocks hs' a b :=
  List.flatMap_congr fun t ht ↦ by
    obtain ⟨h1, h2⟩ := List.mem_range'_1.mp ht
    rw [h t h1 (by omega)]

/-- **The claims of a tiling leave every task's part**, in blocks that are the claims'. -/
theorem parts_all {d0 : DataMem} {e : PlanEnv} {ls : List (List RHint × Nat)} {hp : Nat → BitVec 64} {T n : Nat}
    {gs : Claim → List Region} {M : DataMem} :
    ∀ {a : Nat} {cs : List Claim}, a ≤ n → Tiles T a n cs → (∀ c ∈ cs, PartsOf d0 e ls hp c (gs c) M) → ∃ hs,
        (cs.flatMap gs).Perm (prevBlocks hs a n) ∧
      ∀ t, a ≤ t → t < n → PartIn (HintNames d0 ls hp) M (e.slot t) (hs t) (numberTask (taskHints ls t))
  | a, [], h0, h, _ => by
    obtain rfl : a = n := Nat.le_antisymm h0 h
    exact ⟨fun _ ↦ ⟨⟨0, 0⟩, ⟨0, 0⟩⟩, by simp [prevBlocks], fun t a b ↦ absurd (Nat.lt_of_le_of_lt a b)
        (Nat.lt_irrefl _)⟩
  | a, k :: cs, _, ⟨h1, h2, h3, _, h4⟩, hQ => by
    obtain ⟨hs2, p2, q2⟩ := parts_all h3 h4 fun c hc ↦ hQ c (List.mem_cons_of_mem _ hc)
    obtain ⟨hs1, p1, -, -, q1⟩ := hQ k List.mem_cons_self
    rw [h1] at p1 q1
    refine ⟨fun t ↦ if t < k.stop then hs1 t else hs2 t, ?_, fun t a b ↦ ?_⟩
    · rw [List.flatMap_cons, prevBlocks_append _ (Nat.le_of_lt h2) h3, prevBlocks_congr (hs' := hs1) fun t _ h ↦
        ite_eq_left h,
        prevBlocks_congr (hs' := hs2) (a := k.stop) fun t h _ ↦ ite_eq_right (Nat.not_lt.mpr h)]
      exact p1.append p2
    · by_cases ht : t < k.stop
      · simp only [ht, ↓reduceIte]
        exact q1 t a ht
      · simp only [ht, ↓reduceIte]
        exact q2 t (Nat.not_lt.mp ht) b

end

#guard_axioms plan_claims
#guard_axioms plan_use
#guard_axioms parts_all

end ProverX64V3Clmul.Execute.ExecOnce.PlanJob
