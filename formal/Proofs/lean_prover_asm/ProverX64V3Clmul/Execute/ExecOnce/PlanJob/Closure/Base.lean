module

public import ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Closure.Walks
public import ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Kit.Call

/-!
# `Plan::new::{closure#0}` (x86-64): the call, its entry and the edge rule

A call of the closure (`CC`): the runtime, its callees' stack `S` below the frame, the runtime's
state, the environment, the lists, the tasks `[start, stop)`, the entry state. Its entry's facts
are `PlanClaimPre` with `S + frameSize` bytes of stack (`CC.Entry`, unfolded by `CC.pre`). It
gives back no caller block (`Kit.Call.old = []`).

Every cut past the entry has the six base regions (`baseList`): the frame, the environment, the
empty table and the GOT slots of `malloc`, `realloc` and `free`, all clean (`base_clean`). From
region 6 on a cut has windows: the words the closure reads and the task's slot (clean, not born),
or the ids' next `u32` in their block (heapish, born).

The heap part of every cut (`heap`): the bytes an allocator may hand out and the tasks' slots.
`At2.stepC` is the edge rule between cuts past the entry.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Closure

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (RHint)
open ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Kit (RtNow Heapish Clean Within)

@[expose] public section

/-- A call of the closure. -/
structure CC where
  rt : Runtime
  S : Nat
  σ : RtState
  e : PlanEnv
  ls : List (List RHint × Nat)
  hp : Nat → BitVec 64
  start : Nat
  stop : Nat
  m0 : MachineData

namespace CC

variable (c : CC)

/-- The call for the kit: the frame of `frameSize` bytes, no caller block. -/
def call : Kit.Call := ⟨c.rt, c.S, frameSize, c.σ, c.m0, []⟩

/-- The frame's base. -/
abbrev base : BitVec 64 := rspOf c.m0 - BitVec.ofNat 64 frameSize

/-- The entry's facts. -/
abbrev Entry [Kraken.Labels] : Prop :=
  PlanClaimPre c.rt (c.S + frameSize) c.σ c.e c.ls c.hp c.start c.stop c.m0

/-- What the closure's callees read besides the words: the lists, the hints, their names. -/
abbrev Rd (p : BitVec 64) : Prop := PlanReads c.m0.dmem c.e c.ls c.hp p

/-- The hints' names' bytes, which the parts' names point to. -/
abbrev Nm (p : BitVec 64) : Prop := HintNames c.m0.dmem c.ls c.hp p

/-- The tasks' slots. -/
abbrev Slots (p : BitVec 64) : Prop := c.e.Slots c.start c.stop p

end CC

variable [Kraken.Labels]

/-- The empty table's address. -/
abbrev tblAddr : BitVec 64 := (Kraken.label! SegRun.Args.emptyTableLabel).toBitVec

/-- The empty group's address. -/
abbrev grpAddr : BitVec 64 := (Kraken.label! SegRun.Args.emptyGroupLabel).toBitVec

/-- **The entry's facts**, named. -/
structure Pre (c : CC) : Prop where
  rt : RtPre c.rt (c.S + frameSize) c.σ c.m0
  df : c.m0.df = false
  align : (rspOf c.m0).toNat % 16 = 8
  rdi : reg c.m0 .rdi = c.e.env
  rsi : (reg c.m0 .rsi).toNat = c.start
  rdx : (reg c.m0 .rdx).toNat = c.stop
  tasks : c.stop ≤ c.e.tasks
  words : ∀ w ∈ c.e.words, WordAt c.m0.dmem w.1 8 w.2 ∧ NoWrap w.1 8
  lists : ListsAt c.m0.dmem c.e c.ls c.hp
  nh : (c.ls.flatMap (·.1)).length < 2 ^ 32
  consts : PlanConsts c.m0.dmem
  cdis : Disjoint planConstRegions
  cown : NotOwned c.σ planConstRegions
  cap : ∀ p, InRegions planConstRegions p → ¬ c.Slots p ∧ ¬ scratchRet c.m0 (c.S + frameSize) p
  smap : Mapped c.m0.dmem (c.e.slot c.start) (56 * (c.stop - c.start))
  snw : NoWrap (c.e.slot c.start) (56 * (c.stop - c.start))
  sgot : GotApart (c.e.slot c.start) (56 * (c.stop - c.start))
  rdmap : ∀ p, c.Rd p → (c.m0.dmem.get? p).isSome
  apart : ∀ p, c.Slots p ∨ c.Rd p ∨ (∃ w ∈ c.e.words, InRange w.1 8 p) →
    ¬ c.σ.own p ∧ ¬ scratchRet c.m0 (c.S + frameSize) p ∧
      (c.Slots p → ¬ c.Rd p ∧ ¬ ∃ w ∈ c.e.words, InRange w.1 8 p)

/-- The base regions. -/
def baseList (c : CC) : List (BitVec 64 × Nat) :=
  [(c.base, frameSize + 8), (c.e.env, 8), (tblAddr, 32), (gotAddr "malloc", 8),
    (gotAddr "realloc", 8), (gotAddr "free", 8)]

/-- The base regions' ghosts. -/
structure BaseG (c : CC) (g : Nat → BitVec 64) : Prop where
  g17 : g 17 = c.base
  rdi : g Reg64.rdi.idx = c.e.env
  g18 : g 18 = tblAddr
  g19 : g 19 = gotAddr "malloc"
  g20 : g 20 = gotAddr "realloc"
  g21 : g 21 = gotAddr "free"

/-- Every cut's heap part: the bytes an allocator may hand out, and the tasks' slots. -/
def heap (c : CC) (_ : Nat) (_ : Nat → BitVec 64) (a : BitVec 64) : Prop :=
  Heapish c.call a ∨ c.Slots a

/-- **A window's kind**: clean, not born, apart from the frame and, written, from every base
region; or in the heap and born. -/
def WinKind (c : CC) (B : Cut2) (r : Nat) (b : BitVec 64) (n : Nat) : Prop :=
  (Clean c.call b n ∧ Apart b n c.base (frameSize + 8) ∧
      (r ∉ B.ro → ∀ q ∈ baseList c, Apart b n q.1 q.2) ∧ r ∉ B.born) ∨
    ((∀ i < n, Heapish c.call (b + BitVec.ofNat 64 i)) ∧ r ∈ B.born)

end

public section

variable [Kraken.Labels] {c : CC}

/-- **The entry's facts unfolded.** -/
theorem CC.pre (he : c.Entry) : Pre c := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := he
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩

/-- **The kit's entry.** -/
theorem CC.kit (he : c.Entry) : Kit.Entry c.call where
  rt := (CC.pre he).rt
  old_live _ hb := by cases hb
  old_stack _ hb := by cases hb

omit [Kraken.Labels] in
theorem not_inBlocks_nil {a : BitVec 64} : ¬ Kit.InBlocks [] a := fun ⟨_, hb, _⟩ => by cases hb

omit [Kraken.Labels] in
/-- A region the caller gives: data memory, not wrapping, none of the runtime's, off the stack. -/
theorem clean_of {b : BitVec 64} {n : Nat} (hmap : Mapped c.m0.dmem b n)
    (hnw : NoWrap b n) (hno : ∀ i < n, ¬ c.σ.own (b + BitVec.ofNat 64 i))
    (hap : ∀ i < n, ¬ scratchRet c.m0 (c.S + frameSize) (b + BitVec.ofNat 64 i)) :
    Clean c.call b n :=
  Kit.Entry.clean_of (c := c.call) hmap hnw hno hap fun _ _ => not_inBlocks_nil

omit [Kraken.Labels] in
theorem inRange_of_lt' {a : BitVec 64} {n i : Nat} (hi : i < n) : InRange a n (a + BitVec.ofNat 64 i) :=
  inRange_of_lt _ hi

/-- **A word the closure reads is clean.** -/
theorem word_clean (he : c.Entry) {w : BitVec 64 × Nat} (hw : w ∈ c.e.words) :
    Clean c.call w.1 8 := by
  have hp := CC.pre he
  obtain ⟨hwa, hnw⟩ := hp.words w hw
  exact clean_of hwa.1 hnw (fun i hi => (hp.apart _ (.inr (.inr ⟨w, hw, inRange_of_lt' hi⟩))).1)
    (fun i hi => (hp.apart _ (.inr (.inr ⟨w, hw, inRange_of_lt' hi⟩))).2.1)

omit [Kraken.Labels] in
theorem mapped_of_bytes {d : DataMem} {a : BitVec 64} {bs : List UInt8} (h : BytesAt d a bs) :
    Mapped d a bs.length := fun i hi => by rw [h i hi]; rfl

omit [Kraken.Labels] in
theorem mapped_cat {d : DataMem} {a : BitVec 64} {n m : Nat} (h1 : Mapped d a n)
    (h2 : Mapped d (a + BitVec.ofNat 64 n) m) : Mapped d a (n + m) := fun i hi => by
  by_cases h : i < n
  · exact h1 i h
  · have := h2 (i - n) (by omega)
    rwa [addr_add, show n + (i - n) = i by omega] at this

/-- **A constant region is clean**, given its bytes data memory. -/
theorem const_clean (he : c.Entry) {q : BitVec 64 × Nat} (hq : q ∈ planConstRegions)
    (hmap : Mapped c.m0.dmem q.1 q.2) : Clean c.call q.1 q.2 := by
  have hp := CC.pre he
  exact clean_of hmap (hp.cdis.1 q hq) (fun i hi => hp.cown _ ⟨q, hq, inRange_of_lt' hi⟩)
    (fun i hi => (hp.cap _ ⟨q, hq, inRange_of_lt' hi⟩).2)

/-- The empty table's 32 bytes are data memory. -/
theorem tbl_mapped (he : c.Entry) : Mapped c.m0.dmem tblAddr 32 := by
  obtain ⟨h1, h2, -⟩ := (CC.pre he).consts
  exact mapped_cat (n := 8) (m := 24) h1.1 (by simpa using mapped_of_bytes h2)

/-- The empty group's 16 bytes are data memory. -/
theorem grp_mapped (he : c.Entry) : Mapped c.m0.dmem grpAddr 16 := by
  obtain ⟨-, -, h3, -⟩ := (CC.pre he).consts
  simpa using mapped_of_bytes h3

/-- The frame's bytes are clean. -/
theorem frame_clean (he : c.Entry) : Clean c.call c.base (frameSize + 8) :=
  (CC.kit he).frame_clean

/-- **The base regions are clean**, none empty. -/
theorem base_clean (he : c.Entry) :
    ∀ r < 6, ∀ b n, (baseList c)[r]? = some (b, n) → Clean c.call b n ∧ 0 < n := by
  have hp := CC.pre he
  intro r hr b n hb
  match r, hr, hb with
  | 0, _, hb => cases hb; exact ⟨frame_clean he, by decide⟩
  | 1, _, hb =>
    cases hb
    exact ⟨word_clean he (w := (c.e.env, c.e.cap.toNat)) (by simp [PlanEnv.words]), by decide⟩
  | 2, _, hb =>
    cases hb
    exact ⟨const_clean he (q := (tblAddr, 32)) (by simp [planConstRegions]) (tbl_mapped he),
      by decide⟩
  | 3, _, hb => cases hb; exact ⟨(CC.kit he).got_clean (by simp [runtimeSyms]), by decide⟩
  | 4, _, hb => cases hb; exact ⟨(CC.kit he).got_clean (by simp [runtimeSyms]), by decide⟩
  | 5, _, hb => cases hb; exact ⟨(CC.kit he).got_clean (by simp [runtimeSyms]), by decide⟩

/-- **Task `t`'s slot is clean** and apart from the GOT slots. -/
theorem slot_clean (he : c.Entry) {t : Nat} (h1 : c.start ≤ t) (h2 : t < c.stop) :
    Clean c.call (c.e.slot t) 56 ∧ GotApart (c.e.slot t) 56 := by
  have hp := CC.pre he
  have hnw := hp.snw
  unfold NoWrap at hnw
  have hst : c.e.slot t = c.e.slot c.start + BitVec.ofNat 64 (56 * (t - c.start)) := by
    simp only [PlanEnv.slot]
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2
    omega
  have hoff : 56 * (t - c.start) + 56 ≤ 56 * (c.stop - c.start) := by omega
  have hin : ∀ i < 56, c.Slots (c.e.slot t + BitVec.ofNat 64 i) := fun i hi => by
    show InRange _ _ _
    rw [hst, addr_add]
    exact inRange_of_lt' (by omega)
  refine ⟨clean_of (fun i hi => by rw [hst, addr_add]; exact hp.smap _ (by omega))
    (by unfold NoWrap; rw [hst, toNat_add_ofNat _ _ (by omega)]; omega)
    (fun i hi => (hp.apart _ (.inl (hin i hi))).1) (fun i hi => (hp.apart _ (.inl (hin i hi))).2.1),
    fun l hl j hj h => hp.sgot l hl j hj ?_⟩
  have ht : (c.e.slot t).toNat = (c.e.slot c.start).toNat + 56 * (t - c.start) := by
    rw [hst, toNat_add_ofNat _ _ (by omega)]
  rw [inRange_iff (by omega)] at h
  rw [inRange_iff (by omega)]
  omega

end

/-! ## The base ghosts and regions -/

public section

variable [Kraken.Labels] {c : CC}

/-- An edge keeps the base ghosts it does not give. -/
theorem BaseG.keep {g g' : Nat → BitVec 64} (h : BaseG c g) (hk : ∀ j < 22, g' j = g j) :
    BaseG c g' :=
  ⟨by rw [hk 17 (by decide)]; exact h.g17, by rw [hk _ (by decide)]; exact h.rdi,
    by rw [hk 18 (by decide)]; exact h.g18, by rw [hk 19 (by decide)]; exact h.g19,
    by rw [hk 20 (by decide)]; exact h.g20, by rw [hk 21 (by decide)]; exact h.g21⟩

omit [Kraken.Labels] in
/-- `σ` gives no ghost below all of its own. -/
theorem lookup_lt {σ : List (Nat × Sym)} {m : Nat} (h : ∀ q ∈ σ, m ≤ q.1) {j : Nat} (hj : j < m) :
    σ.lookup j = none := by
  induction σ with
  | nil => rfl
  | cons q t ih =>
    have hq := h q (List.mem_cons_self ..)
    simp only [List.lookup, show (j == q.1) = false from by simp only [beq_eq_false_iff_ne]; omega]
    exact ih fun q' hq' => h q' (List.mem_cons_of_mem _ hq')

/-- A ghost below every one `σ` gives is kept. -/
theorem gOf_lt {σ : List (Nat × Sym)} {m : Nat} (h : ∀ q ∈ σ, m ≤ q.1) {j : Nat}
    (hj : j < m) (env : Env) : gOf σ env j = env.vars j := by
  simp only [gOf, sv, lookup_lt h hj, Option.getD_none]
  rfl

/-- A ghost `σ` does not give is kept. -/
theorem gOf_none {σ : List (Nat × Sym)} {j : Nat} (h : σ.lookup j = none) (env : Env) :
    gOf σ env j = env.vars j := by
  simp only [gOf, sv, h, Option.getD_none]
  rfl

/-- An edge whose ghosts are all from `22` keeps the base ghosts. -/
theorem BaseG.gOf {g : Nat → BitVec 64} (hb : BaseG c g) {σ : List (Nat × Sym)}
    (hσ : ∀ q ∈ σ, 22 ≤ q.1) {env : Env} (henv : env.vars = g) : BaseG c (gOf σ env) :=
  hb.keep fun j hj => by rw [gOf_lt hσ hj, henv]

/-- **A cut's regions**: the base ones, then its windows. -/
theorem cut_regions {B : Cut2} {more : List (Nat × Nat)} (hrs : B.rs = baseRs ++ more)
    {g : Nat → BitVec 64} (hb : BaseG c g) :
    B.regions g = baseList c ++ more.map fun p => (g p.1, p.2) := by
  simp only [Cut.regions, hrs, baseRs, List.cons_append, List.nil_append,
    List.map_cons, baseList, hb.g17, hb.rdi, hb.g18, hb.g19, hb.g20, hb.g21]

theorem baseList_len : (baseList c).length = 6 := rfl

/-- A cut's windows: its regions from 6 on. -/
theorem regions_tail {B : Cut2} {more : List (Nat × Nat)} (hrs : B.rs = baseRs ++ more)
    {g : Nat → BitVec 64} (hb : BaseG c g) {r : Nat} (hr : 6 ≤ r) :
    (B.regions g)[r]? = (more.map fun p => (g p.1, p.2))[r - 6]? := by
  rw [cut_regions hrs hb, List.getElem?_append_right (by rw [baseList_len]; omega), baseList_len]

omit [Kraken.Labels] in
/-- The base regions that are not read-only: the frame. -/
theorem base_rw {B : Cut2} (hro : ∀ r < 6, r ∈ B.ro ↔ r ∈ baseRo) {r : Nat} (hr : r < 6)
    (hn : r ∉ B.ro) : r = 0 := by
  rw [hro r hr] at hn
  simp only [baseRo, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
  omega

/-- **The windows are fresh** at an edge: each data memory, not wrapping, not empty, of its kind;
two of them apart unless both are read-only. -/
theorem fresh_tail (he : c.Entry) {B : Cut2} {more : List (Nat × Nat)}
    (hrs : B.rs = baseRs ++ more) (hro : ∀ r < 6, r ∈ B.ro ↔ r ∈ baseRo) {g' : Nat → BitVec 64}
    (hb : BaseG c g') {d : MachineData}
    (hW : ∀ r, 6 ≤ r → ∀ b n, (B.regions g')[r]? = some (b, n) →
      Mapped d.dmem b n ∧ NoWrap b n ∧ 0 < n ∧ WinKind c B r b n)
    (hpair : ∀ r r2, 6 ≤ r → 6 ≤ r2 → r ≠ r2 → ∀ b n b2 n2, (B.regions g')[r]? = some (b, n) →
      (B.regions g')[r2]? = some (b2, n2) → (r ∉ B.ro ∨ r2 ∉ B.ro) → Apart b n b2 n2) :
    Fresh2 c.m0 d (Kit.Out c.call) B g' 6 := by
  have hreg := cut_regions hrs hb
  intro r hr b n hbn
  obtain ⟨hmap, hnw, hpos, hk⟩ := hW r hr b n hbn
  refine ⟨hmap, hnw, fun r2 b2 n2 hne hb2 hro2 => ?_, fun hnb i hi => ?_, fun hbn' i hi => ?_⟩
  · by_cases h6 : 6 ≤ r2
    · exact hpair r r2 hr h6 (Ne.symm hne) b n b2 n2 hbn hb2 hro2
    · have hb2' : (baseList c)[r2]? = some (b2, n2) := by
        rw [hreg, List.getElem?_append_left (by rw [baseList_len]; omega)] at hb2; exact hb2
      obtain ⟨hc2, hn2⟩ := base_clean he r2 (by omega) b2 n2 hb2'
      rcases hk with ⟨hcl, hf, hall, -⟩ | ⟨hh, -⟩
      · by_cases hr2 : r2 ∈ B.ro
        · exact hall (hro2.resolve_right (not_not.mpr hr2)) _ (List.mem_of_getElem? hb2')
        · have := base_rw hro (by omega) hr2
          subst this; cases hb2'; exact hf
      · exact Kit.apart_of_heapish hpos hn2 hh hc2
  · rcases hk with ⟨hcl, -⟩ | ⟨-, hbr⟩
    · exact hcl.2.2 i hi
    · exact absurd hbr hnb
  · rcases hk with ⟨-, -, -, hnbr⟩ | ⟨hh, -⟩
    · exact absurd hbn' hnbr
    · rcases hh i hi with h | h | h
      · exact .inl (.inl h)
      · exact .inr (Option.isNone_iff_eq_none.mp h)
      · exact absurd h not_inBlocks_nil

end

end ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Closure
