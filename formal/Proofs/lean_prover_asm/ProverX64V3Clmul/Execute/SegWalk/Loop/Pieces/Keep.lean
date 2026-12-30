module

public import ProverX64V3Clmul.Execute.SegWalk.Loop.AccStep
public import ProverX64V3Clmul.Execute.SegWalk.Glue
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Rows
public import ProverX64V3Clmul.Execute.LoopEnv

/-!
# `walk::<Segment>`'s loop: its state across the pieces' own writes

The loop's pieces (`Loop/Inv.lean`, `Pieces`) write the frame's locals, and the dispatch the
bytecode counts and the segment's `abandoned` flag. Outside the frame `Held` reads the objects, the
plan (the shared reads) and the program's sites; inside it, the fixed locals (`slotBytes`), `fp`,
`next_free`, the step count and the rows' headers (`heldFrame`).

- `Held.agree`: `Held` where memory agrees off the frame and on `heldFrame`, the step count's word
  given;
- `On.agree`: `On` likewise, RSP, the direction flag and R15 kept;
- `Step.of_writes`: writes in the frame, the segment's bytes and the loop's blocks are a `Step`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Loop

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Hints (inRange_off inRange_off0 inRange_sub WordAt.of_agreeIn tableNew)
open ProverX64V3Clmul.Execute.SegRun
open ProverX64V3Clmul.Execute.WalkMem (PlanAt ListAt markWord)
open ProverX64V3Clmul.KeccakGkr (Frame not_inRange_of_apart')
open ProverX64V3Clmul.Execute.LoopEnv (wordAt_unique inRegions_mono)

@[expose] public section

/-- The loop's state with the step count `n`. -/
def LS.withSteps (s : LS) (n : Nat) : LS := { s with r := { s.r with steps := n } }

/-- The loop's state with the step count `n`, the segment's `abandoned` flag `b` and the bytecode
counts `f`: what the back edge and the dispatch change. -/
def LS.mod (s : LS) (n : Nat) (b : Bool) (f : Nat → Nat) : LS :=
  { s with mem.seg.abandoned := b, r.steps := n, r.bytecodeCount := f }

/-- A byte of the frame, from `R - 8`. -/
def Ctx.inFrame (c : Ctx) (p : BitVec 64) : Prop := InRange (frameReg c.R).1 (frameReg c.R).2 p

/-- **What `Held` reads in the frame besides the fixed locals**: `fp` (`124`), `next_free`
(`524`), the rows' headers (`rowsArea`); the step count (`1384`) is apart. -/
def heldFrame (c : Ctx) (p : BitVec 64) : Prop :=
  InRange (c.slot 124) 4 p ∨ InRange (c.slot 524) 4 p ∨ rowsArea c.R p

end

public section

theorem LS.withSteps_self (s : LS) : s.withSteps s.r.steps = s := rfl

/-- `b + (x + y) = b + x + y` on `BitVec.ofNat`. -/
theorem add_ofNat_add (b : BitVec 64) (x y : Nat) :
    b + BitVec.ofNat 64 (x + y) = b + BitVec.ofNat 64 x + BitVec.ofNat 64 y := by
  rw [BitVec.ofNat_add, BitVec.add_assoc]

/-! ## Off the frame -/

section
variable [Kraken.Labels] {c : Ctx} {s : LS} {d d' : DataMem}

/-- The loop's regions after the frame. -/
def Ctx.restRegs (c : Ctx) (s : LS) : List Region :=
  ([(c.res, walkResBytes), (c.ra, runBytes), (c.la, 24)] ++
    segRegions c.sa c.ga c.pgt c.n c.pg s.h c.gh s.mem.mem.g) ++ s.blocks

/-- **A byte of a region of the loop's other than the frame is not the frame's.** -/
theorem Held.off_frame (H : Held c s d) {r : Region} (hr : r ∈ c.restRegs s) {p : BitVec 64}
    (hp : InRange r.1 r.2 p) : ¬ c.inFrame p := fun hf ↦ by
  have hd := H.disj
  rw [regions_cons] at hd
  obtain ⟨hnw, hpw⟩ := hd
  exact not_inRange_of_apart' (hnw _ List.mem_cons_self) (hnw _ (List.mem_cons_of_mem _ hr))
    (List.rel_of_pairwise_cons hpw hr) hf hp

omit [Kraken.Labels] in
theorem Ctx.mem_restRegs_blocks {r : Region} (hr : r ∈ s.blocks) : r ∈ c.restRegs s :=
  List.mem_append_right _ hr

omit [Kraken.Labels] in
theorem Ctx.mem_restRegs_seg {r : Region}
    (hr : r ∈ segRegions c.sa c.ga c.pgt c.n c.pg s.h c.gh s.mem.mem.g) : r ∈ c.restRegs s :=
  List.mem_append_left _ (List.mem_append_right _ hr)

/-- A byte of the loop's blocks is not the frame's. -/
theorem Held.blocks_off (H : Held c s d) {p : BitVec 64} (hp : InRegions s.blocks p) :
    ¬ c.inFrame p :=
  let ⟨_, hr, hin⟩ := hp; H.off_frame (Ctx.mem_restRegs_blocks hr) hin

/-- A shared read is not the frame's. -/
theorem Held.reads_off (H : Held c s d) {p : BitVec 64} (hp : c.K.reads p) : ¬ c.inFrame p :=
  fun hf ↦ H.reads p ⟨frameReg c.R, by simp [LS.ownRegions, Ctx.fixedRegs], hf⟩ hp

/-- A byte of the `Run`'s is not the frame's. -/
theorem Held.ra_off (H : Held c s d) {p : BitVec 64} (hp : InRange c.ra runBytes p) :
    ¬ c.inFrame p :=
  H.off_frame (r := (c.ra, runBytes)) (List.mem_append_left _ (List.mem_append_left _ (by simp))) hp

/-- A byte of the `Vec<Lanes>`'s header is not the frame's. -/
theorem Held.la_off (H : Held c s d) {p : BitVec 64} (hp : InRange c.la 24 p) : ¬ c.inFrame p :=
  H.off_frame (r := (c.la, 24)) (List.mem_append_left _ (List.mem_append_left _ (by simp))) hp

/-- A byte of a jump table is not the frame's. -/
theorem Held.jt_off (H : Held c s d) {r : Region} (hr : r ∈ segJtRegions) {p : BitVec 64}
    (hp : InRange r.1 r.2 p) : ¬ c.inFrame p := fun hf ↦
  not_inRange_of_apart' (H.jt.2 r hr).1 (H.disj.1 _ (List.mem_append_left _ List.mem_cons_self))
    ((H.jt.2 r hr).2.2.2.1 _ (List.mem_append_left _ List.mem_cons_self)) hp hf

/-- A byte of a string `ExecError::new` reads is off the frame. -/
theorem Held.err_off (H : Held c s d) {r : Region} (hr : r ∈ errConstRegions) {p : BitVec 64}
    (hp : InRange r.1 r.2 p) : ¬ c.inFrame p := fun hf ↦
  not_inRange_of_apart' (H.errConsts.2 r hr).1 (H.disj.1 _ (List.mem_append_left _ List.mem_cons_self))
    ((H.errConsts.2 r hr).2.2.1 _ (List.mem_append_left _ List.mem_cons_self)) hp hf

/-- A byte of a region of `errConsts` is one of its bytes. -/
theorem errConst_byte {r : Region} (hr : r ∈ errConstRegions) {p : BitVec 64}
    (hp : InRange r.1 r.2 p) :
    ∃ pr ∈ errConsts, ∃ j < pr.2.length, r = (addrOf pr.1, pr.2.length) ∧
      p = addrOf pr.1 + BitVec.ofNat 64 j := by
  obtain ⟨pr, hpr, rfl⟩ := List.mem_map.1 hr
  exact ⟨pr, hpr, (p - addrOf pr.1).toNat, hp, rfl,
    by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; abel⟩

/-- A byte of a string `ExecError::new` reads is mapped. -/
theorem Held.err_mapped (H : Held c s d) {r : Region} (hr : r ∈ errConstRegions) {p : BitVec 64}
    (hp : InRange r.1 r.2 p) : (d.get? p).isSome := by
  obtain ⟨pr, hpr, j, hj, -, rfl⟩ := errConst_byte hr hp
  rw [H.errConsts.1 pr hpr j hj]; rfl

/-- A byte of `KECCAK`'s tables is off the frame. -/
theorem Held.kc_off (H : Held c s d) {r : Region} (hr : r ∈ keccakRoRegions) {p : BitVec 64}
    (hp : InRange r.1 r.2 p) : ¬ c.inFrame p := fun hf ↦
  not_inRange_of_apart' (H.kconsts.2 r hr).1 (H.disj.1 _ (List.mem_append_left _ List.mem_cons_self))
    ((H.kconsts.2 r hr).2.2.1 _ (List.mem_append_left _ List.mem_cons_self)) hp hf

/-- A byte of `KECCAK`'s tables is one of an object's of `keccakRoLabels`. -/
theorem keccakRo_byte {r : Region} (hr : r ∈ keccakRoRegions) {p : BitVec 64}
    (hp : InRange r.1 r.2 p) :
    ∃ o ∈ WalkMem.keccakRoLabels, ∃ j < o.2, r = (addrOf o.1, o.2) ∧
      p = addrOf o.1 + BitVec.ofNat 64 j := by
  obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hr
  exact ⟨o, ho, (p - addrOf o.1).toNat, hp, rfl,
    by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; abel⟩

/-- A byte of `KECCAK`'s tables is mapped. -/
theorem Held.kc_mapped (H : Held c s d) {r : Region} (hr : r ∈ keccakRoRegions) {p : BitVec 64}
    (hp : InRange r.1 r.2 p) : (d.get? p).isSome := by
  obtain ⟨o, ho, j, hj, -, rfl⟩ := keccakRo_byte hr hp
  exact WalkMem.keccakRo_mapped H.kconsts.1 o ho j hj

/-! ## The objects where memory agrees -/

/-- **The jump tables stay** where memory agrees on their bytes. -/
theorem segJtAt_agree (h : SegJtAt d)
    (hag : ∀ r ∈ segJtRegions, ∀ p, InRange r.1 r.2 p → d'.get? p = d.get? p) : SegJtAt d' := by
  intro t ht j hj
  obtain ⟨v, hw, hv⟩ := h t ht j hj
  have hr : (addrOf (segJtLabel t), 4 * (segJtTargets t).length) ∈ segJtRegions := by
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl <;> simp [segJtRegions]
  refine ⟨v, hw.of_agree fun i hi ↦ ?_, hv⟩
  rw [← add_ofNat_add]
  exact hag _ hr _ (inRange_off0 (by omega))

omit [Kraken.Labels] in
/-- **The taken streams and counts stay** where memory agrees on their blocks and the shared
reads. -/
theorem TakenAt.agree (h : TakenAt c s d)
    (hag : ∀ p, InRegions (s.hs.block 40) p ∨ InRegions (s.hc.block 4) p ∨ c.K.reads p →
      d'.get? p = d.get? p) : TakenAt c s d' := by
  obtain ⟨hsz, hcap, hst, hpc, hpl, hcnt, hnm⟩ := h
  refine ⟨hsz, hcap, fun i hi ↦ ⟨LoopEnv.streamAt_of_agree (hst i hi).1 fun p hp ↦
      hag p (.inl (LoopEnv.VecHdr.inBlock_of (by omega) hp)),
    c.K.entries_frame _ _ _ _ (hst i hi).2 fun p hp ↦ hag p (.inr (.inr hp))⟩, hpc, hpl,
    fun i hi ↦ (hcnt i hi).of_agree fun j hj ↦
      hag _ (.inr (.inl (LoopEnv.VecHdr.inBlock (by omega) hj))),
    fun i hi ↦ (hnm i hi).agree fun p hp ↦
      hag p (.inl (LoopEnv.VecHdr.inBlock_of (by omega) hp))⟩

omit [Kraken.Labels] in
theorem LS.hs_blocks {r : Region} (hr : r ∈ s.hs.block 40) : r ∈ s.blocks := by
  simp only [LS.blocks, List.mem_append]; exact .inl (.inl (.inl hr))

omit [Kraken.Labels] in
theorem LS.hc_blocks {r : Region} (hr : r ∈ s.hc.block 4) : r ∈ s.blocks := by
  simp only [LS.blocks, List.mem_append]; exact .inl (.inl (.inr hr))

omit [Kraken.Labels] in
theorem LS.rows_blocks {r : Region} (hr : r ∈ rowBlocks s.rs) : r ∈ s.blocks := by
  simp only [LS.blocks, List.mem_append]; exact .inl (.inr hr)

omit [Kraken.Labels] in
theorem LS.lb_blocks {r : Region} (hr : r ∈ s.lb) : r ∈ s.blocks := by
  simp only [LS.blocks, List.mem_append]; exact .inr hr

omit [Kraken.Labels] in
theorem slotWords_offs : ∀ w ∈ slotWords c s, (w.1, w.2.1) ∈ slotOffs := by
  intro w hw
  simp only [slotWords, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> decide

omit [Kraken.Labels] in
/-- A slot past another. -/
theorem Ctx.slot_shift (c : Ctx) (o k : Nat) : c.slot (o + k) = c.slot o + BitVec.ofNat 64 k := by
  unfold Ctx.slot; rw [BitVec.ofNat_add, BitVec.add_assoc]

omit [Kraken.Labels] in
/-- **The fixed locals stay** where memory agrees on their bytes. -/
theorem Slots.agree {s' : LS} (h : Slots c s d) (hw : slotWords c s' = slotWords c s)
    (hhs : s'.hs = s.hs) (hag : ∀ p, slotBytes c p → d'.get? p = d.get? p) : Slots c s' d' := by
  obtain ⟨hws, ⟨ht, spc, sst, pops, h1, h2, h3, h4, hlt, hat⟩, s0, s1, s2, s3, s4, s5, s6⟩ := h
  have hsv : ∀ {k v : Nat}, k + 8 ≤ 56 → WordAt d (c.slot (2744 + k)) 8 v →
      WordAt d' (c.slot (2744 + k)) 8 v := fun hk hv ↦ by
    rw [c.slot_shift] at hv ⊢
    exact WordAt.of_agreeIn hv hk fun p hp ↦ hag p (.inr (.inr (.inr (.inr (.inr (.inr hp))))))
  refine ⟨fun w hw' ↦ ?_, ⟨LoopEnv.wordAt_of_agree0 ht (le_refl _) fun p hp ↦ hag p (.inr (.inl hp)),
      spc, sst, pops,
      LoopEnv.wordAt_of_agree0 h1 (le_refl _) fun p hp ↦ hag p (.inr (.inr (.inl hp))),
      LoopEnv.wordAt_of_agree0 h2 (le_refl _) fun p hp ↦ hag p (.inr (.inr (.inr (.inr (.inl hp))))),
      LoopEnv.wordAt_of_agree0 h3 (le_refl _) fun p hp ↦ hag p (.inr (.inr (.inr (.inl hp)))),
      ?_, hlt, hat⟩,
    hsv (k := 0) (by decide) s0, hsv (k := 8) (by decide) s1, hsv (k := 16) (by decide) s2,
    hsv (k := 24) (by decide) s3, hsv (k := 32) (by decide) s4, hsv (k := 40) (by decide) s5,
    hsv (k := 48) (by decide) s6⟩
  · rw [hw] at hw'
    exact (hws w hw').of_agree fun i hi ↦ hag _ (.inl ⟨_, slotWords_offs w hw', inRange_off0 hi⟩)
  · rw [hhs]
    exact LoopEnv.wordAt_of_agree0 h4 (le_refl _) fun p hp ↦
      hag p (.inr (.inr (.inr (.inr (.inr (.inl hp))))))

omit [Kraken.Labels] in
/-- **A hint list stays** where memory agrees on its 28 bytes, its hints' 40 and its stream
indices' 4. -/
theorem ListAt.agree {HintAt : DataMem → BitVec 64 → ProverAsm.Model.Execute.RHint → Prop}
    (hframe : ∀ d d' a h, HintAt d a h →
      (∀ i < 40, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) → HintAt d' a h)
    {a sp hp : BitVec 64} {ns first : Nat} {l : ProverAsm.Model.Execute.HintList}
    (H : ListAt HintAt d a sp ns hp first l)
    (hhdr : ∀ j < 28, d'.get? (a + BitVec.ofNat 64 j) = d.get? (a + BitVec.ofNat 64 j))
    (hhint : ∀ i < l.hints.length, ∀ j < 40,
      d'.get? (hp + BitVec.ofNat 64 (40 * i) + BitVec.ofNat 64 j) =
        d.get? (hp + BitVec.ofNat 64 (40 * i) + BitVec.ofNat 64 j))
    (hsid : ∀ i < l.hints.length, ∀ j < 4,
      d'.get? (sp + BitVec.ofNat 64 (4 * (first + i)) + BitVec.ofNat 64 j) =
        d.get? (sp + BitVec.ofNat 64 (4 * (first + i)) + BitVec.ofNat 64 j)) :
    ListAt HintAt d' a sp ns hp first l := by
  have hin : ∀ {o n v : Nat}, WordAt d (a + BitVec.ofNat 64 o) n v → o + n ≤ 28 →
      WordAt d' (a + BitVec.ofNat 64 o) n v := fun hw hon ↦ hw.of_agree fun i hi ↦ by
    rw [← add_ofNat_add]; exact hhdr _ (by omega)
  refine ⟨H.ptr.of_agree fun i hi ↦ hhdr i (by omega), hin (o := 8) H.len (by decide),
    hin (o := 16) H.firstW (by decide), H.fits, fun i hi ↦ ?_, hin (o := 24) H.mark (by decide),
    H.markLt⟩
  obtain ⟨ht, hf, hm, hs⟩ := H.hint i hi
  exact ⟨ht.of_agree fun j hj ↦ hhint i hi j (by omega), hframe _ _ _ _ hf (hhint i hi),
    fun j hj ↦ by rw [hhint i hi j hj]; exact hm j hj, hs.of_agree fun j hj ↦ hsid i hi j hj⟩

/-- **The plan's ranges the loop reads**, not wrapping, among the shared reads (`Held.planReads`). -/
abbrev PlanReads (c : Ctx) : Prop :=
  ∀ q, PlanRange c q → NoWrap q.1 q.2 ∧ ∀ j < q.2, c.K.reads (q.1 + BitVec.ofNat 64 j)

/-- **Each pc's hint list at the pointers `lp`** (`Held.lists`). -/
abbrev ListsAt (c : Ctx) (d : DataMem) : Prop :=
  ∀ pc < c.plan.prog.size, ∀ l, c.plan.lists pc = some l → ListPtrs c d pc (c.lp pc).1 (c.lp pc).2

omit [Kraken.Labels] in
/-- **The plan's bytes the loop reads agree**, where memory agrees on the shared reads. -/
theorem planRange_agree (hR : PlanReads c) (hag : ∀ p, c.K.reads p → d'.get? p = d.get? p)
    {q : Region} (hq : PlanRange c q) {j : Nat} (hj : j < q.2) :
    d'.get? (q.1 + BitVec.ofNat 64 j) = d.get? (q.1 + BitVec.ofNat 64 j) :=
  hag _ ((hR q hq).2 j hj)

omit [Kraken.Labels] in
/-- A word in a range of the plan's. -/
theorem planWord (hR : PlanReads c) (hag : ∀ p, c.K.reads p → d'.get? p = d.get? p)
    {q : Region} (hq : PlanRange c q) {o n v : Nat} (hw : WordAt d (q.1 + BitVec.ofNat 64 o) n v)
    (hon : o + n ≤ q.2) : WordAt d' (q.1 + BitVec.ofNat 64 o) n v :=
  hw.of_agree fun i hi ↦ by rw [← add_ofNat_add]; exact planRange_agree hR hag hq (by omega)

omit [Kraken.Labels] in
/-- A word at the start of a range of the plan's. -/
theorem planWord0 (hR : PlanReads c) (hag : ∀ p, c.K.reads p → d'.get? p = d.get? p)
    {q : Region} (hq : PlanRange c q) {n v : Nat} (hw : WordAt d q.1 n v) (hn : n ≤ q.2) :
    WordAt d' q.1 n v :=
  hw.of_agree fun i hi ↦ planRange_agree hR hag hq (by omega)

omit [Kraken.Labels] in
/-- **A pc's hint list's pointers**, by the plan's `at` and the list's header: the hints at
`lp.1`, the stream indices at `lp.2`, the list `ListAt` there. -/
theorem listAt_of (hP : PlanAt c.LK.HintAt c.LK.OpAt d c.pl c.ph c.plan) (hL : ListsAt c d)
    {pc : Nat} (hpc : pc < c.plan.prog.size)
    {l : ProverAsm.Model.Execute.HintList} (hl : c.plan.lists pc = some l) :
    0 < c.ph.atv pc ∧ c.ph.atv pc ≤ c.ph.nLists ∧
      c.ph.lhp (c.ph.atv pc - 1) = (c.lp pc).1 ∧
      (c.lp pc).2 = c.ph.streams + BitVec.ofNat 64 (4 * c.ph.lfirst (c.ph.atv pc - 1)) ∧
      ListAt c.LK.HintAt d (c.ph.lists + BitVec.ofNat 64 (32 * (c.ph.atv pc - 1))) c.ph.streams
        c.ph.nStreams (c.ph.lhp (c.ph.atv pc - 1)) (c.ph.lfirst (c.ph.atv pc - 1)) l := by
  obtain ⟨j, first, hat, -, hhp, hfirst, hsp⟩ := hL pc hpc l hl
  obtain ⟨hat', hm⟩ := hP.atEntry pc hpc
  rw [hl] at hm
  obtain ⟨hj0, hjn, hLA⟩ := hm
  obtain rfl : c.ph.atv pc = j := wordAt_unique hat' hat
  have e1 : c.ph.lhp (c.ph.atv pc - 1) = (c.lp pc).1 :=
    BitVec.eq_of_toNat_eq (wordAt_unique hLA.ptr hhp)
  have e2 : c.ph.lfirst (c.ph.atv pc - 1) = first := wordAt_unique hLA.firstW hfirst
  exact ⟨hj0, hjn, e1, by rw [e2]; exact hsp, hLA⟩

omit [Kraken.Labels] in
/-- **The plan stays** where memory agrees on the shared reads, the plan's ranges among them. -/
theorem planAt_agree (hP : PlanAt c.LK.HintAt c.LK.OpAt d c.pl c.ph c.plan) (hL : ListsAt c d)
    (hR : PlanReads c) (hag : ∀ p, c.K.reads p → d'.get? p = d.get? p) :
    PlanAt c.LK.HintAt c.LK.OpAt d' c.pl c.ph c.plan := by
  have hh : PlanRange c (c.pl + 8#64, 72) := .inl rfl
  have hp : PlanRange c (c.ph.program + 8#64, 16) := .inr (.inl rfl)
  have e : ∀ o : Nat, c.pl + BitVec.ofNat 64 (8 + o) = c.pl + 8#64 + BitVec.ofNat 64 o :=
    fun o ↦ add_ofNat_add _ _ _
  have hdr : ∀ {o v : Nat}, o + 8 ≤ 72 → WordAt d (c.pl + BitVec.ofNat 64 (8 + o)) 8 v →
      WordAt d' (c.pl + BitVec.ofNat 64 (8 + o)) 8 v := fun hon hw ↦ by
    rw [e] at hw ⊢; exact planWord hR hag hh hw hon
  refine ⟨hdr (o := 0) (by decide) hP.atPtr, hdr (o := 8) (by decide) hP.atLen,
    hdr (o := 24) (by decide) hP.listsPtr, hdr (o := 32) (by decide) hP.listsLen,
    hdr (o := 48) (by decide) hP.streamsPtr, hdr (o := 56) (by decide) hP.streamsLen,
    hdr (o := 64) (by decide) hP.program, planWord0 hR hag hp hP.opsPtr (by simp),
    by have := planWord hR hag hp (o := 8) (by rw [← add_ofNat_add]; exact hP.opsLen) (by simp)
       rwa [← add_ofNat_add] at this,
    fun pc hpc ↦ ?_, fun i hi ↦ ?_, hP.nonempty, hP.fits⟩
  · obtain ⟨hw, hm⟩ := hP.atEntry pc hpc
    refine ⟨planWord0 hR hag (.inr (.inr (.inl ⟨pc, hpc, .inl rfl⟩))) hw (le_refl _), ?_⟩
    cases hl : c.plan.lists pc with
    | none => rw [hl] at hm; exact hm
    | some l =>
      obtain ⟨hj0, hjn, e1, e2, hLA⟩ := listAt_of hP hL hpc hl
      refine ⟨hj0, hjn, ?_⟩
      have hlr : PlanRange c (c.ph.lists + BitVec.ofNat 64 (32 * (c.ph.atv pc - 1)), 28) :=
        .inr (.inr (.inr (.inl ⟨c.ph.atv pc - 1, by omega, rfl⟩)))
      refine ListAt.agree c.LK.hintAt_frame hLA (fun i hi ↦ planRange_agree hR hag hlr hi)
        (fun i hi j hj ↦ ?_) (fun i hi j hj ↦ ?_)
      · rw [e1]
        exact planRange_agree hR hag (.inr (.inr (.inr (.inr ⟨pc, hpc, l, hl, i, hi, .inl rfl⟩)))) hj
      · have ea : c.ph.streams + BitVec.ofNat 64 (4 * (c.ph.lfirst (c.ph.atv pc - 1) + i)) =
            (c.lp pc).2 + BitVec.ofNat 64 (4 * i) := by
          rw [e2, Nat.mul_add, add_ofNat_add]
        rw [ea]
        exact planRange_agree hR hag (.inr (.inr (.inr (.inr ⟨pc, hpc, l, hl, i, hi, .inr rfl⟩)))) hj
  · have hq : PlanRange c (c.ph.ops + BitVec.ofNat 64 (48 * i), 48) :=
      .inr (.inr (.inl ⟨i, hi, .inr rfl⟩))
    obtain ⟨ht, hm, ho⟩ := hP.ops i hi
    exact ⟨planWord0 hR hag hq ht (by simp),
      fun j hj ↦ by rw [planRange_agree hR hag hq hj]; exact hm j hj,
      c.LK.opAt_frame _ _ _ _ ho fun j hj ↦ planRange_agree hR hag hq hj⟩

omit [Kraken.Labels] in
/-- **The lists' pointers stay** where memory agrees on the shared reads. -/
theorem listsAt_agree (hP : PlanAt c.LK.HintAt c.LK.OpAt d c.pl c.ph c.plan) (hL : ListsAt c d)
    (hR : PlanReads c) (hag : ∀ p, c.K.reads p → d'.get? p = d.get? p) : ListsAt c d' := by
  intro pc hpc l hl
  obtain ⟨j, first, hat, hj0, hhp, hfirst, hsp⟩ := hL pc hpc l hl
  obtain ⟨-, hjn, -, -, -⟩ := listAt_of hP hL hpc hl
  obtain rfl : c.ph.atv pc = j := wordAt_unique (hP.atEntry pc hpc).1 hat
  have hlr : PlanRange c (c.ph.lists + BitVec.ofNat 64 (32 * (c.ph.atv pc - 1)), 28) :=
    .inr (.inr (.inr (.inl ⟨c.ph.atv pc - 1, by omega, rfl⟩)))
  exact ⟨c.ph.atv pc, first, planWord0 hR hag (.inr (.inr (.inl ⟨pc, hpc, .inl rfl⟩))) hat
    (le_refl _), hj0, planWord0 hR hag hlr hhp (by simp),
    planWord hR hag hlr (o := 16) hfirst (by simp), hsp⟩

omit [Kraken.Labels] in
/-- **What the hints point to stays** where memory agrees on the shared reads, the hints' 40 bytes
among them. -/
theorem refsOk_agree (hR : PlanReads c) (hag : ∀ p, c.K.reads p → d'.get? p = d.get? p)
    (h : RefsOk c.K.reads d c.lp c.plan) : RefsOk c.K.reads d' c.lp c.plan := by
  intro pc hpc l hl i hi
  obtain ⟨hr, harm⟩ := h pc hpc l hl i hi
  have hq : PlanRange c ((c.lp pc).1 + BitVec.ofNat 64 (40 * i), 40) :=
    .inr (.inr (.inr (.inr ⟨pc, hpc, l, hl, i, hi, .inl rfl⟩)))
  generalize (c.lp pc).1 + BitVec.ofNat 64 (40 * i) = a at hr harm hq ⊢
  -- Memory agrees on the hint's 40 bytes.
  have h40 : ∀ p, InRange a 40 p → d'.get? p = d.get? p := fun p hp ↦ by
    have e : a + BitVec.ofNat 64 (p - a).toNat = p := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
    rw [← e]
    exact planRange_agree hR hag hq hp
  have h40' : ∀ p, InRange a 40 p → d.get? p = d'.get? p := fun p hp ↦ (h40 p hp).symm
  have href : ∀ p, WalkMem.hintRefs d' a l.hints[i].1 p → WalkMem.hintRefs d a l.hints[i].1 p := by
    intro p hp
    cases hh : l.hints[i].1
    case allocArm ptr sel sizes =>
      rw [hh] at hp
      obtain ⟨sp, len, h24, h32, hin⟩ := hp
      exact ⟨sp, len, WordAt.of_agreeIn (o := 24) h24 (by decide) h40',
        WordAt.of_agreeIn (o := 32) h32 (by decide) h40', hin⟩
    all_goals (rw [hh] at hp; simp [WalkMem.hintRefs] at hp)
  refine ⟨fun p hp ↦ hr p (href p hp), fun ptr sel sizes hh ↦ ?_⟩
  obtain ⟨h4, h8, q, h24, h32, hmap, hnw, hw⟩ := harm ptr sel sizes hh
  -- Memory agrees on the sizes, which the hint points to.
  have hsz : ∀ p, InRange q (4 * sizes.length) p → d'.get? p = d.get? p := fun p hp ↦
    hag p (hr p (by
      rw [hh]
      exact ⟨q.toNat, sizes.length, h24, h32, by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; exact hp⟩))
  exact ⟨WordAt.of_agreeIn (o := 4) h4 (by decide) h40, WordAt.of_agreeIn (o := 8) h8 (by decide) h40,
    q, WordAt.of_agreeIn (o := 24) h24 (by decide) h40, WordAt.of_agreeIn (o := 32) h32 (by decide) h40,
    fun j hj ↦ by rw [hsz _ (inRange_off0 hj)]; exact hmap j hj, hnw,
    fun j hj ↦ WordAt.of_agreeIn (hw j hj) (by omega) hsz⟩

/-- A pc's hint list, from `Held` (`listAt_of`). -/
theorem Held.listAt (H : Held c s d) {pc : Nat} (hpc : pc < c.plan.prog.size)
    {l : ProverAsm.Model.Execute.HintList} (hl : c.plan.lists pc = some l) :
    0 < c.ph.atv pc ∧ c.ph.atv pc ≤ c.ph.nLists ∧
      c.ph.lhp (c.ph.atv pc - 1) = (c.lp pc).1 ∧
      (c.lp pc).2 = c.ph.streams + BitVec.ofNat 64 (4 * c.ph.lfirst (c.ph.atv pc - 1)) ∧
      ListAt c.LK.HintAt d (c.ph.lists + BitVec.ofNat 64 (32 * (c.ph.atv pc - 1))) c.ph.streams
        c.ph.nStreams (c.ph.lhp (c.ph.atv pc - 1)) (c.ph.lfirst (c.ph.atv pc - 1)) l :=
  listAt_of H.plan H.lists hpc hl

/-- **The plan stays** where memory agrees on the shared reads (`planAt_agree`). -/
theorem Held.plan_agree (H : Held c s d) (hag : ∀ p, c.K.reads p → d'.get? p = d.get? p) :
    PlanAt c.LK.HintAt c.LK.OpAt d' c.pl c.ph c.plan :=
  planAt_agree H.plan H.lists H.planReads hag

/-- **What `Held` reads outside the frame and the bytecode counts**: the shared reads, the taken
streams', rows' and Keccak steps' blocks, the `Run`, the `Vec<Lanes>`'s header, the jump tables,
the program's sites, the strings, `KECCAK`'s tables. -/
@[expose] def heldReads (c : Ctx) (s : LS) (d : DataMem) (p : BitVec 64) : Prop :=
  c.K.reads p ∨ InRegions (s.hs.block 40 ++ rowBlocks s.rs ++ s.lb) p ∨ InRange c.ra runBytes p ∨
    InRange c.la 24 p ∨ (∃ r ∈ segJtRegions, InRange r.1 r.2 p) ∨
    sitesFoot d (BitVec.ofNat 64 c.ph.program.toNat) p ∨ InRegions errConstRegions p ∨
    InRegions keccakRoRegions p

/-- A byte of the frame is none `Held` reads outside it. -/
theorem Held.frame_not_reads (H : Held c s d) {p : BitVec 64} (hp : c.inFrame p) :
    ¬ heldReads c s d p := by
  rintro (h | h | h | h | ⟨r, hr, h⟩ | h | ⟨r, hr, h⟩ | ⟨r, hr, h⟩)
  · exact H.reads_off h hp
  · obtain ⟨b, hb, hin⟩ := h
    refine H.blocks_off ⟨b, ?_, hin⟩ hp
    rcases List.mem_append.mp hb with hb | hb
    · rcases List.mem_append.mp hb with hb | hb
      · exact LS.hs_blocks hb
      · exact LS.rows_blocks hb
    · exact LS.lb_blocks hb
  · exact H.ra_off h hp
  · exact H.la_off h hp
  · exact H.jt_off hr h hp
  · exact (H.sites.2 p h).2.1 ⟨frameReg c.R, List.mem_append_left _ List.mem_cons_self, hp⟩
  · exact H.err_off hr h hp
  · exact H.kc_off hr h hp

/-- **`Held` where memory agrees** on what it reads outside the frame and the bytecode counts
(`heldReads`) and on what it reads in the frame (`heldFrame`), the step count `n` in its slot, the
taken streams and the bytecode counts `f` given: the state with the step count `n`, the segment's
`abandoned` flag `b` (which `Held` does not read) and the counts `f`. -/
theorem Held.agreeR (H : Held c s d) (hk : Kept d d')
    (hag : ∀ p, heldReads c s d p → d'.get? p = d.get? p)
    (hfr : ∀ p, heldFrame c p → d'.get? p = d.get? p) {n : Nat} {b : Bool} {f : Nat → Nat}
    (hst : WordAt d' (c.slot 1384) 8 n) (htk : TakenAt c (s.mod n b f) d') :
    Held c (s.mod n b f) d' := by
  have hrd : ∀ p, c.K.reads p → d'.get? p = d.get? p := fun p hp ↦ hag p (.inl hp)
  have hbl : ∀ p, InRegions (s.hs.block 40 ++ rowBlocks s.rs ++ s.lb) p → d'.get? p = d.get? p :=
    fun p hp ↦ hag p (.inr (.inl hp))
  have hra : ∀ p, InRange c.ra runBytes p → d'.get? p = d.get? p :=
    fun p hp ↦ hag p (.inr (.inr (.inl hp)))
  have hraw : ∀ {o v : Nat}, o + 8 ≤ runBytes → WordAt d (c.ra + BitVec.ofNat 64 o) 8 v →
      WordAt d' (c.ra + BitVec.ofNat 64 o) 8 v := fun hon hw ↦ WordAt.of_agreeIn hw hon hra
  obtain ⟨p0, p8, p16, p24, p32, p40, prs, p240⟩ := H.places
  have hrows0 : ∀ t < 6, RowTableAt d' (c.ra + BitVec.ofNat 64 (48 + 32 * t)) emptyRowTable := by
    intro t ht
    obtain ⟨ho, -, hcnt, -, -, hn, hcap⟩ := prs t ht
    have hle : 48 + 32 * t + 32 ≤ runBytes := by
      have : runBytes = 288 := rfl
      omega
    have hagR : ∀ p, InRange (c.ra + BitVec.ofNat 64 (48 + 32 * t)) 32 p →
        d'.get? p = d.get? p := fun p hp ↦ hra p (inRange_sub (by omega) hp)
    exact ⟨Hints.VecHdrAt.of_agree ho fun p hp ↦ hagR p (LoopEnv.inRange_mono (by decide) hp),
      fun i hi ↦ absurd hi (by simp [emptyRowTable]),
      WordAt.of_agreeIn (o := 24) hcnt (by decide) hagR,
      fun i hi ↦ absurd hi (by simp [emptyRowTable]), fun i hi ↦ absurd hi (by simp [emptyRowTable]),
      hn, hcap⟩
  have hsites : ∀ q, sitesFoot d (BitVec.ofNat 64 c.ph.program.toNat) q → d'.get? q = d.get? q :=
    fun q hq ↦ hag q (.inr (.inr (.inr (.inr (.inr (.inl hq))))))
  have hrows := H.rows.agree (d' := d') (σ' := s.σ) (fun p hp ↦ hp.elim
      (fun h ↦ hfr p (.inr (.inr h)))
      fun h ↦ hbl p (inRegions_mono (fun _ hb ↦ List.mem_append_left _ (List.mem_append_right _ hb)) h))
    fun b hb ↦ (H.rows.live b hb).1
  exact
  { frame := { H.frame with mapped := fun i hi ↦ hk _ (H.frame.mapped i hi) }
    lookupsOff := H.lookupsOff
    fp := H.fp.of_agree fun i hi ↦ hfr _ (.inl (inRange_off0 hi))
    nextFree := H.nextFree.of_agree fun i hi ↦ hfr _ (.inr (.inl (inRange_off0 hi)))
    steps := hst
    taken := htk
    rows := ⟨hrows.tables, hrows.counts, hrows.live, hrows.disj, hrows.frame⟩
    rowsSeg := H.rowsSeg
    emptyOff := H.emptyOff
    regionsRo := H.regionsRo
    rowsTable := H.rowsTable
    lanes := c.LK.lanes_frame _ _ _ _ _ H.lanes fun p hp ↦ hp.elim
      (fun h ↦ hag p (.inr (.inr (.inr (.inl h))))) fun h ↦
        hbl p (inRegions_mono (fun _ hb ↦ List.mem_append_right _ hb) h)
    places := ⟨by simpa using hraw (o := 0) (by decide) (by simpa using p0),
      hraw (o := 8) (by decide) p8, hraw (o := 16) (by decide) p16,
      hraw (o := 24) (by decide) p24, hraw (o := 32) (by decide) p32,
      hraw (o := 40) (by decide) p40, hrows0, hraw (o := 240) (by decide) p240⟩
    shared := c.K.shared_frame _ _ _ _ _ _ H.shared hrd
    plan := H.plan_agree hrd
    lists := listsAt_agree H.plan H.lists H.planReads hrd
    planReads := H.planReads
    refs := refsOk_agree H.planReads hrd H.refs
    jt := ⟨segJtAt_agree H.jt.1 fun r hr p hp ↦ hag p (.inr (.inr (.inr (.inr (.inl ⟨r, hr, hp⟩))))),
      H.jt.2⟩
    sites := ⟨SitesAt.of_foot H.sites.1 hsites, fun q hq ↦ H.sites.2 q (sitesFoot_of_agree hsites hq)⟩
    errConsts := ⟨fun pr hpr ↦ Hints.BytesAt.of_agree (H.errConsts.1 pr hpr) fun i hi ↦
        hag _ (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, List.mem_map_of_mem hpr,
          inRange_off0 hi⟩))))))),
      H.errConsts.2⟩
    kconsts := ⟨WalkMem.keccakConsts_of_agree H.kconsts.1 fun o ho i hi ↦
        hag _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨_, List.mem_map_of_mem ho,
          inRange_off0 hi⟩))))))),
      H.kconsts.2⟩
    live := fun b hb ↦ ⟨(H.live b hb).1, fun i hi ↦ hk _ ((H.live b hb).2.1 i hi), (H.live b hb).2.2⟩
    mapped := fun r hr i hi ↦ hk _ (H.mapped r hr i hi)
    disj := H.disj
    notOwned := H.notOwned
    got := H.got
    offTable := H.offTable
    reads := H.reads
    readsOk := fun p hp ↦ ⟨(H.readsOk p hp).1, hk _ (H.readsOk p hp).2.1, (H.readsOk p hp).2.2⟩
    pos := H.pos
    stack := H.stack }

/-- **`Held` where memory agrees** off the frame and on what it reads there (`heldFrame`), the
step count `n` in its slot. -/
theorem Held.agree (H : Held c s d) (hk : Kept d d')
    (hag : ∀ p, ¬ c.inFrame p → d'.get? p = d.get? p)
    (hfr : ∀ p, heldFrame c p → d'.get? p = d.get? p) {n : Nat}
    (hst : WordAt d' (c.slot 1384) 8 n) : Held c (s.withSteps n) d' :=
  H.agreeR (b := s.mem.seg.abandoned) (f := s.r.bytecodeCount) hk
    (fun p hp ↦ hag p fun hf ↦ H.frame_not_reads hf hp) hfr hst
    (H.taken.agree fun p hp ↦ hag p (by
      rcases hp with hp | hp | hp
      · exact H.blocks_off (inRegions_mono (fun _ ↦ LS.hs_blocks) hp)
      · exact H.blocks_off (inRegions_mono (fun _ ↦ LS.hc_blocks) hp)
      · exact H.reads_off hp))

end

/-! ## The machine -/

section
variable [Kraken.Labels] {c : Ctx} {s : LS} {m m' : MachineData}

/-- **`On` where memory agrees** off the frame and on what `Held` reads there and the fixed
locals, the step count `n` in its slot, RSP, the direction flag and R15 as they were. -/
theorem On.agree (h : On c s m) (hrsp : rspOf m' = c.R) (hdf : m'.df = false)
    (hr15 : reg m' .r15 = reg m .r15) (hk : Kept m.dmem m'.dmem)
    (hag : ∀ p, ¬ c.inFrame p → m'.dmem.get? p = m.dmem.get? p)
    (hfr : ∀ p, heldFrame c p ∨ slotBytes c p → m'.dmem.get? p = m.dmem.get? p) {n : Nat}
    (hst : WordAt m'.dmem (c.slot 1384) 8 n) : On c (s.withSteps n) m' where
  rsp := hrsp
  align := h.align
  df := hdf
  on := SegOn.of_frame h.on h.held.frame (hrsp.trans h.rsp.symm) hdf hk fun p hp ↦ hag p hp
  held := h.held.agree hk hag (fun p hp ↦ hfr p (.inl hp)) hst
  slots := h.slots.agree rfl rfl fun p hp ↦ hfr p (.inr hp)
  r15 := hr15.trans h.r15

/-- **`On` where memory agrees** off the frame and on what `Held` reads there, the fixed locals and
the step count. -/
theorem On.agree' (h : On c s m) (hrsp : rspOf m' = c.R) (hdf : m'.df = false)
    (hr15 : reg m' .r15 = reg m .r15) (hk : Kept m.dmem m'.dmem)
    (hag : ∀ p, ¬ c.inFrame p → m'.dmem.get? p = m.dmem.get? p)
    (hfr : ∀ p, heldFrame c p ∨ slotBytes c p ∨ InRange (c.slot 1384) 8 p →
      m'.dmem.get? p = m.dmem.get? p) : On c s m' :=
  h.agree hrsp hdf hr15 hk hag (fun p hp ↦ hfr p (hp.elim .inl (.inr ∘ .inl)))
    (n := s.r.steps) (h.held.steps.of_agree fun _ hi ↦ hfr _ (.inr (.inr (inRange_off0 hi))))

omit [Kraken.Labels] in
/-- The names' words stay where memory agrees on the streams' block. -/
theorem SameNames.of_block {hs : VecHdr} {d d' : DataMem} (h : ∀ p, InRegions (hs.block 40) p → d'.get? p = d.get? p) : SameNames hs d d' :=
  fun _ hi _ hj ↦ h _ (LoopEnv.VecHdr.inBlock (size := 40) hi (by omega))

/-- **Writes in the frame, the segment's bytes and the loop's blocks are a step** from `s` to a
state `s'` of the same runtime, tables, blocks and taken parts. -/
theorem Step.of_writes (h : On c s m) (hk : Kept m.dmem m'.dmem) {W : BitVec 64 → Prop}
    (hs : SameOutside m.dmem m'.dmem W)
    (hW : ∀ p, W p → c.inFrame p ∨ InRange c.sa segBytes p ∨ InRegions s.blocks p) {s' : LS}
    (hσ : s'.σ = s.σ) (hh : s'.h = s.h) (htb : s'.tb = s.tb) (hbl : s'.blocks = s.blocks)
    (hg : s'.mem.mem.g = s.mem.mem.g)
    (htk : s'.hs = s.hs ∧ s'.ent = s.ent ∧ s'.hc = s.hc ∧ s'.pcs = s.pcs) (hnm : SameNames s.hs m.dmem m'.dmem) :
    Step c s s' [] m m' := by
  have hfix : frameReg c.R ∈ c.fixedRegs ++ s.blocks := List.mem_append_left _ List.mem_cons_self
  have hseg : (c.sa, segBytes) ∈ segRegions c.sa c.ga c.pgt c.n c.pg s.h c.gh s.mem.mem.g :=
    List.mem_cons_self
  have hown : ∀ p, W p → ¬ s.σ.own p := fun p hp ↦ by
    rcases hW p hp with hf | hf | ⟨r, hr, hin⟩
    · exact h.held.notOwned p ⟨_, hfix, hf⟩
    · exact h.on.held.notOwned p ⟨_, hseg, hf⟩
    · exact h.held.notOwned p ⟨r, List.mem_append_right _ hr, hin⟩
  have hgot : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ W (gotAddr l + BitVec.ofNat 64 i) := fun l hl i hi hp ↦ by
    rcases hW _ hp with hf | hf | ⟨r, hr, hin⟩
    · exact h.held.got _ hfix l hl i hi hf
    · exact h.on.held.got _ hseg l hl i hi hf
    · exact h.held.got r (List.mem_append_right _ hr) l hl i hi hin
  have hfr : Frame c.rt s.σ s.σ W (fun _ ↦ False) m m' :=
    Frame.of_safe h.on.rt.2.1 h.on.rt.2.2.1 h.on.rt.2.2.2.2.1 hk hs hown hgot
  have hnew : s'.h.blocks ++ s'.blocks ++ tableNew s.tb s'.tb ++ [] = s.h.blocks ++ s.blocks := by
    rw [hh, hbl, htb, tableNew_self, List.append_nil, List.append_nil]
  refine ⟨?_, fun b ↦ ?_, fun b hb ↦ .inl (hnew ▸ hb), fun _ ↦ htb, hg, fun e he ↦ hh ▸ he, htk,
    HoleKept.of_sameOutside hs fun p hp ↦ ?_, hnm⟩
  · rw [hσ]
    refine frame_mono' hfr (fun p hp ↦ ?_) fun _ h ↦ h.elim
    rcases hW p hp with hf | hf | hf
    · exact .inl (.inl ⟨_, List.mem_cons_self, hf⟩)
    · exact .inl (.inr (.inl (.inl hf)))
    · exact .inr (.inr hf)
  · rw [hnew, hσ]
    constructor
    · intro hb
      by_cases hb' : b ∈ s.h.blocks ++ s.blocks
      · exact .inr hb'
      · exact .inl ⟨hb, hb'⟩
    · rintro (⟨hb, -⟩ | hb)
      · exact hb
      · rcases List.mem_append.mp hb with hb | hb
        · exact (h.on.held.live b hb).1
        · exact (h.held.live b hb).1
  · -- the writes are data memory: the frame, the segment's bytes, the loop's blocks
    rcases hW p hp with hf | hf | ⟨r, hr, hin⟩
    · exact mapped_byte (h.held.mapped _ List.mem_cons_self) hf
    · exact h.on.held.isSome_of_regions ⟨_, hseg, hf⟩
    · exact mapped_byte (h.held.live r hr).2.1 hin

end

end

end ProverX64V3Clmul.Execute.SegWalk.Loop
