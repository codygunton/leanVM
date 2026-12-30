module

public import ProverX64V3Clmul.Execute.SegWalk.Loop.Pieces.ErrNew
public import ProverX64V3Clmul.Execute.SegWalk.Loop.AccStep
public import ProverX64V3Clmul.Execute.LoopEntry

/-!
# `walk::<Segment>`'s loop across a handler's run (x86-64)

A handler's contract (`Handler.lean`, `Op.lean`) ends in a run on the segment's machine and the
rows' tables (`OpStep`) from the handler's entry, the loop at its state `s`. `On.of_opStep`
carries the loop across it: the loop holds the state `s.afterOp …` (the run's runtime, machine,
tables, `TABLE`, rows' tables and run), and the run is a `Step` of the loop handing out the
blocks `eb` beside the rows'. `On.of_opStepL` is the general form: the run may also write the taken
streams' block and swap the Keccak steps' blocks (`KECCAK`'s push), the loop then at
`s.afterOpL …`; `On.of_opStepT` is its instance with the steps kept.

Every block the run holds after is an old one or was handed out of the runtime's memory, unmapped
memory or the old blocks (`OpStep.src`), so its bytes are of a kind (`NewB`) that no byte of a
region the run keeps (`OldB`: none of the runtime's, data memory, in none of the old blocks) is:
the kept regions are apart from the new blocks (`LoopEntry.cross_sep`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Loop

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart' not_isNone_of_isSome)
open ProverX64V3Clmul.Execute.LoopEnv (inRegions_mono)
open ProverX64V3Clmul.Execute.LoopEntry (Kind cross_sep disjoint_of_kinds disjoint_perm
  disjoint_sublist apart_comm)
open ProverAsm.Model.Execute (Run)
open LeanVM.Semantics (KeccakState)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow babyTable)

@[expose] public section

/-- **The loop's state after a handler's run**: `s` with the run's runtime `σ'`, machine `mem'`,
run `r'`, tables `h'`, `TABLE` `tb'` and rows' tables `rs'`. -/
def LS.afterOp (s : LS) (σ' : RtState) (mem' : SegMem GPow) (r' : Run) (h' : SegHdrs)
    (tb' : Option GPowHdr) (rs' : Nat → RowTable) : LS :=
  { s with σ := σ', mem := mem', r := r', h := h', tb := tb', rs := rs' }

/-- **The loop's state after a handler's run that also swaps the Keccak steps**: `s.afterOp` with
the steps `ks'` in the blocks `lb'`. -/
def LS.afterOpL (s : LS) (σ' : RtState) (mem' : SegMem GPow) (r' : Run) (h' : SegHdrs)
    (tb' : Option GPowHdr) (rs' : Nat → RowTable) (ks' : Array KeccakState) (lb' : List Region) :
    LS :=
  { s with σ := σ', mem := mem', r := r', h := h', tb := tb', rs := rs', ks := ks', lb := lb' }

end

/-! ## A run's new blocks -/

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ σ' : RtState} {sa : BitVec 64}
  {h h' : SegHdrs} {s s' : SegMem GPow} {pg : Nat → BitVec 64} {pgt ga : BitVec 64} {n : Nat}
  {gh : GPowHdr} {tb tb' : Option GPowHdr} {W : BitVec 64 → Prop} {rb rb' : List Region}
  {m m' : MachineData}

public section

omit [Kraken.Labels] in
/-- **A byte of a handed-out block** was the runtime's, unmapped or the gift's, and is none of the
runtime's after nor of the call's stack. -/
theorem handed_at {G : BitVec 64 → Prop} {b : BitVec 64} {k : Nat}
    (hd : Handed S σ σ' G m m' b k) {p : BitVec 64} (hp : InRange b k p) :
    (σ.own p ∨ (m.dmem.get? p).isNone ∨ G p) ∧ ¬ σ'.own p ∧ ¬ scratchRet m S p := by
  have := hd.2.2 _ hp
  rwa [base_off] at this

/-- The bytes of a block a run holds after: the runtime's, unmapped or the old blocks'. -/
def NewB (σ : RtState) (m : MachineData) (o : List Region) (p : BitVec 64) : Prop :=
  σ.own p ∨ (m.dmem.get? p).isNone ∨ InRegions o p

/-- The bytes of a region a run keeps: none of the runtime's, data memory, in none of the old
blocks. -/
def OldB (σ : RtState) (m : MachineData) (o : List Region) (p : BitVec 64) : Prop :=
  ¬ σ.own p ∧ (m.dmem.get? p).isSome ∧ ¬ InRegions o p

omit [Kraken.Labels] in
theorem oldB_not_newB {o : List Region} {p : BitVec 64} (h : OldB σ m o p) : ¬ NewB σ m o p := by
  rintro (h1 | h1 | h1)
  · exact h.1 h1
  · exact not_isNone_of_isSome h.2.1 h1
  · exact h.2.2 h1

omit [Kraken.Labels] in
/-- A gift in two parts is one in the regions' list. -/
theorem inRegions_or {o o' : List Region} {p : BitVec 64} (h : InRegions o p ∨ InRegions o' p) :
    InRegions (o ++ o') p := by
  rcases h with ⟨r, hr, hp⟩ | ⟨r, hr, hp⟩
  · exact ⟨r, List.mem_append_left _ hr, hp⟩
  · exact ⟨r, List.mem_append_right _ hr, hp⟩

/-- **The blocks a run holds after** are old ones or handed out of the runtime's memory, unmapped
memory or the old blocks. -/
theorem _root_.ProverX64V3Clmul.Execute.SegWalk.OpStep.src
    (hs : OpStep rt S σ sa h s pg pgt ga n gh tb W rb σ' h' s' tb' rb' m m')
    {b : Region} (hb : b ∈ h'.blocks ++ rb' ++ tableNew tb tb') :
    b ∈ h.blocks ++ rb ∨ Handed S σ σ' (InRegions (h.blocks ++ rb)) m m' b.1 b.2 := by
  rcases List.mem_append.1 hb with hb | hb
  · exact (hs.handed b hb).imp_right fun hd ↦ hd.mono_gift fun _ ↦ inRegions_or
  · exact .inr ((hs.tableHanded b hb).mono_gift fun _ ↦ inRegions_or)

/-- **The blocks a run holds after are of the new kind**: not wrapping, not empty (given for `rb'`),
their bytes `NewB`. -/
theorem _root_.ProverX64V3Clmul.Execute.SegWalk.OpStep.kind
    (hs : OpStep rt S σ sa h s pg pgt ga n gh tb W rb σ' h' s' tb' rb' m m')
    (hnw : ∀ q ∈ h.blocks ++ rb, NoWrap q.1 q.2) (hpos : ∀ b ∈ rb', 0 < b.2) :
    Kind (NewB σ m (h.blocks ++ rb)) (h'.blocks ++ rb' ++ tableNew tb tb') := by
  intro b hb
  have hpos' : 0 < b.2 := by
    rcases List.mem_append.1 hb with hb | hb
    · rcases List.mem_append.1 hb with hb | hb
      · exact hs.held.pos b hb
      · exact hpos b hb
    · obtain ⟨-, x, hx, hbx⟩ := mem_tableNew hb
      have hT := hs.held.table
      rw [hx] at hT
      exact tableBlocks_pos hT.2.2.2.2.2.1 b hbx
  rcases hs.src hb with hold | hd
  · exact ⟨hnw b hold, hpos', fun p hp ↦ .inr (.inr ⟨b, hold, hp⟩)⟩
  · exact ⟨hd.2.1, hpos', fun p hp ↦ (handed_at hd hp).1⟩

end

end

/-! ## The loop across a run -/

section
variable [Kraken.Labels] {c : Ctx} {s : LS} {m m' : MachineData}

public section

/-- The callees' stack and their return slot, below the frame. -/
def Ctx.calleeStack (c : Ctx) (p : BitVec 64) : Prop :=
  InRange (c.R - 8#64 - BitVec.ofNat 64 c.hS) (c.hS + 16) p

omit [Kraken.Labels] in
/-- The handler's callees' stack at RSP `R` is the callees' stack below the frame. -/
theorem scratchRet_callee (hrsp : rspOf m = c.R) {p : BitVec 64}
    (hp : scratchRet m (c.hS + 8) p) : c.calleeStack p := by
  unfold scratchRet at hp
  rw [hrsp, c.win_eq, show c.hS + 8 + 8 = c.hS + 16 by omega] at hp
  exact hp

omit [Kraken.Labels] in
/-- Two different members of a pairwise apart list are apart. -/
theorem pairwise_apart {l : List Region} (hl : l.Pairwise fun a b ↦ Apart a.1 a.2 b.1 b.2)
    {a b : Region} (ha : a ∈ l) (hb : b ∈ l) (hne : a ≠ b) : Apart a.1 a.2 b.1 b.2 := by
  induction l with
  | nil => cases ha
  | cons x l ih =>
    rw [List.pairwise_cons] at hl
    rcases List.mem_cons.1 ha with ha | ha <;> rcases List.mem_cons.1 hb with hb | hb
    · exact absurd (ha.trans hb.symm) hne
    · rw [ha]
      exact hl.1 b hb
    · rw [hb]
      exact Or.symm (hl.1 a ha)
    · exact ih hl.2 ha hb

/-- **The loop across a handler's run that may also write in the taken streams' block and in the
Keccak steps.** From the loop at `s` at `m` (`On`), a run on the segment's machine, the rows' tables
and the Keccak steps' blocks `K` (`OpStep`, with `S = hS + 8`, the run's own writes `W` the callees'
stack, the frame, `X` (bytes of the taken streams' block) or `LA` (bytes of the steps' header)) to
`m'`, the rows' tables `rs'` in place there (`RowsAt`), `X` off the words of the streams' names, the steps' blocks `K` swapped for `K'`
(each new one apart from the rows'), the others `Kr` kept, the steps `ks'` there (`LK.Lanes`)
wherever memory kept the header off `LA` and `Kr`, handing out the blocks `eb` beside them; RSP
`R`, the direction flag clear, R15 kept; the fixed locals and the step count kept, the run's `fp`
at `124` and its `next_free` at `524`; the run `r'` keeping the step count and the streams' count;
the taken parts (`TakenAt`) at `r'` wherever memory kept the streams' block off `X`, the counts'
block and the shared reads: the loop holds the state after the run, the run is a step of the loop
handing out `eb`, and no block of `eb` is one the loop keeps (the taken streams', the counts', the
kept steps' `Kr`). A run that leaves the Keccak steps has `K = K' = []` and `LA` empty
(`On.of_opStepT`); `KECCAK`'s push has `Kr = []`. -/
theorem On.of_opStepL (h : On c s m) {X W LA : BitVec 64 → Prop}
    (hX : ∀ p, X p → InRegions (s.hs.block 40) p) (hXn : ∀ i < s.hs.cap.toNat, ∀ j < 16, ¬ X (s.hs.ptr + BitVec.ofNat 64 (40 * i) + BitVec.ofNat 64 j))
    (hLA : ∀ p, LA p → InRange c.la 24 p)
    {K Kr K' : List Region} (hK : s.lb = K ++ Kr) {σ' : RtState} {mem' : SegMem GPow}
    {h' : SegHdrs} {tb' : Option GPowHdr} {rs' : Nat → RowTable} {eb : List Region}
    (hs : OpStep c.rt (c.hS + 8) s.σ c.sa s.h s.mem c.pg c.pgt c.ga c.n c.gh s.tb W
      (rowBlocks s.rs ++ K) σ' h' mem' tb' (rowBlocks rs' ++ K' ++ eb) m m')
    (hW : ∀ p, W p → scratchRet m (c.hS + 8) p ∨ c.inFrame p ∨ X p ∨ LA p)
    (hra : RowsAt σ' m'.dmem c.R mem'.seg rs')
    (hK'pos : ∀ b ∈ K', 0 < b.2) (hK'P : K'.Pairwise fun a b ↦ Apart a.1 a.2 b.1 b.2)
    (hlr : ∀ b ∈ K', ∀ r ∈ rowBlocks rs', Apart b.1 b.2 r.1 r.2) (heb : ∀ b ∈ eb, 0 < b.2)
    (hrsp : rspOf m' = c.R) (hdf : m'.df = false) (hr15 : reg m' .r15 = reg m .r15)
    (hkeep : ∀ p, slotBytes c p ∨ InRange (c.slot 1384) 8 p → m'.dmem.get? p = m.dmem.get? p)
    {r' : Run} (hfp : WordAt m'.dmem (c.slot 124) 4 r'.fp)
    (hnf : WordAt m'.dmem (c.slot 524) 4 r'.nextFree)
    (hr' : r'.steps = s.r.steps ∧ r'.streams.size = s.r.streams.size) {ks' : Array KeccakState}
    (hL : (∀ p, (InRange c.la 24 p ∧ ¬ LA p) ∨ InRegions Kr p → m'.dmem.get? p = m.dmem.get? p) →
      c.LK.Lanes m'.dmem c.la ks' (K' ++ Kr))
    (htk' : (∀ p, (InRegions (s.hs.block 40) p ∧ ¬ X p) ∨ InRegions (s.hc.block 4) p ∨
      c.K.reads p → m'.dmem.get? p = m.dmem.get? p) →
      TakenAt c (s.afterOpL σ' mem' r' h' tb' rs' ks' (K' ++ Kr)) m'.dmem) :
    On c (s.afterOpL σ' mem' r' h' tb' rs' ks' (K' ++ Kr)) m' ∧
      Step c s (s.afterOpL σ' mem' r' h' tb' rs' ks' (K' ++ Kr)) eb m m' ∧
      ∀ b ∈ eb, b ∉ s.hs.block 40 ++ s.hc.block 4 ++ Kr := by
  obtain ⟨hst, hsz⟩ := hr'
  set s' := s.afterOpL σ' mem' r' h' tb' rs' ks' (K' ++ Kr) with hs'
  have H := h.held
  have O := h.on
  have OH := O.held
  have hKl : ∀ {b}, b ∈ K → b ∈ s.lb := fun hb ↦ by rw [hK]; exact List.mem_append_left _ hb
  have hKrl : ∀ {b}, b ∈ Kr → b ∈ s.lb := fun hb ↦ by rw [hK]; exact List.mem_append_right _ hb
  set RB : List Region := rowBlocks s.rs ++ K with hRBdef
  have hRB : ∀ {b}, b ∈ RB → b ∈ s.blocks := fun hb ↦ by
    rcases List.mem_append.1 hb with hb | hb
    exacts [LS.rows_blocks hb, LS.lb_blocks (hKl hb)]
  set o : List Region := s.h.blocks ++ RB with ho
  set RB' : List Region := rowBlocks rs' ++ K' with hRB'def
  have posRB' : ∀ b ∈ RB', 0 < b.2 := fun b hb ↦ by
    rcases List.mem_append.1 hb with hb | hb
    exacts [rowBlocks_pos hb, hK'pos b hb]
  set segR := segRegions c.sa c.ga c.pgt c.n c.pg s.h c.gh s.mem.mem.g with hsegR
  have hg : mem'.mem.g = s.mem.mem.g := hs.g
  -- The old regions: the fixed ones, the segment's machine's, the loop's blocks.
  have hdisj := H.disj
  have hnwR : ∀ r ∈ s.regions c, NoWrap r.1 r.2 := hdisj.1
  have hmemF : ∀ {r}, r ∈ c.fixedRegs → r ∈ s.regions c :=
    fun hr ↦ List.mem_append_left _ (List.mem_append_left _ hr)
  have hmemS : ∀ {r}, r ∈ segR → r ∈ s.regions c :=
    fun hr ↦ List.mem_append_left _ (List.mem_append_right _ hr)
  have hmemB : ∀ {r}, r ∈ s.blocks → r ∈ s.regions c := fun hr ↦ List.mem_append_right _ hr
  have hnwO : ∀ q ∈ o, NoWrap q.1 q.2 := fun q hq ↦ by
    rcases List.mem_append.1 hq with hq | hq
    · exact hnwR q (hmemS (mem_segRegions hq))
    · exact hnwR q (hmemB (hRB hq))
  -- The pairs of old regions that are apart.
  have hpw := hdisj.2
  have hpwS : segR.Pairwise fun a b ↦ Apart a.1 a.2 b.1 b.2 := OH.disj.2
  have hcross := H.cross
  -- The blocks' list: the taken streams', the counts', the rows', the Keccak steps'.
  have hpwB : s.blocks.Pairwise fun a b ↦ Apart a.1 a.2 b.1 b.2 :=
    hpw.sublist (List.sublist_append_right _ _)
  have rest_rows : ∀ r ∈ s.hs.block 40 ++ s.hc.block 4 ++ Kr, ∀ b ∈ RB,
      Apart r.1 r.2 b.1 b.2 := by
    have e : s.blocks.Perm ((s.hs.block 40 ++ s.hc.block 4 ++ Kr) ++ RB) :=
      List.perm_iff_count.2 fun r ↦ by
        simp only [LS.blocks, hK, hRBdef, List.count_append]
        omega
    exact (List.pairwise_append.1 (hpwB.perm e fun h ↦ apart_comm h)).2.2
  -- The taken streams' block apart from the fixed regions and the counts' block, so that what `X`
  -- writes misses them.
  have hsApart : ∀ b ∈ s.hs.block 40, ∀ r ∈ c.fixedRegs ++ (s.hc.block 4 ++ s.lb),
      Apart r.1 r.2 b.1 b.2 := by
    have e : s.blocks.Perm (s.hs.block 40 ++ ((s.hc.block 4 ++ s.lb) ++ rowBlocks s.rs)) :=
      List.perm_iff_count.2 fun r ↦ by
        simp only [LS.blocks, List.count_append]
        omega
    have hp := hpwB.perm e fun h ↦ apart_comm h
    intro b hb r hr
    rcases List.mem_append.1 hr with hr | hr
    · exact (List.pairwise_append.1 hpw).2.2 r (List.mem_append_left _ hr) b (LS.hs_blocks hb)
    · exact apart_comm ((List.pairwise_append.1 hp).2.2 b hb r (List.mem_append_left _ hr))
  have notXa : ∀ {r : Region}, NoWrap r.1 r.2 → (∀ b ∈ s.hs.block 40, Apart r.1 r.2 b.1 b.2) →
      ∀ p, InRange r.1 r.2 p → ¬ X p := fun hnw hap p hp hx ↦ by
    obtain ⟨b, hb, hpb⟩ := hX p hx
    exact not_inRange_of_apart' hnw (hnwR b (hmemB (LS.hs_blocks hb))) (hap b hb) hp hpb
  have notXr : ∀ p, (∀ q ∈ s.regions c, ¬ InRange q.1 q.2 p) → ¬ X p := fun p hno hx ↦ by
    obtain ⟨b, hb, hpb⟩ := hX p hx
    exact hno b (hmemB (LS.hs_blocks hb)) hpb
  -- The segment's regions but its blocks: before them, and the g-power table's after.
  set segA : List Region := (c.sa, segBytes) :: (c.ga, gpowBytes) :: (c.pgt, 8 * c.n) ::
    pageRegs c.pg c.n with hsegA
  set segG : List Region := c.gh.blocks s.mem.mem.g with hsegG
  have hsegR_eq : segR = segA ++ s.h.blocks ++ segG := rfl
  have segA_blocks : ∀ r ∈ segA ++ segG, ∀ b ∈ s.h.blocks, Apart r.1 r.2 b.1 b.2 := by
    have hp := hpwS
    rw [hsegR_eq] at hp
    obtain ⟨h12, -, h123⟩ := List.pairwise_append.1 hp
    obtain ⟨-, -, h12'⟩ := List.pairwise_append.1 h12
    intro r hr b hb
    rcases List.mem_append.1 hr with hr | hr
    · exact h12' r hr b hb
    · exact (h123 b (List.mem_append_right _ hb) r hr).symm
  have hsegAG : ∀ {r}, r ∈ segA ++ segG → r ∈ segR := fun hr ↦ by
    rw [hsegR_eq]
    rcases List.mem_append.1 hr with hr | hr
    · exact List.mem_append_left _ (List.mem_append_left _ hr)
    · exact List.mem_append_right _ hr
  -- The stack below the frame.
  have hT := O.rt.1
  have hnwW : NoWrap (c.R - 8#64 - BitVec.ofNat 64 c.hS) (c.hS + 16) := by
    have := ProverX64V3Clmul.Execute.SegWalk.stack_noWrap hT
    rwa [h.rsp, c.win_eq] at this
  -- The kinds.
  have newK := hs.kind hnwO fun b hb ↦ by
    rcases List.mem_append.1 hb with hb | hb
    · exact posRB' b hb
    · exact heb b hb
  have oldOf : ∀ {r : Region}, NoWrap r.1 r.2 → 0 < r.2 → (∀ p, InRange r.1 r.2 p → ¬ s.σ.own p) →
      Mapped m.dmem r.1 r.2 → (∀ b ∈ s.h.blocks, Apart r.1 r.2 b.1 b.2) →
      (∀ b ∈ RB, Apart r.1 r.2 b.1 b.2) →
      NoWrap r.1 r.2 ∧ 0 < r.2 ∧ ∀ q, InRange r.1 r.2 q → OldB s.σ m o q := by
    intro r hnw hpos hown hmap hb hrw
    refine ⟨hnw, hpos, fun q hq ↦ ⟨hown q hq, mapped_byte hmap hq, ?_⟩⟩
    rintro ⟨b, hb', hqb⟩
    rcases List.mem_append.1 hb' with hb' | hb'
    · exact not_inRange_of_apart' hnw (hnwO b (List.mem_append_left _ hb')) (hb b hb') hq hqb
    · exact not_inRange_of_apart' hnw (hnwO b (List.mem_append_right _ hb')) (hrw b hb') hq hqb
  -- A region kept and a new block are apart.
  have sep : ∀ {L : List Region}, Kind (OldB s.σ m o) L → ∀ r ∈ L,
      ∀ b ∈ h'.blocks ++ (RB' ++ eb) ++ tableNew s.tb tb', Apart r.1 r.2 b.1 b.2 :=
    fun hK ↦ cross_sep hK newK fun _ hq ↦ oldB_not_newB hq
  -- The fixed regions apart from the segment's.
  have hFS : ∀ r ∈ c.fixedRegs, ∀ q ∈ segR, Apart r.1 r.2 q.1 q.2 :=
    (List.pairwise_append.1 (List.pairwise_append.1 hpw).1).2.2
  -- The kept regions, of the old kind.
  have hposA : ∀ r ∈ segA, 0 < r.2 := by
    intro r hr
    simp only [hsegA, List.mem_cons, pageRegs, List.mem_map, List.mem_range] at hr
    rcases hr with rfl | rfl | rfl | ⟨i, -, rfl⟩
    · show 0 < segBytes; decide
    · show 0 < gpowBytes; decide
    · have := OH.pagesPos
      dsimp only
      omega
    · show 0 < cellBytes * pageCells; decide
  have kFixed : Kind (OldB s.σ m o) c.fixedRegs := fun r hr ↦
    oldOf (hnwR r (hmemF hr)) (c.loopRegs_pos r (List.mem_append_left _ hr))
      (fun p hp ↦ H.notOwned p ⟨r, List.mem_append_left _ hr, hp⟩) (H.mapped r hr)
      (fun b hb ↦ hFS r hr b (mem_segRegions hb))
      fun b hb ↦ hcross r (List.mem_append_left _ hr) b (hRB hb)
  have kSeg : Kind (OldB s.σ m o) (segA ++ segG) := by
    intro r hr
    have hrS := hsegAG hr
    refine oldOf (OH.disj.1 r hrS) ?_ (fun p hp ↦ OH.notOwned p ⟨r, hrS, hp⟩) ?_
      (segA_blocks r hr) fun b hb ↦ hcross r (List.mem_append_right _ hrS) b (hRB hb)
    · rcases List.mem_append.1 hr with hr | hr
      · exact hposA r hr
      · exact GPowAt.blocks_pos OH.gpow OH.inv hr
    · rcases List.mem_append.1 hr with hr | hr
      · exact OH.mapped r hr
      · exact (OH.gLive r hr).2.1
  set rest : List Region := s.hs.block 40 ++ s.hc.block 4 ++ Kr with hrest
  have hrestB : ∀ {r}, r ∈ rest → r ∈ s.blocks := fun hr ↦ by
    rcases List.mem_append.1 hr with hr | hr
    · rcases List.mem_append.1 hr with hr | hr
      · exact LS.hs_blocks hr
      · exact LS.hc_blocks hr
    · exact LS.lb_blocks (hKrl hr)
  have kRest : Kind (OldB s.σ m o) rest := fun r hr ↦
    oldOf (hnwR r (hmemB (hrestB hr))) (H.pos r (hrestB hr))
      (fun p hp ↦ H.notOwned p ⟨r, List.mem_append_right _ (hrestB hr), hp⟩)
      (H.live r (hrestB hr)).2.1
      (fun b hb ↦ (hcross b (List.mem_append_right _ (mem_segRegions hb)) r (hrestB hr)).symm)
      (rest_rows r hr)
  -- The new blocks: the segment's, the rows', `TABLE`'s, `eb`.
  have hmemR' : ∀ {b}, b ∈ RB' →
      b ∈ h'.blocks ++ (RB' ++ eb) ++ tableNew s.tb tb' := fun hb ↦
    List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ hb))
  have hmemN : ∀ {b}, b ∈ rowBlocks rs' →
      b ∈ h'.blocks ++ (RB' ++ eb) ++ tableNew s.tb tb' := fun hb ↦
    hmemR' (List.mem_append_left _ hb)
  have hmemH : ∀ {b}, b ∈ h'.blocks →
      b ∈ h'.blocks ++ (RB' ++ eb) ++ tableNew s.tb tb' := fun hb ↦
    List.mem_append_left _ (List.mem_append_left _ hb)
  have hmemT : ∀ {b}, b ∈ tableNew s.tb tb' →
      b ∈ h'.blocks ++ (RB' ++ eb) ++ tableNew s.tb tb' := fun hb ↦
    List.mem_append_right _ hb
  -- Memory and the runtime after the run.
  have hk : ∀ p, OldB s.σ m o p → (m'.dmem.get? p).isSome := fun p hp ↦ hs.frame.1 p (fun h ↦ h.elim hp.1 fun h ↦ hp.2.2 (inRegions_or h)) hp.2.1
  have hla' : LiveApart σ' m'.dmem := hs.frame.2.2.1
  have hgs' : GotSlots σ' m'.dmem := hs.frame.2.2.2.2.2.1
  have notOwn' : ∀ p, OldB s.σ m o p → ¬ σ'.own p := fun p hp ho' ↦ by
    rcases hs.frame.2.2.2.2.1 p ho' with h1 | h1 | h1
    · exact hp.1 h1
    · exact not_isNone_of_isSome hp.2.1 h1
    · exact hp.2.2 (inRegions_or h1)
  have notTab' : ∀ p, OldB s.σ m o p → ¬ TableMem s.tb p → ¬ TableMem tb' p := by
    intro p hp hTb ht
    cases htb : s.tb with
    | some y =>
      have e : tb' = s.tb := hs.table (by rw [htb]; rfl)
      rw [e] at ht
      exact hTb ht
    | none =>
      rcases ht with ht | ⟨y, hy, b, hb, hpb⟩
      · exact hTb (by rw [htb]; exact .inl ht)
      · have hbn : b ∈ tableNew s.tb tb' := by rw [htb, hy]; exact hb
        exact oldB_not_newB hp ((newK b (hmemT hbn)).2.2 p hpb)
  have keep : ∀ p, OldB s.σ m o p → ¬ InRange c.sa segBytes p →
      (∀ i < c.n, ¬ InRange (c.pg i) (cellBytes * pageCells) p) → ¬ TableMem s.tb p →
      ¬ c.inFrame p → ¬ c.calleeStack p → ¬ X p → ¬ LA p →
      m'.dmem.get? p = m.dmem.get? p := by
    intro p hp hsa hpg hTb hF hS hXp hla
    refine hs.frame.2.2.2.1 p fun hh ↦ ?_
    rcases hh with h1 | ((h1 | h1 | h1) | h1 | h1 | h1) | h1 | h1
    · exact hp.1 h1
    · exact hsa h1
    · exact hp.2.2 (inRegions_or (.inl h1))
    · obtain ⟨kc, hkc, -, hin⟩ := h1
      have hj : kc / pageCells < c.n := by
        rw [Nat.div_lt_iff_lt_mul (by decide)]; rw [Nat.mul_comm]; exact hkc
      have hpm : (c.pg (kc / pageCells), cellBytes * pageCells) ∈ segR :=
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_append_left _ (List.mem_append_left _
            (List.mem_map.2 ⟨_, List.mem_range.2 hj, rfl⟩)))))
      exact hpg _ hj (inRange_of_off (OH.disj.1 _ hpm) (o := cellBytes * (kc % pageCells))
        (k := cellBytes) (by
          have := Nat.mod_lt kc (show 0 < pageCells by decide)
          simp only [cellBytes] at *; omega) hin)
    · exact notTab' p hp hTb h1
    · rcases hW p h1 with h2 | h2 | h2 | h2
      · exact hS (scratchRet_callee h.rsp h2)
      · exact hF h2
      · exact hXp h2
      · exact hla h2
    · exact hp.2.2 (inRegions_or (.inr h1))
    · exact hp.2.2 (inRegions_or h1)
    · exact not_isNone_of_isSome hp.2.1 h1
  have hlaR : (c.la, 24) ∈ s.regions c := hmemF (by simp [Ctx.fixedRegs])
  -- A kept region's bytes: off the segment, the pages, `TABLE`, the frame and the stack.
  have keepR : ∀ r ∈ c.fixedRegs.tail ++ rest, ∀ p, InRange r.1 r.2 p → ¬ X p → ¬ LA p →
      m'.dmem.get? p = m.dmem.get? p := by
    intro r hr p hp hXp hLAp
    have hr' : r ∈ c.fixedRegs ++ s.blocks := by
      rcases List.mem_append.1 hr with hr | hr
      · exact List.mem_append_left _ (List.mem_of_mem_tail hr)
      · exact List.mem_append_right _ (hrestB hr)
    have hrR : r ∈ s.regions c := by
      rcases List.mem_append.1 hr' with hr' | hr'
      · exact hmemF hr'
      · exact hmemB hr'
    have hold : OldB s.σ m o p := by
      rcases List.mem_append.1 hr with hr | hr
      · exact (kFixed r (List.mem_of_mem_tail hr)).2.2 p hp
      · exact (kRest r hr).2.2 p hp
    have hRest : r ∈ ([(c.res, walkResBytes), (c.ra, runBytes), (c.la, 24)] ++ segR) ++
        s.blocks := by
      rcases List.mem_append.1 hr with hr | hr
      · exact List.mem_append_left _ (List.mem_append_left _ hr)
      · exact List.mem_append_right _ (hrestB hr)
    have hoffF : ¬ c.inFrame p := fun hf ↦ by
      have hd := H.disj
      rw [regions_cons] at hd
      obtain ⟨hnw, hpw'⟩ := hd
      exact not_inRange_of_apart' (hnw _ List.mem_cons_self) (hnw _ (List.mem_cons_of_mem _ hRest))
        (List.rel_of_pairwise_cons hpw' hRest) hf hp
    have hoff : ∀ q ∈ segR, ¬ InRange q.1 q.2 p := fun q hq hpq ↦ by
      rcases List.mem_append.1 hr' with hr' | hr'
      · exact not_inRange_of_apart' (hnwR r hrR) (hnwR q (hmemS hq)) (hFS r hr' q hq) hp hpq
      · exact not_inRange_of_apart' (hnwR r hrR) (hnwR q (hmemS hq))
          (hcross q (List.mem_append_right _ hq) r hr').symm hp hpq
    refine keep p hold (hoff _ List.mem_cons_self)
      (fun i hi ↦ hoff (c.pg i, cellBytes * pageCells) ?_) ?_
      hoffF ?_ hXp hLAp
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_append_left _ (List.mem_append_left _
          (List.mem_map.2 ⟨_, List.mem_range.2 hi, rfl⟩)))))
    · exact fun ht ↦ by
        have hoT := (H.offTable r hr').1
        rcases ht with ht | ⟨y, hy, q, hq, hpq⟩
        · exact not_inRange_of_apart' (hnwR r hrR) OH.table.2.1 hoT hp ht
        · have hT' := OH.table
          rw [hy] at hT'
          exact not_inRange_of_apart' (hnwR r hrR)
            (hT'.2.2.2.2.2.2.2.2.1.1 q (List.mem_cons_of_mem _ hq))
            ((H.offTable r hr').2 y hy q hq) hp hpq
    · exact not_inRange_of_apart' (hnwR r hrR) hnwW
        (H.stack r (by
          rcases List.mem_append.1 hr with hr | hr
          · exact List.mem_append_right _ hr
          · exact List.mem_append_left _ (hrestB hr))) hp
  -- `TABLE`'s bytes and blocks before, off a region apart from them.
  have notTabOf : ∀ {r : Region}, NoWrap r.1 r.2 → OffTable s.tb [r] → ∀ p, InRange r.1 r.2 p →
      ¬ TableMem s.tb p := by
    intro r hnw hoT p hp ht
    obtain ⟨hT1, hT2⟩ := hoT r List.mem_cons_self
    rcases ht with ht | ⟨y, hy, q, hq, hpq⟩
    · exact not_inRange_of_apart' hnw OH.table.2.1 hT1 hp ht
    · have hT' := OH.table
      rw [hy] at hT'
      exact not_inRange_of_apart' hnw (hT'.2.2.2.2.2.2.2.2.1.1 q (List.mem_cons_of_mem _ hq))
        (hT2 y hy q hq) hp hpq
  -- A byte apart from the old regions is off the segment and the pages.
  have offSeg : ∀ p, (∀ q ∈ s.regions c, ¬ InRange q.1 q.2 p) →
      ¬ InRange c.sa segBytes p ∧ ∀ i < c.n, ¬ InRange (c.pg i) (cellBytes * pageCells) p :=
    fun p hq ↦ ⟨hq _ (hmemS List.mem_cons_self), fun i hi ↦ hq _ (hmemS
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_append_left _ (List.mem_append_left _
          (List.mem_map.2 ⟨_, List.mem_range.2 hi, rfl⟩)))))))⟩
  have oldO : ∀ p, (∀ q ∈ s.regions c, ¬ InRange q.1 q.2 p) → ¬ InRegions o p := by
    rintro p hq ⟨b, hb, hpb⟩
    rcases List.mem_append.1 hb with hb | hb
    · exact hq b (hmemS (mem_segRegions hb)) hpb
    · exact hq b (hmemB (hRB hb)) hpb
  -- The shared reads: kept.
  have hstk : ∀ {p}, ¬ InRange (c.R - BitVec.ofNat 64 (c.hS + 8)) (c.hS + 16) p →
      ¬ c.calleeStack p := fun h1 h2 ↦ h1 (by rw [c.win_eq]; exact h2)
  -- The loop's own regions (`LS.ownRegions`), which the shared reads miss.
  have ownH : ∀ {b}, b ∈ s.h.blocks → b ∈ s.ownRegions c := fun hb ↦
    List.mem_append_left _ (List.mem_append_right _ hb)
  have ownB : ∀ {b}, b ∈ s.blocks → b ∈ s.ownRegions c := fun hb ↦ List.mem_append_right _ hb
  have ownSP : ∀ {q}, q ∈ (c.sa, segBytes) :: pageRegs c.pg c.n → q ∈ s.ownRegions c := by
    intro q hq
    refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_))
    rcases List.mem_cons.1 hq with rfl | hq
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hq)
  have readsOld : ∀ p, c.K.reads p → OldB s.σ m o p := fun p hr ↦
    ⟨(H.readsOk p hr).1, (H.readsOk p hr).2.1, fun ⟨b, hb, hpb⟩ ↦ H.reads p ⟨b, by
      rcases List.mem_append.1 hb with hb | hb
      · exact ownH hb
      · exact ownB (hRB hb), hpb⟩ hr⟩
  have hrd : ∀ p, c.K.reads p → m'.dmem.get? p = m.dmem.get? p := by
    intro p hr
    have hno : ∀ q ∈ (c.sa, segBytes) :: pageRegs c.pg c.n, ¬ InRange q.1 q.2 p :=
      fun q hq hpq ↦ H.reads p ⟨q, ownSP hq, hpq⟩ hr
    refine keep p (readsOld p hr) (hno _ List.mem_cons_self)
      (fun i hi ↦ hno _ (List.mem_cons_of_mem _ (List.mem_map.2 ⟨_, List.mem_range.2 hi, rfl⟩)))
      (H.readsOk p hr).2.2.1 (H.reads_off hr) (hstk (H.readsOk p hr).2.2.2) (fun hx ↦ by
        obtain ⟨b, hb, hpb⟩ := hX p hx
        exact H.reads p ⟨b, ownB (LS.hs_blocks hb), hpb⟩ hr)
      fun hl ↦ H.reads p ⟨(c.la, 24), by simp [LS.ownRegions, Ctx.fixedRegs], hLA p hl⟩ hr
  -- The read-only data: of the old kind.
  have roOld : ∀ p, SegWalk.RoByte p → OldB s.σ m o p := by
    intro p hp
    obtain ⟨x, hin, hm, ⟨hnw, -, hown⟩, hap⟩ := O.ro hp
    refine ⟨?_, mapped_byte hm hin, ?_⟩
    · have := hown _ (show (p - x.1).toNat < x.2 from hin)
      rwa [base_off] at this
    · rintro ⟨b, hb, hpb⟩
      rcases List.mem_append.1 hb with hb | hb
      · exact not_inRange_of_apart' hnw (OH.disj.1 b (mem_segRegions hb))
          (hap b (mem_segRegions hb)) hin hpb
      · exact H.regionsRo b (List.mem_append_right _ (hRB hb)) p hpb hp
  -- The segment's machine after the run, and the frame.
  have hR : ∀ p, SegWalk.RoByte p → ¬ InRegions RB p := fun p hp hr ↦
    (roOld p hp).2.2 (inRegions_or (.inr hr))
  have hFrb : ∀ p, c.inFrame p → ¬ InRegions RB p := fun p hp hr ↦
    H.blocks_off (inRegions_mono (fun _ ↦ hRB) hr) hp
  have hrbS : ∀ p, InRegions RB p → ¬ scratchRet m (c.hS + 8) p := by
    rintro p ⟨b, hb, hpb⟩ hsc
    exact not_inRange_of_apart' (hnwR b (hmemB (hRB hb))) hnwW
      (H.stack b (List.mem_append_left _ (hRB hb))) hpb (scratchRet_callee h.rsp hsc)
  have hWro : ∀ p, W p → ¬ SegWalk.RoByte p := by
    intro p hw hro
    rcases hW p hw with h1 | h1 | h1 | h1
    · obtain ⟨x, hin, -, ⟨hnw, hst, -⟩, -⟩ := O.ro hro
      have hT1 := O.rt.1
      exact not_inRange_of_apart' hnw (ProverX64V3Clmul.Execute.SegWalk.stack_noWrap hT1) hst hin h1
    · exact h.frame_not_ro h1 hro
    · obtain ⟨b, hb, hpb⟩ := hX p h1
      exact H.regionsRo b (List.mem_append_right _ (LS.hs_blocks hb)) p hpb hro
    · exact H.regionsRo (c.la, 24) (List.mem_append_left _ (by simp [Ctx.fixedRegs])) p (hLA p h1)
        hro
  have hOn : SegOn c.rt (c.hS + 8) σ' c.sa h' mem' c.pg c.pgt c.ga c.n c.gh tb' m' :=
    O.of_opStep hs (hrsp.trans h.rsp.symm) hdf hWro hR hrbS
  obtain ⟨hF', hlk'⟩ := FrameOk.of_opStep O H.frame H.lookupsOff hs hR hFrb
  -- The regions after the run: the kept ones (`oldL`) and the new blocks among the regions.
  set NEW : List Region := h'.blocks ++ (RB' ++ eb) ++ tableNew s.tb tb' with hNEW
  set oldL : List Region := c.fixedRegs ++ (segA ++ segG) ++ rest with holdL
  have kOld : Kind (OldB s.σ m o) oldL := (kFixed.append kSeg).append kRest
  have oldL_sub : oldL.Sublist (s.regions c) :=
    ((List.Sublist.refl _).append ((List.sublist_append_left segA s.h.blocks).append
      (List.Sublist.refl segG))).append
      ((List.sublist_append_left (s.hs.block 40 ++ s.hc.block 4) (rowBlocks s.rs)).append
        (by rw [hK]; exact List.sublist_append_right K Kr))
  have hsegR' :
      segRegions c.sa c.ga c.pgt c.n c.pg h' c.gh mem'.mem.g = segA ++ h'.blocks ++ segG := by
    rw [hg]; rfl
  have regs'_eq : s'.regions c = c.fixedRegs ++ (segA ++ h'.blocks ++ segG) ++
      (s.hs.block 40 ++ s.hc.block 4 ++ rowBlocks rs' ++ (K' ++ Kr)) := by
    show c.fixedRegs ++ segRegions c.sa c.ga c.pgt c.n c.pg h' c.gh mem'.mem.g ++ _ = _
    rw [hsegR']; rfl
  have regs'_cases : ∀ {r}, r ∈ s'.regions c → r ∈ oldL ∨ r ∈ h'.blocks ∨ r ∈ RB' := by
    intro r hr
    rw [regs'_eq] at hr
    rcases List.mem_append.1 hr with hr | hr
    · rcases List.mem_append.1 hr with hr | hr
      · exact .inl (List.mem_append_left _ (List.mem_append_left _ hr))
      · rcases List.mem_append.1 hr with hr | hr
        · rcases List.mem_append.1 hr with hr | hr
          · exact .inl (List.mem_append_left _
              (List.mem_append_right _ (List.mem_append_left _ hr)))
          · exact .inr (.inl hr)
        · exact .inl (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ hr)))
    · rcases List.mem_append.1 hr with hr | hr
      · rcases List.mem_append.1 hr with hr | hr
        · exact .inl (List.mem_append_right _ (List.mem_append_left _ hr))
        · exact .inr (.inr (List.mem_append_left _ hr))
      · rcases List.mem_append.1 hr with hr | hr
        · exact .inr (.inr (List.mem_append_right _ hr))
        · exact .inl (List.mem_append_right _ (List.mem_append_right _ hr))
  have oldL_regs : ∀ {r}, r ∈ oldL → r ∈ s.regions c := fun hr ↦ oldL_sub.subset hr
  -- A kept byte is in none of the new blocks.
  have notNew : ∀ p, OldB s.σ m o p → ∀ b ∈ NEW, ¬ InRange b.1 b.2 p :=
    fun p hp b hb hpb ↦ oldB_not_newB hp ((newK b hb).2.2 p hpb)
  -- A region of the old kind, apart from the new blocks.
  have oldOne : ∀ {x : Region}, NoWrap x.1 x.2 → 0 < x.2 →
      (∀ p, InRange x.1 x.2 p → ¬ s.σ.own p ∧ (m.dmem.get? p).isSome) →
      (∀ q ∈ s.regions c, Apart x.1 x.2 q.1 q.2) → ∀ b ∈ NEW, Apart x.1 x.2 b.1 b.2 := by
    intro x hnw hpos hby hap
    refine sep (L := [x]) (fun r hr ↦ ?_) x List.mem_cons_self
    rw [List.mem_singleton.1 hr]
    refine ⟨hnw, hpos, fun q hq ↦ ⟨(hby q hq).1, (hby q hq).2, ?_⟩⟩
    rintro ⟨b, hb, hqb⟩
    rcases List.mem_append.1 hb with hb | hb
    · exact not_inRange_of_apart' hnw (hnwO b (List.mem_append_left _ hb))
        (hap b (hmemS (mem_segRegions hb))) hq hqb
    · exact not_inRange_of_apart' hnw (hnwO b (List.mem_append_right _ hb))
        (hap b (hmemB (hRB hb))) hq hqb
  -- A region apart from the loop's regions, off `TABLE` and the callees' stack: kept.
  have keepAp : ∀ {x : Region}, NoWrap x.1 x.2 →
      (∀ p, InRange x.1 x.2 p → ¬ s.σ.own p ∧ (m.dmem.get? p).isSome) →
      (∀ q ∈ s.regions c, Apart x.1 x.2 q.1 q.2) → OffTable s.tb [x] →
      Apart x.1 x.2 (c.R - 8#64 - BitVec.ofNat 64 c.hS) (c.hS + 16) →
      ∀ p, InRange x.1 x.2 p → m'.dmem.get? p = m.dmem.get? p := by
    intro x hnw hby hap hoT hst p hp
    have hno : ∀ q ∈ s.regions c, ¬ InRange q.1 q.2 p := fun q hq hpq ↦
      not_inRange_of_apart' hnw (hnwR q hq) (hap q hq) hp hpq
    obtain ⟨hsa, hpg⟩ := offSeg p hno
    exact keep p ⟨(hby p hp).1, (hby p hp).2, oldO p hno⟩ hsa hpg (notTabOf hnw hoT p hp)
      (hno _ (List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self)))
      (not_inRange_of_apart' hnw hnwW hst hp) (notXr p hno) (fun hl ↦ hno _ hlaR (hLA p hl))
  -- `OffTable` across the run, for a region of the old kind.
  have offOld : ∀ {x : Region}, NoWrap x.1 x.2 → 0 < x.2 → Mapped m.dmem x.1 x.2 →
      (∀ p, InRange x.1 x.2 p → OldB s.σ m o p) → OffTable s.tb [x] → OffTable tb' [x] :=
    fun hnw hpos hmap hold hoT ↦ OffTable.of_opStep hs hnw hpos hmap (fun p hp ↦ (hold p hp).1)
      (fun p hp h1 ↦ (hold p hp).2.2 (inRegions_or h1)) hoT
  -- The new blocks among the regions: live in `σ'`, apart from each other.
  have liveH' : ∀ b ∈ h'.blocks, b ∈ σ'.live := fun b hb ↦ (hs.held.live b hb).1
  have liveR' : ∀ b ∈ RB', b ∈ σ'.live := fun b hb ↦ (hs.live b).2 (.inr
    (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ hb))))
  have restLive : ∀ b ∈ rest, b ∈ σ'.live := by
    intro b hb
    refine (hs.live b).2 (.inl ⟨(H.live b (hrestB hb)).1, fun hbo ↦ ?_⟩)
    have hpb := H.pos b (hrestB hb)
    rcases List.mem_append.1 hbo with hbo | hbo
    · have := apart_self_pos (hcross b (List.mem_append_right _ (mem_segRegions hbo)) b
        (hrestB hb))
      omega
    · have := apart_self_pos (rest_rows b hb b hbo)
      omega
  -- The rows' new blocks apart from the segment's after and from `TABLE`.
  have rowsSeg' : ∀ b ∈ rowBlocks rs',
      ∀ r ∈ segRegions c.sa c.ga c.pgt c.n c.pg h' c.gh mem'.mem.g, Apart b.1 b.2 r.1 r.2 := by
    intro b hb r hr
    rw [hsegR'] at hr
    rcases List.mem_append.1 hr with hr | hr
    · rcases List.mem_append.1 hr with hr | hr
      · exact apart_comm (sep kSeg r (List.mem_append_left _ hr) b (hmemN hb))
      · exact hs.apart b (List.mem_append_left _ (List.mem_append_left _ hb)) r (List.mem_append_left _ hr)
    · exact apart_comm (sep kSeg r (List.mem_append_right _ hr) b (hmemN hb))
  have hposT : 0 < tableBytes := by decide
  have tabOld : ∀ b ∈ NEW, Apart (addrOf tableLabel) tableBytes b.1 b.2 :=
    oldOne OH.table.2.1 hposT (fun p hp ↦ ⟨OH.table.2.2.1 p ⟨_, List.mem_cons_self, hp⟩,
      mapped_byte OH.table.1 hp⟩) fun q hq ↦ by
        rcases List.mem_append.1 hq with hq | hq
        · rcases List.mem_append.1 hq with hq | hq
          · exact apart_comm (H.offTable q (List.mem_append_left _ hq)).1
          · exact apart_comm (OH.offTable q hq).1
        · exact apart_comm (H.offTable q (List.mem_append_right _ hq)).1
  have rowsTable' : OffTable tb' RB' := by
    intro b hb
    refine ⟨apart_comm (tabOld b (hmemR' hb)), fun y hy q hq ↦ ?_⟩
    cases htb : s.tb with
    | some z =>
      have e : tb' = s.tb := hs.table (by rw [htb]; rfl)
      rw [e, htb] at hy
      cases hy
      have hT' := OH.table
      rw [htb] at hT'
      obtain ⟨hql, hqm, hqnw⟩ := hT'.2.2.2.2.2.2.2.1 q hq
      refine apart_comm (oldOne hqnw (tableBlocks_pos hT'.2.2.2.2.2.1 q hq)
        (fun p hp ↦ ⟨not_own_of_live O.rt.2.2.1 hql hp, mapped_byte hqm hp⟩)
        (fun r hr ↦ ?_) b (hmemR' hb))
      rcases List.mem_append.1 hr with hr | hr
      · rcases List.mem_append.1 hr with hr | hr
        · exact apart_comm ((H.offTable r (List.mem_append_left _ hr)).2 y htb q hq)
        · exact apart_comm ((OH.offTable r hr).2 y htb q hq)
      · exact apart_comm ((H.offTable r (List.mem_append_right _ hr)).2 y htb q hq)
    | none =>
      have hqn : q ∈ tableNew s.tb tb' := by rw [htb, hy]; exact hq
      exact hs.apart b (List.mem_append_left _ hb) q (List.mem_append_right _ hqn)
  -- The loop's blocks after: kept ones and the rows' new ones.
  have blocks'_cases : ∀ {b}, b ∈ s'.blocks → b ∈ rest ∨ b ∈ RB' := by
    intro b hb
    rcases List.mem_append.1 hb with hb | hb
    · rcases List.mem_append.1 hb with hb | hb
      · exact .inl (List.mem_append_left _ hb)
      · exact .inr (List.mem_append_left _ hb)
    · rcases List.mem_append.1 hb with hb | hb
      · exact .inr (List.mem_append_right _ hb)
      · exact .inl (List.mem_append_right _ hb)
  have fixed'_cases : ∀ {r}, r ∈ c.fixedRegs ++ s'.blocks →
      r ∈ c.fixedRegs ++ s.blocks ∧ r ∈ oldL ∨ r ∈ RB' := by
    intro r hr
    rcases List.mem_append.1 hr with hr | hr
    · exact .inl ⟨List.mem_append_left _ hr, List.mem_append_left _ (List.mem_append_left _ hr)⟩
    · rcases blocks'_cases hr with hr | hr
      · exact .inl ⟨List.mem_append_right _ (hrestB hr), List.mem_append_right _ hr⟩
      · exact .inr hr
  have oldL_kind : ∀ {r}, r ∈ oldL → ∀ p, InRange r.1 r.2 p → OldB s.σ m o p :=
    fun hr ↦ (kOld _ hr).2.2
  -- The program's sites, the jump tables and the strings: kept, apart from the new blocks.
  have hsites : ∀ q, sitesFoot m.dmem (BitVec.ofNat 64 c.ph.program.toNat) q →
      m'.dmem.get? q = m.dmem.get? q := by
    intro q hq
    obtain ⟨h1, h2, h3, h4⟩ := H.sites.2 q hq
    have hno : ∀ r ∈ s.regions c, ¬ InRange r.1 r.2 q := fun r hr hqr ↦ h2 ⟨r, hr, hqr⟩
    obtain ⟨hsa, hpg⟩ := offSeg q hno
    exact keep q ⟨h1, SitesAt.foot_mapped H.sites.1 hq, oldO q hno⟩ hsa hpg h3
      (hno _ (List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self))) (hstk h4)
      (notXr q hno) (fun hl ↦ hno _ hlaR (hLA q hl))
  have hjtpos : ∀ r ∈ segJtRegions, 0 < r.2 := by
    intro r hr
    simp only [segJtRegions, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · show 0 < 4 * (segJtTargets 0).length; decide
    · show 0 < 4 * (segJtTargets 1).length; decide
  have herrpos : ∀ r ∈ errConstRegions, 0 < r.2 := ProverX64V3Clmul.Execute.errConstRegion_pos
  have jtBytes : ∀ r ∈ segJtRegions, ∀ p, InRange r.1 r.2 p →
      ¬ s.σ.own p ∧ (m.dmem.get? p).isSome := fun r hr p hp ↦
    ⟨(H.jt.2 r hr).2.1 p ⟨r, List.mem_cons_self, hp⟩, segJt_mapped H.jt.1 hr hp⟩
  have errBytes' : ∀ r ∈ errConstRegions, ∀ p, InRange r.1 r.2 p →
      ¬ s.σ.own p ∧ (m.dmem.get? p).isSome := fun r hr p hp ↦
    ⟨(H.errConsts.2 r hr).2.1 p ⟨r, List.mem_cons_self, hp⟩, H.err_mapped hr hp⟩
  have jtKeep : ∀ r ∈ segJtRegions, ∀ p, InRange r.1 r.2 p → m'.dmem.get? p = m.dmem.get? p :=
    fun r hr ↦ keepAp (H.jt.2 r hr).1 (jtBytes r hr) (H.jt.2 r hr).2.2.2.1
      (H.jt.2 r hr).2.2.2.2.1 (H.jt.2 r hr).2.2.2.2.2
  have errKeep : ∀ r ∈ errConstRegions, ∀ p, InRange r.1 r.2 p →
      m'.dmem.get? p = m.dmem.get? p :=
    fun r hr ↦ keepAp (H.errConsts.2 r hr).1 (errBytes' r hr) (H.errConsts.2 r hr).2.2.1
      (H.errConsts.2 r hr).2.2.2.1 (H.errConsts.2 r hr).2.2.2.2
  -- An old region apart from the loop's regions is apart from the regions after.
  have apart' : ∀ {x : Region}, NoWrap x.1 x.2 → 0 < x.2 →
      (∀ p, InRange x.1 x.2 p → ¬ s.σ.own p ∧ (m.dmem.get? p).isSome) →
      (∀ q ∈ s.regions c, Apart x.1 x.2 q.1 q.2) → ∀ q ∈ s'.regions c, Apart x.1 x.2 q.1 q.2 := by
    intro x hnw hpos hby hap q hq
    rcases regs'_cases hq with hq | hq | hq
    · exact hap q (oldL_regs hq)
    · exact oldOne hnw hpos hby hap q (hmemH hq)
    · exact oldOne hnw hpos hby hap q (hmemR' hq)
  have ownR : ∀ {x : Region}, (∀ p, InRange x.1 x.2 p → OldB s.σ m o p) → NotOwned σ' [x] := by
    rintro x hx p ⟨r, hr, hp⟩
    rw [List.mem_singleton.1 hr] at hp
    exact notOwn' p (hx p hp)
  have jtOld : ∀ r ∈ segJtRegions, ∀ p, InRange r.1 r.2 p → OldB s.σ m o p := by
    intro r hr p hp
    refine ⟨(jtBytes r hr p hp).1, (jtBytes r hr p hp).2, fun hpo ↦ ?_⟩
    obtain ⟨b, hb, hpb⟩ := hpo
    have hbR : b ∈ s.regions c := by
      rcases List.mem_append.1 hb with hb | hb
      · exact hmemS (mem_segRegions hb)
      · exact hmemB (hRB hb)
    exact not_inRange_of_apart' (H.jt.2 r hr).1 (hnwR b hbR) ((H.jt.2 r hr).2.2.2.1 b hbR) hp hpb
  have errOld : ∀ r ∈ errConstRegions, ∀ p, InRange r.1 r.2 p → OldB s.σ m o p := by
    intro r hr p hp
    refine ⟨(errBytes' r hr p hp).1, (errBytes' r hr p hp).2, fun hpo ↦ ?_⟩
    obtain ⟨b, hb, hpb⟩ := hpo
    have hbR : b ∈ s.regions c := by
      rcases List.mem_append.1 hb with hb | hb
      · exact hmemS (mem_segRegions hb)
      · exact hmemB (hRB hb)
    exact not_inRange_of_apart' (H.errConsts.2 r hr).1 (hnwR b hbR)
      ((H.errConsts.2 r hr).2.2.1 b hbR) hp hpb
  -- `KECCAK`'s tables, as the strings.
  have hkpos : ∀ r ∈ keccakRoRegions, 0 < r.2 := by
    intro r hr
    obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hr
    exact WalkMem.keccakRoLabels_pos o ho
  have kBytes' : ∀ r ∈ keccakRoRegions, ∀ p, InRange r.1 r.2 p →
      ¬ s.σ.own p ∧ (m.dmem.get? p).isSome := fun r hr p hp ↦
    ⟨(H.kconsts.2 r hr).2.1 p ⟨r, List.mem_cons_self, hp⟩, H.kc_mapped hr hp⟩
  have kKeep : ∀ r ∈ keccakRoRegions, ∀ p, InRange r.1 r.2 p →
      m'.dmem.get? p = m.dmem.get? p :=
    fun r hr ↦ keepAp (H.kconsts.2 r hr).1 (kBytes' r hr) (H.kconsts.2 r hr).2.2.1
      (H.kconsts.2 r hr).2.2.2.1 (H.kconsts.2 r hr).2.2.2.2
  have kcOld : ∀ r ∈ keccakRoRegions, ∀ p, InRange r.1 r.2 p → OldB s.σ m o p := by
    intro r hr p hp
    refine ⟨(kBytes' r hr p hp).1, (kBytes' r hr p hp).2, fun hpo ↦ ?_⟩
    obtain ⟨b, hb, hpb⟩ := hpo
    have hbR : b ∈ s.regions c := by
      rcases List.mem_append.1 hb with hb | hb
      · exact hmemS (mem_segRegions hb)
      · exact hmemB (hRB hb)
    exact not_inRange_of_apart' (H.kconsts.2 r hr).1 (hnwR b hbR)
      ((H.kconsts.2 r hr).2.2.1 b hbR) hp hpb
  -- `Held` after the run.
  -- A fixed region past the frame, or a counts' or Keccak steps' block: off `X`.
  have notXf : ∀ {r : Region}, r ∈ c.fixedRegs ++ (s.hc.block 4 ++ s.lb) →
      ∀ p, InRange r.1 r.2 p → ¬ X p := fun hr ↦
    notXa (hnwR _ (by
      rcases List.mem_append.1 hr with hr | hr
      · exact hmemF hr
      · rcases List.mem_append.1 hr with hr | hr
        · exact hmemB (LS.hc_blocks hr)
        · exact hmemB (LS.lb_blocks hr))) fun b hb ↦ hsApart b hb _ hr
  -- A region apart from the steps' header: off `LA`.
  have notLA : ∀ {r : Region}, r ∈ s.regions c → Apart r.1 r.2 c.la 24 →
      ∀ p, InRange r.1 r.2 p → ¬ LA p := fun hr hap p hp hl ↦
    not_inRange_of_apart' (hnwR _ hr) (hnwR _ hlaR) hap hp (hLA p hl)
  have laBlocks : ∀ b ∈ s.blocks, Apart b.1 b.2 c.la 24 := fun b hb ↦
    apart_comm (hcross (c.la, 24) (List.mem_append_left _ (by simp [Ctx.fixedRegs])) b hb)
  have raLa : Apart c.ra runBytes c.la 24 := by
    have hd := H.disj
    rw [regions_cons] at hd
    have hp := (List.pairwise_cons.1 hd.2).2
    simp only [List.cons_append, List.pairwise_cons] at hp
    exact hp.2.1 (c.la, 24) List.mem_cons_self
  have hraM : (c.ra, runBytes) ∈ c.fixedRegs.tail :=
    List.mem_cons_of_mem _ List.mem_cons_self
  have hlaM : (c.la, 24) ∈ c.fixedRegs.tail :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have hraK : ∀ p, InRange c.ra runBytes p → m'.dmem.get? p = m.dmem.get? p := fun p hp ↦
    keepR (c.ra, runBytes) (List.mem_append_left _ hraM) p hp
      (notXf (List.mem_append_left _ (List.mem_of_mem_tail hraM)) p hp)
      (notLA (hmemF (List.mem_of_mem_tail hraM)) raLa p hp)
  have hraw : ∀ {o v : Nat}, o + 8 ≤ runBytes → WordAt m.dmem (c.ra + BitVec.ofNat 64 o) 8 v →
      WordAt m'.dmem (c.ra + BitVec.ofNat 64 o) 8 v := fun hon hw ↦ WordAt.of_agreeIn hw hon hraK
  obtain ⟨p0, p8, p16, p24, p32, p40, prs, p240⟩ := H.places
  have hrows0 :
      ∀ t < 6, RowTableAt m'.dmem (c.ra + BitVec.ofNat 64 (48 + 32 * t)) emptyRowTable := by
    intro t ht
    obtain ⟨hov, -, hcn, -, -, hn, hcap⟩ := prs t ht
    have hle : 48 + 32 * t + 32 ≤ runBytes := by
      have : runBytes = 288 := rfl
      omega
    have hagR : ∀ p, InRange (c.ra + BitVec.ofNat 64 (48 + 32 * t)) 32 p →
        m'.dmem.get? p = m.dmem.get? p := fun p hp ↦ hraK p (inRange_sub (by omega) hp)
    exact ⟨Hints.VecHdrAt.of_agree hov fun p hp ↦ hagR p (LoopEnv.inRange_mono (by decide) hp),
      fun i hi ↦ absurd hi (by simp [emptyRowTable]),
      WordAt.of_agreeIn (o := 24) hcn (by decide) hagR,
      fun i hi ↦ absurd hi (by simp [emptyRowTable]),
      fun i hi ↦ absurd hi (by simp [emptyRowTable]),
      hn, hcap⟩
  have htk : TakenAt c s' m'.dmem := htk' fun p hp ↦ by
    rcases hp with ⟨⟨r, hr, hin⟩, hXp⟩ | ⟨r, hr, hin⟩ | hp
    · exact keepR r (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ hr)))
        p hin hXp (notLA (hmemB (LS.hs_blocks hr)) (laBlocks r (LS.hs_blocks hr)) p hin)
    · exact keepR r (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ hr)))
        p hin (notXf (List.mem_append_right _ (List.mem_append_left _ hr)) p hin)
        (notLA (hmemB (LS.hc_blocks hr)) (laBlocks r (LS.hc_blocks hr)) p hin)
    · exact hrd p hp
  have hHeld : Held c s' m'.dmem :=
    { frame := hF'
      lookupsOff := hlk'
      fp := hfp
      nextFree := hnf
      steps := by
        rw [show s'.r.steps = s.r.steps from hst]
        exact H.steps.of_agree fun i hi ↦ hkeep _ (.inr (inRange_off0 hi))
      taken := htk
      rows := hra
      rowsSeg := rowsSeg'
      emptyOff := fun e he r hr ↦ by
        have he0 := hs.empty e he
        rcases fixed'_cases hr with ⟨hr, -⟩ | hr
        · exact H.emptyOff e he0 r hr
        · obtain ⟨hnw, hmap, hown, -, hap, -, -⟩ := OH.empty e he0
          exact oldOne hnw (Nat.zero_lt_succ _) (fun p hp ↦ ⟨hown p ⟨_, List.mem_cons_self, hp⟩,
            mapped_byte hmap hp⟩) (fun q hq ↦ by
              rcases List.mem_append.1 hq with hq | hq
              · rcases List.mem_append.1 hq with hq | hq
                · exact H.emptyOff e he0 q (List.mem_append_left _ hq)
                · exact hap q hq
              · exact H.emptyOff e he0 q (List.mem_append_right _ hq)) r (hmemR' hr)
      rowsTable := fun b hb ↦ rowsTable' b (List.mem_append_left _ hb)
      lanes := hL fun p hp ↦ hp.elim
        (fun ⟨hin, hnl⟩ ↦ keepR (c.la, 24) (List.mem_append_left _ hlaM) p hin
          (notXf (List.mem_append_left _ (List.mem_of_mem_tail hlaM)) p hin) hnl)
        fun ⟨b, hb, hpb⟩ ↦ keepR b (List.mem_append_right _ (List.mem_append_right _ hb)) p hpb
          (notXf (List.mem_append_right _ (List.mem_append_right _ (hKrl hb))) p hpb)
          (notLA (hmemB (LS.lb_blocks (hKrl hb))) (laBlocks _ (LS.lb_blocks (hKrl hb))) p hpb)
      places := ⟨by simpa using hraw (o := 0) (by decide) (by simpa using p0),
        hraw (o := 8) (by decide) p8, hraw (o := 16) (by decide) p16,
        hraw (o := 24) (by decide) p24, hraw (o := 32) (by decide) p32,
        hraw (o := 40) (by decide) p40, hrows0, hraw (o := 240) (by decide) p240⟩
      shared := by
        show c.K.Shared _ _ _ _ mem'.mem.g
        rw [hg]
        exact c.K.shared_frame _ _ _ _ _ _ H.shared hrd
      plan := H.plan_agree hrd
      lists := listsAt_agree H.plan H.lists H.planReads hrd
      planReads := H.planReads
      refs := refsOk_agree H.planReads hrd H.refs
      sites := ⟨SitesAt.of_foot H.sites.1 hsites, fun q hq ↦ by
        have hq' : sitesFoot m.dmem (BitVec.ofNat 64 c.ph.program.toNat) q :=
          sitesFoot_of_agree hsites hq
        obtain ⟨h1, h2, h3, h4⟩ := H.sites.2 q hq'
        have hno : ∀ r ∈ s.regions c, ¬ InRange r.1 r.2 q := fun r hr hqr ↦ h2 ⟨r, hr, hqr⟩
        have hold : OldB s.σ m o q := ⟨h1, SitesAt.foot_mapped H.sites.1 hq', oldO q hno⟩
        refine ⟨notOwn' q hold, fun ⟨r, hr, hqr⟩ ↦ ?_, notTab' q hold h3, h4⟩
        rcases regs'_cases hr with hr | hr | hr
        · exact hno r (oldL_regs hr) hqr
        · exact notNew q hold r (hmemH hr) hqr
        · exact notNew q hold r (hmemR' hr) hqr⟩
      jt := ⟨segJtAt_agree H.jt.1 fun r hr p hp ↦ jtKeep r hr p hp, fun r hr ↦
        ⟨(H.jt.2 r hr).1, ownR (jtOld r hr), (H.jt.2 r hr).2.2.1,
          apart' (H.jt.2 r hr).1 (hjtpos r hr) (jtBytes r hr) (H.jt.2 r hr).2.2.2.1,
          offOld (H.jt.2 r hr).1 (hjtpos r hr) (fun i hi ↦ by
            have := (jtBytes r hr _ (inRange_off0 hi)).2
            exact this) (jtOld r hr) (H.jt.2 r hr).2.2.2.2.1,
          (H.jt.2 r hr).2.2.2.2.2⟩⟩
      errConsts := ⟨fun pr hpr ↦ Hints.BytesAt.of_agree (H.errConsts.1 pr hpr) fun i hi ↦
          errKeep _ (List.mem_map_of_mem hpr) _ (inRange_off0 hi), fun r hr ↦
        ⟨(H.errConsts.2 r hr).1, ownR (errOld r hr),
          apart' (H.errConsts.2 r hr).1 (herrpos r hr) (errBytes' r hr)
            (H.errConsts.2 r hr).2.2.1,
          offOld (H.errConsts.2 r hr).1 (herrpos r hr) (fun i hi ↦
            (errBytes' r hr _ (inRange_off0 hi)).2) (errOld r hr) (H.errConsts.2 r hr).2.2.2.1,
          (H.errConsts.2 r hr).2.2.2.2⟩⟩
      kconsts := ⟨WalkMem.keccakConsts_of_agree H.kconsts.1 fun o ho i hi ↦
          kKeep _ (List.mem_map_of_mem ho) _ (inRange_off0 hi), fun r hr ↦
        ⟨(H.kconsts.2 r hr).1, ownR (kcOld r hr),
          apart' (H.kconsts.2 r hr).1 (hkpos r hr) (kBytes' r hr)
            (H.kconsts.2 r hr).2.2.1,
          offOld (H.kconsts.2 r hr).1 (hkpos r hr) (fun i hi ↦
            (kBytes' r hr _ (inRange_off0 hi)).2) (kcOld r hr) (H.kconsts.2 r hr).2.2.2.1,
          (H.kconsts.2 r hr).2.2.2.2⟩⟩
      live := fun b hb ↦ by
        rcases blocks'_cases hb with hb | hb
        · exact ⟨restLive b hb, fun i hi ↦ hk _ ((kRest b hb).2.2 _ (inRange_off0 hi)),
            (H.live b (hrestB hb)).2.2⟩
        · exact ⟨liveR' b hb, (hla'.2.2 b (liveR' b hb)).1, (hla'.2.2 b (liveR' b hb)).2.1⟩
      mapped := fun r hr i hi ↦ hk _ ((kFixed r hr).2.2 _ (inRange_off0 hi))
      disj := by
        have dOld : Disjoint oldL := disjoint_sublist oldL_sub H.disj
        have dRB' : RB'.Pairwise fun a b ↦ Apart a.1 a.2 b.1 b.2 :=
          List.pairwise_append.2 ⟨hra.disj.2, hK'P, fun a ha b hb ↦ apart_comm (hlr b hb a ha)⟩
        have dNew : Disjoint (h'.blocks ++ RB') := by
          refine ⟨fun r hr ↦ ?_, List.pairwise_append.2 ⟨?_, dRB', fun a ha b hb ↦
            apart_comm (hs.apart b (List.mem_append_left _ hb) a (List.mem_append_left _ ha))⟩⟩
          · rcases List.mem_append.1 hr with hr | hr
            · exact hs.held.disj.1 r (mem_segRegions hr)
            · exact (hla'.2.2 r (liveR' r hr)).2.1
          · have hp := hs.held.disj.2
            rw [hsegR'] at hp
            exact hp.sublist ((List.sublist_append_right segA _).trans
              (List.sublist_append_left _ segG))
        have kNew : Kind (NewB s.σ m o) (h'.blocks ++ RB') := fun r hr ↦ by
          rcases List.mem_append.1 hr with hr | hr
          · exact newK r (hmemH hr)
          · exact newK r (hmemR' hr)
        refine disjoint_perm ?_ (disjoint_of_kinds dOld dNew kOld kNew
          fun _ hq ↦ oldB_not_newB hq)
        rw [regs'_eq]
        refine List.perm_iff_count.2 fun r ↦ ?_
        simp only [holdL, hrest, hRB'def, List.count_append]
        omega
      notOwned := fun p ⟨r, hr, hp⟩ ↦ by
        rcases fixed'_cases hr with ⟨-, hr⟩ | hr
        · exact notOwn' p (oldL_kind hr p hp)
        · exact not_own_of_live hla' (liveR' r hr) hp
      got := fun r hr ↦ by
        rcases fixed'_cases hr with ⟨hr, -⟩ | hr
        · exact H.got r hr
        · exact hgs'.2.1 r (liveR' r hr)
      offTable := fun r hr ↦ by
        rcases fixed'_cases hr with ⟨hr0, hr⟩ | hr
        · have hrR := oldL_regs hr
          exact offOld (hnwR r hrR) (kOld r hr).2.1 (by
              rcases List.mem_append.1 hr0 with hr0 | hr0
              · exact H.mapped r hr0
              · exact (H.live r hr0).2.1) (oldL_kind hr)
            (fun r' hr' ↦ by rw [List.mem_singleton.1 hr']; exact H.offTable r hr0) r
            List.mem_cons_self
        · exact rowsTable' r hr
      reads := fun p ⟨r, hr, hp⟩ hrd' ↦ by
        have hold := readsOld p hrd'
        rcases List.mem_append.1 hr with hr | hr
        · rcases List.mem_append.1 hr with hr | hr
          · exact H.reads p ⟨r, List.mem_append_left _ (List.mem_append_left _ hr), hp⟩ hrd'
          · exact notNew p hold r (hmemH hr) hp
        · rcases blocks'_cases hr with hr | hr
          · exact H.reads p ⟨r, ownB (hrestB hr), hp⟩ hrd'
          · exact notNew p hold r (hmemR' hr) hp
      readsOk := fun p hp ↦ ⟨notOwn' p (readsOld p hp), hk _ (readsOld p hp),
        notTab' p (readsOld p hp) (H.readsOk p hp).2.2.1, (H.readsOk p hp).2.2.2⟩
      pos := fun b hb ↦ by
        rcases blocks'_cases hb with hb | hb
        · exact H.pos b (hrestB hb)
        · exact posRB' b hb
      regionsRo := fun r hr p hp hro ↦ by
        rcases List.mem_append.1 hr with hr | hr
        · exact H.regionsRo r (List.mem_append_left _ hr) p hp hro
        · rcases blocks'_cases hr with hr | hr
          · exact H.regionsRo r (List.mem_append_right _ (hrestB hr)) p hp hro
          · exact notNew p (roOld p hro) r (hmemR' hr) hp
      stack := fun r hr ↦ by
        rcases List.mem_append.1 hr with hr | hr
        · rcases blocks'_cases hr with hr | hr
          · exact H.stack r (List.mem_append_left _ (hrestB hr))
          · rcases hs.src (List.mem_append_left _ (List.mem_append_right _
              (List.mem_append_left _ hr))) with hold | hd
            · rcases List.mem_append.1 hold with hold | hold
              · have := O.stack r (mem_segRegions hold)
                rwa [h.rsp, c.win_eq, show c.hS + 8 + 8 = c.hS + 16 by omega] at this
              · exact H.stack r (List.mem_append_left _ (hRB hold))
            · have := apart_stack_of_bytes hT hd.2.1 (posRB' r hr)
                fun p hp ↦ (handed_at hd hp).2.2
              rwa [h.rsp, c.win_eq, show c.hS + 8 + 8 = c.hS + 16 by omega] at this
        · exact H.stack r (List.mem_append_right _ hr) }
  have hsl : Slots c s' m'.dmem :=
    h.slots.agree (by simp only [hs', LS.afterOpL, slotWords, hsz]) rfl fun p hp ↦ hkeep p (.inl hp)
  have hOn' : On c s' m' :=
    { rsp := hrsp
      align := h.align
      df := hdf
      on := hOn
      held := hHeld
      slots := hsl
      r15 := hr15.trans h.r15 }
  -- The callees' stack and return slot: the stack below the frame, or the frame.
  have split : ∀ p, scratchRet m (c.hS + 8) p →
      InRange (c.R - BitVec.ofNat 64 (c.hS + 8)) (c.hS + 8) p ∨ c.inFrame p := by
    intro p hp
    have hT1 := O.rt.1.1
    have htop := O.rt.1.2.1
    rw [h.rsp] at hT1 htop
    have hnwF : NoWrap (c.R - 8#64) frameRegBytes :=
      (h.loop_ok _ (List.mem_append_left _ List.mem_cons_self)).2
    unfold NoWrap at hnwF
    have e8 : (c.R - 8#64).toNat = c.R.toNat - 8 :=
      ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 8) (by omega)
    have e1 : (c.R - BitVec.ofNat 64 (c.hS + 8)).toNat = c.R.toNat - (c.hS + 8) :=
      ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le hT1
    have hF : frameRegBytes = 2808 := rfl
    unfold scratchRet at hp
    rw [h.rsp, ProverX64V3Clmul.Runtime.inRange_iff (by rw [e1]; omega), e1] at hp
    by_cases hlo : p.toNat < c.R.toNat
    · left
      rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e1]; omega), e1]
      omega
    · right
      show InRange (c.R - 8#64) frameRegBytes p
      rw [ProverX64V3Clmul.Runtime.inRange_iff hnwF, e8, hF]
      omega
  -- The blocks the loop holds after.
  have T_cases : ∀ {b}, b ∈ s'.h.blocks ++ s'.blocks ++ tableNew s.tb s'.tb ++ eb →
      b ∈ rest ∨ b ∈ NEW := by
    intro b hb
    rcases List.mem_append.1 hb with hb | hb
    · rcases List.mem_append.1 hb with hb | hb
      · rcases List.mem_append.1 hb with hb | hb
        · exact .inr (hmemH hb)
        · rcases blocks'_cases hb with hb | hb
          · exact .inl hb
          · exact .inr (hmemR' hb)
      · exact .inr (hmemT hb)
    · exact .inr (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ hb)))
  have rest_T : ∀ {b}, b ∈ rest → b ∈ s'.h.blocks ++ s'.blocks ++ tableNew s.tb s'.tb ++ eb := by
    intro b hb
    refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_))
    rcases List.mem_append.1 hb with hb | hb
    · exact List.mem_append_left _ (List.mem_append_left _ hb)
    · exact List.mem_append_right _ (List.mem_append_right _ hb)
  have NEW_T : ∀ {b}, b ∈ NEW → b ∈ s'.h.blocks ++ s'.blocks ++ tableNew s.tb s'.tb ++ eb := by
    intro b hb
    rcases List.mem_append.1 hb with hb | hb
    · rcases List.mem_append.1 hb with hb | hb
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hb))
      · rcases List.mem_append.1 hb with hb | hb
        · refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_))
          rcases List.mem_append.1 hb with hb | hb
          · exact List.mem_append_left _ (List.mem_append_right _ hb)
          · exact List.mem_append_right _ (List.mem_append_left _ hb)
        · exact List.mem_append_right _ hb
    · exact List.mem_append_left _ (List.mem_append_right _ hb)
  have hebK : ∀ b ∈ eb, b ∉ rest := fun b hb hr ↦ by
    have h1 := sep kRest b hr b
      (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ hb)))
    have h2 := heb b hb
    unfold Apart at h1
    omega
  refine ⟨hOn', ⟨frame_mono' hs.frame (fun p hp ↦ ?_)
    (fun p hp ↦ hp.imp_right (inRegions_mono fun _ ↦ hRB)), fun b ↦ ?_,
    fun b hb ↦ ?_, hs.table, hg, hs.empty, ⟨rfl, rfl, rfl, rfl⟩, hs.hole, fun i hi j hj ↦ by
      obtain ⟨r, hr, hin⟩ := LoopEnv.VecHdr.inBlock (size := 40) hi (show j < 40 by omega)
      exact keepR r (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ hr))) _ hin (hXn i hi j hj)
        (notLA (hmemB (LS.hs_blocks hr)) (laBlocks r (LS.hs_blocks hr)) _ hin)⟩, hebK⟩
  · rcases hp with h1 | h1 | h1 | h1
    · exact .inl (.inr (.inl h1))
    · exact .inl (.inr (.inr (.inl h1)))
    · rcases hW p h1 with h2 | h2 | h2 | h2
      · rcases split p h2 with h3 | h3
        · exact .inl (.inr (.inr (.inr h3)))
        · exact .inl (.inl ⟨frameReg c.R, List.mem_cons_self, h3⟩)
      · exact .inl (.inl ⟨frameReg c.R, List.mem_cons_self, h2⟩)
      · exact .inr (.inr (inRegions_mono (fun _ ↦ LS.hs_blocks) (hX p h2)))
      · exact .inl (.inl ⟨(c.la, 24), by simp [Ctx.fixedRegs], hLA p h2⟩)
    · exact .inr (.inr (inRegions_mono (fun _ ↦ hRB) h1))
  · constructor
    · intro hb
      rcases (hs.live b).1 hb with ⟨hl, hn⟩ | hb
      · by_cases hr : b ∈ rest
        · exact .inr (rest_T hr)
        · refine .inl ⟨hl, fun hm ↦ ?_⟩
          rcases List.mem_append.1 hm with hm | hm
          · exact hn (List.mem_append_left _ hm)
          · rcases List.mem_append.1 hm with hm | hm
            · rcases List.mem_append.1 hm with hm | hm
              · exact hr (List.mem_append_left _ hm)
              · exact hn (List.mem_append_right _ (List.mem_append_left _ hm))
            · rw [hK] at hm
              rcases List.mem_append.1 hm with hm | hm
              · exact hn (List.mem_append_right _ (List.mem_append_right _ hm))
              · exact hr (List.mem_append_right _ hm)
      · exact .inr (NEW_T hb)
    · rintro (⟨hl, hn⟩ | hb)
      · refine (hs.live b).2 (.inl ⟨hl, fun hm ↦ hn ?_⟩)
        rcases List.mem_append.1 hm with hm | hm
        · exact List.mem_append_left _ hm
        · exact List.mem_append_right _ (hRB hm)
      · rcases T_cases hb with hb | hb
        · exact restLive b hb
        · exact (hs.live b).2 (.inr hb)
  · rcases T_cases hb with hb | hb
    · exact .inl (List.mem_append_right _ (hrestB hb))
    · rcases hs.src hb with hold | hd
      · rcases List.mem_append.1 hold with hold | hold
        · exact .inl (List.mem_append_left _ hold)
        · exact .inl (List.mem_append_right _ (hRB hold))
      · refine .inr (hd.mono_gift fun p hp ↦ ?_)
        obtain ⟨r, hr, hpr⟩ := hp
        rcases List.mem_append.1 hr with hr | hr
        · exact .inl ⟨r, hr, hpr⟩
        · exact .inr ⟨r, hRB hr, hpr⟩

/-- **The loop across a handler's run that may also write in the taken streams' block.**
`On.of_opStepL` with the Keccak steps kept (`K = K' = []`, `LA` empty): from the loop at `s` at `m`
(`On`), a run on the segment's machine and the rows' tables (`OpStep`, with `S = hS + 8`, the run's
own writes `W` the callees' stack, the frame or `X`, bytes of the taken streams' block) to `m'`, the
rows' tables `rs'` in place there (`RowsAt`), handing out the blocks `eb` beside them; RSP `R`, the
direction flag clear, R15 kept; the fixed locals and the step count kept, the run's `fp` at `124`
and its `next_free` at `524`; the run `r'` keeping the step count and the streams' count; the taken
parts (`TakenAt`) at `r'` wherever memory kept the streams' block off `X`, the counts' block and the
shared reads: the loop holds the state after the run, the run is a step of the loop handing out
`eb`, and no block of `eb` is one the loop keeps (the taken streams', the counts', the Keccak
steps'). -/
theorem On.of_opStepT (h : On c s m) {X W : BitVec 64 → Prop}
    (hX : ∀ p, X p → InRegions (s.hs.block 40) p) (hXn : ∀ i < s.hs.cap.toNat, ∀ j < 16, ¬ X (s.hs.ptr + BitVec.ofNat 64 (40 * i) + BitVec.ofNat 64 j))
    {σ' : RtState} {mem' : SegMem GPow}
    {h' : SegHdrs} {tb' : Option GPowHdr} {rs' : Nat → RowTable} {eb : List Region}
    (hs : OpStep c.rt (c.hS + 8) s.σ c.sa s.h s.mem c.pg c.pgt c.ga c.n c.gh s.tb W
      (rowBlocks s.rs) σ' h' mem' tb' (rowBlocks rs' ++ eb) m m')
    (hW : ∀ p, W p → scratchRet m (c.hS + 8) p ∨ c.inFrame p ∨ X p)
    (hra : RowsAt σ' m'.dmem c.R mem'.seg rs') (heb : ∀ b ∈ eb, 0 < b.2)
    (hrsp : rspOf m' = c.R) (hdf : m'.df = false) (hr15 : reg m' .r15 = reg m .r15)
    (hkeep : ∀ p, slotBytes c p ∨ InRange (c.slot 1384) 8 p → m'.dmem.get? p = m.dmem.get? p)
    {r' : Run} (hfp : WordAt m'.dmem (c.slot 124) 4 r'.fp)
    (hnf : WordAt m'.dmem (c.slot 524) 4 r'.nextFree)
    (hr' : r'.steps = s.r.steps ∧ r'.streams.size = s.r.streams.size)
    (htk' : (∀ p, (InRegions (s.hs.block 40) p ∧ ¬ X p) ∨ InRegions (s.hc.block 4) p ∨
      c.K.reads p → m'.dmem.get? p = m.dmem.get? p) →
      TakenAt c (s.afterOp σ' mem' r' h' tb' rs') m'.dmem) :
    On c (s.afterOp σ' mem' r' h' tb' rs') m' ∧
      Step c s (s.afterOp σ' mem' r' h' tb' rs') eb m m' ∧
      ∀ b ∈ eb, b ∉ s.hs.block 40 ++ s.hc.block 4 ++ s.lb := by
  have hs' := hs
  rw [← List.append_nil (rowBlocks s.rs), ← List.append_nil (rowBlocks rs')] at hs'
  exact h.of_opStepL (LA := fun _ ↦ False) (K := []) (Kr := s.lb) (K' := []) hX hXn
    (fun _ h ↦ h.elim) rfl hs' (fun p hp ↦ (hW p hp).imp_right (Or.imp_right Or.inl)) hra
    (fun _ h ↦ by cases h) List.Pairwise.nil (fun _ h ↦ by cases h) heb hrsp hdf hr15 hkeep hfp
    hnf hr' (fun hag ↦ c.LK.lanes_frame _ _ _ _ _ h.held.lanes fun p hp ↦
      hag p (hp.imp_left fun h ↦ ⟨h, id⟩)) htk'

/-- **The loop across a handler's run that writes `next_free`.** From the loop at `s` at `m`
(`On`), a run on the segment's machine and the rows' tables (`OpStep`, with `S = hS + 8`, the run's
own writes `W` the callees' stack or the frame) to `m'`, the rows' tables `rs'` in place there
(`RowsAt`), handing out the blocks `eb` beside them; RSP `R`, the direction flag clear, R15 kept;
the fixed locals and the step count kept, the run's `fp` at `124` and its `next_free` at `524`; the
run `r'` keeping the step count, the streams and the bytecode counts: the loop holds the state
after the run, the run is a step of the loop handing out `eb`, and no block of `eb` is one the
loop keeps (the taken streams', the counts', the Keccak steps'). `On.of_opStepT` with no write in
the streams' block. -/
theorem On.of_opStepW (h : On c s m) {W : BitVec 64 → Prop} {σ' : RtState} {mem' : SegMem GPow}
    {h' : SegHdrs} {tb' : Option GPowHdr} {rs' : Nat → RowTable} {eb : List Region}
    (hs : OpStep c.rt (c.hS + 8) s.σ c.sa s.h s.mem c.pg c.pgt c.ga c.n c.gh s.tb W
      (rowBlocks s.rs) σ' h' mem' tb' (rowBlocks rs' ++ eb) m m')
    (hW : ∀ p, W p → scratchRet m (c.hS + 8) p ∨ c.inFrame p)
    (hra : RowsAt σ' m'.dmem c.R mem'.seg rs') (heb : ∀ b ∈ eb, 0 < b.2)
    (hrsp : rspOf m' = c.R) (hdf : m'.df = false) (hr15 : reg m' .r15 = reg m .r15)
    (hkeep : ∀ p, slotBytes c p ∨ InRange (c.slot 1384) 8 p → m'.dmem.get? p = m.dmem.get? p)
    {r' : Run} (hfp : WordAt m'.dmem (c.slot 124) 4 r'.fp)
    (hnf : WordAt m'.dmem (c.slot 524) 4 r'.nextFree)
    (hr' : r'.steps = s.r.steps ∧ r'.streams = s.r.streams ∧
      r'.bytecodeCount = s.r.bytecodeCount) :
    On c (s.afterOp σ' mem' r' h' tb' rs') m' ∧
      Step c s (s.afterOp σ' mem' r' h' tb' rs') eb m m' ∧
      ∀ b ∈ eb, b ∉ s.hs.block 40 ++ s.hc.block 4 ++ s.lb := by
  obtain ⟨hst, hstr, hcnt⟩ := hr'
  refine h.of_opStepT (X := fun _ ↦ False) (fun _ hx ↦ hx.elim) (fun _ _ _ _ hx ↦ hx) hs
    (fun p hp ↦ (hW p hp).imp_right .inl) hra heb hrsp hdf hr15 hkeep hfp hnf
    ⟨hst, by rw [hstr]⟩ fun hag ↦ ?_
  have htk0 : TakenAt c s m'.dmem := h.held.taken.agree fun p hp ↦ hag p (by
    rcases hp with hp | hp | hp
    exacts [.inl ⟨hp, fun hx ↦ hx⟩, .inr (.inl hp), .inr (.inr hp)])
  unfold TakenAt at htk0 ⊢
  simpa only [LS.afterOp, hstr, hcnt] using htk0

/-- **The loop across a handler's run.** `On.of_opStepW` with `next_free` kept: the run `r'`
keeping it too, its bytes at `524` with the fixed locals. -/
theorem On.of_opStep (h : On c s m) {W : BitVec 64 → Prop} {σ' : RtState} {mem' : SegMem GPow}
    {h' : SegHdrs} {tb' : Option GPowHdr} {rs' : Nat → RowTable} {eb : List Region}
    (hs : OpStep c.rt (c.hS + 8) s.σ c.sa s.h s.mem c.pg c.pgt c.ga c.n c.gh s.tb W
      (rowBlocks s.rs) σ' h' mem' tb' (rowBlocks rs' ++ eb) m m')
    (hW : ∀ p, W p → scratchRet m (c.hS + 8) p ∨ c.inFrame p)
    (hra : RowsAt σ' m'.dmem c.R mem'.seg rs') (heb : ∀ b ∈ eb, 0 < b.2)
    (hrsp : rspOf m' = c.R) (hdf : m'.df = false) (hr15 : reg m' .r15 = reg m .r15)
    (hkeep : ∀ p, slotBytes c p ∨ InRange (c.slot 524) 4 p ∨ InRange (c.slot 1384) 8 p →
      m'.dmem.get? p = m.dmem.get? p)
    {r' : Run} (hfp : WordAt m'.dmem (c.slot 124) 4 r'.fp)
    (hr' : r'.nextFree = s.r.nextFree ∧ r'.steps = s.r.steps ∧ r'.streams = s.r.streams ∧
      r'.bytecodeCount = s.r.bytecodeCount) :
    On c (s.afterOp σ' mem' r' h' tb' rs') m' ∧
      Step c s (s.afterOp σ' mem' r' h' tb' rs') eb m m' ∧
      ∀ b ∈ eb, b ∉ s.hs.block 40 ++ s.hc.block 4 ++ s.lb := by
  obtain ⟨hnf, hrest⟩ := hr'
  have hnfW : WordAt m'.dmem (c.slot 524) 4 r'.nextFree := by
    rw [hnf]
    exact h.held.nextFree.of_agree fun i hi ↦ hkeep _ (.inr (.inl (inRange_off0 hi)))
  exact h.of_opStepW hs hW hra heb hrsp hdf hr15 (fun p hp ↦ hkeep p (hp.imp_right .inr)) hfp
    hnfW hrest

end

end

end ProverX64V3Clmul.Execute.SegWalk.Loop
