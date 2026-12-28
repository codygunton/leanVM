module

public import ProverX64V3Clmul.Pool.FinishCall.OutDrops

/-!
# What `finish` leaves of the caller's memory (x86-64)

`Left` tells the state after the outputs' drops against `RowSet::append`'s call. Here it is told against `finish`'s start `L567`,
for each byte and each block:

- `Mine`: the bytes that `finish` may map, own or give out: the runtime's own bytes and the unmapped ones at `L567`, and the
  regions `rs0` (`steps`, `IN_TASK`, the `RowSet`, the outputs). Each other byte stays mapped, is not the runtime's, and is in no
  new live block (`Left.off`).
- each live block that is not in `rs0` is live, a worker's line too (`Left.live0`); a new one is made of `Mine` bytes (`Left.new0`).
- `Wrote`: the bytes that may differ (`Left.same0`).
- the workers' lines are those at `L567` (`Left.sameLines`): the append gives no block back that it has not made, and no `SCRATCH`
  cell is a byte that a dispatch writes.
-/

namespace ProverX64V3Clmul.Pool.FinishCall

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.Trace.Append (Tbl InLive not_own_of_live)
open ProverX64V3Clmul.Trace.Append.Body (Idle Foreign)
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec

namespace FinG

@[expose] public section

variable [Kraken.Labels] (F : FinG)

/-- **The bytes that `finish` may map, own or give out**, at `L567`: the runtime's own, the unmapped ones, and the regions `rs0`. -/
def Mine (q : BitVec 64) : Prop := F.σ.own q ∨ (F.d.get? q).isNone ∨ InRegions F.rs0 q

/-- **The bytes of the pool and of its workers** at `L567`: the live blocks with a byte that the pool or its threads may write, such
bytes in no live block, and the workers' scratches. -/
def PoolW (q : BitVec 64) : Prop :=
  (2 ≤ F.T ∧ (PoolMem F.p F.wp F.T F.d q ∨ LateMem F.σ F.T F.tbs q ∨
    ∃ b ∈ F.σ.live, InRange b.1 b.2 q ∧ ∃ q', InRange b.1 b.2 q' ∧ (PoolMem F.p F.wp F.T F.d q' ∨ LateMem F.σ F.T F.tbs q'))) ∨
  ∃ i < F.T, InScratch (scratchCell (F.tbs i) F.off) (F.lines i) q

/-- **The bytes that may differ after `finish`**: its own, its stack, the counts that the two passes write, the pool's. -/
def Wrote (q : BitVec 64) : Prop := F.Mine q ∨ stk F.R F.S q ∨ F.PassW q ∨ F.PoolW q

end

public section

variable [Kraken.Labels] {F : FinG} {rt : Runtime} {σ1 σ2 σ' σ : RtState} {l1 l2 l : Nat → BitVec 64 × Nat}
  {m1 m2 d1 dS d : DataMem} {hh : VecHdr} {pp b : BitVec 64} {m : MachineData} {D : List (BitVec 64 × Nat)}
  {W : BitVec 64 → Prop} {obl : Nat → List (BitVec 64 × Nat)}

theorem steps_rs0 {b0 : BitVec 64 × Nat} (h : b0 ∈ F.h0.block 200) : b0 ∈ F.rs0 :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ h)))

theorem app_rs0 {b0 : BitVec 64 × Nat} (h : b0 ∈ F.A.sfBlks ++ F.A.Bs) : b0 ∈ F.rs0 :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ h)))

/-- A `Loose` byte is `Mine`, or a line's. -/
theorem mine_of_loose {q : BitVec 64} (h : Loose F.σ F.T F.lines F.rs0 F.d q) :
    F.Mine q ∨ ∃ i < F.T, InRange (lineBlock (F.lines i)).1 (lineBlock (F.lines i)).2 q :=
  h.elim (fun h ↦ h.elim (fun h ↦ .inl (.inl h)) fun h ↦ h.elim (fun h ↦ .inl (.inr (.inl h))) .inr) fun h ↦ .inl (.inr (.inr h))

/-- A byte that is not `Mine` and in no line is `Old`. -/
theorem old_of_not_mine {q : BitVec 64} (h : ¬ F.Mine q)
    (hn : ¬ ∃ i < F.T, InRange (lineBlock (F.lines i)).1 (lineBlock (F.lines i)).2 q) : F.Old q :=
  ⟨fun hr ↦ (mine_of_loose (.inl hr)).elim h hn, fun ⟨s, hs, hin⟩ ↦ h (.inr (.inr ⟨s, steps_rs0 hs, hin⟩))⟩

omit [Kraken.Labels] in
/-- The blocks that `finish` frees after the append: the outputs' but their array, the count pass's buffer and the parts' array. -/
theorem mem_dropped (o : F.OutsHeap obl) {b0 : BitVec 64 × Nat} (h : b0 ∈ F.dropped obl pp b F.L) :
    (b0 ∈ F.A.Bs ∧ b0 ≠ (F.base, 584 * F.L)) ∨ b0 = (b, 8 * F.L) ∨ b0 = (pp, 24 * F.L) := by
  have hL : F.L ≠ 0 := by have := o.pos; omega
  have key : ∀ n ≤ F.L, b0 ∈ F.dropped obl pp b n → (b0 ∈ F.A.Bs ∧ b0 ≠ (F.base, 584 * F.L)) ∨ b0 = (b, 8 * F.L) ∨ b0 = (pp, 24 * F.L) := by
    intro n
    induction n with
    | zero =>
      intro _ h
      simp only [dropped, freed, hL, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at h
      exact .inr h
    | succ n ih =>
      intro hn h
      rcases List.mem_append.mp h with h | h
      · exact .inl ⟨o.obl_mem hn h, fun e ↦ o.base_ne hn (e ▸ h)⟩
      · exact ih (by omega) h
  exact key _ le_rfl h

section
variable (H : F.Here rt σ2 l2 m2 d1 dS σ' hh pp m) (hF : F.FixOut rt σ1 l1 m1) (hC : F.CntOut rt σ1 l1 m1 σ2 l2 m2 b)
  (o : F.OutsHeap obl)
include H hF hC o

/-- A live block at `L567` that is no line and none of `steps`' is none of the two that `finish` has taken since. -/
theorem Here.not_freed {b0 : BitVec 64 × Nat} (h0 : b0 ∈ F.σ.live) (hs : b0 ∉ F.h0.block 200) (hn : ∀ i < F.T, b0 ≠ lineBlock (F.lines i)) :
    b0 ≠ (b, 8 * F.L) ∧ b0 ≠ (pp, 24 * F.L) := by
  have hL : F.L ≠ 0 := by have := o.pos; omega
  have hq := inRange_first (H.pre.live.2.2 b0 h0).2.2.2.2.1
  have old := H.pre.blk_old h0 hn hs hq
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [h] at hq old
    have := (hC.bufLive hL).2.1 _ hq
    rw [addr_of_sub'] at this
    exact old.1 (hF.reach.rtMem this)
  · rw [h] at hq old
    exact H.not_born old (H.pp_born hL hq)

/-- A live block at `L567` that is no line and not in `rs0` is not freed. -/
theorem Here.not_dropped {b0 : BitVec 64 × Nat} (h0 : b0 ∈ F.σ.live) (hr : b0 ∉ F.rs0)
    (hn : ∀ i < F.T, b0 ≠ lineBlock (F.lines i)) : b0 ∉ F.dropped obl pp b F.L := fun hd ↦ by
  obtain ⟨n1, n2⟩ := H.not_freed hF hC o h0 (fun hs ↦ hr (steps_rs0 hs)) hn
  rcases mem_dropped o hd with ⟨h, -⟩ | h | h
  · exact hr (app_rs0 (List.mem_append_right _ h))
  · exact n1 h
  · exact n2 h

omit hF in
/-- A worker's line is not freed. -/
theorem Here.line_not_dropped {i : Nat} (hi : i < F.T) (hp : 0 < (l2 i).2) : lineBlock (l2 i) ∉ F.dropped obl pp b F.L := fun hd ↦ by
  have hL : F.L ≠ 0 := by have := o.pos; omega
  have hq : InRange (lineBlock (l2 i)).1 (lineBlock (l2 i)).2 (lineBlock (l2 i)).1 :=
    inRange_first (show 0 < lineBytes * (l2 i).2 from Nat.mul_pos (by decide) hp)
  rcases mem_dropped o hd with ⟨h, -⟩ | h | h
  · exact (H.pre.app_blk (List.mem_append_right _ h) hq).1 (H.line_rt hi hq)
  · exact (hC.bufLive hL).2.2 i hi h.symm
  · exact H.pp_line hL hi h

omit hF hC o in
/-- **A byte of a `SCRATCH` cell is as after the passes.** -/
theorem Left.cell_same (w : F.Left rt l2 m2 σ' pp m D W σ l d) (hW : ∀ q, W q → FinishCall.stk F.R F.S q) {i : Nat} (hi : i < F.T) {q : BitVec 64}
    (hq : InRange (scratchCell (F.tbs i) F.off) scratchCellBytes q) : d.get? q = m2.get? q := by
  have h := H.pre
  have old := h.cell_old hi hq
  have hs := h.cell_stk hi hq
  have hl : ¬ InLive F.σ q := fun ⟨b0, h0, hin⟩ ↦ (h.tls i hi).2.2.2.2.2.2 q (.inl hq) b0 h0 hin
  have hR := inScratch_regions (sc := F.sc) hi (.inl hq)
  have id : Idle F.Sap (F.callG m2 l2 σ' pp) m q :=
    { mapped := H.mapped old
      notOwn := H.not_own old
      notLive := H.not_live old hl
      notScr := fun h1 ↦ hs (H.scr_stk h1)
      notHdr := fun tb h1 ↦ (h.rows_firm (tb.hdr_rows h.rows.sfNw h1)).1.off.2.2 i hi (.inl hq)
      notIt := fun h1 ↦ h.pool.itOff.2.2 i hi (.inl (by have e : q = F.it := BarFix.one h1; exact e ▸ hq))
      notLate := fun hT h1 ↦ by
        obtain ⟨r, hr, hin⟩ := hR
        exact ((h.pool.entry .xor).shared.2.2.2.1 q ((lateMem_same H.threads h1).elim (fun h2 ↦ .inr (.inr ⟨hT, h2⟩)) fun ⟨j, _, hj, h2⟩ ↦
          .inr (.inl ⟨j, hj, .inr h2⟩))).2.2.2 ⟨r, List.mem_append_left _ hr, hin⟩ }
  exact ((w.idle q id).1 fun h1 ↦ hs (hW q h1)).trans (H.cell2 hi hq)

omit hF hC o in
/-- **The workers' lines are those at `L567`.** -/
theorem Left.sameLines (w : F.Left rt l2 m2 σ' pp m D W σ l d) (hW : ∀ q, W q → FinishCall.stk F.R F.S q) (hL : F.SameLines l2) (hT : 2 ≤ F.T) :
    F.SameLines l := fun i hi ↦
  (SiteG.line_of_cell (H.after.tls i hi).1 ((w.pool hT).tls i hi).1 fun _ hq ↦ w.cell_same H hW hi hq).trans (hL i hi)

variable (w : F.Left rt l2 m2 σ' pp m (F.dropped obl pp b F.L) W σ l d) (hW : ∀ q, W q → FinishCall.stk F.R F.S q) (hL : F.SameLines l2)
include w hW hL

omit hF in
/-- **A worker's line at `L567` is still live.** -/
theorem Left.line_live {i : Nat} (hi : i < F.T) (hp : 0 < (F.lines i).2) : lineBlock (F.lines i) ∈ σ.live := by
  by_cases hT : 2 ≤ F.T
  · have := ((w.pool hT).tls i hi).2.1
    rw [w.sameLines H hW hL hT i hi] at this
    exact this hp
  · rw [← hL i hi] at hp ⊢
    refine (w.foreign _ ?_ (H.line_not_dropped hC o hi hp)).1
    have hq : InRange (lineBlock (l2 i)).1 (lineBlock (l2 i)).2 (lineBlock (l2 i)).1 :=
      inRange_first (show 0 < lineBytes * (l2 i).2 from Nat.mul_pos (by decide) hp)
    exact
      { live := H.line_live hi hp
        notSf := fun hs ↦ (H.pre.app_blk (List.mem_append_left _ hs) hq).1 (H.line_rt hi hq)
        pool := fun h2 ↦ absurd h2 hT
        line := fun h2 ↦ absurd h2 hT }

/-- **A live block at `L567` that is not in `rs0` is still live**, a worker's line too. -/
theorem Left.live0 {b0 : BitVec 64 × Nat} (h0 : b0 ∈ F.σ.live) (hr : b0 ∉ F.rs0) : b0 ∈ σ.live := by
  by_cases hn : ∀ i < F.T, b0 ≠ lineBlock (F.lines i)
  · by_cases hT : 2 ≤ F.T
    · exact (w.pool hT).live b0 h0 hn hr
    · exact (w.foreign _
        { live := H.blk_live h0 hn fun hs ↦ hr (steps_rs0 hs)
          notSf := fun hs ↦ hr (app_rs0 (List.mem_append_left _ hs))
          pool := fun h2 ↦ absurd h2 hT
          line := fun h2 ↦ absurd h2 hT } (H.not_dropped hF hC o h0 hr hn)).1
  · simp only [Classical.not_forall, Decidable.not_not] at hn
    obtain ⟨i, hi, e⟩ := hn
    have hpos := (H.pre.live.2.2 b0 h0).2.2.2.2.1
    rw [e] at hpos ⊢
    exact w.line_live H hC o hW hL hi (Nat.pos_of_mul_pos_left hpos)

/-- **A byte that is not `Mine`** stays mapped, is not the runtime's, and is in no new live block. -/
theorem Left.off {q : BitVec 64} (hq : ¬ F.Mine q) :
    (d.get? q).isSome ∧ ¬ σ.own q ∧ ∀ b0 ∈ σ.live, InRange b0.1 b0.2 q → b0 ∈ F.σ.live := by
  have h := H.pre
  have la : LiveApart σ d := w.rt.2.1
  by_cases hl : InLive F.σ q
  · obtain ⟨b0, h0, hin⟩ := hl
    have h1 := w.live0 H hF hC o hW hL h0 fun hr ↦ hq (.inr (.inr ⟨b0, hr, hin⟩))
    exact ⟨live_mapped la h1 hin, not_own_of_live la h1 hin, fun b1 hb1 hin1 ↦ live_eq la h1 hb1 hin hin1 ▸ h0⟩
  · have hn : ¬ ∃ i < F.T, InRange (lineBlock (F.lines i)).1 (lineBlock (F.lines i)).2 q := fun ⟨i, hi, hin⟩ ↦
      hl ⟨_, (h.tls i hi).2.1 (linePos hin), hin⟩
    by_cases hT : 2 ≤ F.T
    · have nl : ¬ Loose F.σ F.T F.lines F.rs0 F.d q := fun h1 ↦ (mine_of_loose h1).elim hq hn
      have P := w.pool hT
      exact ⟨P.since.kept q nl (mapped_of_not_rtMem fun h1 ↦ nl (.inl h1)), fun ho ↦ nl (P.since.own q ho), fun b1 hb1 hin1 ↦
        Classical.byContradiction fun h2 ↦ nl (P.new b1 hb1 h2 q hin1)⟩
    · have old := old_of_not_mine hq hn
      have fin : ∀ {q}, (d.get? q).isSome ∧ ¬ σ.own q ∧ ¬ InLive σ q →
          (d.get? q).isSome ∧ ¬ σ.own q ∧ ∀ b0 ∈ σ.live, InRange b0.1 b0.2 q → b0 ∈ F.σ.live :=
        fun h1 ↦ ⟨h1.1, h1.2.1, fun b1 hb1 hin1 ↦ absurd ⟨b1, hb1, hin1⟩ h1.2.2⟩
      by_cases hs : scratchRet m (F.Sap + 224) q
      · exact fin (w.scr q hs)
      · exact fin (w.idle q
          { mapped := H.mapped old
            notOwn := H.not_own old
            notLive := H.not_live old hl
            notScr := hs
            notHdr := fun tb h1 ↦ hq (.inr (.inr ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),
              tb.hdr_rows h.rows.sfNw h1⟩))
            notIt := fun h1 ↦ hq (.inr (.inr ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, h1⟩))
            notLate := fun h2 ↦ absurd h2 hT }).2

/-- **A new live block is made of `Mine` bytes.** -/
theorem Left.new0 {b0 : BitVec 64 × Nat} (hb : b0 ∈ σ.live) (hn : b0 ∉ F.σ.live) {q : BitVec 64} (hq : InRange b0.1 b0.2 q) :
    F.Mine q :=
  Classical.byContradiction fun h ↦ hn ((w.off H hF hC o hW hL h).2.2 b0 hb hq)

omit H hF hC o w hW hL in
/-- A byte that `finish` does not write is as after the passes. -/
theorem passes_same (_h : F.FinPre rt) (hF : F.FixOut rt σ1 l1 m1) (hC : F.CntOut rt σ1 l1 m1 σ2 l2 m2 b) {q : BitVec 64}
    (hq : ¬ F.Wrote q) : m2.get? q = F.d.get? q := by
  obtain ⟨n1, n2, n3, n4⟩ : ¬ F.Mine q ∧ ¬ FinishCall.stk F.R F.S q ∧ ¬ F.PassW q ∧ ¬ F.PoolW q := by
    simpa only [Wrote, not_or] using hq
  have hit : ¬ InRange F.it 1 q := fun h1 ↦ n1 (.inr (.inr ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, h1⟩))
  have hsc : ∀ i < F.T, ¬ InScratch (scratchCell (F.tbs i) F.off) (F.lines i) q := fun i hi h1 ↦ n4 (.inr ⟨i, hi, h1⟩)
  have hrt : ¬ RtMem F.σ F.T F.lines F.d q := fun h1 ↦ (mine_of_loose (.inl h1)).elim n1 fun ⟨i, hi, h2⟩ ↦ hsc i hi (.inr h2)
  have hpl : 2 ≤ F.T → ¬ PoolMem F.p F.wp F.T F.d q ∧ ¬ LateMem F.σ F.T F.tbs q := fun hT ↦
    ⟨fun h1 ↦ n4 (.inl ⟨hT, .inl h1⟩), fun h1 ↦ n4 (.inl ⟨hT, .inr (.inl h1)⟩)⟩
  have key : ∀ {σa : RtState} {la : Nat → BitVec 64 × Nat} {da : DataMem},
      (RtMem σa F.T la da q → RtMem F.σ F.T F.lines F.d q) →
      (2 ≤ F.T → PoolMem F.p F.wp F.T da q → PoolMem F.p F.wp F.T F.d q ∨ LateMem F.σ F.T F.tbs q) →
      (LateMem σa F.T F.tbs q → LateMem F.σ F.T F.tbs q) → ¬ F.FixG σa la da q := by
    intro σa la da hr hp hl
    rintro (h' | h' | ⟨hT, h' | h'⟩ | ⟨i, hi, h' | h'⟩ | h' | h')
    · exact n2 h'
    · exact hit h'
    · exact (hp hT h').elim (hpl hT).1 (hpl hT).2
    · exact (hpl hT).2 (hl h')
    · exact hsc i hi (.inl h')
    · exact hrt (hr (.inr (.inr ⟨i, hi, h'⟩)))
    · exact hrt (hr (.inl h'))
    · exact hrt (hr (.inr (.inl h')))
  have g0 : ¬ F.FixG F.σ F.lines F.d q := key id (fun _ ↦ .inl) id
  have g1 : ¬ F.FixG σ1 l1 m1 q := key hF.reach.rtMem
    (fun hT hm ↦ (poolMem_since (sc := F.sc) (m := F.m0) hT (hF.reach.pool hT).1 hm).imp_right .inl) (lateMem_same hF.reach.threads)
  exact (hC.same q (not_or.mpr ⟨g1, fun ⟨j, hj, hs⟩ ↦ n3 (.inr ⟨j, hj, hs⟩)⟩)).trans
    ((hF.bytes q g0).2 fun k hk hs ↦ n3 (.inl ⟨k, hk, hs⟩))

/-- **A byte that `finish` does not write is as at `L567`.** -/
theorem Left.same0 {q : BitVec 64} (hq : ¬ F.Wrote q) : d.get? q = F.d.get? q := by
  have h := H.pre
  refine Eq.trans ?_ (passes_same h hF hC hq)
  obtain ⟨n1, n2, n3, n4⟩ : ¬ F.Mine q ∧ ¬ FinishCall.stk F.R F.S q ∧ ¬ F.PassW q ∧ ¬ F.PoolW q := by
    simpa only [Wrote, not_or] using hq
  have hsc : ∀ i < F.T, ¬ InScratch (scratchCell (F.tbs i) F.off) (F.lines i) q := fun i hi h1 ↦ n4 (.inr ⟨i, hi, h1⟩)
  have old := old_of_not_mine n1 fun ⟨i, hi, h2⟩ ↦ hsc i hi (.inr h2)
  have hit : ¬ InRange F.it 1 q := fun h1 ↦ n1 (.inr (.inr ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, h1⟩))
  refine Eq.trans ?_ (H.same2 old (fun h1 ↦ n1 (.inr (.inr ⟨_, List.mem_cons_self, h1⟩))) n2 hit)
  by_cases hl : InLive F.σ q
  · obtain ⟨b0, h0, hin⟩ := hl
    have hr : b0 ∉ F.rs0 := fun hr ↦ n1 (.inr (.inr ⟨b0, hr, hin⟩))
    have hn : ∀ i < F.T, b0 ≠ lineBlock (F.lines i) := fun i hi e ↦ hsc i hi (.inr (e ▸ hin))
    exact (w.foreign _
      { live := H.blk_live h0 hn fun hs ↦ hr (steps_rs0 hs)
        notSf := fun hs ↦ hr (app_rs0 (List.mem_append_left _ hs))
        pool := fun hT q' hq' ↦ by
          have bad : ¬ (PoolMem F.p F.wp F.T F.d q' ∨ LateMem F.σ F.T F.tbs q') := fun h1 ↦
            n4 (.inl ⟨hT, .inr (.inr ⟨b0, h0, hin, q', hq', h1⟩)⟩)
          exact ⟨fun h1 ↦ bad ((poolMem_since (sc := F.sc) (m := F.m0) hT (H.since hT) h1).imp_right .inl), fun h1 ↦
            bad (.inr (lateMem_same H.threads h1))⟩
        line := fun _ i hi _ e ↦ hn i hi (by rw [← hL i hi]; exact e.symm) } (H.not_dropped hF hC o h0 hr hn)).2 q hin
  · exact (w.idle q
      { mapped := H.mapped old
        notOwn := H.not_own old
        notLive := H.not_live old hl
        notScr := fun h1 ↦ n2 (H.scr_stk h1)
        notHdr := fun tb h1 ↦ n1 (.inr (.inr ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),
          tb.hdr_rows h.rows.sfNw h1⟩))
        notIt := hit
        notLate := fun hT h1 ↦ n4 (.inl ⟨hT, .inr (.inl (lateMem_same H.threads h1))⟩) }).1 fun h1 ↦ n2 (hW q h1)

end

end

end FinG

end ProverX64V3Clmul.Pool.FinishCall

#guard_axioms ProverX64V3Clmul.Pool.FinishCall.FinG.Left.cell_same
#guard_axioms ProverX64V3Clmul.Pool.FinishCall.FinG.Left.sameLines
#guard_axioms ProverX64V3Clmul.Pool.FinishCall.FinG.Left.live0
#guard_axioms ProverX64V3Clmul.Pool.FinishCall.FinG.Left.off
#guard_axioms ProverX64V3Clmul.Pool.FinishCall.FinG.Left.new0
#guard_axioms ProverX64V3Clmul.Pool.FinishCall.FinG.Left.same0
