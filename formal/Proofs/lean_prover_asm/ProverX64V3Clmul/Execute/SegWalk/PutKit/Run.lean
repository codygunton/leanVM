module

public import ProverX64V3Clmul.Execute.SegWalk.PutKit.RunL

/-!
# An inlined `Machine::put` of `walk::<Segment>` (x86-64): a copy's run from `ensure` to `put` done

`run_ens`: a copy whose code holds the cell `t` as the kit's ghost `33`, its cuts `Cuts` (`Cuts.Ok`)
and its walks `Walks` over the kit's atoms (`PutKit.Steps`), the word's other lanes as the copy
holds them (`Cuts.w1`, `Cuts.w2`), the own test's frame writes `Cuts.nlim` (`NlimIn`):

- `ens_next`: the own test, the page table's bound, `Segment::over` or the page's slot;
- `pgSlot_cell`: the own cell's place; `cell_next`: the store's tests;
- `ev_next`: the push (`stored_next`, `grow_next` are `PutKit.Steps`');
- `linked_next`: `Segment::spread` (`spread_exit`);
- `run_ens`: from `ens` to `exit`, or a stop entry.

A copy of one cell cut whose word has one lane and whose own test writes nothing may use `run_ensL`
(`PutKit.RunL`) instead; one of several cell cuts, `run_ensW` (`PutKit.RunW`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.PutKit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH)
open ProverX64V3Clmul.Execute.SegWalk.Arith.Put (outFlag_low own_false own_true1 own_true2
  state_eval load_word lane_eval eq64_eval word_eq_iff linked_eval limCall climSeg limAb u32v)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

/-! ## The steps -/

public section

variable [Host] {k : Nat} {X : PCtx} {fr : List (Nat × Nat)} {os : List Nat} {C : Cuts}
  {jt : List (Nat × Nat)}

/-- **The own test and the slot**: from `ens`, an own cell's page slot (`pgSlot`), any other's
cell through `Segment::over` (`cell`), or a stop entry in `over`; a page
past the table is dead (`ownPaged_page_lt`). -/
theorem ens_next {E : RunCfg} (hR : E.Ok) (hF : E.Full) (hI : HIn E X.d) (hp : Placed code k) (hO : OverE E X.d.rt X.d.S) (H : LPre X fr os)
    (hC : C.Ok os) (hnl : NlimIn C fr) (W : WalkOf jt C.ens (NLeaf C)) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k X.d.m0 8 (Out X.d) NoH C.ens (PN X fr) g st) :
    Eventually E.tr
      (fun st' ↦ AtP k X C.pgSlot (PP X fr) st' ∨ AtP k X C.cell (PC X fr) st' ∨ E.Stp st')
      st := by
  obtain ⟨cs, lv, hw, hl⟩ := W
  have hg : Gh X g := hA.p.1
  have hc : X.t < 2 ^ 28 := H.tlt
  obtain ⟨-, -, ho2, ho3⟩ := own_lt H.toHFrame
  have h33 : (C.ens.envAt k g st.data).vars 33 = BitVec.ofNat 64 X.t := hg.t
  obtain ⟨eA, eB, eC, eI⟩ := own_evals H (env := C.ens.envAt k g st.data) hg (.reg .rsi)
    (.reg .rdx)
  have fl : ∀ R : Sym, low .W8 ((flagT R).eval (C.ens.envAt k g st.data)) =
      if decide (X.d.s.seg.own.2.1 ≤ X.t) && decide (X.t < X.d.s.seg.own.2.2) then 0#8
      else 1#8 := fun R ↦
    outFlag_low R (.reg .rcx) h33 hg.own2 hg.own3 (by omega) ho2 ho3
  refine At2.walkE hR hp hA (cut0 hR hI hC.ens hA.p.1 _) hw (allOf_of_forall fun lf hlf ↦ ?_)
    (allOf_of_forall fun lf hlf st' ⟨hm, hcd, hpc⟩ ↦ ?_)
  · rcases hl lf hlf with ⟨hs, -⟩ | ⟨hs, -⟩ | ⟨hs, -⟩ <;> rw [hs]
    · exact retOk_of hC.ensR
    · trivial
    · trivial
  have hk := consistent_of (as := nAtoms _ _ _ _) ⟨eA, eB, eC, eI, trivial⟩ hcd
  rcases hl lf hlf with ⟨hs, hb, R, a34, rfl, hok, hlim, hcov, hrsp, hrdi, hrsi⟩ | ⟨hs, hb⟩ |
    ⟨hs, a34, a36, a37, hfl, rfl, rfl, hok, hcov⟩ <;> rw [hs] at hpc
  · have h := hb _ _ _ _ hk
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    have h2 : ¬ (X.d.s.seg.own.2.1 ≤ X.t ∧ X.t < X.d.s.seg.own.2.2) := h.2
    have hfl : ((flagT R).eval (C.ens.envAt k g st.data)).setWidth 8 = 1#8 := by
      refine (fl R).trans ?_
      by_cases h1 : X.d.s.seg.own.2.1 ≤ X.t
      · have h2' : ¬ X.t < X.d.s.seg.own.2.2 := fun h2' ↦ h2 ⟨h1, h2'⟩
        simp [h2']
      · simp [h1]
    exact (over_leafW hF hI hO H hC.ens hC.ensB hC.cell hC.cellA hC.cellB hA rfl (SegMem.ensure_ranges _ _) (own_false h.1 h2) hok
      hlim hnl hcov hrsp hrdi hrsi hfl hm hpc).monoR
      fun _ h ↦ h.elim (fun h ↦ .inr (.inl h)) fun h ↦ .inr (.inr h)
  · -- an own cell, its page past the table: dead, an own cell's page is one of the `n`
    have h := hb _ _ _ _ hk
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      decide_eq_true_eq, not_not] at h
    obtain ⟨h1 | h1, h2⟩ := h
    · exact absurd (ownPaged_page_lt H.toHFrame.ownPaged (own_true2 h1))
        (by simp only [pageCells]; exact h2)
    · exact absurd (ownPaged_page_lt H.toHFrame.ownPaged (own_true1 (t := X.t) ⟨by omega, by omega⟩))
        (by simp only [pageCells]; exact h2)
  · have hoff := offT_eval (env := C.ens.envAt k g st.data) h33 (by omega)
    have hidx := idxT_eval (env := C.ens.envAt k g st.data) h33 (by omega)
    rcases hfl with ⟨hb, R, rfl⟩ | ⟨hb, rfl⟩
    · have h := hb _ _ _ _ hk
      simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not,
        not_not] at h
      have h0 : ((flagT R).eval (C.ens.envAt k g st.data)).setWidth 8 = 0#8 :=
        (fl R).trans (by simp [h.1.1, h.1.2])
      exact .done _ (.inl (pg_leafW H hC.ens hC.pg hC.pgA hC.pgB hA rfl hok hcov hnl hoff hidx h0
        (own_true2 h.1) h.2 hm hpc))
    · have h := hb _ _ _ _ hk
      simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not,
        not_lt,
        not_le] at h
      exact .done _ (.inl (pg_leafW H hC.ens hC.pg hC.pgA hC.pgB hA rfl hok hcov hnl hoff hidx rfl
        (own_true1 ⟨h.1.1, h.1.2⟩) h.2 hm hpc))

/-- **An own cell's place**: from the page's slot, the cell in its page. -/
theorem pgSlot_cell {E : RunCfg} (hR : E.Ok) (hI : HIn E X.d) (hp : Placed code k) (H : LPre X fr os) (hC : C.Ok os)
    (W : WalkOf jt C.pgSlot (PLeaf C)) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.d.m0 8 (Out X.d) NoH C.pgSlot (PP X fr) g st) :
    Eventually E.tr (AtP k X C.cell (PC X fr)) st := by
  obtain ⟨cs, lv, hw, hl⟩ := W
  refine At2.walkE hR hp hA (cut_pg hR hI hC.pg hC.pgRo hA.p) hw (allOf_of_forall fun lf hlf ↦ by rw [(hl lf hlf).1]; trivial)
    (allOf_of_forall fun lf hlf st' ⟨hm, _, hpc⟩ ↦ ?_)
  obtain ⟨hs, a22, rfl, hok, hcov⟩ := hl lf hlf
  rw [hs] at hpc
  exact .done _ (pgCell_leaf H hC.pg hC.cell hC.cellA hC.cellB hA rfl hok hcov rfl hm hpc)

/-- **The store's tests**: from the slot's cell, not written: the cell stored (`stored`); written,
`put` done (`exit`): another word abandons the segment, the same word leaves it. -/
theorem cell_next {E : RunCfg} (hR : E.Ok) (hI : HIn E X.d) (hp : Placed code k) (H : LPre X fr os) (hC : C.Ok os)
    (hl1 : LaneSym X X.v.c1.lane C.w1) (hl2 : LaneSym X X.v.c2.lane C.w2)
    (hz : C.sameRw = true → X.v.c1.lane.toNat = 0 ∧ X.v.c2.lane.toNat = 0)
    (W : WalkOf jt C.cell (CLeaf C)) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.d.m0 8 (Out X.d) NoH C.cell (PC X fr) g st) :
    Eventually E.tr
      (fun st' ↦ AtP k X C.stored (PT X fr) st' ∨ AtP k X C.exit (PX X fr) st') st := by
  obtain ⟨cs, lv, hw, hl⟩ := W
  obtain ⟨hg, -, -, -, -, -, hcell, -, -⟩ := hA.p
  have hcell : CellAt st.data.dmem (g 22) (cx X) := hcell
  have hb2 : (C.cell.envAt k g st.data).base 2 = g 22 :=
    Env.base_eq (by rw [cell_regions hC.cell hg]; rfl)
  have eS : stAtom.eval (C.cell.envAt k g st.data) = decide ((cx X).state = .written) := by
    have h : (!stAtom.eval (C.cell.envAt k g st.data)) = decide ((cx X).state ≠ .written) :=
      state_eval hb2 hcell
    rw [← Bool.not_not (stAtom.eval _), h]
    simp
  have eL : ∀ (o : Nat) (s : Sym) (x y : UInt64),
      WordAt st.data.dmem (g 22 + BitVec.ofNat 64 o) 8 x.toNat →
      s.eval (C.cell.envAt k g st.data) = y.toBitVec →
      (SBool.cmp .eq .W64 (.load 2 o 8) s).eval (C.cell.envAt k g st.data) =
        decide (x.toBitVec = y.toBitVec) := fun o s x y hx hy ↦ by
    show CmpOp.apply .eq .W64 ((Sym.load 2 o 8).eval _) (s.eval _) = _
    rw [load_word hb2 hx, hy, lane_eval, eq64_eval]
  have hc0 : WordAt st.data.dmem (g 22 + BitVec.ofNat 64 0) 8 (cx X).word.c0.lane.toNat := by
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact hcell.c0
  have e0 := eL 0 (.var 30) _ _ hc0 hg.v0
  have e1 := eL 8 C.w1 _ _ hcell.c1 (hl1.eval_eq hg)
  have e2 := eL 16 C.w2 _ _ hcell.c2 (hl2.eval_eq hg)
  refine At2.walkE hR hp hA (cut_cell hR hI hC.cell hA.p) hw (allOf_of_forall fun lf hlf ↦ ?_)
    (allOf_of_forall fun lf hlf st' ⟨hm, hcd, hpc⟩ ↦ ?_)
  · rcases hl lf hlf with ⟨hs, -⟩ | ⟨hs, -⟩ | ⟨hs, -⟩ <;> rw [hs] <;> trivial
  have hk := consistent_of (as := cAtoms C.w1 C.w2 _ _ _ _) ⟨eS, e0, e1, e2, trivial⟩ hcd
  rcases hl lf hlf with ⟨hs, hb, a48, rfl, hok, hcov, c0, c1, c2, c3, ckeep⟩ |
    ⟨hs, hb, hok, hab⟩ | ⟨hs, hb, hrw⟩ <;> rw [hs] at hpc
  · have hnw : (cx X).state ≠ .written := by simpa using hb _ _ _ _ hk
    exact .done _ (.inl (store_leaf H hC.cell hC.cellB hC.cellD hC.stored hC.storedA hA hnw rfl
      hok hcov c0 c1 c2 c3 ckeep LaneSym.v0 hl1 hl2 hm hpc))
  · have h := hb _ _ _ _ hk
    have hwr : (cx X).state = .written := by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1
    have hne : (cx X).word ≠ X.v := fun he ↦ by
      obtain ⟨q0, q1, q2⟩ := word_eq_iff.1 he
      simp [q0, q1, q2] at h
    exact .done _ (.inr (conflict_leaf H hC.cell hC.cellB hC.cellD hC.exit hC.exitA hA hwr hne
      hok hC.covConf hab hm hpc))
  · have h := hb _ _ _ _ hk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have hweq := word_eq_iff.2 ⟨h.1.1.2, h.1.2, h.2⟩
    split at hrw
    · next hR =>
      obtain ⟨hok, hsame⟩ := hrw
      obtain ⟨hv1, hv2⟩ := hz hR
      exact .done _ (.inr (same_leaf H hC.cell hC.cellB hC.cellD hC.exit hC.exitA hA h.1.1.1
        hweq hok hC.covSame
        (fun i hi ↦ by have := hsame i (by omega); rwa [Nat.mod_eq_of_lt hi] at this)
        (fun i hi ↦ by
          have := hsame (8 + i) (by omega)
          rwa [show 8 + (8 + i) = 16 + i by omega, show (8 + i) % 8 = i by omega] at this)
        (LaneSym.zero hv1) (LaneSym.zero hv2) hm hpc))
    · exact .done _ (.inr (same_leaf0 H hC.cell hC.cellB hC.cellD hC.exit hC.exitA hA h.1.1.1
        hweq hrw hC.covSame hm hpc))

/-- **The event pushed**: from `evSlot`, the event `Put(t, v)` and the length plus one written,
to `linked`. -/
theorem ev_next {E : RunCfg} (hR : E.Ok) (hI : HIn E X.d) (hp : Placed code k) (H : LPre X fr os) (hC : C.Ok os)
    (hl1 : LaneSym X X.v.c1.lane C.w1) (hl2 : LaneSym X X.v.c2.lane C.w2)
    (W : WalkOf jt C.evSlot (VLeaf C)) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.d.m0 8 (Out X.d) NoH C.evSlot (PV X fr) g st) :
    Eventually E.tr (AtP k X C.linked (PL X fr)) st := by
  obtain ⟨cs, lv, hw, hl⟩ := W
  refine At2.walkE hR hp hA (cut_ev hR hI hC.ev hA.p) hw (allOf_of_forall fun lf hlf ↦ by rw [(hl lf hlf).1]; trivial)
    (allOf_of_forall fun lf hlf st' ⟨hm, _, hpc⟩ ↦ ?_)
  obtain ⟨hs, hok, hcov, p0, p1, p2, p3, p4, p5⟩ := hl lf hlf
  rw [hs] at hpc
  exact .done _ (push_leaf H hC.ev hC.evB hC.linked hC.linkedA hA hok hcov p0 p1 p2 p3 p4 p5
    LaneSym.v0 hl1 hl2 hm hpc)

/-- **`spread` if the cell was linked**: from `linked`, `put` done at `exit` (through
`Segment::spread` for a linked cell), or a stop entry in `spread`. -/
theorem linked_next {E : RunCfg} (hR : E.Ok) (hF : E.Full) (hI : HIn E X.d) (hp : Placed code k) (hSp : SpreadE E X.d.rt X.d.S) (H : LPre X fr os)
    (hC : C.Ok os) (W : WalkOf jt C.linked (LLeaf C)) (WA : WalkOf jt C.afterSpread (ALeaf C))
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.d.m0 8 (Out X.d) NoH C.linked (PL X fr) g st) :
    Eventually E.tr (fun st' ↦ AtP k X C.exit (PX X fr) st' ∨ E.Stp st') st := by
  obtain ⟨cs, lv, hw, hl⟩ := W
  obtain ⟨hg, -, -, -, -, -, hw3, h48⟩ := hA.p
  have eL := linked_eval (E := C.linked.envAt k g st.data) h48
  refine At2.walkE hR hp hA (cut0 hR hI hC.linked hA.p.1 _) hw (allOf_of_forall fun lf hlf ↦ ?_)
    (allOf_of_forall fun lf hlf st' ⟨hm, hcd, hpc⟩ ↦ ?_)
  · rcases hl lf hlf with ⟨hs, -⟩ | ⟨hs, -⟩ <;> rw [hs]
    · exact retOk_of hC.linkedR
    · trivial
  have hk := consistent_of (as := lAtoms _) ⟨eL, trivial⟩ hcd
  rcases hl lf hlf with ⟨hs, hb, hok, hlim, hcov, hrsp, hrdi, hrsi, hrdx⟩ |
    ⟨hs, hb, hok, hcov⟩ <;> rw [hs] at hpc
  · refine (spread_leaf hR hF hI hSp H hC.linked hC.linkedB hC.after hC.afterA hC.vo hC.val hA
      (by simpa using hb _ hk) hok hlim hcov hrsp hrdi hrsi hrdx hm hpc).bindR fun st'' h ↦ ?_
    rcases h with ⟨_, hS⟩ | h
    · exact (spread_exit hR hI hp H hC WA hS).monoR fun _ h ↦ .inl h
    · exact .done _ (.inr h)
  · have hput : X.d.s.put X.t X.v = s3 X := by
      have hne : (cx X).state ≠ .linked := by simpa using hb _ hk
      rw [put_s3 hw3]; simp [hne]
    exact .done _ (.inl (keep_leaf H hC.linked hC.exit hC.exitA hput s3_seg_own hA
      (fun ⟨hg, hdf, σ2, h2, tb2, hs, _⟩ ↦ ⟨hg, hdf, σ2, h2, tb2, hs, trivial⟩) hok hcov hm hpc))

/-- **A copy's run**: from `ens` (after `ensure(t)`), `put(t, v)` done at `exit`, or a stop
entry. -/
theorem run_ens {E : RunCfg} (hR : E.Ok) (hF : E.Full) (hI : HIn E X.d) (hp : Placed code k) (hO : OverE E X.d.rt X.d.S)
    (hG : GrowOneE E ProverAsm.Statement.RawVec.eventGrowOneSym 32 8
      X.d.rt X.d.S) (hSp : SpreadE E X.d.rt X.d.S) (H : LPre X fr os) (hC : C.Ok os)
    (W : Walks C jt) (hl1 : LaneSym X X.v.c1.lane C.w1) (hl2 : LaneSym X X.v.c2.lane C.w2)
    (hz : C.sameRw = true → X.v.c1.lane.toNat = 0 ∧ X.v.c2.lane.toNat = 0)
    {st : MachineState} (hE : AtP k X C.ens (PN X fr) st)
    (hnl : NlimIn C fr := by intro _ h; cases h) :
    Eventually E.tr (fun st' ↦ AtP k X C.exit (PX X fr) st' ∨ E.Stp st') st := by
  have fromGrow : ∀ st', AtP k X C.grow (PG X fr) st' →
      Eventually E.tr (fun st' ↦ AtP k X C.linked (PL X fr) st' ∨ E.Stp st') st' :=
    fun _ ⟨_, hG'⟩ ↦ ((grow_next hR hI hp H hC W.g hG').bindR fun _ ⟨_, hV⟩ ↦
      ev_next hR hI hp H hC hl1 hl2 W.v hV).monoR fun _ h ↦ .inl h
  have fromRet : ∀ st', AtP k X C.ret (PG X fr) st' →
      Eventually E.tr (fun st' ↦ AtP k X C.linked (PL X fr) st' ∨ E.Stp st') st' := by
    rcases W.r with hr | hr
    · rw [hr]; exact fromGrow
    · exact fun _ ⟨_, hRt⟩ ↦ (ret_grow hR hI hp H hC hr hRt).bindR fromGrow
  have fromCell : ∀ st', AtP k X C.cell (PC X fr) st' →
      Eventually E.tr (fun st' ↦ AtP k X C.exit (PX X fr) st' ∨ E.Stp st') st' :=
    fun _ ⟨_, hc⟩ ↦ (cell_next hR hI hp H hC hl1 hl2 hz W.c hc).bindR fun _ h ↦ h.elim
      (fun ⟨_, hT⟩ ↦ (stored_next hR hF hI hp hG H hC W.t fromRet fromGrow hT).bindR fun _ h ↦ h.elim
        (fun ⟨_, hL⟩ ↦ linked_next hR hF hI hp hSp H hC W.l W.a hL) fun h ↦ .done _ (.inr h))
      fun h ↦ .done _ (.inl h)
  obtain ⟨_, hN⟩ := hE
  refine (ens_next hR hF hI hp hO H hC hnl W.n hN).bindR fun st' h ↦ ?_
  rcases h with ⟨_, hP⟩ | h | h
  · exact (pgSlot_cell hR hI hp H hC W.p hP).bindR fromCell
  · exact fromCell st' h
  · exact .done _ (.inr h)

end

end ProverX64V3Clmul.Execute.SegWalk.PutKit
