module

public import ProverX64V3Clmul.Execute.SegWalk.HintRun
public import ProverX64V3Clmul.Execute.SegWalk.Log2Ceil.Body.Walks
public import ProverX64V3Clmul.Execute.SegWalk.Log2Ceil.Contract
public import ProverX64V3Clmul.Execute.SegWalk.ObsKit.Observe
public import ProverX64V3Clmul.Execute.SegWalk.PutKit.Move
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Get.Arith

/-!
# `walk::<Segment>`'s `Log2Ceil` handler (x86-64), the read loop: one observe

An iteration's inlined `Segment::observe` of its cell `t` as a `PutKit` piece `X` (the handler's
context at the head, the cell `X.t`): from the own test (`own1`), the first own range through its
page's slot (`pgO`) to `cellO`, the second through `pgA` and its slot (`pg2`) to `cell`, any other
cell through `Segment::over` (`ovC`, back at `overR`) to `cell`, the page table's bound a stop entry
(`own_run`); then the cell's state (`GetKit`): kept, given up, or the event `Unwritten(t)` (`ev`),
its `Vec` with room (`evR`, through `grow_one<Event>` back at `gret` if full), its slot (`evS`), the
event pushed. `obs_done`: from the own test, the observe done at `obs` (`ObsKit.obs_run`), or a
stop entry.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Log2Ceil.Body

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH wordAt_lt)
open ProverX64V3Clmul.Execute.SegWalk.PutKit (PCtx Gh PF PPb PCb AtP LPre Flag pg_leaf
  pgCell_leaf pgCell_leafA over_leafE cell_move frame_leaf own_evals offT_eval idxT_eval
  own_lt at2_withP lookup_none flag_eval)
open ProverX64V3Clmul.Execute.SegWalk.GetKit (sl OD OE OG OV keep_leaf abandon_leaf event_leaf
  room_leaf grow_leaf gret_leaf evSlot_leaf push_leaf so_keep so_abandon evNext_of)
open ProverX64V3Clmul.Execute.SegWalk.Arith.Put (own_false own_true1 own_true2 load_word)
open ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Get (st0_eval st1_eval st1b_eval)
open ProverAsm.Model.Segments (inRange)
open LeanVM.Prover

@[expose] public section

/-- The piece's frame ranges: an iteration's writes. -/
abbrev fr : List (Nat × Nat) := iterRs

/-- **After the second own range's test** (`pgA`, `ovC`): the not-own flag (ghost 34), the cell
own (`pgA`) or not (`ovC`). -/
def PFl [Kraken.Labels] (X : PCtx) (own : Bool) (g : Nat → BitVec 64) (m : MachineData) : Prop :=
  PF X fr X.d.s (fun _ ↦ True) g m ∧ Flag X g ∧ X.d.s.own X.t = own

/-- **At the slot's cell** (`cellO` or `cell`): `PutKit.PCb` over the entry's machine; at `cellO`
(the first own range's path) the cell own. -/
def PC [Kraken.Labels] (X : PCtx) (C : Cut2) (g : Nat → BitVec 64) (m : MachineData) : Prop :=
  PCb X fr X.d.s g m ∧ (C.i = 1270 → X.d.s.own X.t = true)

end

public section

theorem fr_ok : ∀ q ∈ fr, 0 < q.2 ∧ q.1 + q.2 ≤ 2800 := by decide +kernel

theorem limT_ok : ∀ q ∈ limT, q.1 = 0 ∧ 8 ≤ q.2.1 ∧ q.2.2 ≤ 2808 ∧
    (q.2.1 - 8, q.2.2 - q.2.1) ∈ fr := by decide +kernel

theorem limL2_ok : ∀ q ∈ limL2, q.1 = 0 ∧ 8 ≤ q.2.1 ∧ q.2.2 ≤ 2808 ∧
    (q.2.1 - 8, q.2.2 - q.2.1) ∈ fr := by decide +kernel

theorem limEv_ok : ∀ q ∈ limEv, q.1 = 0 ∧ 8 ≤ q.2.1 ∧ q.2.2 ≤ 2808 ∧
    (q.2.1 - 8, q.2.2 - q.2.1) ∈ fr := by decide +kernel

theorem cell_dirty : ∀ x ∈ cell.dirty, x ∈ dirtyRs ∨ (x.1 = 2 ∧ x.2.2 ≤ 32) := by decide +kernel

theorem cellO_dirty : ∀ x ∈ cellO.dirty, x ∈ dirtyRs ∨ (x.1 = 2 ∧ x.2.2 ≤ 32) := by
  decide +kernel

/-- The new ghosts from the cell keep the kit's. -/
theorem σW_none : ∀ j, PutKit.KeptG j → σW.lookup j = none :=
  lookup_none (ks := [24, 25, 26]) rfl (by decide)

variable [Host] {ρ : RunCfg} {k : Nat} {X : PCtx}

/-- **The second range's slot to its cell.** -/
theorem pg2_cell (hp : On ρ k X.d) (H : LPre X fr []) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.d.m0 8 (Out X.d) NoH pg2 (PPb X fr X.d.s) g st) :
    Eventually ρ.tr (AtP k X cell (PCb X fr X.d.s)) st :=
  hp.walk hA (run_cut hp hA.p) wPg2 ⟨trivial, trivial⟩ ⟨fun _ hl ↦ .done _
    (pgCell_leaf H (A := pg2) (B := cell) ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ rfl rfl hA rfl
      ok_pg2Cell.1 ok_pg2Cell.2.1 (by rw [ok_pg2Cell.2.2]; rfl) hl.1 hl.2.2), trivial⟩

/-- **Back from `Segment::over` to the cell.** -/
theorem overR_cell (hp : On ρ k X.d) (H : LPre X fr []) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k X.d.m0 8 (Out X.d) NoH overR (PCb X fr X.d.s) g st) :
    Eventually ρ.tr (AtP k X cell (PCb X fr X.d.s)) st :=
  hp.walk hA (run_cut hp hA.p) wOverR ⟨trivial, trivial⟩ ⟨fun _ hl ↦ .done _
    (cell_move H (A := overR) (B := cell) ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ rfl hA rfl
      ok_overRCell.1 ok_overRCell.2 hl.1 hl.2.2), trivial⟩

/-- **The first range's slot to its cell**, the cell addressed through the page's pointer (ghost
48) and its offset (ghost 36). -/
theorem pgO_cellO (hp : On ρ k X.d) (H : LPre X fr []) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k X.d.m0 8 (Out X.d) NoH pgO (PPb X fr X.d.s) g st) :
    Eventually ρ.tr (AtP k X cellO (PCb X fr X.d.s)) st := by
  obtain ⟨hg, -, -, -, -, -, -, -, -, h36, -, -⟩ := hA.p
  refine hp.walk hA (run_cut hp hA.p) wPgO ⟨trivial, trivial⟩ ⟨fun _ hl ↦ .done _
    (pgCell_leafA H (A := pgO) (B := cellO) ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ rfl hA rfl
      ok_pgOCellO.1 ok_pgOCellO.2.1 rfl hl.1 hl.2.2 fun q hq ↦ ?_), trivial⟩
  rw [ok_pgOCellO.2.2, List.mem_singleton] at hq
  subst hq
  refine ⟨rfl, rfl, ?_⟩
  show BinOp.apply .add .W64 _ (offT.eval (pgO.envAt k g st.data)) = BinOp.apply .add .W64 _ (g 36)
  rw [offT_eval hg.t (by have := H.tlt; omega), h36]
  rfl

/-- **An own cell of the second range**: its page's slot, then its cell; or a stop entry (the
page table's bound). -/
theorem pgA_cell (hp : On ρ k X.d) (H : LPre X fr []) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k X.d.m0 8 (Out X.d) NoH pgA (PFl X true) g st) :
    Eventually ρ.tr (fun st' ↦ AtP k X cell (PCb X fr X.d.s) st' ∨ ρ.Stp st') st := by
  obtain ⟨⟨hg, -, -⟩, hfl, hown⟩ := hA.p
  have hA' := at2_withP (P' := PF X fr X.d.s fun _ ↦ True) hA hA.p.1
  have hc : X.t < 2 ^ 28 := H.tlt
  have h33 : (pgA.envAt k g st.data).vars 33 = BitVec.ofNat 64 X.t := hg.t
  obtain ⟨-, -, -, eI⟩ := own_evals H (env := pgA.envAt k g st.data) hg (.reg .rbp) (.reg .rax)
  refine hp.walk hA (run_cut hp hA.p) wPgA ⟨trivial, trivial, trivial⟩ ⟨?_, ?_, trivial⟩ <;>
    intro st' ⟨hm, hcd, hpc⟩ <;>
    simp only [CondsOk, AllOf, eI, decide_eq_true_eq, decide_eq_false_iff_not, not_not,
      and_true] at hcd
  · exact absurd (ownPaged_page_lt H.toHFrame.ownPaged hown) (by simp only [pageCells]; omega)
  · obtain ⟨_, hB⟩ := pg_leaf H (A := pgA) (B := pg2) ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ rfl rfl hA'
      rfl (a34 := .var 34) (a36 := rg wPgA.S1 .rax) (a37 := rg wPgA.S1 .rcx) ok_pgAPg2.1
      ok_pgAPg2.2.1 (by rw [ok_pgAPg2.2.2.1]; exact offT_eval h33 (by omega))
      (by rw [ok_pgAPg2.2.2.2]; exact idxT_eval h33 (by omega))
      (by show (g 34).setWidth 8 = 0#8; rw [hfl, hown]; rfl) hown hcd hm hpc
    exact (pg2_cell hp H hB).monoR fun _ h ↦ .inl h

/-- **A cell not own**: `Segment::over`, then its cell; or a stop entry in `over`. -/
theorem ovC_cell (hp : On ρ k X.d) (hO : OverE ρ X.d.rt X.d.S) (H : LPre X fr [])
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.d.m0 8 (Out X.d) NoH ovC (PFl X false) g st) :
    Eventually ρ.tr (fun st' ↦ AtP k X cell (PCb X fr X.d.s) st' ∨ ρ.Stp st') st := by
  obtain ⟨⟨hg, -, -⟩, hfl, hown⟩ := hA.p
  have hA' := at2_withP (P' := PF X fr X.d.s fun _ ↦ True) hA hA.p.1
  obtain ⟨hok, hlim, hcov, hrsp, hrdi, hrsi⟩ := ok_ovC
  refine hp.walk hA (run_cut hp hA.p) wOvC ⟨rfl, trivial⟩ ⟨fun st1 hl ↦ ?_, trivial⟩
  obtain ⟨hm, -, hpc⟩ := hl
  refine (over_leafE hp.full hp.hin hO H (A := ovC) (B := overR) ⟨rfl, rfl, rfl⟩ rfl ⟨rfl, rfl, rfl⟩ rfl rfl hA'
    rfl (.refl _) hown hok hlim hcov hrsp hrdi hrsi hg.t
    (by show (g 34).setWidth 8 = 1#8; rw [hfl, hown]; rfl) hm hpc).bindR fun st2 h ↦ ?_
  rcases h with ⟨_, hB⟩ | h
  · exact (overR_cell hp H hB).monoR fun _ h ↦ .inl h
  · exact .done _ (.inr h)

/-- **The own test**: from `own1`, the slot's cell at `cellO` (the first own range) or `cell` (the
second, or any other cell through `Segment::over`), or a stop entry in
`over`; a page past the table is dead (`ownPaged_page_lt`). -/
theorem own_run (hp : On ρ k X.d) (hO : OverE ρ X.d.rt X.d.S) (H : LPre X fr [])
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.d.m0 8 (Out X.d) NoH own1 (PF X fr X.d.s fun _ ↦ True) g st) :
    Eventually ρ.tr (fun st' ↦
      (∃ C ∈ [cellO, cell], AtP k X C (PC X C) st') ∨ ρ.Stp st') st := by
  have hg : Gh X g := hA.p.1
  have hc : X.t < 2 ^ 28 := H.tlt
  obtain ⟨-, -, ho2, ho3⟩ := own_lt H.toHFrame
  have h33 : (own1.envAt k g st.data).vars 33 = BitVec.ofNat 64 X.t := hg.t
  obtain ⟨eA, eB, -, eI⟩ := own_evals H (env := own1.envAt k g st.data) hg (.reg .rbp) (.reg .rax)
  have fl := ObsKit.flag2_low (env := own1.envAt k g st.data) (.reg .r12) (.reg .rax) h33 hg.own2 hg.own3
    (by omega) ho2 ho3
  have eF : (SBool.cmp .eq .W8 flagE (.lit 1)).not.eval (own1.envAt k g st.data) =
      (decide (X.d.s.seg.own.2.1 ≤ X.t) && decide (X.t < X.d.s.seg.own.2.2)) := by
    show (!(SBool.cmp .eq .W8 flagE (.lit 1)).eval _) = _
    rw [ObsKit.eq1_eval fl, Bool.not_not]
  have hg' : Gh X (gOf σF (own1.envAt k g st.data)) := hg.over H.ex (lookup_none (ks := [34]) rfl (by decide))
  have hF : (gOf σF (own1.envAt k g st.data) 34).setWidth 8 =
      if decide (X.d.s.seg.own.2.1 ≤ X.t) && decide (X.t < X.d.s.seg.own.2.2) then 0#8 else 1#8 :=
    fl
  have toCell : ∀ st', AtP k X cell (PCb X fr X.d.s) st' ∨ ρ.Stp st' →
      (∃ C ∈ [cellO, cell], AtP k X C (PC X C) st') ∨ ρ.Stp st' := fun _ h ↦ h.imp
    (fun ⟨g', h⟩ ↦ ⟨cell, by simp, g', at2_withP h ⟨h.p, fun h ↦ absurd h (by decide)⟩⟩) id
  -- not in the first own range: the second's test decides.
  have second : ∀ st', Match (own1.envAt k g st.data) wOwn1.S0 st'.data →
      (X.t < X.d.s.seg.own.1.1 ∨ X.d.s.seg.own.1.2 ≤ X.t) →
      (st'.pc = Host.addrOf (k + 1290) ∧ (X.d.s.seg.own.2.1 ≤ X.t ∧ X.t < X.d.s.seg.own.2.2) ∨
        st'.pc = Host.addrOf (k + 1286) ∧ ¬ (X.d.s.seg.own.2.1 ≤ X.t ∧ X.t < X.d.s.seg.own.2.2)) →
      Eventually ρ.tr (fun st' ↦
        (∃ C ∈ [cellO, cell], AtP k X C (PC X C) st') ∨ ρ.Stp st') st' := by
    intro st' hm h1 h2
    rcases h2 with ⟨hpc, h2⟩ | ⟨hpc, h2⟩
    · have hown : X.d.s.own X.t = true := own_true2 h2
      have hB := frame_leaf H (A := own1) (B := pgA) (restA := []) rfl rfl hA
        (P' := PFl X true) id rfl (σ := σF) (lim := limT) (p := 2) ok_own1PgA.1 ok_own1PgA.2
        limT_ok hg' hm hpc (fresh2_none (by decide)) (fun q hq ↦ by cases hq)
        (fun q hq ↦ by cases hq) fun hP ↦ ⟨hP, by
          show _ = _; rw [hF, hown]; simp [h2.1, h2.2], hown⟩
      exact (pgA_cell hp H hB).monoR toCell
    · have hown : X.d.s.own X.t = false := own_false h1 h2
      have hB := frame_leaf H (A := own1) (B := ovC) (restA := []) rfl rfl hA
        (P' := PFl X false) id rfl (σ := σF) (lim := limT) (p := 2) ok_own1OvC.1 ok_own1OvC.2
        limT_ok hg' hm hpc (fresh2_none (by decide)) (fun q hq ↦ by cases hq)
        (fun q hq ↦ by cases hq) fun hP ↦ ⟨hP, by
          show _ = _; rw [hF, hown]
          have : (decide (X.d.s.seg.own.2.1 ≤ X.t) && decide (X.t < X.d.s.seg.own.2.2)) = false := by
            simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
          rw [this], hown⟩
      exact (ovC_cell hp hO H hB).monoR toCell
  refine hp.walk hA (run_cut hp hA.p) wOwn1 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
    ⟨?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;> intro st' ⟨hm, hcd, hpc⟩ <;>
    simp only [CondsOk, AllOf, eA, eB, eF, eI, Bool.and_eq_true, Bool.and_eq_false_iff,
      decide_eq_true_eq, decide_eq_false_iff_not, not_not, and_true] at hcd
  · exact second st' hm (.inl hcd.2) (.inl ⟨hpc, hcd.1⟩)
  · exact second st' hm (.inl hcd.2) (.inr ⟨hpc, by omega⟩)
  · exact second st' hm (.inr hcd.2.1) (.inl ⟨hpc, hcd.1⟩)
  · exact second st' hm (.inr hcd.2.1) (.inr ⟨hpc, by omega⟩)
  · exact absurd (ownPaged_page_lt H.toHFrame.ownPaged
      (own_true1 (t := X.t) ⟨by omega, by omega⟩))
      (by simp only [pageCells]; omega)
  · obtain ⟨_, hB⟩ := pg_leaf H (A := own1) (B := pgO) ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ rfl rfl hA
      rfl (a34 := .lit 0) (a36 := offT) (a37 := rg wOwn1.S2 .rax) ok_own1PgO.1 ok_own1PgO.2.1
      (offT_eval h33 (by omega)) (by rw [ok_own1PgO.2.2]; exact idxT_eval h33 (by omega)) rfl
      (own_true1 ⟨by omega, by omega⟩) (by omega) hm hpc
    exact (pgO_cellO hp H hB).monoR fun _ ⟨g', h⟩ ↦
      .inl ⟨cellO, List.mem_cons_self, g', at2_withP h ⟨h.p, fun _ ↦
        own_true1 ⟨by omega, by omega⟩⟩⟩

/-- **The state byte** at a cut over the slot's cell. -/
theorem state_load {C : Cut2} (hrs : C.rs = PutKit.rs ++ [(22, 32)])
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.d.m0 8 (Out X.d) NoH C (PCb X fr X.d.s) g st) :
    (Sym.load 2 28 1).eval (C.envAt k g st.data) =
      BitVec.ofNat 64 (stateCode (sl X).1.state) := by
  obtain ⟨hg, -, -, -, -, -, hcell, -, -⟩ := hA.p
  have hb2 : (C.envAt k g st.data).base 2 = g 22 :=
    Env.base_eq (by rw [PutKit.regions_eq (k := k) (B := C) hrs hg]; rfl)
  exact load_word hb2 hcell.state

/-- **From the first own range's cell**: linked, given up; else kept. -/
theorem cellO_next (hp : On ρ k X.d) (H : LPre X fr []) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k X.d.m0 8 (Out X.d) NoH cellO (PC X cellO) g st) :
    Eventually ρ.tr (AtP k X obs (OD X fr)) st := by
  have hA' := at2_withP (P' := PCb X fr X.d.s) hA hA.p.1
  have hown : X.d.s.own X.t = true := hA.p.2 rfl
  have hx := state_load (C := cellO) rfl hA'
  refine hp.walk hA (run_cut hp hA.p) wCellO ⟨trivial, trivial, trivial⟩ ⟨?_, ?_, trivial⟩ <;>
    intro st' ⟨hm, hcd, hpc⟩ <;>
    simp only [CondsOk, AllOf, SBool.eval, Bool.not_eq_true', Bool.not_eq_false', and_true] at hcd <;>
    rw [show CmpOp.apply .eq .W8 ((Sym.load 2 28 1).eval (cellO.envAt k g st.data))
      ((Sym.lit 1).eval (cellO.envAt k g st.data)) = decide ((sl X).1.state = .linked) from
      st1b_eval hx] at hcd <;>
    simp only [decide_eq_true_eq, decide_eq_false_iff_not] at hcd
  · have hk : (sl X).1.state = .written ∨ ((sl X).1.state = .unwritten ∧ X.d.s.own X.t = true) := by
      cases h : (sl X).1.state
      · exact .inr ⟨rfl, hown⟩
      · exact absurd h hcd
      · exact .inl rfl
    exact .done _ (keep_leaf H (A := cellO) (B := obs) ⟨rfl, rfl, rfl⟩ rfl cellO_dirty
      ⟨rfl, rfl, rfl⟩ rfl hA' (so_keep hk) σW_none ⟨rfl, rfl, rfl⟩ ok_cellOKeep.1 ok_cellOKeep.2
      (fun _ h ↦ by cases h) hm hpc)
  · obtain ⟨hok, hcov, hw⟩ := ok_cellOAb
    exact .done _ (abandon_leaf H (A := cellO) (B := obs) ⟨rfl, rfl, rfl⟩ rfl cellO_dirty
      ⟨rfl, rfl, rfl⟩ rfl hA' (so_abandon hcd (.inl hown)) σW_none ⟨rfl, rfl, rfl⟩ hok hcov
      (fun _ h ↦ by cases h) hw hm hpc)

/-- **From the slot's cell**: kept, given up, or an event `Unwritten(t)` (`ev`). -/
theorem cell_next (hp : On ρ k X.d) (H : LPre X fr []) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k X.d.m0 8 (Out X.d) NoH cell (PC X cell) g st) :
    Eventually ρ.tr (fun st' ↦
      AtP k X obs (OD X fr) st' ∨ AtP k X ev (OE X fr) st') st := by
  have hA' := at2_withP (P' := PCb X fr X.d.s) hA hA.p.1
  obtain ⟨hg, -, σ2, h2, tb2, hs, -, -, hflag⟩ := hA'.p
  have hx := state_load (C := cell) rfl hA'
  have hb1 : (cell.envAt k g st.data).base 1 = X.d.sa :=
    Env.base_eq (by rw [PutKit.regions_eq (k := k) (B := cell) (rest := [(22, 32)]) rfl hg]; rfl)
  have hnx : (X.d.s.slot X.t).2.seg.next = X.d.s.seg.next := ObsKit.sl_next (X := X)
  have hS := hs.held.full.seg.next
  rw [hnx] at hS
  have hc : X.t < 2 ^ 28 := H.tlt
  have hn1 := wordAt_lt hS.1
  have hn2 := wordAt_lt hS.2
  have eN1 := ObsKit.belowL_eval (env := cell.envAt k g st.data) (L := .load 1 240 4) hg.t
    (load_word hb1 hS.1) (by omega) (by simpa using hn1)
  have eN2 := ObsKit.atLeastL_eval (env := cell.envAt k g st.data) (L := .load 1 244 4) hg.t
    (load_word hb1 hS.2) (by omega) (by simpa using hn2)
  have eN2' : (SBool.cmp .ult .W32 (.var 33) (.load 1 244 4)).eval (cell.envAt k g st.data) =
      decide (X.t < X.d.s.seg.next.2) := by
    have h := eN2
    revert h
    show (!(SBool.cmp .ult .W32 (.var 33) (.load 1 244 4)).eval _) = _ → _
    cases (SBool.cmp .ult .W32 (.var 33) (.load 1 244 4)).eval (cell.envAt k g st.data) <;>
      simp only [Bool.not_false, Bool.not_true, true_eq_decide_iff, false_eq_decide_iff, not_le,
        not_lt] <;> intro h <;> omega
  have hown := flag_eval (env := cell.envAt k g st.data) hflag
  refine hp.walk hA (run_cut hp hA.p) wCell ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;> intro st' ⟨hm, hcd, hpc⟩ <;>
    simp only [CondsOk, AllOf, st0_eval hx, st1_eval hx, hown, eN1, eN2', Bool.not_eq_true',
      Bool.not_eq_false', decide_eq_true_eq, decide_eq_false_iff_not, and_true] at hcd
  · -- unwritten, own: kept
    exact .done _ (.inl (keep_leaf H (A := cell) (B := obs) ⟨rfl, rfl, rfl⟩ rfl cell_dirty
      ⟨rfl, rfl, rfl⟩ rfl hA' (so_keep (.inr ⟨hcd.2, hcd.1⟩)) σW_none ⟨rfl, rfl, rfl⟩
      ok_cellKeep.1 ok_cellKeep.2.2 limL2_ok hm hpc))
  · -- unwritten, not own: an event
    exact .done _ (.inr (event_leaf H (A := cell) (B := ev) ⟨rfl, rfl, rfl⟩ rfl cell_dirty
      ⟨rfl, rfl, rfl⟩ rfl hA' (evNext_of hcd.1 (.inl hcd.2)) σW_none ⟨rfl, rfl, rfl⟩
      ok_cellEv.1 ok_cellEv.2.2.2 limEv_ok hm hpc))
  · -- written: kept
    have hw : (sl X).1.state = .written := by
      cases h : (sl X).1.state <;> simp_all
    exact .done _ (.inl (keep_leaf H (A := cell) (B := obs) ⟨rfl, rfl, rfl⟩ rfl cell_dirty
      ⟨rfl, rfl, rfl⟩ rfl hA' (so_keep (.inl hw)) σW_none ⟨rfl, rfl, rfl⟩ ok_cellKeep.2.1
      ok_cellKeep.2.2 limL2_ok hm hpc))
  · -- linked, own: given up
    obtain ⟨hok, -, hcov, hw, -⟩ := ok_cellAb
    exact .done _ (.inl (abandon_leaf H (A := cell) (B := obs) ⟨rfl, rfl, rfl⟩ rfl cell_dirty
      ⟨rfl, rfl, rfl⟩ rfl hA' (so_abandon hcd.2.1 (.inl hcd.1)) σW_none ⟨rfl, rfl, rfl⟩ hok
      hcov limL2_ok hw hm hpc))
  · -- linked, not own, below the next segment's first frame: an event
    have hr : inRange X.d.s.seg.next X.t = false :=
      Bool.eq_false_iff.2 fun h ↦ by simp [inRange] at h; omega
    exact .done _ (.inr (event_leaf H (A := cell) (B := ev) ⟨rfl, rfl, rfl⟩ rfl cell_dirty
      ⟨rfl, rfl, rfl⟩ rfl hA' (evNext_of hcd.2.1 (.inr ⟨hcd.2.2.1, hr⟩)) σW_none ⟨rfl, rfl, rfl⟩
      ok_cellEv.2.1 ok_cellEv.2.2.2 limEv_ok hm hpc))
  · -- linked, not own, in the next segment's first frame: given up
    obtain ⟨-, hok, hcov, -, hw⟩ := ok_cellAb
    have hr : inRange X.d.s.seg.next X.t = true := by
      simp [inRange]; omega
    exact .done _ (.inl (abandon_leaf H (A := cell) (B := obs) ⟨rfl, rfl, rfl⟩ rfl cell_dirty
      ⟨rfl, rfl, rfl⟩ rfl hA' (so_abandon hcd.2.2.2.1 (.inr ⟨hcd.2.2.1, hr⟩)) σW_none
      ⟨rfl, rfl, rfl⟩ hok hcov limL2_ok hw hm hpc))
  · -- linked, not own, at or past its end: an event
    have hr : inRange X.d.s.seg.next X.t = false :=
      Bool.eq_false_iff.2 fun h ↦ by simp [inRange] at h; omega
    exact .done _ (.inr (event_leaf H (A := cell) (B := ev) ⟨rfl, rfl, rfl⟩ rfl cell_dirty
      ⟨rfl, rfl, rfl⟩ rfl hA' (evNext_of hcd.2.2.1 (.inr ⟨hcd.2.2.2.1, hr⟩)) σW_none
      ⟨rfl, rfl, rfl⟩ ok_cellEv.2.2.1 ok_cellEv.2.2.2 limEv_ok hm hpc))

/-- **The event's `Vec`**: room, or `grow_one<Event>` and back at `gret`, at `evR`. -/
theorem ev_next (hp : On ρ k X.d) (hG : GrowOneE ρ ProverAsm.Statement.RawVec.eventGrowOneSym 32 8 X.d.rt X.d.S)
    (H : LPre X fr []) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.d.m0 8 (Out X.d) NoH ev (OE X fr) g st) :
    Eventually ρ.tr (fun st' ↦ AtP k X evR (OG X fr) st' ∨ ρ.Stp st') st := by
  refine hp.walk hA (run_cut hp hA.p) wEv ⟨trivial, rfl, trivial⟩ ⟨fun st' hl ↦ ?_, fun st' hl ↦ ?_, trivial⟩
  · obtain ⟨hm, hcd, hpc⟩ := hl
    have hroom : CmpOp.apply .eq .W64 ((Sym.load 1 16 8).eval (ev.envAt k g st.data))
        ((Sym.load 1 0 8).eval (ev.envAt k g st.data)) = false := by
      have := hcd.1
      revert this
      show (!(CmpOp.apply .eq .W64 _ _)) = true → _
      cases CmpOp.apply .eq .W64 _ _ <;> simp
    exact .done _ (.inl (room_leaf H (A := ev) (B := evR) ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ rfl hA
      rfl ok_evRoom.1 ok_evRoom.2 hm hroom hpc))
  · obtain ⟨hm, hcd, hpc⟩ := hl
    obtain ⟨hok, hlim, hcov, hrsp, hrdi⟩ := ok_evGrow
    refine (grow_leaf hp.full hp.hin hG H (A := ev) (B := gret) ⟨rfl, rfl, rfl⟩ rfl ⟨rfl, rfl, rfl⟩ rfl hA rfl
      hok hlim hcov hrsp hrdi hm (PutKit.full_of hcd.1) hpc).bindR fun st2 h ↦ ?_
    rcases h with ⟨_, hB⟩ | h
    · exact hp.walk hB (run_cut hp hB.p) wGret ⟨trivial, trivial⟩ ⟨fun _ hl ↦ .done _ (.inl
        (gret_leaf H (A := gret) (B := evR) ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ rfl hB ok_gret.1
          ok_gret.2 hl.1 hl.2.2)), trivial⟩
    · exact .done _ (.inr h)

/-- **The event's slot**, at `evS`. -/
theorem evR_next (hp : On ρ k X.d) (H : LPre X fr []) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k X.d.m0 8 (Out X.d) NoH evR (OG X fr) g st) :
    Eventually ρ.tr (AtP k X evS (OV X fr)) st :=
  hp.walk hA (run_cut hp hA.p) wEvR ⟨trivial, trivial⟩ ⟨fun _ hl ↦ .done _
    (evSlot_leaf H (A := evR) (B := evS) ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ rfl rfl hA rfl rfl
      ok_evSlot.1 ok_evSlot.2 hl.1 hl.2.2), trivial⟩

/-- **`Unwritten(t)` pushed**: the observe done at `obs`. -/
theorem evS_next (hp : On ρ k X.d) (H : LPre X fr []) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k X.d.m0 8 (Out X.d) NoH evS (OV X fr) g st) :
    Eventually ρ.tr (AtP k X obs (OD X fr)) st := by
  obtain ⟨hok, hcov, p0, p1, p2⟩ := ok_evPush
  exact hp.walk hA (run_cut hp hA.p) wEvS ⟨trivial, trivial⟩ ⟨fun _ hl ↦ .done _
    (push_leaf H (A := evS) ⟨rfl, rfl, rfl⟩ rfl ⟨rfl, rfl, rfl⟩ rfl hA hok hcov p0 p1 p2 hl.1
      hl.2.2), trivial⟩

/-- **The observe**: from the own test, the observe done at `obs`, or a stop entry. -/
theorem obs_done (hp : On ρ k X.d) (hO : OverE ρ X.d.rt X.d.S)
    (hG : GrowOneE ρ ProverAsm.Statement.RawVec.eventGrowOneSym 32 8 X.d.rt X.d.S)
    (H : LPre X fr []) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.d.m0 8 (Out X.d) NoH own1 (PF X fr X.d.s fun _ ↦ True) g st) :
    Eventually ρ.tr (fun st' ↦ AtP k X obs (OD X fr) st' ∨ ρ.Stp st') st :=
  ObsKit.obs_run (own_run hp hO H hA)
    (fun C hC _ ⟨_, h⟩ ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
      rcases hC with rfl | rfl
      · exact (cellO_next hp H h).monoR fun _ h ↦ .inl h
      · exact cell_next hp H h)
    (fun _ ⟨_, h⟩ ↦ ev_next hp hG H h) (fun _ ⟨_, h⟩ ↦ evR_next hp H h)
    (fun _ ⟨_, h⟩ ↦ evS_next hp H h)

end

end ProverX64V3Clmul.Execute.SegWalk.Log2Ceil.Body
