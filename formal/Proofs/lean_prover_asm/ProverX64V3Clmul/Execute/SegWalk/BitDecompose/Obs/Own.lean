module

public import ProverX64V3Clmul.Execute.SegWalk.HintRun
public import ProverX64V3Clmul.Execute.SegWalk.BitDecompose.Obs.Entry
public import ProverX64V3Clmul.Execute.SegWalk.ObsKit.Observe
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Get.Arith

/-!
# `walk::<Segment>`'s `BitDecompose` handler (x86-64), to the loop: the observe

From the own test (`own1`, the entry's machine) to the slot's cell over the entry's machine
(`PutKit.PCb`): a cell of the first own range through its page's slot (`pgO`) to `cellO`; of the
second through its slot (`pg2`) to `cell`; any other through `Segment::over` (`overR`) to `cell`
(`own_run`). From the slot's cell the cell's state decides (`GetKit`): kept, given up, or an event
`Unwritten(t)` (`ev`), its `Vec` with room (`evR`, through `grow_one<Event>` if full), its slot
(`evS`), the event pushed. `obs_done`: from the own test, the observe done at `obs`
(`ObsKit.obs_run`), or a stop entry.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.BitDecompose.Obs

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH wordAt_lt)
open ProverX64V3Clmul.Execute.SegWalk.PutKit (PCtx Gh PF PPb PCb AtP LPre pg_leaf pgCell_leaf
  pgCell_leafA over_leaf cell_move own_evals offT_eval idxT_eval own_lt at2_withP
  lookup_none flag_eval)
open ProverX64V3Clmul.Execute.SegWalk.GetKit (sl OD OE OG OV keep_leaf abandon_leaf event_leaf
  room_leaf grow_leaf evSlot_leaf push_leaf so_keep so_abandon evNext_of)
open ProverX64V3Clmul.Execute.SegWalk.Arith.Put (own_false own_true1 own_true2 load_word)
open ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Get (st0_eval st1_eval st1b_eval)
open ProverAsm.Model.Segments (inRange)
open ProverAsm.Model.Execute (CellState)
open LeanVM.Prover (Exec.BitsDest)

@[expose] public section

/-- **At the slot's cell** (`cellO` or `cell`): `PutKit.PCb` over the entry's machine; at `cellO`
(the first own range's path) the cell own. -/
def PC [Kraken.Labels] (c : HCtx) (value : Nat) (bits : Exec.BitsDest) (nbits : Nat) (C : Cut2)
    (g : Nat → BitVec 64) (m : MachineData) : Prop :=
  PCb (X c value bits nbits) fwRs c.s g m ∧ (C.i = cellO.i → c.s.own (c.fp + value) = true)

end

public section

theorem cell_dirty : ∀ x ∈ cell.dirty, x ∈ dirtyRs ∨ (x.1 = 2 ∧ x.2.2 ≤ 32) := by decide +kernel

theorem cellO_dirty : ∀ x ∈ cellO.dirty, x ∈ dirtyRs ∨ (x.1 = 2 ∧ x.2.2 ≤ 32) := by
  decide +kernel

/-- The first range's own cell's address, `cellOSym` simplified. -/
theorem cellO_aliases : cellO.aliases = [(.bin .add .W64 (.var 48) (.var 36), 2, 0)] := by
  decide +kernel

/-- The observe's frame writes are the handler's. -/
theorem limW_fw : ∀ x ∈ limW, x.1 = 0 ∧ 8 ≤ x.2.1 ∧ x.2.2 ≤ 2808 ∧
    (x.2.1 - 8, x.2.2 - x.2.1) ∈ fwRs := by decide +kernel

/-- The new ghosts from the cell keep the kit's. -/
theorem σWo_none : ∀ j, PutKit.KeptG j → σWo.lookup j = none :=
  lookup_none (ks := [24, 25, 26]) rfl (by decide)

variable [Host] {ρ : RunCfg} {k : Nat} {c : HCtx} {value nbits : Nat} {bits : Exec.BitsDest}

/-! ## The own test -/

/-- **The second range's slot to its cell.** -/
theorem pg2_cell (hp : On ρ k c) (H : LPre (X c value bits nbits) fwRs [56])
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 8 (Out c) NoH pg2 (PPb (X c value bits nbits) fwRs c.s) g st) :
    Eventually ρ.tr (AtP k (X c value bits nbits) cell
      (PCb (X c value bits nbits) fwRs c.s)) st :=
  hp.walk hA (run_cut hp hA.p) wPg2 ⟨trivial, trivial⟩ ⟨fun _ hl ↦ .done _
    (pgCell_leaf H (A := pg2) (B := cell) ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ rfl rfl hA rfl
      ok_P2C.1 ok_P2C.2 rfl hl.1 hl.2.2), trivial⟩

/-- **Back from `Segment::over` to the cell.** -/
theorem overR_cell (hp : On ρ k c) (H : LPre (X c value bits nbits) fwRs [56])
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 8 (Out c) NoH overR (PCb (X c value bits nbits) fwRs c.s) g st) :
    Eventually ρ.tr (AtP k (X c value bits nbits) cell
      (PCb (X c value bits nbits) fwRs c.s)) st :=
  hp.walk hA (run_cut hp hA.p) wOverR ⟨trivial, trivial⟩ ⟨fun _ hl ↦ .done _
    (cell_move H (A := overR) (B := cell) ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ rfl hA rfl
      ok_RC.1 ok_RC.2 hl.1 hl.2.2), trivial⟩

/-- **The first range's slot to its cell**, the cell addressed through the page's pointer (ghost
48) and its offset (ghost 36). -/
theorem pgO_cellO (hp : On ρ k c) (H : LPre (X c value bits nbits) fwRs [56])
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 8 (Out c) NoH pgO (PPb (X c value bits nbits) fwRs c.s) g st) :
    Eventually ρ.tr (AtP k (X c value bits nbits) cellO
      (PCb (X c value bits nbits) fwRs c.s)) st := by
  obtain ⟨hg, -, -, -, -, -, -, -, -, h36, -, -⟩ := hA.p
  refine hp.walk hA (run_cut hp hA.p) wPgO ⟨trivial, trivial⟩ ⟨fun _ hl ↦ .done _
    (pgCell_leafA H (A := pgO) (B := cellO) ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ rfl hA rfl
      ok_PC.1 ok_PC.2 rfl hl.1 hl.2.2 fun q hq ↦ ?_), trivial⟩
  rw [cellO_aliases, List.mem_singleton] at hq
  subst hq
  refine ⟨rfl, rfl, ?_⟩
  show BinOp.apply .add .W64 _ (offO.eval (pgO.envAt k g st.data)) = BinOp.apply .add .W64 _ (g 36)
  rw [offT_eval hg.t (by have := H.tlt; omega), h36]
  rfl

/-- **The own test**: from `own1`, the slot's cell at `cellO` (the first own range) or `cell` (the
second, or any other cell through `Segment::over`), or a stop entry in
`over`; a page past the table is dead (`ownPaged_page_lt`). -/
theorem own_run (hp : On ρ k c) (hO : OverE ρ c.rt c.S)
    (H : LPre (X c value bits nbits) fwRs [56]) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 8 (Out c) NoH own1 (PF (X c value bits nbits) fwRs c.s fun _ ↦ True) g st) :
    Eventually ρ.tr (fun st' ↦
      (∃ C ∈ [cellO, cell], AtP k (X c value bits nbits) C (PC c value bits nbits C) st') ∨
      ρ.Stp st') st := by
  have hg : Gh (X c value bits nbits) g := hA.p.1
  have hc : (X c value bits nbits).t < 2 ^ 28 := H.tlt
  obtain ⟨-, -, ho2, ho3⟩ := own_lt H.toHFrame
  obtain ⟨-, -, -, -, -, -, -⟩ := ok_O_regs
  have h33 : (own1.envAt k g st.data).vars 33 = BitVec.ofNat 64 (X c value bits nbits).t := hg.t
  obtain ⟨eA, eB, -, eI⟩ := own_evals H (env := own1.envAt k g st.data) hg (.reg .rbp) (.reg .rax)
  have fl := ObsKit.flag2_low (env := own1.envAt k g st.data) (.reg .rbp) (.reg .rax) h33 hg.own2
    hg.own3 (by omega) ho2 ho3
  have eF : (SBool.cmp .eq .W8 flagO (.lit 1)).not.eval (own1.envAt k g st.data) =
      (decide ((X c value bits nbits).d.s.seg.own.2.1 ≤ (X c value bits nbits).t) &&
        decide ((X c value bits nbits).t < (X c value bits nbits).d.s.seg.own.2.2)) := by
    show (!(SBool.cmp .eq .W8 flagO (.lit 1)).eval _) = _
    rw [ObsKit.eq1_eval fl, Bool.not_not]
  have toCell : ∀ st', AtP k (X c value bits nbits) cell (PCb (X c value bits nbits) fwRs c.s) st' →
      (∃ C ∈ [cellO, cell], AtP k (X c value bits nbits) C (PC c value bits nbits C) st') ∨
        ρ.Stp st' := fun _ ⟨g', h⟩ ↦
    .inl ⟨cell, by simp, g', at2_withP h ⟨h.p, fun h ↦ absurd h (by decide)⟩⟩
  have pg2_ : ∀ st', Match (own1.envAt k g st.data) wOwn1.S1 st'.data →
      st'.pc = Host.addrOf (k + pg2.i) →
      (X c value bits nbits).d.s.seg.own.2.1 ≤ (X c value bits nbits).t →
      (X c value bits nbits).t < (X c value bits nbits).d.s.seg.own.2.2 →
      (X c value bits nbits).t / 65536 < (X c value bits nbits).d.n →
      Eventually ρ.tr (fun st' ↦ (∃ C ∈ [cellO, cell],
        AtP k (X c value bits nbits) C (PC c value bits nbits C) st') ∨ ρ.Stp st') st' :=
    fun st' hm hpc h1 h2 h3 ↦ by
      obtain ⟨_, hB⟩ := pg_leaf H (A := own1) (B := pg2) ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ rfl rfl hA
        rfl (a34 := flagO) (a36 := offO) (a37 := idxO) ok_OP2.1 ok_OP2.2
        (offT_eval h33 (by omega)) (idxT_eval h33 (by omega))
        (fl.trans (by simp [h1, h2])) (own_true2 ⟨h1, h2⟩) h3 hm hpc
      exact (pg2_cell hp H hB).monoR toCell
  have over_ : ∀ st', Match (own1.envAt k g st.data) wOwn1.S2 st'.data →
      Stop.Ok (own1.envAt k g st.data) k st' (.call overLabel overR.i) →
      ((X c value bits nbits).t < (X c value bits nbits).d.s.seg.own.1.1 ∨
        (X c value bits nbits).d.s.seg.own.1.2 ≤ (X c value bits nbits).t) →
      ¬ ((X c value bits nbits).d.s.seg.own.2.1 ≤ (X c value bits nbits).t ∧
        (X c value bits nbits).t < (X c value bits nbits).d.s.seg.own.2.2) →
      Eventually ρ.tr (fun st' ↦ (∃ C ∈ [cellO, cell],
        AtP k (X c value bits nbits) C (PC c value bits nbits C) st') ∨ ρ.Stp st') st' :=
    fun st' hm hpc h1 h2 ↦ by
      obtain ⟨hok, hlim, hcov, hrsp, hrdi, hrsi⟩ := ok_OO
      have hf : (decide ((X c value bits nbits).d.s.seg.own.2.1 ≤ (X c value bits nbits).t) &&
          decide ((X c value bits nbits).t < (X c value bits nbits).d.s.seg.own.2.2)) = false := by
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
      refine (over_leaf hp.full hp.hin hO H (A := own1) (B := overR) ⟨rfl, rfl, rfl⟩ rfl ⟨rfl, rfl, rfl⟩ rfl rfl
        hA rfl (.refl _) (own_false h1 h2) hok hlim hcov hrsp hrdi hrsi
        (fl.trans (by rw [hf]; rfl)) hm hpc).bindR fun st2 h ↦ ?_
      rcases h with ⟨_, hB⟩ | h
      · exact (overR_cell hp H hB).monoR toCell
      · exact .done _ (.inr h)
  have pgO_ : ∀ st', Match (own1.envAt k g st.data) wOwn1.S4 st'.data →
      st'.pc = Host.addrOf (k + pgO.i) →
      (X c value bits nbits).d.s.seg.own.1.1 ≤ (X c value bits nbits).t →
      (X c value bits nbits).t < (X c value bits nbits).d.s.seg.own.1.2 →
      (X c value bits nbits).t / 65536 < (X c value bits nbits).d.n →
      Eventually ρ.tr (fun st' ↦ (∃ C ∈ [cellO, cell],
        AtP k (X c value bits nbits) C (PC c value bits nbits C) st') ∨ ρ.Stp st') st' :=
    fun st' hm hpc h1 h2 h3 ↦ by
      obtain ⟨_, hB⟩ := pg_leaf H (A := own1) (B := pgO) ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ rfl rfl hA
        rfl (a34 := .lit 0) (a36 := offO) (a37 := idxO) ok_OPO.1 ok_OPO.2
        (offT_eval h33 (by omega)) (idxT_eval h33 (by omega)) rfl
        (own_true1 ⟨h1, h2⟩) h3 hm hpc
      exact (pgO_cellO hp H hB).monoR fun _ ⟨g', h⟩ ↦
        .inl ⟨cellO, List.mem_cons_self, g', at2_withP h ⟨h.p, fun _ ↦ own_true1 ⟨h1, h2⟩⟩⟩
  refine hp.walk hA (run_cut hp hA.p) wOwn1 ⟨trivial, trivial, rfl, trivial, trivial, rfl, trivial, trivial, trivial⟩
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;> intro st' ⟨hm, hcd, hpc⟩ <;>
    simp only [CondsOk, AllOf, eA, eB, eF, eI, Bool.and_eq_true, Bool.and_eq_false_iff,
      decide_eq_true_eq, decide_eq_false_iff_not, not_not, and_true] at hcd
  · exact absurd (ownPaged_page_lt H.toHFrame.ownPaged
      (own_true2 (t := (X c value bits nbits).t) ⟨by omega, by omega⟩))
      (by simp only [pageCells]; omega)
  · exact pg2_ st' hm hpc (by omega) (by omega) (by omega)
  · exact over_ st' hm hpc (by omega) (by omega)
  · exact absurd (ownPaged_page_lt H.toHFrame.ownPaged
      (own_true2 (t := (X c value bits nbits).t) ⟨by omega, by omega⟩))
      (by simp only [pageCells]; omega)
  · exact pg2_ st' hm hpc (by omega) (by omega) (by omega)
  · exact over_ st' hm hpc (by omega) (by omega)
  · exact absurd (ownPaged_page_lt H.toHFrame.ownPaged
      (own_true1 (t := (X c value bits nbits).t) ⟨by omega, by omega⟩))
      (by simp only [pageCells]; omega)
  · exact pgO_ st' hm hpc (by omega) (by omega) (by omega)

/-! ## The slot's cell -/

/-- **The state byte** at a cut over the slot's cell. -/
theorem state_load {C : Cut2} (hrs : C.rs = PutKit.rs ++ [(22, 32)])
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 8 (Out c) NoH C (PCb (X c value bits nbits) fwRs c.s) g st) :
    (Sym.load 2 28 1).eval (C.envAt k g st.data) =
      BitVec.ofNat 64 (stateCode (sl (X c value bits nbits)).1.state) := by
  obtain ⟨hg, -, -, -, -, -, hcell, -, -⟩ := hA.p
  have hb2 : (C.envAt k g st.data).base 2 = g 22 :=
    Env.base_eq (by rw [PutKit.regions_eq (k := k) (B := C) hrs hg]; rfl)
  exact load_word hb2 hcell.state

/-- **From the first own range's cell**: linked, given up; else kept. -/
theorem cellO_next (hp : On ρ k c) (H : LPre (X c value bits nbits) fwRs [56])
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 8 (Out c) NoH cellO (PC c value bits nbits cellO) g st) :
    Eventually ρ.tr
      (AtP k (X c value bits nbits) obs (OD (X c value bits nbits) fwRs)) st := by
  have hA' := at2_withP (P' := PCb (X c value bits nbits) fwRs c.s) hA hA.p.1
  have hown : c.s.own (c.fp + value) = true := hA.p.2 rfl
  have hx := state_load (C := cellO) rfl hA'
  refine hp.walk hA (run_cut hp hA.p) wCellO ⟨trivial, trivial, trivial⟩ ⟨?_, ?_, trivial⟩ <;>
    intro st' ⟨hm, hcd, hpc⟩ <;>
    simp only [CondsOk, AllOf, st1b_eval hx, decide_eq_true_eq, decide_eq_false_iff_not,
      and_true] at hcd
  · obtain ⟨hok, hcov, hw⟩ := ok_COa
    exact .done _ (abandon_leaf H (A := cellO) (B := obs) ⟨rfl, rfl, rfl⟩ rfl cellO_dirty
      ⟨rfl, rfl, rfl⟩ rfl hA' (so_abandon hcd (.inl hown)) σWo_none ⟨rfl, rfl, rfl⟩ hok hcov
      limW_fw hw hm hpc)
  · have hk : (sl (X c value bits nbits)).1.state = .written ∨
        ((sl (X c value bits nbits)).1.state = .unwritten ∧ c.s.own (c.fp + value) = true) := by
      cases h : (sl (X c value bits nbits)).1.state
      · exact .inr ⟨rfl, hown⟩
      · exact absurd h hcd
      · exact .inl rfl
    exact .done _ (keep_leaf H (A := cellO) (B := obs) ⟨rfl, rfl, rfl⟩ rfl cellO_dirty
      ⟨rfl, rfl, rfl⟩ rfl hA' (so_keep hk) σWo_none ⟨rfl, rfl, rfl⟩ ok_COk.1 ok_COk.2
      limW_fw hm hpc)

/-- **From the slot's cell**: kept, given up, or an event `Unwritten(t)` (`ev`). -/
theorem cell_next (hp : On ρ k c) (HL : LPre (X c value bits nbits) fwRs [56])
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 8 (Out c) NoH cell (PC c value bits nbits cell) g st) :
    Eventually ρ.tr (fun st' ↦
      AtP k (X c value bits nbits) obs (OD (X c value bits nbits) fwRs) st' ∨
      AtP k (X c value bits nbits) ev (OE (X c value bits nbits) fwRs) st') st := by
  have hA' := at2_withP (P' := PCb (X c value bits nbits) fwRs c.s) hA hA.p.1
  obtain ⟨hg, -, σ2, h2, tb2, hs, -, -, hflag⟩ := hA'.p
  have hx := state_load (C := cell) rfl hA'
  have hb1 : (cell.envAt k g st.data).base 1 = c.sa :=
    Env.base_eq (by rw [PutKit.regions_eq (k := k) (B := cell) (rest := [(22, 32)]) rfl hg]; rfl)
  have hnx : (c.s.slot (X c value bits nbits).t).2.seg.next = c.s.seg.next :=
    ObsKit.sl_next (X := X c value bits nbits)
  have hS := hs.held.full.seg.next
  rw [hnx] at hS
  have hc : (X c value bits nbits).t < 2 ^ 28 := HL.tlt
  have ht : (X c value bits nbits).t = c.fp + value := rfl
  have hn1 := wordAt_lt hS.1
  have hn2 := wordAt_lt hS.2
  have eN1 := ObsKit.belowL_eval (env := cell.envAt k g st.data) (L := .load 1 240 4) hg.t
    (load_word hb1 hS.1) (by omega) (by simpa using hn1)
  have eN2 := ObsKit.atLeastL_eval (env := cell.envAt k g st.data) (L := .load 1 244 4) hg.t
    (load_word hb1 hS.2) (by omega) (by simpa using hn2)
  have hown := flag_eval (env := cell.envAt k g st.data) hflag
  refine hp.walk hA (run_cut hp hA.p) wCell ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;> intro st' ⟨hm, hcd, hpc⟩ <;>
    simp only [CondsOk, AllOf, st0_eval hx, st1_eval hx, hown, eN1, eN2, Bool.not_eq_true',
      Bool.not_eq_false', decide_eq_true_eq, decide_eq_false_iff_not, and_true] at hcd
  · -- unwritten, own: kept
    exact .done _ (.inl (keep_leaf HL (A := cell) (B := obs) ⟨rfl, rfl, rfl⟩ rfl cell_dirty
      ⟨rfl, rfl, rfl⟩ rfl hA' (so_keep (.inr ⟨hcd.2, hcd.1⟩)) σWo_none ⟨rfl, rfl, rfl⟩
      ok_Ck.1 ok_Ck.2.2 limW_fw hm hpc))
  · -- unwritten, not own: an event
    exact .done _ (.inr (event_leaf HL (A := cell) (B := ev) ⟨rfl, rfl, rfl⟩ rfl cell_dirty
      ⟨rfl, rfl, rfl⟩ rfl hA' (evNext_of hcd.1 (.inl hcd.2)) σWo_none ⟨rfl, rfl, rfl⟩
      ok_Ce.1 ok_Ce.2.2.2 limW_fw hm hpc))
  · -- written: kept
    have hw : (sl (X c value bits nbits)).1.state = .written := by
      cases h : (sl (X c value bits nbits)).1.state <;> simp_all
    exact .done _ (.inl (keep_leaf HL (A := cell) (B := obs) ⟨rfl, rfl, rfl⟩ rfl cell_dirty
      ⟨rfl, rfl, rfl⟩ rfl hA' (so_keep (.inl hw)) σWo_none ⟨rfl, rfl, rfl⟩ ok_Ck.2.1
      ok_Ck.2.2 limW_fw hm hpc))
  · -- linked, own: given up
    obtain ⟨hok, -, hcov, hw, -⟩ := ok_Ca
    exact .done _ (.inl (abandon_leaf HL (A := cell) (B := obs) ⟨rfl, rfl, rfl⟩ rfl cell_dirty
      ⟨rfl, rfl, rfl⟩ rfl hA' (so_abandon hcd.2.1 (.inl hcd.1)) σWo_none ⟨rfl, rfl, rfl⟩ hok
      hcov limW_fw hw hm hpc))
  · -- linked, not own, below the next segment's first frame: an event
    have hr : inRange c.s.seg.next (c.fp + value) = false :=
      Bool.eq_false_iff.2 fun h ↦ by simp [inRange] at h; omega
    exact .done _ (.inr (event_leaf HL (A := cell) (B := ev) ⟨rfl, rfl, rfl⟩ rfl cell_dirty
      ⟨rfl, rfl, rfl⟩ rfl hA' (evNext_of hcd.2.1 (.inr ⟨hcd.2.2.1, hr⟩)) σWo_none ⟨rfl, rfl, rfl⟩
      ok_Ce.2.1 ok_Ce.2.2.2 limW_fw hm hpc))
  · -- linked, not own, at or past its end: an event
    have hr : inRange c.s.seg.next (c.fp + value) = false :=
      Bool.eq_false_iff.2 fun h ↦ by simp [inRange] at h; omega
    exact .done _ (.inr (event_leaf HL (A := cell) (B := ev) ⟨rfl, rfl, rfl⟩ rfl cell_dirty
      ⟨rfl, rfl, rfl⟩ rfl hA' (evNext_of hcd.2.2.1 (.inr ⟨hcd.2.2.2.1, hr⟩)) σWo_none
      ⟨rfl, rfl, rfl⟩ ok_Ce.2.2.1 ok_Ce.2.2.2 limW_fw hm hpc))
  · -- linked, not own, in the next segment's first frame: given up
    obtain ⟨-, hok, hcov, -, hw⟩ := ok_Ca
    have hr : inRange c.s.seg.next (c.fp + value) = true := by
      simp [inRange]; omega
    exact .done _ (.inl (abandon_leaf HL (A := cell) (B := obs) ⟨rfl, rfl, rfl⟩ rfl cell_dirty
      ⟨rfl, rfl, rfl⟩ rfl hA' (so_abandon hcd.2.2.2.1 (.inr ⟨hcd.2.2.1, hr⟩)) σWo_none
      ⟨rfl, rfl, rfl⟩ hok hcov limW_fw hw hm hpc))

/-! ## The event -/

/-- **The event's `Vec`**: room, or `grow_one<Event>`, at `evR`. -/
theorem ev_next (hp : On ρ k c) (hG : GrowOneE ρ ProverAsm.Statement.RawVec.eventGrowOneSym 32 8 c.rt c.S)
    (H : LPre (X c value bits nbits) fwRs [56]) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 8 (Out c) NoH ev (OE (X c value bits nbits) fwRs) g st) :
    Eventually ρ.tr (fun st' ↦
      AtP k (X c value bits nbits) evR (OG (X c value bits nbits) fwRs) st' ∨ ρ.Stp st') st := by
  refine hp.walk hA (run_cut hp hA.p) wEv ⟨trivial, rfl, trivial⟩ ⟨fun st' hl ↦ ?_, fun st' hl ↦ ?_, trivial⟩
  · obtain ⟨hm, hcd, hpc⟩ := hl
    have hroom : CmpOp.apply .eq .W64 ((Sym.load 1 16 8).eval (ev.envAt k g st.data))
        ((Sym.load 1 0 8).eval (ev.envAt k g st.data)) = false := by
      have := hcd.1
      revert this
      show (!(CmpOp.apply .eq .W64 _ _)) = true → _
      cases CmpOp.apply .eq .W64 _ _ <;> simp
    exact .done _ (.inl (room_leaf H (A := ev) (B := evR) ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ rfl hA
      rfl ok_VR.1 ok_VR.2 hm hroom hpc))
  · obtain ⟨hm, hcd, hpc⟩ := hl
    obtain ⟨hok, hlim, hcov, hrsp, hrdi⟩ := ok_VG
    exact grow_leaf hp.full hp.hin hG H (A := ev) (B := evR) ⟨rfl, rfl, rfl⟩ rfl ⟨rfl, rfl, rfl⟩ rfl hA rfl hok
      hlim hcov hrsp hrdi hm (PutKit.full_of hcd.1) hpc

/-- **The event's slot**, at `evS`. -/
theorem evR_next (hp : On ρ k c) (H : LPre (X c value bits nbits) fwRs [56])
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 8 (Out c) NoH evR (OG (X c value bits nbits) fwRs) g st) :
    Eventually ρ.tr
      (AtP k (X c value bits nbits) evS (OV (X c value bits nbits) fwRs)) st :=
  hp.walk hA (run_cut hp hA.p) wEvR ⟨trivial, trivial⟩ ⟨fun _ hl ↦ .done _
    (evSlot_leaf H (A := evR) (B := evS) ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ rfl rfl hA rfl rfl
      ok_VS.1 ok_VS.2 hl.1 hl.2.2), trivial⟩

/-- **`Unwritten(t)` pushed**: the observe done at `obs`. -/
theorem evS_next (hp : On ρ k c) (H : LPre (X c value bits nbits) fwRs [56])
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 8 (Out c) NoH evS (OV (X c value bits nbits) fwRs) g st) :
    Eventually ρ.tr
      (AtP k (X c value bits nbits) obs (OD (X c value bits nbits) fwRs)) st := by
  obtain ⟨hok, hcov, p0, p1, p2⟩ := ok_VP
  exact hp.walk hA (run_cut hp hA.p) wEvS ⟨trivial, trivial⟩ ⟨fun _ hl ↦ .done _
    (push_leaf H (A := evS) ⟨rfl, rfl, rfl⟩ rfl ⟨rfl, rfl, rfl⟩ rfl hA hok hcov p0 p1 p2 hl.1
      hl.2.2), trivial⟩

/-- **The observe**: from the own test, the observe done at `obs`, or a stop entry. -/
theorem obs_done (hp : On ρ k c) (hO : OverE ρ c.rt c.S)
    (hG : GrowOneE ρ ProverAsm.Statement.RawVec.eventGrowOneSym 32 8 c.rt c.S)
    (HL : LPre (X c value bits nbits) fwRs [56]) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 8 (Out c) NoH own1 (PF (X c value bits nbits) fwRs c.s fun _ ↦ True) g st) :
    Eventually ρ.tr (fun st' ↦
      AtP k (X c value bits nbits) obs (OD (X c value bits nbits) fwRs) st' ∨ ρ.Stp st') st :=
  ObsKit.obs_run (own_run hp hO HL hA)
    (fun C hC _ ⟨_, h⟩ ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
      rcases hC with rfl | rfl
      · exact (cellO_next hp HL h).monoR fun _ h ↦ .inl h
      · exact cell_next hp HL h)
    (fun _ ⟨_, h⟩ ↦ ev_next hp hG HL h) (fun _ ⟨_, h⟩ ↦ evR_next hp HL h)
    (fun _ ⟨_, h⟩ ↦ evS_next hp HL h)

end

end ProverX64V3Clmul.Execute.SegWalk.BitDecompose.Obs
