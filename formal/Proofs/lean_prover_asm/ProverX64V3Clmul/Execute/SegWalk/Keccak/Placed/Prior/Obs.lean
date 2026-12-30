module

public import ProverX64V3Clmul.Execute.SegWalk.Keccak.RunIn
public import ProverX64V3Clmul.Execute.SegWalk.PutKit.Cert
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Prior.Walks
public import ProverX64V3Clmul.Execute.SegWalk.GetKit.Leaves
public import ProverX64V3Clmul.Execute.SegWalk.ObsKit.Observe
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Get.Arith

/-!
# `walk::<Segment>`'s `KECCAK` handler (x86-64), the prior words: the observe

A cell's `observe` as a `PutKit` piece `X` over any entry (`FieldLimbs.Obs.Own`, `Cell`): from the
own test (`own1`) to the slot's cell over the entry's machine (`cellO`, `cell`), then kept, given
up, or the event `Unwritten(t)` pushed, the observe done at `obs` (`obs_done`). The page-index
panics (7850, 7875) are dead: an own cell's page is one of the `n` (`hpg`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Prior

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH wordAt_lt)
open ProverX64V3Clmul.Execute.SegWalk.PutKit (PCtx Gh PF PPb PCb AtP LPre pg_leaf pgCell_leaf
  pgCell_leafA over_leaf cell_move own_evals offV_eval idxT_eval own_lt at2_withP lookup_none
  flag_eval)
open ProverX64V3Clmul.Execute.SegWalk.GetKit (OD OE OG OV keep_leaf abandon_leaf event_leaf
  room_leaf grow_leaf gret_leaf evSlot_leaf push_leaf so_keep so_abandon evNext_of slAt)
open ProverX64V3Clmul.Execute.SegWalk.Arith.Put (own_false own_true1 own_true2 load_word)
open ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Get (st0_eval st1_eval st1b_eval)
open ProverAsm.Model.Segments (inRange)

@[expose] public section

/-- The frame range the observe writes: the word's two lanes at `48(%rsp)`. -/
abbrev fr : List (Nat × Nat) := [(48, 16)]

/-- The cuts' 16-aligned frame word: `48(%rsp)`. -/
abbrev os : List Nat := [56]

/-- **At the slot's cell** (`cellO` or `cell`): `PutKit.PCb` over the entry's machine; at `cellO`
(the first own range's path) the cell own. -/
def PC [Kraken.Labels] (X : PCtx) (C : Cut2) (g : Nat → BitVec 64) (m : MachineData) : Prop :=
  PCb X fr X.d.s g m ∧ (C.i = 7855 → X.d.s.own X.t = true)

end

public section

variable [Host] {ρ : RunCfg} {k : Nat} {X : PCtx}

/-- **The new event's place**, after an observe. -/
theorem cut_ev {fr : List (Nat × Nat)} {B : Cut2} {g : Nat → BitVec 64} {d : MachineData} (hp : Under ρ k X.d) (hP : OV X fr g d)
    (hrs : B.rs = PutKit.rs ++ [(23, 32)]) : B.In (ρ.Rd d.dmem) (ρ.Wr d.dmem) g := by
  obtain ⟨⟨hg, -, σ2, h2, tb2, hs, -, -, hlt, -, h23⟩, -⟩ := hP
  refine PutKit.cut_one hp.ok hp.hin hrs hg ?_
  rw [h23]
  exact (hp.hin.has_block hp.ok hs.frame.2.1 hs.frame.2.2.1 hs.held hs.g (Arith.Put.events_block hlt)).sub (by dsimp only; omega)

/-- **The second range's slot to its cell.** -/
theorem pg2_cell (hp : Under ρ k X.d) (H : LPre X fr os) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.d.m0 8 (Out X.d) NoH pg2 (PPb X fr X.d.s) g st) :
    Eventually ρ.tr (AtP k X cell (PCb X fr X.d.s)) st :=
  hp.walk hA (PutKit.cut_pg (os := os) hp.ok hp.hin ⟨rfl, rfl, rfl⟩ (by decide) hA.p) wPg2 ⟨trivial, trivial⟩ ⟨fun _ hl ↦ .done _
    (pgCell_leaf H (A := pg2) (B := cell) ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ rfl rfl hA rfl
      ok_pg2Cell.1 ok_pg2Cell.2.1 (by rw [ok_pg2Cell.2.2]; rfl) hl.1 hl.2.2), trivial⟩

/-- **Back from `Segment::over` to the cell.** -/
theorem overR_cell (hp : Under ρ k X.d) (H : LPre X fr os) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k X.d.m0 8 (Out X.d) NoH overR (PCb X fr X.d.s) g st) :
    Eventually ρ.tr (AtP k X cell (PCb X fr X.d.s)) st :=
  hp.walk hA (PutKit.cut_cell (os := os) hp.ok hp.hin ⟨rfl, rfl, rfl⟩ hA.p) wOverR ⟨trivial, trivial⟩ ⟨fun _ hl ↦ .done _
    (cell_move H (A := overR) (B := cell) ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ rfl hA rfl
      ok_overRCell.1 ok_overRCell.2 hl.1 hl.2.2), trivial⟩

/-- **The first range's slot to its cell**, addressed through the page's pointer (ghost 48) and
its offset (ghost 36). -/
theorem pgO_cellO (hp : Under ρ k X.d) (H : LPre X fr os) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k X.d.m0 8 (Out X.d) NoH pgO (PPb X fr X.d.s) g st) :
    Eventually ρ.tr (AtP k X cellO (PCb X fr X.d.s)) st := by
  obtain ⟨hg, -, -, -, -, -, -, -, -, h36, -, -⟩ := hA.p
  refine hp.walk hA (PutKit.cut_pg (os := os) hp.ok hp.hin ⟨rfl, rfl, rfl⟩ (by decide) hA.p) wPgO ⟨trivial, trivial⟩ ⟨fun _ hl ↦ .done _
    (pgCell_leafA H (A := pgO) (B := cellO) ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ rfl hA rfl
      ok_pgOCellO.1 ok_pgOCellO.2.1 rfl hl.1 hl.2.2 fun q hq ↦ ?_), trivial⟩
  rw [ok_pgOCellO.2.2, List.mem_singleton] at hq
  subst hq
  refine ⟨rfl, rfl, ?_⟩
  show BinOp.apply .add .W64 _ (offV.eval (pgO.envAt k g st.data)) = BinOp.apply .add .W64 _ (g 36)
  rw [offV_eval hg.t (by have := H.tlt; omega), h36]
  rfl

/-- **The own test**: from `own1`, the slot's cell at `cellO` (the first own range) or `cell` (the
second, or any other cell through `Segment::over`), or a stop entry in `over`. The page-index
panics are dead: an own cell's page is one of the `n` (`hpg`). -/
theorem own_run (hp : Under ρ k X.d) (hO : OverE ρ X.d.rt X.d.S) (H : LPre X fr os)
    (hpg : X.d.s.own X.t = true → X.t / 65536 < X.d.n) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.d.m0 8 (Out X.d) NoH own1 (PF X fr X.d.s fun _ ↦ True) g st) :
    Eventually ρ.tr (fun st' ↦
      (∃ C ∈ [cellO, cell], AtP k X C (PC X C) st') ∨ ρ.Stp st') st := by
  have hg : Gh X g := hA.p.1
  have hc : X.t < 2 ^ 28 := H.tlt
  obtain ⟨-, -, ho2, ho3⟩ := own_lt H.toHFrame
  have h33 : (own1.envAt k g st.data).vars 33 = BitVec.ofNat 64 X.t := hg.t
  obtain ⟨eA, eB, -, eI⟩ := own_evals H (env := own1.envAt k g st.data) hg (.reg .r12) (.reg .rax)
  have fl := ObsKit.flag2_low (env := own1.envAt k g st.data) (.reg .r12) (.reg .rax) h33 hg.own2
    hg.own3 (by omega) ho2 ho3
  have eF : (SBool.cmp .eq .W8 flagE (.lit 1)).not.eval (own1.envAt k g st.data) =
      (decide (X.d.s.seg.own.2.1 ≤ X.t) && decide (X.t < X.d.s.seg.own.2.2)) := by
    show (!(SBool.cmp .eq .W8 flagE (.lit 1)).eval _) = _
    rw [ObsKit.eq1_eval fl, Bool.not_not]
  have toCell : ∀ st', AtP k X cell (PCb X fr X.d.s) st' →
      (∃ C ∈ [cellO, cell], AtP k X C (PC X C) st') ∨ ρ.Stp st' := fun _ ⟨g', h⟩ ↦
    .inl ⟨cell, by simp, g', at2_withP h ⟨h.p, fun h ↦ absurd h (by decide)⟩⟩
  have pg2_ : ∀ st', Match (own1.envAt k g st.data) wOwn1.S1 st'.data →
      st'.pc = Host.addrOf (k + 7879) →
      X.d.s.seg.own.2.1 ≤ X.t → X.t < X.d.s.seg.own.2.2 → X.t / 65536 < X.d.n →
      Eventually ρ.tr (fun st' ↦ (∃ C ∈ [cellO, cell],
        AtP k X C (PC X C) st') ∨ ρ.Stp st') st' :=
    fun st' hm hpc h1 h2 h3 ↦ by
      obtain ⟨_, hB⟩ := pg_leaf H (A := own1) (B := pg2) ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ rfl rfl hA
        rfl (a34 := rg wOwn1.S1 .r12) (a36 := rg wOwn1.S1 .rax) (a37 := rg wOwn1.S1 .rcx)
        ok_own1Pg2.1 ok_own1Pg2.2.1
        (by rw [ok_own1Pg2.2.2.1]; exact offV_eval h33 (by omega))
        (by rw [ok_own1Pg2.2.2.2]; exact idxT_eval h33 (by omega))
        (by rw [ok_own1Flag.1]; exact fl.trans (by simp [h1, h2])) (own_true2 ⟨h1, h2⟩) h3 hm hpc
      exact (pg2_cell hp H hB).monoR toCell
  have over_ : ∀ st', Match (own1.envAt k g st.data) wOwn1.S2 st'.data →
      Stop.Ok (own1.envAt k g st.data) k st' (.call overLabel 7870) →
      (X.t < X.d.s.seg.own.1.1 ∨ X.d.s.seg.own.1.2 ≤ X.t) →
      ¬ (X.d.s.seg.own.2.1 ≤ X.t ∧ X.t < X.d.s.seg.own.2.2) →
      Eventually ρ.tr (fun st' ↦ (∃ C ∈ [cellO, cell],
        AtP k X C (PC X C) st') ∨ ρ.Stp st') st' :=
    fun st' hm hpc h1 h2 ↦ by
      obtain ⟨hok, hlim, hcov, hrsp, hrdi, hrsi⟩ := ok_own1Over
      have hf : (decide (X.d.s.seg.own.2.1 ≤ X.t) && decide (X.t < X.d.s.seg.own.2.2)) = false := by
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
      refine (over_leaf hp.full hp.hin hO H (A := own1) (B := overR) ⟨rfl, rfl, rfl⟩ rfl ⟨rfl, rfl, rfl⟩ rfl rfl
        hA rfl (.refl _) (own_false h1 h2) hok hlim hcov hrsp hrdi hrsi
        (by rw [ok_own1Flag.2]; exact fl.trans (by rw [hf]; rfl)) hm hpc).bindR fun st2 h ↦ ?_
      rcases h with ⟨_, hB⟩ | h
      · exact (overR_cell hp H hB).monoR toCell
      · exact .done _ (.inr h)
  have pgO_ : ∀ st', Match (own1.envAt k g st.data) wOwn1.S4 st'.data →
      st'.pc = Host.addrOf (k + 7852) →
      X.d.s.seg.own.1.1 ≤ X.t → X.t < X.d.s.seg.own.1.2 → X.t / 65536 < X.d.n →
      Eventually ρ.tr (fun st' ↦ (∃ C ∈ [cellO, cell],
        AtP k X C (PC X C) st') ∨ ρ.Stp st') st' :=
    fun st' hm hpc h1 h2 h3 ↦ by
      obtain ⟨_, hB⟩ := pg_leaf H (A := own1) (B := pgO) ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ rfl rfl hA
        rfl (a34 := .lit 0) (a36 := offV) (a37 := rg wOwn1.S4 .rax) ok_own1PgO.1 ok_own1PgO.2.1
        (offV_eval h33 (by omega)) (by rw [ok_own1PgO.2.2]; exact idxT_eval h33 (by omega)) rfl
        (own_true1 ⟨h1, h2⟩) h3 hm hpc
      exact (pgO_cellO hp H hB).monoR fun _ ⟨g', h⟩ ↦
        .inl ⟨cellO, List.mem_cons_self, g', at2_withP h ⟨h.p, fun _ ↦ own_true1 ⟨h1, h2⟩⟩⟩
  refine hp.walk hA (PutKit.cut_rs hp.ok hp.hin rfl hg.base hg.sa _) wOwn1 ⟨trivial, trivial, rfl, trivial, trivial, rfl, trivial, trivial, trivial⟩
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;> intro st' ⟨hm, hcd, hpc⟩ <;>
    simp only [CondsOk, AllOf, eA, eB, eF, eI, Bool.and_eq_true, Bool.and_eq_false_iff,
      decide_eq_true_eq, decide_eq_false_iff_not, not_not, and_true] at hcd
  all_goals first
    | exact pg2_ st' hm hpc (by omega) (by omega) (by omega)
    | exact over_ st' hm hpc (by omega) (by omega)
    | exact pgO_ st' hm hpc (by omega) (by omega) (by omega)
    | (exfalso; have := hpg (own_true1 ⟨by omega, by omega⟩); omega)
    | (exfalso; have := hpg (own_true2 ⟨by omega, by omega⟩); omega)

/-! ## The cell -/

omit [Host] in
theorem cell_dirty : ∀ x ∈ cell.dirty, x ∈ dirtyRs ∨ (x.1 = 2 ∧ x.2.2 ≤ 32) := by decide +kernel

omit [Host] in
theorem cellO_dirty : ∀ x ∈ cellO.dirty, x ∈ dirtyRs ∨ (x.1 = 2 ∧ x.2.2 ≤ 32) := by
  decide +kernel

omit [Host] in
/-- The word's lanes' frame words are the piece's writes. -/
theorem limL_ok : ∀ x ∈ limL, x.1 = 0 ∧ 8 ≤ x.2.1 ∧ x.2.2 ≤ 2808 ∧
    (x.2.1 - 8, x.2.2 - x.2.1) ∈ fr := by decide +kernel

omit [Host] in
/-- The new ghosts from the cell keep the kit's. -/
theorem σW_none : ∀ j, PutKit.KeptG j → σW.lookup j = none :=
  lookup_none (ks := [24, 25, 26]) rfl (by decide)

/-- **The state byte** at a cut over the slot's cell. -/
theorem state_load {C : Cut2} (hrs : C.rs = PutKit.rs ++ [(22, 32)])
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.d.m0 8 (Out X.d) NoH C (PCb X fr X.d.s) g st) :
    (Sym.load 2 28 1).eval (C.envAt k g st.data) =
      BitVec.ofNat 64 (stateCode (slAt X.d.s X).1.state) := by
  obtain ⟨hg, -, -, -, -, -, hcell, -, -⟩ := hA.p
  have hb2 : (C.envAt k g st.data).base 2 = g 22 :=
    Env.base_eq (by rw [PutKit.regions_eq (k := k) (B := C) hrs hg]; rfl)
  exact load_word hb2 hcell.state

/-- **From the first own range's cell**: linked, given up; else kept. -/
theorem cellO_next (hp : Under ρ k X.d) (H : LPre X fr os) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k X.d.m0 8 (Out X.d) NoH cellO (PC X cellO) g st) :
    Eventually ρ.tr (AtP k X obs (OD X fr)) st := by
  have hA' := at2_withP (P' := PCb X fr X.d.s) hA hA.p.1
  have hown : X.d.s.own X.t = true := hA.p.2 rfl
  have hx := state_load (C := cellO) rfl hA'
  refine hp.walk hA (PutKit.cut_cell (os := os) hp.ok hp.hin ⟨rfl, rfl, rfl⟩ hA'.p) wCellO ⟨trivial, trivial, trivial⟩ ⟨?_, ?_, trivial⟩ <;>
    intro st' ⟨hm, hcd, hpc⟩ <;>
    simp only [CondsOk, AllOf, st1b_eval hx, decide_eq_true_eq, decide_eq_false_iff_not,
      and_true] at hcd
  · obtain ⟨hok, hcov, hw⟩ := ok_cellOAb
    exact .done _ (abandon_leaf H (A := cellO) (B := obs) ⟨rfl, rfl, rfl⟩ rfl cellO_dirty
      ⟨rfl, rfl, rfl⟩ rfl hA' (so_abandon hcd (.inl hown)) σW_none ⟨rfl, rfl, rfl⟩ hok hcov
      limL_ok hw hm hpc)
  · have hk : (slAt X.d.s X).1.state = .written ∨
        ((slAt X.d.s X).1.state = .unwritten ∧ X.d.s.own X.t = true) := by
      cases h : (slAt X.d.s X).1.state
      · exact .inr ⟨rfl, hown⟩
      · exact absurd h hcd
      · exact .inl rfl
    exact .done _ (keep_leaf H (A := cellO) (B := obs) ⟨rfl, rfl, rfl⟩ rfl cellO_dirty
      ⟨rfl, rfl, rfl⟩ rfl hA' (so_keep hk) σW_none ⟨rfl, rfl, rfl⟩ ok_cellOKeep.1 ok_cellOKeep.2
      limL_ok hm hpc)

/-- **From the slot's cell**: kept, given up, or an event `Unwritten(t)` (`ev`). -/
theorem cell_next (hp : Under ρ k X.d) (HL : LPre X fr os) {g : Nat → BitVec 64}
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
  have hc : X.t < 2 ^ 28 := HL.tlt
  have hn1 := wordAt_lt hS.1
  have hn2 := wordAt_lt hS.2
  have eN1 := ObsKit.belowL_eval (env := cell.envAt k g st.data) (L := .load 1 240 4) hg.t
    (load_word hb1 hS.1) (by omega) (by simpa using hn1)
  have eN2 := ObsKit.atLeastL_eval (env := cell.envAt k g st.data) (L := .load 1 244 4) hg.t
    (load_word hb1 hS.2) (by omega) (by simpa using hn2)
  have eN2' : (SBool.cmp .ult .W32 (.var 33) (.load 1 244 4)).eval (cell.envAt k g st.data) =
      decide (X.t < X.d.s.seg.next.2) := by
    have h : (!(SBool.cmp .ult .W32 (.var 33) (.load 1 244 4)).eval (cell.envAt k g st.data)) =
        decide (X.d.s.seg.next.2 ≤ X.t) := eN2
    cases hb : (SBool.cmp .ult .W32 (.var 33) (.load 1 244 4)).eval (cell.envAt k g st.data) <;>
      rw [hb] at h <;> simp at h ⊢ <;> omega
  have hown := flag_eval (env := cell.envAt k g st.data) hflag
  have hrF : X.d.s.seg.next.1 ≤ X.t → X.t < X.d.s.seg.next.2 →
      inRange X.d.s.seg.next X.t = true := fun h1 h2 ↦ by simp [inRange]; omega
  have hrT : ¬ (X.d.s.seg.next.1 ≤ X.t ∧ X.t < X.d.s.seg.next.2) →
      inRange X.d.s.seg.next X.t = false := fun h ↦
    Bool.eq_false_iff.2 fun h' ↦ h (by simp [inRange] at h'; omega)
  refine hp.walk hA (PutKit.cut_cell (os := os) hp.ok hp.hin ⟨rfl, rfl, rfl⟩ hA'.p) wCell ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;> intro st' ⟨hm, hcd, hpc⟩ <;>
    simp only [CondsOk, AllOf, st0_eval hx, st1_eval hx, hown, eN1, eN2', Bool.not_eq_true',
      Bool.not_eq_false', decide_eq_true_eq, decide_eq_false_iff_not, and_true] at hcd
  · -- unwritten, own: kept
    exact .done _ (.inl (keep_leaf HL (A := cell) (B := obs) ⟨rfl, rfl, rfl⟩ rfl cell_dirty
      ⟨rfl, rfl, rfl⟩ rfl hA' (so_keep (.inr ⟨hcd.2, hcd.1⟩)) σW_none ⟨rfl, rfl, rfl⟩
      ok_cellKeep.1 ok_cellKeep.2.2 limL_ok hm hpc))
  · -- unwritten, not own: an event
    exact .done _ (.inr (event_leaf HL (A := cell) (B := ev) ⟨rfl, rfl, rfl⟩ rfl cell_dirty
      ⟨rfl, rfl, rfl⟩ rfl hA' (evNext_of hcd.1 (.inl hcd.2)) σW_none ⟨rfl, rfl, rfl⟩
      ok_cellEv.1 ok_cellEv.2.2.2 limL_ok hm hpc))
  · -- written: kept
    have hw : (slAt X.d.s X).1.state = .written := by
      cases h : (slAt X.d.s X).1.state <;> simp_all
    exact .done _ (.inl (keep_leaf HL (A := cell) (B := obs) ⟨rfl, rfl, rfl⟩ rfl cell_dirty
      ⟨rfl, rfl, rfl⟩ rfl hA' (so_keep (.inl hw)) σW_none ⟨rfl, rfl, rfl⟩ ok_cellKeep.2.1
      ok_cellKeep.2.2 limL_ok hm hpc))
  · -- linked, own: given up
    obtain ⟨hok, -, hcov, hw, -⟩ := ok_cellAb
    exact .done _ (.inl (abandon_leaf HL (A := cell) (B := obs) ⟨rfl, rfl, rfl⟩ rfl cell_dirty
      ⟨rfl, rfl, rfl⟩ rfl hA' (so_abandon hcd.2.1 (.inl hcd.1)) σW_none ⟨rfl, rfl, rfl⟩ hok
      hcov limL_ok hw hm hpc))
  · -- linked, not own, below the next segment's first frame: an event
    exact .done _ (.inr (event_leaf HL (A := cell) (B := ev) ⟨rfl, rfl, rfl⟩ rfl cell_dirty
      ⟨rfl, rfl, rfl⟩ rfl hA' (evNext_of hcd.2.1 (.inr ⟨hcd.2.2.1, hrT (by omega)⟩)) σW_none
      ⟨rfl, rfl, rfl⟩ ok_cellEv.2.1 ok_cellEv.2.2.2 limL_ok hm hpc))
  · -- linked, not own, in the next segment's first frame: given up
    obtain ⟨-, hok, hcov, -, hw⟩ := ok_cellAb
    exact .done _ (.inl (abandon_leaf HL (A := cell) (B := obs) ⟨rfl, rfl, rfl⟩ rfl cell_dirty
      ⟨rfl, rfl, rfl⟩ rfl hA' (so_abandon hcd.2.2.2.1 (.inr ⟨hcd.2.2.1, hrF (by omega) (by omega)⟩))
      σW_none ⟨rfl, rfl, rfl⟩ hok hcov limL_ok hw hm hpc))
  · -- linked, not own, at or past its end: an event
    exact .done _ (.inr (event_leaf HL (A := cell) (B := ev) ⟨rfl, rfl, rfl⟩ rfl cell_dirty
      ⟨rfl, rfl, rfl⟩ rfl hA' (evNext_of hcd.2.2.1 (.inr ⟨hcd.2.2.2.1, hrT (by omega)⟩)) σW_none
      ⟨rfl, rfl, rfl⟩ ok_cellEv.2.2.1 ok_cellEv.2.2.2 limL_ok hm hpc))

/-! ## The event -/

/-- **The event's `Vec`**: room (`evR`), or `grow_one<Event>` and back (`evRet`, then `evR`). -/
theorem ev_next (hp : Under ρ k X.d) (hG : GrowOneE ρ
      ProverAsm.Statement.RawVec.eventGrowOneSym 32 8 X.d.rt X.d.S)
    (H : LPre X fr os) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.d.m0 8 (Out X.d) NoH ev (OE X fr) g st) :
    Eventually ρ.tr (fun st' ↦ AtP k X evR (OG X fr) st' ∨ ρ.Stp st') st := by
  refine hp.walk hA (PutKit.cut_rs hp.ok hp.hin rfl hA.p.1.1.base hA.p.1.1.sa _) wEv ⟨trivial, rfl, trivial⟩ ⟨fun st' hl ↦ ?_, fun st' hl ↦ ?_, trivial⟩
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
    refine (grow_leaf hp.full hp.hin hG H (A := ev) (B := evRet) ⟨rfl, rfl, rfl⟩ rfl ⟨rfl, rfl, rfl⟩ rfl hA rfl
      hok hlim hcov hrsp hrdi hm (PutKit.full_of hcd.1) hpc).bindR fun st2 h ↦ ?_
    rcases h with ⟨g2, h2⟩ | h
    · exact hp.walk h2 (PutKit.cut_rs hp.ok hp.hin rfl h2.p.1.1.base h2.p.1.1.sa _) wEvRet ⟨trivial, trivial⟩ ⟨fun _ hl ↦ .done _ (.inl
        (gret_leaf H (A := evRet) (B := evR) ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ rfl h2
          ok_evRet.1 ok_evRet.2 hl.1 hl.2.2)), trivial⟩
    · exact .done _ (.inr h)

/-- **The event's slot**, at `evS`. -/
theorem evR_next (hp : Under ρ k X.d) (H : LPre X fr os) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.d.m0 8 (Out X.d) NoH evR (OG X fr) g st) :
    Eventually ρ.tr (AtP k X evS (OV X fr)) st :=
  hp.walk hA (PutKit.cut_rs hp.ok hp.hin rfl hA.p.1.1.base hA.p.1.1.sa _) wEvR ⟨trivial, trivial⟩ ⟨fun _ hl ↦ .done _
    (evSlot_leaf H (A := evR) (B := evS) ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ rfl rfl hA rfl rfl
      ok_evSlot.1 ok_evSlot.2 hl.1 hl.2.2), trivial⟩

/-- **`Unwritten(t)` pushed**: the observe done at `obs`. -/
theorem evS_next (hp : Under ρ k X.d) (H : LPre X fr os) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.d.m0 8 (Out X.d) NoH evS (OV X fr) g st) :
    Eventually ρ.tr (AtP k X obs (OD X fr)) st := by
  obtain ⟨hok, hcov, p0, p1, p2⟩ := ok_evPush
  exact hp.walk hA (cut_ev hp hA.p rfl) wEvS ⟨trivial, trivial⟩ ⟨fun _ hl ↦ .done _
    (push_leaf H (A := evS) ⟨rfl, rfl, rfl⟩ rfl ⟨rfl, rfl, rfl⟩ rfl hA hok hcov p0 p1 p2 hl.1
      hl.2.2), trivial⟩

/-- **The observe**: from the own test, the observe done at `obs`, or a stop entry (in `over` or
`grow_one<Event>`). -/
theorem obs_done (hp : Under ρ k X.d) (hO : OverE ρ X.d.rt X.d.S)
    (hG : GrowOneE ρ
      ProverAsm.Statement.RawVec.eventGrowOneSym 32 8 X.d.rt X.d.S)
    (HL : LPre X fr os) (hpg : X.d.s.own X.t = true → X.t / 65536 < X.d.n)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.d.m0 8 (Out X.d) NoH own1 (PF X fr X.d.s fun _ ↦ True) g st) :
    Eventually ρ.tr (fun st' ↦ AtP k X obs (OD X fr) st' ∨ ρ.Stp st') st :=
  ObsKit.obs_run (own_run hp hO HL hpg hA)
    (fun C hC _ ⟨_, h⟩ ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
      rcases hC with rfl | rfl
      · exact (cellO_next hp HL h).monoR fun _ h ↦ .inl h
      · exact cell_next hp HL h)
    (fun _ ⟨_, h⟩ ↦ ev_next hp hG HL h) (fun _ ⟨_, h⟩ ↦ evR_next hp HL h)
    (fun _ ⟨_, h⟩ ↦ evS_next hp HL h)

end

end ProverX64V3Clmul.Execute.SegWalk.Keccak.Placed.Prior
