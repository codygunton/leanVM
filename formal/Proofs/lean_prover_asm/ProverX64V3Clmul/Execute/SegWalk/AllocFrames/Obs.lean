module

public import ProverX64V3Clmul.Execute.SegWalk.HintCert
public import ProverX64V3Clmul.Execute.SegWalk.AllocFrames.Err
public import ProverX64V3Clmul.Execute.SegWalk.ObsKit.Observe
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Get.Arith
public import ProverX64V3Clmul.Execute.SegWalk.PutKit.Move

/-!
# `walk::<Segment>`'s `AllocFrames` handler (x86-64): the observe

From the entry (760) the cell `t = fp + end` below `MAX_CELLS` (else `err1_at`), the own test
(`own1`), the slot's cell (`cellO` for the first own range, `cell` for the second or through
`Segment::over`), its state (kept, given up, an event `Unwritten(t)`), the event pushed, to the
observe done (`obs`, `GetKit.OD`), on `ObsKit.obs_run` and `PutKit`'s and `GetKit`'s leaves:

This copy forms the own test as `PutKit.own_evals` states it and the second range's flag (R13B) as
`ObsKit.flag2_low`; it stores the word's lanes 0 and 1 at `32(%rsp)` (`limW`, in `fr`).

- `lpre`: the piece's facts; `own_run`, `cellO_next`, `cell_next`, `ev_next`, `evR_next`,
  `evS_next`: the observe's steps; `obs_done`: from the own test to `obs`;
- `entry_run`: from the entry, `OutOfMemory`'s exit or the own test.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.AllocFrames

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH wordAt_lt toNat_ofNat_lt)
open ProverX64V3Clmul.Execute.SegWalk.PutKit (PCtx Gh PF PPb PCb AtP LPre pg_leaf pgCell_leaf
  pgCell_leafA over_leaf cell_move own_evals own_lt at2_withP lookup_none flag_eval
  offT_eval idxT_eval)
open ProverX64V3Clmul.Execute.SegWalk.GetKit (sl OD OE OG OV keep_leaf abandon_leaf event_leaf
  room_leaf grow_leaf evSlot_leaf push_leaf so_keep so_abandon evNext_of)
open ProverX64V3Clmul.Execute.SegWalk.Arith.Put (own_false own_true1 own_true2 load_word
  below_eval u32v_eval ult32 eq32)
open ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Get (st0_eval st1_eval st1b_eval)
open ProverX64V3Clmul.Execute.SegWalk.AllocKit (Pre FramesAt)
open ProverAsm.Model.Segments (inRange)
open ProverAsm.Model.Execute (maxCells)
open LeanVM.Parameters (K)

@[expose] public section

/-- **At the slot's cell** (`cellO` or `cell`): `PutKit.PCb` over the entry's machine; at `cellO`
(the first own range's path) the cell own. -/
def PCd [Kraken.Labels] (c : HCtx) (ptr size stop : Nat) (si : K) (tail : Nat) (C : Cut2) (g : Nat → BitVec 64)
    (m : MachineData) : Prop :=
  PCb (X c ptr size stop si tail) fr c.s g m ∧ (C.i = 797 → c.s.own (c.fp + stop) = true)

end

public section

variable [Host] {ρ : RunCfg} {k : Nat} {c : HCtx} {ptr size stop nf tail : Nat} {si : K}

/-- **The piece's facts**, the cell below `MAX_CELLS`. -/
theorem lpre (H : Pre c nf) (ht : c.fp + stop < maxCells) : LPre (X c ptr size stop si tail) fr [40] where
  toHFrame := H.toHFrame
  ex := ObsKit.X_exOk
  tlt := by simp only [X, ObsKit.X, maxCells] at ht ⊢; omega
  frIn := PutKit.frIn_of H.toHFrame fr_ok
  osOk := by decide

/-! ## The own test -/

/-- **The second range's slot to its cell.** -/
theorem pg2_cell (hp : On ρ k c) (H : LPre (X c ptr size stop si tail) fr [40])
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 8 (Out c) NoH pg2 (PPb (X c ptr size stop si tail) fr c.s) g st) :
    Eventually ρ.tr (AtP k (X c ptr size stop si tail) cell (PCb (X c ptr size stop si tail) fr c.s)) st :=
  hp.walk hA (obs_cut hp hA.p) wPg2 ⟨trivial, trivial⟩ ⟨fun _ hl ↦ .done _
    (pgCell_leaf H (A := pg2) (B := cell) ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ rfl rfl hA rfl
      ok_pg2Cell.1 ok_pg2Cell.2.1 (by rw [ok_pg2Cell.2.2]; rfl) hl.1 hl.2.2), trivial⟩

/-- **Back from `Segment::over` to the cell.** -/
theorem overR_cell (hp : On ρ k c) (H : LPre (X c ptr size stop si tail) fr [40])
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 8 (Out c) NoH overR (PCb (X c ptr size stop si tail) fr c.s) g st) :
    Eventually ρ.tr (AtP k (X c ptr size stop si tail) cell (PCb (X c ptr size stop si tail) fr c.s)) st :=
  hp.walk hA (obs_cut hp hA.p) wOverR ⟨trivial, trivial⟩ ⟨fun _ hl ↦ .done _
    (cell_move H (A := overR) (B := cell) ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ rfl hA rfl
      ok_overRCell.1 ok_overRCell.2 hl.1 hl.2.2), trivial⟩

/-- **The first range's slot to its cell**, the cell addressed through the page's pointer (ghost
48) and its offset. -/
theorem pgO_cellO (hp : On ρ k c) (H : LPre (X c ptr size stop si tail) fr [40])
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 8 (Out c) NoH pgO (PPb (X c ptr size stop si tail) fr c.s) g st) :
    Eventually ρ.tr (AtP k (X c ptr size stop si tail) cellO (PCb (X c ptr size stop si tail) fr c.s)) st := by
  obtain ⟨hg, -, -, -, -, -, -, -, -, h36, -, -⟩ := hA.p
  have hc : (X c ptr size stop si tail).t < 2 ^ 28 := H.tlt
  have eO : offS.eval (pgO.envAt k g st.data) = g 36 := by
    rw [h36]; exact offT_eval hg.t (by omega)
  refine hp.walk hA (obs_cut hp hA.p) wPgO ⟨trivial, trivial⟩ ⟨fun st' hl ↦ .done _
    (pgCell_leafA H (A := pgO) (B := cellO) (a22 := cellOA) (σx := [(48, .load 2 0 8)])
      ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ rfl hA rfl ok_pgOCell.1 ok_pgOCell.2.1
      (by show BinOp.apply .add .W64 _ (offS.eval _) = _; rw [eO]; rfl) hl.1 hl.2.2
      fun q hq ↦ ?_), trivial⟩
  rw [ok_pgOCell.2.2, List.mem_singleton] at hq
  subst hq
  refine ⟨rfl, rfl, ?_⟩
  have e33 : (cellO.envAt k (gOf σO (pgO.envAt k g st.data)) st'.data).vars 33 =
      BitVec.ofNat 64 (X c ptr size stop si tail).t := hg.t
  show BinOp.apply .add .W64 ((Sym.load 2 0 8).eval (pgO.envAt k g st.data))
      (offS.eval (cellO.envAt k (gOf σO (pgO.envAt k g st.data)) st'.data)) =
    BinOp.apply .add .W64 ((Sym.load 2 0 8).eval (pgO.envAt k g st.data))
      (offS.eval (pgO.envAt k g st.data))
  have e1 : offS.eval (cellO.envAt k (gOf σO (pgO.envAt k g st.data)) st'.data) =
      BitVec.ofNat 64 (32 * ((X c ptr size stop si tail).t % 65536)) := offT_eval e33 (by omega)
  have e2 : offS.eval (pgO.envAt k g st.data) =
      BitVec.ofNat 64 (32 * ((X c ptr size stop si tail).t % 65536)) := offT_eval hg.t (by omega)
  rw [e1, e2]

/-- **The own test**: from `own1`, the slot's cell at `cellO` (the first own range) or `cell` (the
second, or any other cell through `Segment::over`), or a stop entry in
`over`; a page past the table is dead (`ownPaged_page_lt`). -/
theorem own_run (hp : On ρ k c) (hO : OverE ρ c.rt c.S) (H : LPre (X c ptr size stop si tail) fr [40])
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 8 (Out c) NoH own1 (PF (X c ptr size stop si tail) fr c.s fun _ ↦ True) g st) :
    Eventually ρ.tr (fun st' ↦
      (∃ C ∈ [cellO, cell], AtP k (X c ptr size stop si tail) C (PCd c ptr size stop si tail C) st') ∨ ρ.Stp st') st := by
  have hg : Gh (X c ptr size stop si tail) g := hA.p.1
  have hc : (X c ptr size stop si tail).t < 2 ^ 28 := H.tlt
  obtain ⟨-, ho1, ho2, ho3⟩ := own_lt H.toHFrame
  have h33 : (own1.envAt k g st.data).vars 33 = BitVec.ofNat 64 (X c ptr size stop si tail).t := hg.t
  obtain ⟨eA, eB, -, eI⟩ := own_evals H (env := own1.envAt k g st.data) hg (.reg .rbp) (.reg .rax)
  have fl := ObsKit.flag2_low (env := own1.envAt k g st.data) (.reg .r13) (.reg .rax) h33 hg.own2
    hg.own3 (by omega) ho2 ho3
  have eF : (SBool.cmp .eq .W8 flagF (.lit 1)).not.eval (own1.envAt k g st.data) =
      (decide ((X c ptr size stop si tail).d.s.seg.own.2.1 ≤ (X c ptr size stop si tail).t) &&
        decide ((X c ptr size stop si tail).t < (X c ptr size stop si tail).d.s.seg.own.2.2)) := by
    show (!(SBool.cmp .eq .W8 flagF (.lit 1)).eval _) = _
    rw [ObsKit.eq1_eval fl, Bool.not_not]
  have toCell : ∀ st', AtP k (X c ptr size stop si tail) cell (PCb (X c ptr size stop si tail) fr c.s) st' →
      (∃ C ∈ [cellO, cell], AtP k (X c ptr size stop si tail) C (PCd c ptr size stop si tail C) st') ∨ ρ.Stp st' :=
    fun _ ⟨g', h⟩ ↦ .inl ⟨cell, by simp, g', at2_withP h ⟨h.p, fun h ↦ absurd h (by decide)⟩⟩
  have pg2_ : ∀ st', Match (own1.envAt k g st.data) wOwn1.S1 st'.data →
      st'.pc = Host.addrOf (k + 1738) →
      (X c ptr size stop si tail).d.s.seg.own.2.1 ≤ (X c ptr size stop si tail).t →
      (X c ptr size stop si tail).t < (X c ptr size stop si tail).d.s.seg.own.2.2 →
      (X c ptr size stop si tail).t / 65536 < (X c ptr size stop si tail).d.n →
      Eventually ρ.tr (fun st' ↦ (∃ C ∈ [cellO, cell],
        AtP k (X c ptr size stop si tail) C (PCd c ptr size stop si tail C) st') ∨ ρ.Stp st') st' :=
    fun st' hm hpc h1 h2 h3 ↦ by
      obtain ⟨_, hB⟩ := pg_leaf H (A := own1) (B := pg2) ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ rfl rfl hA
        rfl (a34 := rg wOwn1.S1 .r13) (a36 := rg wOwn1.S1 .rax) (a37 := rg wOwn1.S1 .rcx)
        ok_ownPg2.1 ok_ownPg2.2.1
        (by rw [ok_ownPg2.2.2.1]; exact offT_eval h33 (by omega))
        (by rw [ok_ownPg2.2.2.2]; exact idxT_eval h33 (by omega))
        (by rw [ok_ownFlag.1]; exact fl.trans (by simp [h1, h2])) (own_true2 ⟨h1, h2⟩) h3 hm hpc
      exact (pg2_cell hp H hB).monoR toCell
  have over_ : ∀ st', Match (own1.envAt k g st.data) wOwn1.S2 st'.data →
      Stop.Ok (own1.envAt k g st.data) k st' (.call overLabel 1429) →
      ((X c ptr size stop si tail).t < (X c ptr size stop si tail).d.s.seg.own.1.1 ∨
        (X c ptr size stop si tail).d.s.seg.own.1.2 ≤ (X c ptr size stop si tail).t) →
      ¬ ((X c ptr size stop si tail).d.s.seg.own.2.1 ≤ (X c ptr size stop si tail).t ∧
        (X c ptr size stop si tail).t < (X c ptr size stop si tail).d.s.seg.own.2.2) →
      Eventually ρ.tr (fun st' ↦ (∃ C ∈ [cellO, cell],
        AtP k (X c ptr size stop si tail) C (PCd c ptr size stop si tail C) st') ∨ ρ.Stp st') st' :=
    fun st' hm hpc h1 h2 ↦ by
      obtain ⟨hok, hlim, hcov, hrsp, hrdi, hrsi⟩ := ok_ownOver
      have hf : (decide ((X c ptr size stop si tail).d.s.seg.own.2.1 ≤ (X c ptr size stop si tail).t) &&
          decide ((X c ptr size stop si tail).t < (X c ptr size stop si tail).d.s.seg.own.2.2)) = false := by
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
      refine (over_leaf hp.full hp.hin hO H (A := own1) (B := overR) ⟨rfl, rfl, rfl⟩ rfl ⟨rfl, rfl, rfl⟩ rfl rfl
        hA rfl (.refl _) (own_false h1 h2) hok hlim hcov hrsp hrdi hrsi
        (by rw [ok_ownFlag.2]; exact fl.trans (by rw [hf]; rfl)) hm hpc).bindR fun st2 h ↦ ?_
      rcases h with ⟨_, hB⟩ | h
      · exact (overR_cell hp H hB).monoR toCell
      · exact .done _ (.inr h)
  have pgO_ : ∀ st', Match (own1.envAt k g st.data) wOwn1.S4 st'.data →
      st'.pc = Host.addrOf (k + 794) →
      (X c ptr size stop si tail).d.s.seg.own.1.1 ≤ (X c ptr size stop si tail).t →
      (X c ptr size stop si tail).t < (X c ptr size stop si tail).d.s.seg.own.1.2 →
      (X c ptr size stop si tail).t / 65536 < (X c ptr size stop si tail).d.n →
      Eventually ρ.tr (fun st' ↦ (∃ C ∈ [cellO, cell],
        AtP k (X c ptr size stop si tail) C (PCd c ptr size stop si tail C) st') ∨ ρ.Stp st') st' :=
    fun st' hm hpc h1 h2 h3 ↦ by
      obtain ⟨_, hB⟩ := pg_leaf H (A := own1) (B := pgO) ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ rfl rfl hA
        rfl (a34 := .lit 0) (a36 := offS) (a37 := rg wOwn1.S4 .rax) ok_ownPgO.1 ok_ownPgO.2.1
        (offT_eval h33 (by omega)) (by rw [ok_ownPgO.2.2]; exact idxT_eval h33 (by omega)) rfl
        (own_true1 ⟨h1, h2⟩) h3 hm hpc
      exact (pgO_cellO hp H hB).monoR fun _ ⟨g', h⟩ ↦
        .inl ⟨cellO, List.mem_cons_self, g', at2_withP h ⟨h.p, fun _ ↦ own_true1 ⟨h1, h2⟩⟩⟩
  refine hp.walk hA (obs_cut hp hA.p) wOwn1 ⟨trivial, trivial, rfl, trivial, trivial, rfl, trivial, trivial, trivial⟩
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;> intro st' ⟨hm, hcd, hpc⟩ <;>
    simp only [CondsOk, AllOf, eA, eB, eF, eI, Bool.and_eq_true, Bool.and_eq_false_iff,
      decide_eq_true_eq, decide_eq_false_iff_not, not_not, and_true] at hcd
  · exact absurd (ownPaged_page_lt H.toHFrame.ownPaged
      (own_true2 (t := (X c ptr size stop si tail).t) ⟨by omega, by omega⟩))
      (by simp only [pageCells]; omega)
  · exact pg2_ st' hm hpc (by omega) (by omega) (by omega)
  · exact over_ st' hm hpc (by omega) (by omega)
  · exact absurd (ownPaged_page_lt H.toHFrame.ownPaged
      (own_true2 (t := (X c ptr size stop si tail).t) ⟨by omega, by omega⟩))
      (by simp only [pageCells]; omega)
  · exact pg2_ st' hm hpc (by omega) (by omega) (by omega)
  · exact over_ st' hm hpc (by omega) (by omega)
  · exact absurd (ownPaged_page_lt H.toHFrame.ownPaged
      (own_true1 (t := (X c ptr size stop si tail).t) ⟨by omega, by omega⟩))
      (by simp only [pageCells]; omega)
  · exact pgO_ st' hm hpc (by omega) (by omega) (by omega)

/-! ## The slot's cell -/

omit [Host] in
theorem cell_dirty : ∀ x ∈ cell.dirty, x ∈ dirtyRs ∨ (x.1 = 2 ∧ x.2.2 ≤ 32) := by decide +kernel

omit [Host] in
theorem cellO_dirty : ∀ x ∈ cellO.dirty, x ∈ dirtyRs ∨ (x.1 = 2 ∧ x.2.2 ≤ 32) := by
  decide +kernel

omit [Host] in
/-- The new ghosts from the cell keep the kit's. -/
theorem σW_none : ∀ j, PutKit.KeptG j → σW.lookup j = none :=
  lookup_none (ks := [24, 25, 26]) rfl (by decide)

/-- **The state byte** at a cut over the slot's cell. -/
theorem state_load {C : Cut2} (hrs : C.rs = PutKit.rs ++ [(22, 32)])
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 8 (Out c) NoH C (PCb (X c ptr size stop si tail) fr c.s) g st) :
    (Sym.load 2 28 1).eval (C.envAt k g st.data) =
      BitVec.ofNat 64 (stateCode (sl (X c ptr size stop si tail)).1.state) := by
  obtain ⟨hg, -, -, -, -, -, hcell, -, -⟩ := hA.p
  have hb2 : (C.envAt k g st.data).base 2 = g 22 :=
    Env.base_eq (by rw [PutKit.regions_eq (k := k) (B := C) hrs hg]; rfl)
  exact load_word hb2 hcell.state

/-- **From the first own range's cell**: linked, given up; else kept. -/
theorem cellO_next (hp : On ρ k c) (H : LPre (X c ptr size stop si tail) fr [40])
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 8 (Out c) NoH cellO (PCd c ptr size stop si tail cellO) g st) :
    Eventually ρ.tr (AtP k (X c ptr size stop si tail) obs (OD (X c ptr size stop si tail) fr)) st := by
  have hA' := at2_withP (P' := PCb (X c ptr size stop si tail) fr c.s) hA hA.p.1
  have hown : c.s.own (c.fp + stop) = true := hA.p.2 rfl
  have hx := state_load (C := cellO) rfl hA'
  refine hp.walk hA (obs_cut hp hA.p) wCellO ⟨trivial, trivial, trivial⟩ ⟨?_, ?_, trivial⟩ <;>
    intro st' ⟨hm, hcd, hpc⟩ <;>
    simp only [CondsOk, AllOf, st1b_eval hx, decide_eq_true_eq, decide_eq_false_iff_not,
      and_true] at hcd
  · obtain ⟨hok, hcov, hw⟩ := ok_cellOAb
    exact .done _ (abandon_leaf H (A := cellO) (B := obs) ⟨rfl, rfl, rfl⟩ rfl cellO_dirty
      ⟨rfl, rfl, rfl⟩ rfl hA' (so_abandon hcd (.inl hown)) σW_none ⟨rfl, rfl, rfl⟩ hok hcov
      (by decide) hw hm hpc)
  · have hk : (sl (X c ptr size stop si tail)).1.state = .written ∨
        ((sl (X c ptr size stop si tail)).1.state = .unwritten ∧ c.s.own (c.fp + stop) = true) := by
      cases h : (sl (X c ptr size stop si tail)).1.state
      · exact .inr ⟨rfl, hown⟩
      · exact absurd h hcd
      · exact .inl rfl
    exact .done _ (keep_leaf H (A := cellO) (B := obs) ⟨rfl, rfl, rfl⟩ rfl cellO_dirty
      ⟨rfl, rfl, rfl⟩ rfl hA' (so_keep hk) σW_none ⟨rfl, rfl, rfl⟩ ok_cellOKeep.1 ok_cellOKeep.2
      (by decide) hm hpc)

/-- **From the slot's cell**: kept, given up, or an event `Unwritten(t)` (`ev`). -/
theorem cell_next (hp : On ρ k c) (HL : LPre (X c ptr size stop si tail) fr [40])
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 8 (Out c) NoH cell (PCd c ptr size stop si tail cell) g st) :
    Eventually ρ.tr (fun st' ↦
      AtP k (X c ptr size stop si tail) obs (OD (X c ptr size stop si tail) fr) st' ∨
      AtP k (X c ptr size stop si tail) ev (OE (X c ptr size stop si tail) fr) st') st := by
  have hA' := at2_withP (P' := PCb (X c ptr size stop si tail) fr c.s) hA hA.p.1
  obtain ⟨hg, -, σ2, h2, tb2, hs, -, -, hflag⟩ := hA'.p
  have hx := state_load (C := cell) rfl hA'
  have hb1 : (cell.envAt k g st.data).base 1 = c.sa :=
    Env.base_eq (by rw [PutKit.regions_eq (k := k) (B := cell) (rest := [(22, 32)]) rfl hg]; rfl)
  have hnx : (c.s.slot (X c ptr size stop si tail).t).2.seg.next = c.s.seg.next :=
    ObsKit.sl_next (X := X c ptr size stop si tail)
  have hS := hs.held.full.seg.next
  rw [hnx] at hS
  have hc : (X c ptr size stop si tail).t < 2 ^ 28 := HL.tlt
  have ht : (X c ptr size stop si tail).t = c.fp + stop := rfl
  have hn1 := wordAt_lt hS.1
  have hn2 := wordAt_lt hS.2
  have eN1 := ObsKit.belowL_eval (env := cell.envAt k g st.data) (L := .load 1 240 4) hg.t
    (load_word hb1 hS.1) (by omega) (by simpa using hn1)
  have eN2 := ObsKit.atLeastL_eval (env := cell.envAt k g st.data) (L := .load 1 244 4) hg.t
    (load_word hb1 hS.2) (by omega) (by simpa using hn2)
  have hown := flag_eval (env := cell.envAt k g st.data) hflag
  refine hp.walk hA (obs_cut hp hA.p) wCell ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;> intro st' ⟨hm, hcd, hpc⟩ <;>
    simp only [CondsOk, AllOf, st0_eval hx, st1_eval hx, hown, eN1, eN2, Bool.not_eq_true',
      Bool.not_eq_false', decide_eq_true_eq, decide_eq_false_iff_not, and_true] at hcd
  · -- unwritten, own: kept
    exact .done _ (.inl (keep_leaf HL (A := cell) (B := obs) ⟨rfl, rfl, rfl⟩ rfl cell_dirty
      ⟨rfl, rfl, rfl⟩ rfl hA' (so_keep (.inr ⟨hcd.2, hcd.1⟩)) σW_none ⟨rfl, rfl, rfl⟩
      ok_cellKeep.1 ok_cellKeep.2.2 (by decide) hm hpc))
  · -- unwritten, not own: an event
    exact .done _ (.inr (event_leaf HL (A := cell) (B := ev) ⟨rfl, rfl, rfl⟩ rfl cell_dirty
      ⟨rfl, rfl, rfl⟩ rfl hA' (evNext_of hcd.1 (.inl hcd.2)) σW_none ⟨rfl, rfl, rfl⟩
      ok_cellEv.1 ok_cellEv.2.2.2 (by decide) hm hpc))
  · -- written: kept
    have hw : (sl (X c ptr size stop si tail)).1.state = .written := by
      cases h : (sl (X c ptr size stop si tail)).1.state <;> simp_all
    exact .done _ (.inl (keep_leaf HL (A := cell) (B := obs) ⟨rfl, rfl, rfl⟩ rfl cell_dirty
      ⟨rfl, rfl, rfl⟩ rfl hA' (so_keep (.inl hw)) σW_none ⟨rfl, rfl, rfl⟩ ok_cellKeep.2.1
      ok_cellKeep.2.2 (by decide) hm hpc))
  · -- linked, own: given up
    obtain ⟨hok, -, hcov, hw, -⟩ := ok_cellAb
    exact .done _ (.inl (abandon_leaf HL (A := cell) (B := obs) ⟨rfl, rfl, rfl⟩ rfl cell_dirty
      ⟨rfl, rfl, rfl⟩ rfl hA' (so_abandon hcd.2.1 (.inl hcd.1)) σW_none ⟨rfl, rfl, rfl⟩ hok
      hcov (by decide) hw hm hpc))
  · -- linked, not own, below the next segment's first frame: an event
    have hr : inRange c.s.seg.next (c.fp + stop) = false :=
      Bool.eq_false_iff.2 fun h ↦ by simp [inRange] at h; omega
    exact .done _ (.inr (event_leaf HL (A := cell) (B := ev) ⟨rfl, rfl, rfl⟩ rfl cell_dirty
      ⟨rfl, rfl, rfl⟩ rfl hA' (evNext_of hcd.2.1 (.inr ⟨hcd.2.2.1, hr⟩)) σW_none ⟨rfl, rfl, rfl⟩
      ok_cellEv.2.1 ok_cellEv.2.2.2 (by decide) hm hpc))
  · -- linked, not own, at or past its end: an event
    have hr : inRange c.s.seg.next (c.fp + stop) = false :=
      Bool.eq_false_iff.2 fun h ↦ by simp [inRange] at h; omega
    exact .done _ (.inr (event_leaf HL (A := cell) (B := ev) ⟨rfl, rfl, rfl⟩ rfl cell_dirty
      ⟨rfl, rfl, rfl⟩ rfl hA' (evNext_of hcd.2.2.1 (.inr ⟨hcd.2.2.2.1, hr⟩)) σW_none
      ⟨rfl, rfl, rfl⟩ ok_cellEv.2.2.1 ok_cellEv.2.2.2 (by decide) hm hpc))
  · -- linked, not own, in the next segment's first frame: given up
    obtain ⟨-, hok, hcov, -, hw⟩ := ok_cellAb
    have hr : inRange c.s.seg.next (c.fp + stop) = true := by
      simp [inRange]; omega
    exact .done _ (.inl (abandon_leaf HL (A := cell) (B := obs) ⟨rfl, rfl, rfl⟩ rfl cell_dirty
      ⟨rfl, rfl, rfl⟩ rfl hA' (so_abandon hcd.2.2.2.1 (.inr ⟨hcd.2.2.1, hr⟩)) σW_none
      ⟨rfl, rfl, rfl⟩ hok hcov (by decide) hw hm hpc))

/-! ## The event -/

/-- **The event's `Vec`**: room, or `grow_one<Event>`, at `evR`. -/
theorem ev_next (hp : On ρ k c) (hG : GrowOneE ρ ProverAsm.Statement.RawVec.eventGrowOneSym 32 8 c.rt c.S)
    (H : LPre (X c ptr size stop si tail) fr [40]) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 8 (Out c) NoH ev (OE (X c ptr size stop si tail) fr) g st) :
    Eventually ρ.tr (fun st' ↦
      AtP k (X c ptr size stop si tail) evR (OG (X c ptr size stop si tail) fr) st' ∨ ρ.Stp st') st := by
  refine hp.walk hA (obs_cut hp hA.p) wEv ⟨trivial, rfl, trivial⟩ ⟨fun st' hl ↦ ?_, fun st' hl ↦ ?_, trivial⟩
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
    exact grow_leaf hp.full hp.hin hG H (A := ev) (B := evR) ⟨rfl, rfl, rfl⟩ rfl ⟨rfl, rfl, rfl⟩ rfl hA rfl hok
      hlim hcov hrsp hrdi hm (PutKit.full_of hcd.1) hpc

/-- **The event's slot**, at `evS`. -/
theorem evR_next (hp : On ρ k c) (H : LPre (X c ptr size stop si tail) fr [40])
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 8 (Out c) NoH evR (OG (X c ptr size stop si tail) fr) g st) :
    Eventually ρ.tr (AtP k (X c ptr size stop si tail) evS (OV (X c ptr size stop si tail) fr)) st :=
  hp.walk hA (obs_cut hp hA.p) wEvR ⟨trivial, trivial⟩ ⟨fun _ hl ↦ .done _
    (evSlot_leaf H (A := evR) (B := evS) ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ rfl rfl hA rfl rfl
      ok_evSlot.1 ok_evSlot.2 hl.1 hl.2.2), trivial⟩

/-- **`Unwritten(t)` pushed**: the observe done at `obs`. -/
theorem evS_next (hp : On ρ k c) (H : LPre (X c ptr size stop si tail) fr [40])
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 8 (Out c) NoH evS (OV (X c ptr size stop si tail) fr) g st) :
    Eventually ρ.tr (AtP k (X c ptr size stop si tail) obs (OD (X c ptr size stop si tail) fr)) st := by
  obtain ⟨hok, hcov, p0, p1, p2⟩ := ok_evPush
  exact hp.walk hA (obs_cut hp hA.p) wEvS ⟨trivial, trivial⟩ ⟨fun _ hl ↦ .done _
    (push_leaf H (A := evS) ⟨rfl, rfl, rfl⟩ rfl ⟨rfl, rfl, rfl⟩ rfl hA hok hcov p0 p1 p2 hl.1
      hl.2.2), trivial⟩

/-- **The observe**: from the own test, the observe done at `obs`, or a stop entry. -/
theorem obs_done (hp : On ρ k c) (hO : OverE ρ c.rt c.S)
    (hG : GrowOneE ρ ProverAsm.Statement.RawVec.eventGrowOneSym 32 8 c.rt c.S)
    (HL : LPre (X c ptr size stop si tail) fr [40]) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 8 (Out c) NoH own1 (PF (X c ptr size stop si tail) fr c.s fun _ ↦ True) g st) :
    Eventually ρ.tr (fun st' ↦
      AtP k (X c ptr size stop si tail) obs (OD (X c ptr size stop si tail) fr) st' ∨ ρ.Stp st') st :=
  ObsKit.obs_run (own_run hp hO HL hA)
    (fun C hC _ ⟨_, h⟩ ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
      rcases hC with rfl | rfl
      · exact (cellO_next hp HL h).monoR fun _ h ↦ .inl h
      · exact cell_next hp HL h)
    (fun _ ⟨_, h⟩ ↦ ev_next hp hG HL h) (fun _ ⟨_, h⟩ ↦ evR_next hp HL h)
    (fun _ ⟨_, h⟩ ↦ evS_next hp HL h)

/-! ## The entry -/

/-- **From the entry**: past `MAX_CELLS`, `OutOfMemory`'s exit or a stop entry (`err1_at`'s
`SpecQ`); below it, the own test (`own1`) with the entry's machine. -/
theorem entry_run (hp : On ρ k c) (hE : ExecErrorNewE ρ c.rt c.S) (H : Pre c nf)
    (hh : FramesAt c.m0.dmem c.q ptr size stop si tail) :
    Eventually ρ.tr (fun st ↦
      AllocKit.SpecQ ρ k AllocKit.framesExits c (AllocKit.framesE c.s c.fp nf ptr size stop si tail) st ∨
      (c.fp + stop < maxCells ∧
        AtP k (X c ptr size stop si tail) own1 (PF (X c ptr size stop si tail) fr c.s fun _ ↦ True) st))
      ⟨c.m0, Host.addrOf (k + 760)⟩ := by
  have hA := entry_at (k := k) H hh
  obtain ⟨hg, -, -⟩ := hA.p
  have ho := ObsKit.ogh hg
  have hfp : c.fp < 2 ^ 32 := H.locals.fpLt
  have hstop : stop < 2 ^ 32 := by simpa using wordAt_lt hh.2.2.1
  have h62 : PutKit.gE (X c ptr size stop si tail) 62 = BitVec.ofNat 64 stop :=
    ho.field 2 (by simp [fsK, fs])
  have hlt := AllocDyn.tLt_eval (j := 62) (env := E0 k c ptr size stop si tail) ho.fp h62
    (by omega) hstop
  refine hp.walk hA (On.hintC hg ho.q hp rfl (by decide) _) wEntry ⟨trivial, rfl, trivial⟩
    ⟨fun st' hl ↦ ?_, fun st' hl ↦ ?_, trivial⟩ <;> obtain ⟨hm, hcd, hpc⟩ := hl <;>
    simp only [CondsOk, AllOf, hlt, decide_eq_true_eq, decide_eq_false_iff_not, and_true] at hcd
  · have ht : c.fp + stop < maxCells := by rw [show maxCells = 268435456 from rfl]; exact hcd
    have hg' : Gh (X c ptr size stop si tail) (gOf (σT wEntry.S0) (E0 k c ptr size stop si tail)) := by
      refine PutKit.Gh.of_eq hg (fun j _ ↦ ?_) ObsKit.X_exOk
      by_cases hj : j = 33
      · subst hj
        show (rg wEntry.S0 .r12).eval _ = PutKit.gE (X c ptr size stop si tail) 33
        rw [ok_entryOwn.2.2, AllocDyn.t_eval (j := 62) ho.fp h62 hstop]
        exact hg.t.symm
      · have hj' : (j == 33) = false := by simpa using hj
        have e : sv (σT wEntry.S0) j = .var j := by simp [sv, σT, List.lookup, hj']
        show (sv (σT wEntry.S0) j).eval _ = PutKit.gE (X c ptr size stop si tail) j
        rw [e]
        rfl
    exact .done _ (.inr ⟨ht, _, PutKit.frame_leaf (lpre H ht) (A := entry) (B := own1)
      (restA := [(50, 32)]) rfl rfl hA (P' := PF (X c ptr size stop si tail) fr c.s fun _ ↦ True) id rfl
      (σ := σT wEntry.S0) (lim := limE) (p := 2) ok_entryOwn.1 ok_entryOwn.2.1
      (by decide) hg' hm hpc (fresh2_none (by decide))
      (fun q hq ↦ by simp [own1, mkCut] at hq)
      (PutKit.Shape.bd (lpre H ht) (B := own1) ⟨rfl, rfl, rfl⟩ hg') id⟩)
  · exact (err1_at hp hE H hh (by rw [show maxCells = 268435456 from rfl]; exact hcd) hm
      hpc).monoR fun _ h ↦ .inl h

end

end ProverX64V3Clmul.Execute.SegWalk.AllocFrames
