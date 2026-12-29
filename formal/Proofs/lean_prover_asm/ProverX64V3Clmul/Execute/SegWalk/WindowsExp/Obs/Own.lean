module

public import ProverX64V3Clmul.Execute.SegWalk.HintRun
public import ProverX64V3Clmul.Execute.SegWalk.WindowsExp.Obs.Entry
public import ProverX64V3Clmul.Execute.SegWalk.ObsKit.Observe

/-!
# `walk::<Segment>`'s `WindowsExp` handler (x86-64), to the puts: the own test

From the own test (`own1`, the entry's machine) to the slot's cell over the entry's machine
(`PutKit.PCb`): a cell of the first own range through its page's slot (`pgO`) to `cellO` (the cell
addressed through the page's pointer, `pgCell_leafA`); of the second through its slot (`pg2`) to
`cell` (`pgCell_leaf`); any other through `Segment::over` (`overR`) to `cell` (`cell_move`); the
page table's bound a stop entry (`own_run`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.WindowsExp.Obs


open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH)
open ProverX64V3Clmul.Execute.SegWalk.PutKit (PCtx Gh PF PPb PCb AtP LPre pg_leaf pgCell_leaf
  pgCell_leafA over_leaf cell_move own_evals offT_eval idxT_eval own_lt at2_withP)
open ProverX64V3Clmul.Execute.SegWalk.Arith.Put (own_false own_true1 own_true2)
open LeanVM.Prover

@[expose] public section

/-- **At the slot's cell** (`cellO` or `cell`): `PutKit.PCb` over the entry's machine; at `cellO`
(the first own range's path) the cell own. -/
def PC [Kraken.Labels] (c : HCtx) (value : Nat) (dest : Exec.BitsDest) (pos start width count : Nat) (C : Cut2)
    (g : Nat → BitVec 64) (m : MachineData) : Prop :=
  PCb (X c value dest pos start width count) fr c.s g m ∧ (C.i = 461 → c.s.own (c.fp + value) = true)

end

public section

variable [Host] {ρ : RunCfg} {k : Nat} {c : HCtx} {value pos start width count : Nat} {dest : Exec.BitsDest}

/-- **The second range's slot to its cell.** -/
theorem pg2_cell (hp : On ρ k c) (H : LPre (X c value dest pos start width count) fr os)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 8 (Out c) NoH pg2 (PPb (X c value dest pos start width count) fr c.s) g st) :
    Eventually ρ.tr (AtP k (X c value dest pos start width count) cell
      (PCb (X c value dest pos start width count) fr c.s)) st :=
  hp.walk hA (run_cut hp hA.p) wPg2 ⟨trivial, trivial⟩ ⟨fun _ hl ↦ .done _
    (pgCell_leaf H (A := pg2) (B := cell) ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ rfl rfl hA rfl
      ok_pg2Cell.1 ok_pg2Cell.2.1 (by rw [ok_pg2Cell.2.2]; rfl) hl.1 hl.2.2), trivial⟩

/-- **Back from `Segment::over` to the cell.** -/
theorem overR_cell (hp : On ρ k c) (H : LPre (X c value dest pos start width count) fr os)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 8 (Out c) NoH overR (PCb (X c value dest pos start width count) fr c.s) g st) :
    Eventually ρ.tr (AtP k (X c value dest pos start width count) cell
      (PCb (X c value dest pos start width count) fr c.s)) st :=
  hp.walk hA (run_cut hp hA.p) wOverR ⟨trivial, trivial⟩ ⟨fun _ hl ↦ .done _
    (cell_move H (A := overR) (B := cell) ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ rfl hA rfl
      ok_overRCell.1 ok_overRCell.2 hl.1 hl.2.2), trivial⟩

/-- **The first range's slot to its cell**, the cell addressed through the page's pointer (ghost
48) and its offset (ghost 36). -/
theorem pgO_cellO (hp : On ρ k c) (H : LPre (X c value dest pos start width count) fr os)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 8 (Out c) NoH pgO (PPb (X c value dest pos start width count) fr c.s) g st) :
    Eventually ρ.tr (AtP k (X c value dest pos start width count) cellO
      (PCb (X c value dest pos start width count) fr c.s)) st := by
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

/-- **The own test**: from `own1`, the slot's cell at `cellO` (the first own range) or `cell` (the
second, or any other cell through `Segment::over`), or a stop entry in
`over`; a page past the table is dead (`ownPaged_page_lt`). -/
theorem own_run (hp : On ρ k c) (hO : OverE ρ c.rt c.S)
    (H : LPre (X c value dest pos start width count) fr os) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 8 (Out c) NoH own1 (PF (X c value dest pos start width count) fr c.s fun _ ↦ True) g st) :
    Eventually ρ.tr (fun st' ↦
      (∃ C ∈ [cellO, cell], AtP k (X c value dest pos start width count) C (PC c value dest pos start width count C) st') ∨
      ρ.Stp st') st := by
  have hg : Gh (X c value dest pos start width count) g := hA.p.1
  have hc : (X c value dest pos start width count).t < 2 ^ 28 := H.tlt
  obtain ⟨-, -, ho2, ho3⟩ := own_lt H.toHFrame
  have h33 : (own1.envAt k g st.data).vars 33 = BitVec.ofNat 64 (X c value dest pos start width count).t := hg.t
  obtain ⟨eA, eB, -, eI⟩ := own_evals H (env := own1.envAt k g st.data) hg (.reg .r14) (.reg .rax)
  have fl := ObsKit.flag2_low (env := own1.envAt k g st.data) (.reg .r14) (.reg .rax) h33 hg.own2
    hg.own3 (by omega) ho2 ho3
  have eF : (SBool.cmp .eq .W8 flagE (.lit 1)).not.eval (own1.envAt k g st.data) =
      (decide ((X c value dest pos start width count).d.s.seg.own.2.1 ≤ (X c value dest pos start width count).t) &&
        decide ((X c value dest pos start width count).t < (X c value dest pos start width count).d.s.seg.own.2.2)) := by
    show (!(SBool.cmp .eq .W8 flagE (.lit 1)).eval _) = _
    rw [ObsKit.eq1_eval fl, Bool.not_not]
  have toCell : ∀ st', AtP k (X c value dest pos start width count) cell (PCb (X c value dest pos start width count) fr c.s) st' →
      (∃ C ∈ [cellO, cell], AtP k (X c value dest pos start width count) C (PC c value dest pos start width count C) st') ∨
        ρ.Stp st' := fun _ ⟨g', h⟩ ↦
    .inl ⟨cell, by simp, g', at2_withP h ⟨h.p, fun h ↦ absurd h (by decide)⟩⟩
  have pg2_ : ∀ st', Match (own1.envAt k g st.data) wOwn1.S1 st'.data →
      st'.pc = Host.addrOf (k + 1799) →
      (X c value dest pos start width count).d.s.seg.own.2.1 ≤ (X c value dest pos start width count).t → (X c value dest pos start width count).t < (X c value dest pos start width count).d.s.seg.own.2.2 →
      (X c value dest pos start width count).t / 65536 < (X c value dest pos start width count).d.n →
      Eventually ρ.tr (fun st' ↦ (∃ C ∈ [cellO, cell],
        AtP k (X c value dest pos start width count) C (PC c value dest pos start width count C) st') ∨ ρ.Stp st') st' :=
    fun st' hm hpc h1 h2 h3 ↦ by
      obtain ⟨_, hB⟩ := pg_leaf H (A := own1) (B := pg2) ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ rfl rfl hA
        rfl (a34 := rg wOwn1.S1 .r14) (a36 := rg wOwn1.S1 .rax) (a37 := rg wOwn1.S1 .rcx)
        ok_own1Pg2.1 ok_own1Pg2.2.1
        (by rw [ok_own1Pg2.2.2.1]; exact offT_eval h33 (by omega))
        (by rw [ok_own1Pg2.2.2.2]; exact idxT_eval h33 (by omega))
        (by rw [ok_own1Flag.1]; exact fl.trans (by simp [h1, h2])) (own_true2 ⟨h1, h2⟩) h3 hm hpc
      exact (pg2_cell hp H hB).monoR toCell
  have over_ : ∀ st', Match (own1.envAt k g st.data) wOwn1.S2 st'.data →
      Stop.Ok (own1.envAt k g st.data) k st' (.call overLabel 1494) →
      ((X c value dest pos start width count).t < (X c value dest pos start width count).d.s.seg.own.1.1 ∨ (X c value dest pos start width count).d.s.seg.own.1.2 ≤ (X c value dest pos start width count).t) →
      ¬ ((X c value dest pos start width count).d.s.seg.own.2.1 ≤ (X c value dest pos start width count).t ∧ (X c value dest pos start width count).t < (X c value dest pos start width count).d.s.seg.own.2.2) →
      Eventually ρ.tr (fun st' ↦ (∃ C ∈ [cellO, cell],
        AtP k (X c value dest pos start width count) C (PC c value dest pos start width count C) st') ∨ ρ.Stp st') st' :=
    fun st' hm hpc h1 h2 ↦ by
      obtain ⟨hok, hlim, hcov, hrsp, hrdi, hrsi⟩ := ok_own1Over
      have hf : (decide ((X c value dest pos start width count).d.s.seg.own.2.1 ≤ (X c value dest pos start width count).t) &&
          decide ((X c value dest pos start width count).t < (X c value dest pos start width count).d.s.seg.own.2.2)) = false := by
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
      refine (over_leaf hp.full hp.hin hO H (A := own1) (B := overR) ⟨rfl, rfl, rfl⟩ rfl ⟨rfl, rfl, rfl⟩ rfl rfl
        hA rfl (.refl _) (own_false h1 h2) hok hlim hcov hrsp hrdi hrsi
        (by rw [ok_own1Flag.2]; exact fl.trans (by rw [hf]; rfl)) hm hpc).bindR fun st2 h ↦ ?_
      rcases h with ⟨_, hB⟩ | h
      · exact (overR_cell hp H hB).monoR toCell
      · exact .done _ (.inr h)
  have pgO_ : ∀ st', Match (own1.envAt k g st.data) wOwn1.S4 st'.data →
      st'.pc = Host.addrOf (k + 458) →
      (X c value dest pos start width count).d.s.seg.own.1.1 ≤ (X c value dest pos start width count).t → (X c value dest pos start width count).t < (X c value dest pos start width count).d.s.seg.own.1.2 →
      (X c value dest pos start width count).t / 65536 < (X c value dest pos start width count).d.n →
      Eventually ρ.tr (fun st' ↦ (∃ C ∈ [cellO, cell],
        AtP k (X c value dest pos start width count) C (PC c value dest pos start width count C) st') ∨ ρ.Stp st') st' :=
    fun st' hm hpc h1 h2 h3 ↦ by
      obtain ⟨_, hB⟩ := pg_leaf H (A := own1) (B := pgO) ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ rfl rfl hA
        rfl (a34 := .lit 0) (a36 := offT) (a37 := rg wOwn1.S4 .rax) ok_own1PgO.1 ok_own1PgO.2.1
        (offT_eval h33 (by omega)) (by rw [ok_own1PgO.2.2]; exact idxT_eval h33 (by omega)) rfl
        (own_true1 ⟨h1, h2⟩) h3 hm hpc
      exact (pgO_cellO hp H hB).monoR fun _ ⟨g', h⟩ ↦
        .inl ⟨cellO, List.mem_cons_self, g', at2_withP h ⟨h.p, fun _ ↦ own_true1 ⟨h1, h2⟩⟩⟩
  refine hp.walk hA (run_cut hp hA.p) wOwn1 ⟨trivial, trivial, rfl, trivial, trivial, rfl, trivial, trivial, trivial⟩
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;> intro st' ⟨hm, hcd, hpc⟩ <;>
    simp only [CondsOk, AllOf, eA, eB, eF, eI, Bool.and_eq_true, Bool.and_eq_false_iff,
      decide_eq_true_eq, decide_eq_false_iff_not, not_not, and_true] at hcd
  · exact absurd (ownPaged_page_lt H.toHFrame.ownPaged
      (own_true2 (t := (X c value dest pos start width count).t) ⟨by omega, by omega⟩))
      (by simp only [pageCells]; omega)
  · exact pg2_ st' hm hpc (by omega) (by omega) (by omega)
  · exact over_ st' hm hpc (by omega) (by omega)
  · exact absurd (ownPaged_page_lt H.toHFrame.ownPaged
      (own_true2 (t := (X c value dest pos start width count).t) ⟨by omega, by omega⟩))
      (by simp only [pageCells]; omega)
  · exact pg2_ st' hm hpc (by omega) (by omega) (by omega)
  · exact over_ st' hm hpc (by omega) (by omega)
  · exact absurd (ownPaged_page_lt H.toHFrame.ownPaged
      (own_true1 (t := (X c value dest pos start width count).t) ⟨by omega, by omega⟩))
      (by simp only [pageCells]; omega)
  · exact pgO_ st' hm hpc (by omega) (by omega) (by omega)

end

end ProverX64V3Clmul.Execute.SegWalk.WindowsExp.Obs
