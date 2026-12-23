module

public import ProverX64V3Clmul.Execute.SegWalk.DigitDecomposeExp.Start.Setup
public import ProverX64V3Clmul.Execute.SegWalk.ObsKit.Observe

/-!
# `walk::<Segment>`'s `DigitDecomposeExp` handler (x86-64), the start cell's observe: the own test

As `Obs.Own`, over the second observe's piece (`X2`) and the machine `b` it observes (the value's
observe's, with `c.s`'s own ranges, `hbo`): from the own test (`own1`) to the slot's cell
(`PutKit.PCb … b`) at `cellO` or `cell` (`own_run`). The page table's bound (the bounds panic,
9665) is dead (`OwnPaged`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.DigitDecomposeExp.Start

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH)
open ProverX64V3Clmul.Execute.SegWalk.PutKit (PCtx Gh PF PPb PCb AtP LPre pg_leaf pgCell_leaf
  pgCell_leafA over_leaf cell_move own_evals offT_eval idxT_eval own_lt
  at2_withP)
open ProverX64V3Clmul.Execute.SegWalk.Arith.Put (own_false own_true1 own_true2)
open LeanVM.Prover

open ProverX64V3Clmul.Execute.SegWalk.DigitDecomposeExp.Obs (DHint rg offT flagE fr)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

/-- **At the slot's cell** (`cellO` or `cell`): `PutKit.PCb` over the entry's machine; at `cellO`
(the first own range's path) the cell own. -/
def PC [Kraken.Labels] (c : HCtx) (y : DHint) (t n : Nat) (b : SegMem GPow) (C : Cut2)
    (g : Nat → BitVec 64) (m : MachineData) : Prop :=
  PCb (X2 c y t n) fr b g m ∧ (C.i = 3452 → c.s.own t = true)

end

public section

variable [Host] {k : Nat} {c : HCtx} {y : DHint} {t n : Nat} {b : SegMem GPow}


/-- **The second range's slot to its cell.** -/
theorem pg2_cell (hp : Placed code k) (H : LPre (X2 c y t n) fr []) (hbo : b.seg.own = c.s.seg.own)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 8 (Out c) NoH pg2 (PPb (X2 c y t n) fr b) g st) :
    Eventually (step1 Host.exe) (AtP k (X2 c y t n) cell
      (PCb (X2 c y t n) fr b)) st :=
  hA.walk hp wPg2 ⟨trivial, trivial⟩ ⟨fun _ hl ↦ .done _
    (pgCell_leaf H (A := pg2) (B := cell) ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ rfl rfl hA hbo
      ok_pg2Cell.1 ok_pg2Cell.2.1 (by rw [ok_pg2Cell.2.2]; rfl) hl.1 hl.2.2), trivial⟩

/-- **Back from `Segment::over` to the cell.** -/
theorem overR_cell (hp : Placed code k) (H : LPre (X2 c y t n) fr []) (hbo : b.seg.own = c.s.seg.own)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 8 (Out c) NoH overR (PCb (X2 c y t n) fr b) g st) :
    Eventually (step1 Host.exe) (AtP k (X2 c y t n) cell
      (PCb (X2 c y t n) fr b)) st :=
  hA.walk hp wOverR ⟨trivial, trivial⟩ ⟨fun _ hl ↦ .done _
    (cell_move H (A := overR) (B := cell) ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ rfl hA hbo
      ok_overRCell.1 ok_overRCell.2 hl.1 hl.2.2), trivial⟩

/-- **The first range's slot to its cell**, the cell addressed through the page's pointer (ghost
48) and its offset (ghost 36). -/
theorem pgO_cellO (hp : Placed code k) (H : LPre (X2 c y t n) fr []) (hbo : b.seg.own = c.s.seg.own)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 8 (Out c) NoH pgO (PPb (X2 c y t n) fr b) g st) :
    Eventually (step1 Host.exe) (AtP k (X2 c y t n) cellO
      (PCb (X2 c y t n) fr b)) st := by
  obtain ⟨hg, -, -, -, -, -, -, -, -, h36, -, -⟩ := hA.p
  refine hA.walk hp wPgO ⟨trivial, trivial⟩ ⟨fun _ hl ↦ .done _
    (pgCell_leafA H (A := pgO) (B := cellO) ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ rfl hA hbo
      ok_pgOCellO.1 ok_pgOCellO.2.1 rfl hl.1 hl.2.2 fun q hq ↦ ?_), trivial⟩
  rw [ok_pgOCellO.2.2, List.mem_singleton] at hq
  subst hq
  refine ⟨rfl, rfl, ?_⟩
  show BinOp.apply .add .W64 _ (offT.eval (pgO.envAt k g st.data)) = BinOp.apply .add .W64 _ (g 36)
  rw [offT_eval hg.t (by have := H.tlt; omega), h36]
  rfl

/-- **The own test**: from `own1`, the slot's cell at `cellO` (the first own range) or `cell` (the
second, or any other cell through `Segment::over`), or a stop entry (`over`'s). -/
theorem own_run (hp : Placed code k) (hO : OverSpec c.rt c.S) (hpg : OwnPaged c)
    (H : LPre (X2 c y t n) fr []) (hbo : b.seg.own = c.s.seg.own) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 8 (Out c) NoH own1 (PF (X2 c y t n) fr b fun _ ↦ True) g st) :
    Eventually (step1 Host.exe) (fun st' ↦
      (∃ C ∈ [cellO, cell], AtP k (X2 c y t n) C (PC c y t n b C) st') ∨
      AtStop st') st := by
  have hg : Gh (X2 c y t n) g := hA.p.1
  have hc : (X2 c y t n).t < 2 ^ 28 := H.tlt
  obtain ⟨-, -, ho2, ho3⟩ := own_lt H.toHFrame
  have h33 : (own1.envAt k g st.data).vars 33 = BitVec.ofNat 64 (X2 c y t n).t := hg.t
  obtain ⟨eA, eB, -, eI⟩ := own_evals H (env := own1.envAt k g st.data) hg (.reg .rbp) (.reg .rax)
  have fl := ObsKit.flag2_low (env := own1.envAt k g st.data) (.reg .rbp) (.reg .rax) h33 hg.own2
    hg.own3 (by omega) ho2 ho3
  have eF : (SBool.cmp .eq .W8 flagE (.lit 1)).not.eval (own1.envAt k g st.data) =
      (decide ((X2 c y t n).d.s.seg.own.2.1 ≤ (X2 c y t n).t) &&
        decide ((X2 c y t n).t < (X2 c y t n).d.s.seg.own.2.2)) := by
    show (!(SBool.cmp .eq .W8 flagE (.lit 1)).eval _) = _
    rw [ObsKit.eq1_eval fl, Bool.not_not]
  have toCell : ∀ st', AtP k (X2 c y t n) cell (PCb (X2 c y t n) fr b) st' →
      (∃ C ∈ [cellO, cell], AtP k (X2 c y t n) C (PC c y t n b C) st') ∨
        AtStop st' := fun _ ⟨g', h⟩ ↦
    .inl ⟨cell, by simp, g', at2_withP h ⟨h.p, fun h ↦ absurd h (by decide)⟩⟩
  have pg2_ : ∀ st', Match (own1.envAt k g st.data) wOwn1.S1 st'.data →
      st'.pc = Host.addrOf (k + 3481) →
      (X2 c y t n).d.s.seg.own.2.1 ≤ (X2 c y t n).t → (X2 c y t n).t < (X2 c y t n).d.s.seg.own.2.2 →
      (X2 c y t n).t / 65536 < (X2 c y t n).d.n →
      Eventually (step1 Host.exe) (fun st' ↦ (∃ C ∈ [cellO, cell],
        AtP k (X2 c y t n) C (PC c y t n b C) st') ∨ AtStop st') st' :=
    fun st' hm hpc h1 h2 h3 ↦ by
      obtain ⟨_, hB⟩ := pg_leaf H (A := own1) (B := pg2) ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ rfl rfl hA
        hbo (a34 := rg wOwn1.S1 .rbp) (a36 := rg wOwn1.S1 .rax) (a37 := rg wOwn1.S1 .rcx)
        ok_own1Pg2.1 ok_own1Pg2.2.1
        (by rw [ok_own1Pg2.2.2.1]; exact offT_eval h33 (by omega))
        (by rw [ok_own1Pg2.2.2.2]; exact idxT_eval h33 (by omega))
        (by rw [ok_own1Flag.1]; exact fl.trans (by simp [h1, h2])) (own_true2 ⟨h1, h2⟩) h3 hm hpc
      exact (pg2_cell hp H hbo hB).mono toCell
  have over_ : ∀ st', Match (own1.envAt k g st.data) wOwn1.S2 st'.data →
      Stop.Ok (own1.envAt k g st.data) k st' (.call overLabel 3471) →
      ((X2 c y t n).t < (X2 c y t n).d.s.seg.own.1.1 ∨ (X2 c y t n).d.s.seg.own.1.2 ≤ (X2 c y t n).t) →
      ¬ ((X2 c y t n).d.s.seg.own.2.1 ≤ (X2 c y t n).t ∧ (X2 c y t n).t < (X2 c y t n).d.s.seg.own.2.2) →
      Eventually (step1 Host.exe) (fun st' ↦ (∃ C ∈ [cellO, cell],
        AtP k (X2 c y t n) C (PC c y t n b C) st') ∨ AtStop st') st' :=
    fun st' hm hpc h1 h2 ↦ by
      obtain ⟨hok, hlim, hcov, hrsp, hrdi, hrsi⟩ := ok_own1Over
      have hf : (decide ((X2 c y t n).d.s.seg.own.2.1 ≤ (X2 c y t n).t) &&
          decide ((X2 c y t n).t < (X2 c y t n).d.s.seg.own.2.2)) = false := by
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
      refine (over_leaf hO H (A := own1) (B := overR) ⟨rfl, rfl, rfl⟩ rfl ⟨rfl, rfl, rfl⟩ rfl rfl
        hA hbo (own_false h1 h2) hok hlim hcov hrsp hrdi hrsi
        (by rw [ok_own1Flag.2]; exact fl.trans (by rw [hf]; rfl)) hm hpc).bind fun st2 h ↦ ?_
      rcases h with ⟨_, hB⟩ | h
      · exact (overR_cell hp H hbo hB).mono toCell
      · exact .done _ (.inr h)
  have pgO_ : ∀ st', Match (own1.envAt k g st.data) wOwn1.S4 st'.data →
      st'.pc = Host.addrOf (k + 3449) →
      (X2 c y t n).d.s.seg.own.1.1 ≤ (X2 c y t n).t → (X2 c y t n).t < (X2 c y t n).d.s.seg.own.1.2 →
      (X2 c y t n).t / 65536 < (X2 c y t n).d.n →
      Eventually (step1 Host.exe) (fun st' ↦ (∃ C ∈ [cellO, cell],
        AtP k (X2 c y t n) C (PC c y t n b C) st') ∨ AtStop st') st' :=
    fun st' hm hpc h1 h2 h3 ↦ by
      obtain ⟨_, hB⟩ := pg_leaf H (A := own1) (B := pgO) ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ rfl rfl hA
        hbo (a34 := .lit 0) (a36 := offT) (a37 := rg wOwn1.S4 .rax) ok_own1PgO.1 ok_own1PgO.2.1
        (offT_eval h33 (by omega)) (by rw [ok_own1PgO.2.2]; exact idxT_eval h33 (by omega)) rfl
        (own_true1 ⟨h1, h2⟩) h3 hm hpc
      exact (pgO_cellO hp H hbo hB).mono fun _ ⟨g', h⟩ ↦
        .inl ⟨cellO, List.mem_cons_self, g', at2_withP h ⟨h.p, fun _ ↦ own_true1 ⟨h1, h2⟩⟩⟩
  refine hA.walk hp wOwn1 ⟨trivial, trivial, rfl, trivial, trivial, rfl, trivial, trivial, trivial⟩
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;> intro st' ⟨hm, hcd, hpc⟩ <;>
    simp only [CondsOk, AllOf, eA, eB, eF, eI, Bool.and_eq_true, Bool.and_eq_false_iff,
      decide_eq_true_eq, decide_eq_false_iff_not, not_not, and_true] at hcd
  · have : (X2 c y t n).t / pageCells < (X2 c y t n).d.n :=
      hpg _ (own_true2 (s := (X2 c y t n).d.s) (t := (X2 c y t n).t) ⟨by omega, by omega⟩)
    simp only [pageCells] at this
    omega
  · exact pg2_ st' hm hpc (by omega) (by omega) (by omega)
  · exact over_ st' hm hpc (by omega) (by omega)
  · have : (X2 c y t n).t / pageCells < (X2 c y t n).d.n :=
      hpg _ (own_true2 (s := (X2 c y t n).d.s) (t := (X2 c y t n).t) ⟨by omega, by omega⟩)
    simp only [pageCells] at this
    omega
  · exact pg2_ st' hm hpc (by omega) (by omega) (by omega)
  · exact over_ st' hm hpc (by omega) (by omega)
  · have : (X2 c y t n).t / pageCells < (X2 c y t n).d.n :=
      hpg _ (own_true1 (s := (X2 c y t n).d.s) (t := (X2 c y t n).t) ⟨by omega, by omega⟩)
    simp only [pageCells] at this
    omega
  · exact pgO_ st' hm hpc (by omega) (by omega) (by omega)

end

end ProverX64V3Clmul.Execute.SegWalk.DigitDecomposeExp.Start
