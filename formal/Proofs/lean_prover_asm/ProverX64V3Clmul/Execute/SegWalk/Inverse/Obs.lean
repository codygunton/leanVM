module

public import ProverX64V3Clmul.Execute.SegWalk.HintCert
public import ProverX64V3Clmul.Execute.SegWalk.Inverse.Setup
public import ProverX64V3Clmul.Execute.SegWalk.ObsKit.Observe
public import ProverX64V3Clmul.Execute.SegWalk.PutKit.Move
public import ProverX64V3Clmul.Execute.SegWalk.CellsKit.Arith
public import ProverX64V3Clmul.Execute.SegWalk.CellAddress.Err
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Get.Arith

/-!
# `walk::<Segment>`'s `Inverse` handler (x86-64): the observe of `value`'s cell

The piece `X c value dst` (`Inverse.Setup`) from the handler's entry:

- `entry_run`: `a = fp + value` below `MAX_CELLS`, the own test (`own1`) with the entry's
  machine; past it, `ExecError::new` and the error exit 9593, the machine as at the entry;
- `own_run`: from the own test, the slot's cell (`cellO` for the first own range, through the
  page's pointer; `cell` for the second; `overR` after `Segment::over`);
- `cellO_next`, `cell_next`: the cell's state decides (`GetKit`): kept, given up, an event;
- `ev_next`, `evR_next`, `evS_next`: the event pushed;
- `obs_done`: from the own test, the observe done at `obs` (`ObsKit.obs_run`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Inverse

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH toNat_ofNat_lt wordAt_lt niche_ne)
open ProverX64V3Clmul.Execute.SegWalk.PutKit (PCtx Gh PF PPb PCb AtP LPre pg_leaf pgCell_leaf
  pgCell_leafA over_leaf cell_move own_evals offT_eval idxT_eval own_lt at2_withP gE offT
  lookup_none flag_eval)
open ProverX64V3Clmul.Execute.SegWalk.GetKit (sl OD OE OG OV keep_leaf abandon_leaf event_leaf
  room_leaf grow_leaf evSlot_leaf push_leaf so_keep so_abandon evNext_of)
open ProverAsm.Model.Segments (inRange)
open ProverX64V3Clmul.Execute.SegWalk.Arith.Put (own_false own_true1 own_true2 load_word)
open ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Get (st0_eval st1_eval st1b_eval)
open ProverX64V3Clmul.Execute.SegWalk.ObsKit (ogh X_exOk)
open ProverAsm.Model.Execute (maxCells CellState)

public section

section
variable [Kraken.Labels] {env : Env}

/-- **The cell `fp + value`**, both `u32`s. -/
theorem aS_eval {fp v : Nat} (h55 : env.vars 55 = BitVec.ofNat 64 fp)
    (h60 : env.vars 60 = BitVec.ofNat 64 v) (hfp : fp < 2 ^ 32) (hv : v < 2 ^ 32) :
    aS.eval env = BitVec.ofNat 64 (fp + v) := by
  have hb : Sym.bytesOf (BitVec.ofNat 64 v) 0 4 = BitVec.ofNat 64 v := by
    unfold Sym.bytesOf
    rw [toNat_ofNat_lt (by omega), Nat.mul_zero, Nat.pow_zero, Nat.div_one,
      Nat.mod_eq_of_lt (show v < 2 ^ (8 * 4) by omega)]
  apply BitVec.eq_of_toNat_eq
  simp only [Sym.eval, BinOp.apply, UnOp.apply, low, ext, h55, h60, Width.bits,
    BitVec.setWidth_eq, BitVec.toNat_add, hb]
  rw [toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]

/-- **The first range's cell's alias** (`cellOSym`): the page's pointer plus the cell's offset. -/
theorem cellO_alias {E E' : Env} {t : Nat} (h33 : E'.vars 33 = BitVec.ofNat 64 t)
    (ht : t < 2 ^ 32) (h48 : E'.vars 48 = (Sym.load 2 0 8).eval E)
    (h36 : E.vars 36 = BitVec.ofNat 64 (cellBytes * (t % pageCells))) :
    cellOSym.eval E' = a22O.eval E := by
  have hoff : PutKit.offT.eval E' = BitVec.ofNat 64 (32 * (t % 65536)) := PutKit.offT_eval h33 ht
  show (mkAdd64 (mkAdd64 (.var 48) (mkBin .mul .W64 offS (.lit 1))) (.lit 0)).eval E' = _
  rw [eval_mkAdd64, eval_mkAdd64, eval_mkBin, show offS = PutKit.offT from rfl, hoff]
  show E'.vars 48 + BinOp.apply .mul .W64 _ (BitVec.ofNat 64 1) + BitVec.ofInt 64 0 =
    BinOp.apply .add .W64 _ (E.vars 36)
  rw [h48, h36]
  simp only [BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq, BitVec.mul_one]
  rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  rfl

end

theorem cell_dirty : ∀ x ∈ cell.dirty, x ∈ dirtyRs ∨ (x.1 = 2 ∧ x.2.2 ≤ 32) := by decide +kernel

theorem overR_dirty : ∀ x ∈ overR.dirty, x ∈ dirtyRs ∨ (x.1 = 2 ∧ x.2.2 ≤ 32) := by
  decide +kernel

theorem cellO_dirty : ∀ x ∈ cellO.dirty, x ∈ dirtyRs ∨ (x.1 = 2 ∧ x.2.2 ≤ 32) := by
  decide +kernel

/-- The new ghosts from the cell keep the kit's. -/
theorem σW_none : ∀ j, PutKit.KeptG j → σW.lookup j = none :=
  lookup_none (ks := [24, 25, 26]) rfl (by decide)

variable [Host] {ρ : RunCfg} {k : Nat} {c : HCtx} {value dst : Nat}

/-! ## The entry -/

/-- **From the entry**: `a = fp + value` below `MAX_CELLS`, the own test (`own1`) with the
entry's machine; past it, `ExecError::new` and the error exit 9593 (`OutOfMemory`), the machine
as at the entry, the error's first 12 bytes in RAX and EBX; or a stop entry in the call. -/
theorem entry_run (hp : On ρ k c) (hE : ExecErrorNewE ρ c.rt c.S)
    (H : ObsKit.OPre c 12 (fs value dst)) :
    Eventually ρ.tr (fun st ↦
      (st.pc = Host.addrOf (k + 9593) ∧ maxCells ≤ c.fp + value ∧
        ErrOut c (fw c) kept c.s (CellAddress.ErrIn c .rax .rbx FrameAddress.outOfMemoryTag)
          st.data) ∨
      (c.fp + value < maxCells ∧ AtP k (X c value dst) own1 (PE c value dst) st) ∨
      ρ.Stp st) ⟨c.m0, Host.addrOf (k + 310)⟩ := by
  have hA := entry_at (k := k) H
  have hg : Gh (X c value dst) (gE (X c value dst)) := hA.p.1
  have ho := ogh hg
  obtain ⟨hfp, hv, -⟩ := nums H
  have h60 : gE (X c value dst) 60 = BitVec.ofNat 64 value := ho.field 0 (by simp [fs])
  have haS := aS_eval (env := entry.envAt k (gE (X c value dst)) c.m0) ho.fp h60 hfp hv
  have hlt : (SBool.cmp .ult .W64 aS (.lit 268435456)).eval (entry.envAt k (gE (X c value dst)) c.m0) =
      decide (c.fp + value < 268435456) :=
    CellsKit.cellLt_eval haS (by omega)
  refine hp.walk hA (On.hintC hg ho.q hp rfl (by decide) _) wEntry ⟨trivial, rfl, trivial⟩
    ⟨fun st' hl ↦ ?_, fun st' hl ↦ ?_, trivial⟩ <;> obtain ⟨hm, hcd, hpc⟩ := hl <;>
    simp only [CondsOk, AllOf, hlt, decide_eq_true_eq, decide_eq_false_iff_not, and_true] at hcd
  · -- `a < MAX_CELLS`: the own test.
    have ht : c.fp + value < maxCells := hcd
    have hg' : Gh (X c value dst) (gOf [(33, aS)] (entry.envAt k (gE (X c value dst)) c.m0)) := by
      refine PutKit.Gh.of_eq hg (fun j _ ↦ ?_) X_exOk
      by_cases hj : j = 33
      · subst hj
        show aS.eval _ = gE (X c value dst) 33
        rw [haS]
        exact hg.t.symm
      · have hj' : (j == 33) = false := by simpa using hj
        show (sv [(33, aS)] j).eval _ = gE (X c value dst) j
        simp only [sv, List.lookup, hj', Option.getD_none]
        rfl
    exact .done _ (.inr (.inl ⟨ht, _, PutKit.frame_leaf (lpre H ht) (A := entry) (B := own1)
      (restA := [(50, 12)]) rfl rfl hA (P' := PE c value dst) id rfl
      (σ := [(33, aS)]) (lim := []) (p := 2) ok_entryOwn.1 ok_entryOwn.2
      (fun q hq ↦ by cases hq) hg' hm hpc (fresh2_none (by decide))
      (fun q hq ↦ by cases hq) (fun q hq ↦ by cases hq) id⟩))
  · -- `a ≥ MAX_CELLS`: `ExecError::new`, then the error exit 9593.
    have hge : maxCells ≤ c.fp + value := by simpa [maxCells] using hcd
    obtain ⟨hok, hlim, hcov, hrsp, hrdi, hrcx, hrsi, htag⟩ := ok_entryErr
    refine (ObsKit.err_leaf hp.ok hp.full hp.hin (X := X c value dst) (fr := fr) (B := afterErr1)
      (restA := [(50, 12)]) (tag := 6) hE H.toPieceCore (PutKit.frIn_of H.toHFrame fr_ok)
      rfl rfl rfl hA (hint_mapped H rfl hg) hA.p rfl hm hpc rfl hok hlim limErr_ok hcov hrsp hrdi
      hrcx hrsi ho.prog htag (by decide) (by decide) rfl rfl rfl).bindR fun st2 h2 ↦ ?_
    rcases h2 with h2 | h2
    · refine hp.walk h2 (obs_cut hp h2.p) wAfterErr1 ⟨trivial, trivial, trivial⟩
        ⟨fun st3 hl ↦ ?_, fun st3 hl ↦ ?_, trivial⟩
      · obtain ⟨hm3, -, hpc3⟩ := hl
        obtain ⟨hB, hEo⟩ := ObsKit.err_exit (fwRs := fwRs) (A := afterErr1) (E := exitErr)
          H.toHFrame h2 hm3 hpc3 ok_err1Exit.1 ok_err1Exit.2 rfl rfl rfl rfl rfl dirty_ok
        have h0 : (exitErr.envAt k (gOf [] (afterErr1.envAt k (gC [] [] errRes (entry.envAt k (gE (X c value dst)) c.m0) st2.data) st2.data))
            st3.data).regions[0]? =
            some (c.R - 8#64, FrameAddress.frameBytes + 8) := by
          rw [PutKit.regions_rs (k := k) (B := exitErr) (rest := []) rfl]
          exact congrArg (fun x ↦ some (x, 2808)) hB.p.1
        have hR := errIn_of (ra := .rax) (rb := .rbx) hB h0 (by decide) (by decide)
          rfl rfl
        exact .done _ (.inl ⟨hpc3, hge, { hEo with err := ErrBodyS.res (c := c) hEo.err fun _ h ↦ ⟨h, hR⟩ }⟩)
      · obtain ⟨-, hc, -⟩ := hl
        have h0 : (SBool.not (SBool.cmp .eq .W64 (.var 40) (.lit 18446744073709551615))).eval
            (afterErr1.envAt k (gC [] [] errRes (entry.envAt k (gE (X c value dst)) c.m0) st2.data)
              st2.data) = false := hc.1
        rw [niche_ne h2.p.2.2.1] at h0
        exact absurd h0 (by decide)
    · exact .done _ (.inr (.inr h2))

/-! ## The own test -/

/-- **At the slot's cell** (`cellO`, `cell` or `overR`): `PutKit.PCb` over the entry's machine; at
`cellO` (the first own range's path) the cell own. -/
def PC [Kraken.Labels] (c : HCtx) (value dst : Nat) (C : Cut2) (g : Nat → BitVec 64)
    (m : MachineData) : Prop :=
  PCb (X c value dst) fr c.s g m ∧ (C.i = cellO.i → c.s.own (c.fp + value) = true)

/-- **The second range's slot to its cell.** -/
theorem pg2_cell (hp : On ρ k c) (H : LPre (X c value dst) fr []) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 8 (Out c) NoH pg2 (PPb (X c value dst) fr c.s) g st) :
    Eventually ρ.tr (AtP k (X c value dst) cell (PCb (X c value dst) fr c.s)) st :=
  hp.walk hA (obs_cut hp hA.p) wPg2 ⟨trivial, trivial⟩ ⟨fun _ hl ↦ .done _
    (pgCell_leaf H (A := pg2) (B := cell) ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ rfl rfl hA rfl
      ok_pg2Cell.1 ok_pg2Cell.2.1 (by rw [ok_pg2Cell.2.2]; rfl) hl.1 hl.2.2), trivial⟩

/-- **The first range's slot to its cell**, addressed through the page's pointer (ghost 48) and
the cell's offset. -/
theorem pgO_cellO (hp : On ρ k c) (H : LPre (X c value dst) fr []) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 8 (Out c) NoH pgO (PPb (X c value dst) fr c.s) g st) :
    Eventually ρ.tr (AtP k (X c value dst) cellO (PCb (X c value dst) fr c.s)) st := by
  obtain ⟨hg, -, -, -, -, -, -, -, -, h36, -, -⟩ := hA.p
  refine hp.walk hA (obs_cut hp hA.p) wPgO ⟨trivial, trivial⟩ ⟨fun st' hl ↦ .done _
    (pgCell_leafA H (A := pgO) (B := cellO) ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ rfl hA rfl
      ok_pgOCell.1 ok_pgOCell.2.1 rfl hl.1 hl.2.2 fun q hq ↦ ?_), trivial⟩
  simp only [cellO, mkCut, List.mem_singleton] at hq
  subst hq
  exact ⟨rfl, rfl, cellO_alias (t := (X c value dst).t) hg.t (by have := H.tlt; omega)
    (by show (rg wPgO.S0 .rax).eval _ = _; rw [ok_pgOCell.2.2]) h36⟩

/-- **The own test**: from `own1`, the slot's cell at `cellO` (the first own range), `cell` (the
second) or `overR` (any other, through `Segment::over`), or a stop entry in
`over`; a page past the table is dead (`ownPaged_page_lt`). -/
theorem own_run (hp : On ρ k c) (hO : OverE ρ c.rt c.S) (H : LPre (X c value dst) fr [])
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 8 (Out c) NoH own1 (PE c value dst) g st) :
    Eventually ρ.tr (fun st' ↦
      (∃ C ∈ [cellO, cell, overR], AtP k (X c value dst) C (PC c value dst C) st') ∨
      ρ.Stp st') st := by
  have hg : Gh (X c value dst) g := hA.p.1
  have hc : (X c value dst).t < 2 ^ 28 := H.tlt
  obtain ⟨-, -, ho2, ho3⟩ := own_lt H.toHFrame
  have h33 : (own1.envAt k g st.data).vars 33 = BitVec.ofNat 64 (X c value dst).t := hg.t
  obtain ⟨eA, eB, -, eI⟩ := own_evals H (env := own1.envAt k g st.data) hg (.reg .rbp) (.reg .rax)
  have fl := ObsKit.flag2_low (env := own1.envAt k g st.data) (.reg .rbp) (.reg .rax) h33 hg.own2
    hg.own3 (by omega) ho2 ho3
  have eF : (SBool.cmp .eq .W8 flagE (.lit 1)).not.eval (own1.envAt k g st.data) =
      (decide ((X c value dst).d.s.seg.own.2.1 ≤ (X c value dst).t) &&
        decide ((X c value dst).t < (X c value dst).d.s.seg.own.2.2)) := by
    show (!(SBool.cmp .eq .W8 flagE (.lit 1)).eval _) = _
    rw [ObsKit.eq1_eval fl, Bool.not_not]
  have toC : ∀ C ∈ [cellO, cell, overR], C.i ≠ cellO.i → ∀ st',
      AtP k (X c value dst) C (PCb (X c value dst) fr c.s) st' →
      (∃ C ∈ [cellO, cell, overR], AtP k (X c value dst) C (PC c value dst C) st') ∨
        ρ.Stp st' := fun C hC hne _ ⟨g', h⟩ ↦
    .inl ⟨C, hC, g', at2_withP h ⟨h.p, fun h ↦ absurd h hne⟩⟩
  have pg2_ : ∀ st', Match (own1.envAt k g st.data) wOwn1.S1 st'.data →
      st'.pc = Host.addrOf (k + pg2.i) →
      (X c value dst).d.s.seg.own.2.1 ≤ (X c value dst).t →
      (X c value dst).t < (X c value dst).d.s.seg.own.2.2 →
      (X c value dst).t / 65536 < (X c value dst).d.n →
      Eventually ρ.tr (fun st' ↦ (∃ C ∈ [cellO, cell, overR],
        AtP k (X c value dst) C (PC c value dst C) st') ∨ ρ.Stp st') st' :=
    fun st' hm hpc h1 h2 h3 ↦ by
      obtain ⟨_, hB⟩ := pg_leaf H (A := own1) (B := pg2) ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ rfl rfl hA
        rfl (a34 := rg wOwn1.S1 .rbp) (a36 := rg wOwn1.S1 .rax) (a37 := rg wOwn1.S1 .rcx)
        ok_ownPg2.1 ok_ownPg2.2.1
        (by rw [ok_ownPg2.2.2.1]; exact offT_eval h33 (by omega))
        (by rw [ok_ownPg2.2.2.2]; exact idxT_eval h33 (by omega))
        (by rw [ok_ownFlag.1]; exact fl.trans (by simp [h1, h2])) (own_true2 ⟨h1, h2⟩) h3 hm hpc
      exact (pg2_cell hp H hB).monoR (toC cell (by simp) (by decide))
  have over_ : ∀ st', Match (own1.envAt k g st.data) wOwn1.S2 st'.data →
      Stop.Ok (own1.envAt k g st.data) k st' (.call overLabel overR.i) →
      ((X c value dst).t < (X c value dst).d.s.seg.own.1.1 ∨
        (X c value dst).d.s.seg.own.1.2 ≤ (X c value dst).t) →
      ¬ ((X c value dst).d.s.seg.own.2.1 ≤ (X c value dst).t ∧
        (X c value dst).t < (X c value dst).d.s.seg.own.2.2) →
      Eventually ρ.tr (fun st' ↦ (∃ C ∈ [cellO, cell, overR],
        AtP k (X c value dst) C (PC c value dst C) st') ∨ ρ.Stp st') st' :=
    fun st' hm hpc h1 h2 ↦ by
      obtain ⟨hok, hlim, hcov, hrsp, hrdi, hrsi⟩ := ok_ownOver
      have hf : (decide ((X c value dst).d.s.seg.own.2.1 ≤ (X c value dst).t) &&
          decide ((X c value dst).t < (X c value dst).d.s.seg.own.2.2)) = false := by
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
      refine (over_leaf hp.full hp.hin hO H (A := own1) (B := overR) ⟨rfl, rfl, rfl⟩ rfl ⟨rfl, rfl, rfl⟩ rfl rfl
        hA rfl (.refl _) (own_false h1 h2) hok hlim hcov hrsp hrdi hrsi
        (by rw [ok_ownFlag.2]; exact fl.trans (by rw [hf]; rfl)) hm hpc).bindR fun st2 h ↦ ?_
      rcases h with hB | h
      · exact .done _ (toC overR (by simp) (by decide) st2 hB)
      · exact .done _ (.inr h)
  have pgO_ : ∀ st', Match (own1.envAt k g st.data) wOwn1.S4 st'.data →
      st'.pc = Host.addrOf (k + pgO.i) →
      (X c value dst).d.s.seg.own.1.1 ≤ (X c value dst).t →
      (X c value dst).t < (X c value dst).d.s.seg.own.1.2 →
      (X c value dst).t / 65536 < (X c value dst).d.n →
      Eventually ρ.tr (fun st' ↦ (∃ C ∈ [cellO, cell, overR],
        AtP k (X c value dst) C (PC c value dst C) st') ∨ ρ.Stp st') st' :=
    fun st' hm hpc h1 h2 h3 ↦ by
      obtain ⟨_, hB⟩ := pg_leaf H (A := own1) (B := pgO) ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ rfl rfl hA
        rfl (a34 := .lit 0) (a36 := offT) (a37 := rg wOwn1.S4 .rax) ok_ownPgO.1 ok_ownPgO.2.1
        (offT_eval h33 (by omega)) (by rw [ok_ownPgO.2.2]; exact idxT_eval h33 (by omega)) rfl
        (own_true1 ⟨h1, h2⟩) h3 hm hpc
      exact (pgO_cellO hp H hB).monoR fun _ ⟨g', h⟩ ↦
        .inl ⟨cellO, List.mem_cons_self, g', at2_withP h ⟨h.p, fun _ ↦ own_true1 ⟨h1, h2⟩⟩⟩
  refine hp.walk hA (obs_cut hp hA.p) wOwn1 ⟨trivial, trivial, rfl, trivial, trivial, rfl, trivial, trivial, trivial⟩
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;> intro st' ⟨hm, hcd, hpc⟩ <;>
    simp only [CondsOk, AllOf, eA, eB, eF, eI, Bool.and_eq_true, Bool.and_eq_false_iff,
      decide_eq_true_eq, decide_eq_false_iff_not, not_not, and_true] at hcd
  · exact absurd (ownPaged_page_lt H.toHFrame.ownPaged
      (own_true2 (t := (X c value dst).t) ⟨by omega, by omega⟩))
      (by simp only [pageCells]; omega)
  · exact pg2_ st' hm hpc (by omega) (by omega) (by omega)
  · exact over_ st' hm hpc (by omega) (by omega)
  · exact absurd (ownPaged_page_lt H.toHFrame.ownPaged
      (own_true2 (t := (X c value dst).t) ⟨by omega, by omega⟩))
      (by simp only [pageCells]; omega)
  · exact pg2_ st' hm hpc (by omega) (by omega) (by omega)
  · exact over_ st' hm hpc (by omega) (by omega)
  · exact absurd (ownPaged_page_lt H.toHFrame.ownPaged
      (own_true1 (t := (X c value dst).t) ⟨by omega, by omega⟩))
      (by simp only [pageCells]; omega)
  · exact pgO_ st' hm hpc (by omega) (by omega) (by omega)

/-! ## The cell's state -/

/-- **The state byte** at a cut over the slot's cell. -/
theorem state_load {C : Cut2} (hrs : C.rs = PutKit.rs ++ [(22, 32)])
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 8 (Out c) NoH C (PCb (X c value dst) fr c.s) g st) :
    (Sym.load 2 28 1).eval (C.envAt k g st.data) =
      BitVec.ofNat 64 (stateCode (sl (X c value dst)).1.state) := by
  obtain ⟨hg, -, -, -, -, -, hcell, -, -⟩ := hA.p
  have hb2 : (C.envAt k g st.data).base 2 = g 22 :=
    Env.base_eq (by rw [PutKit.regions_eq (k := k) (B := C) hrs hg]; rfl)
  exact load_word hb2 hcell.state

/-- **From the first own range's cell**: linked, given up; else kept. -/
theorem cellO_next (hp : On ρ k c) (H : LPre (X c value dst) fr []) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 8 (Out c) NoH cellO (PC c value dst cellO) g st) :
    Eventually ρ.tr (AtP k (X c value dst) obs (OD (X c value dst) fr)) st := by
  have hA' := at2_withP (P' := PCb (X c value dst) fr c.s) hA hA.p.1
  have hown : c.s.own (c.fp + value) = true := hA.p.2 rfl
  have hx := state_load (C := cellO) rfl hA'
  refine hp.walk hA (obs_cut hp hA.p) wCellO ⟨trivial, trivial, trivial⟩ ⟨?_, ?_, trivial⟩ <;>
    intro st' ⟨hm, hcd, hpc⟩ <;>
    simp only [CondsOk, AllOf, st1b_eval hx, decide_eq_true_eq, decide_eq_false_iff_not,
      and_true] at hcd
  · obtain ⟨hok, hcov, hw⟩ := ok_cellOAb
    exact .done _ (abandon_leaf H (A := cellO) (B := obs) ⟨rfl, rfl, rfl⟩ rfl cellO_dirty
      ⟨rfl, rfl, rfl⟩ rfl hA' (so_abandon hcd (.inl hown)) σW_none ⟨rfl, rfl, rfl⟩ hok hcov
      (fun _ h ↦ by cases h) hw hm hpc)
  · have hk : (sl (X c value dst)).1.state = .written ∨
        ((sl (X c value dst)).1.state = .unwritten ∧ c.s.own (c.fp + value) = true) := by
      cases h : (sl (X c value dst)).1.state
      · exact .inr ⟨rfl, hown⟩
      · exact absurd h hcd
      · exact .inl rfl
    exact .done _ (keep_leaf H (A := cellO) (B := obs) ⟨rfl, rfl, rfl⟩ rfl cellO_dirty
      ⟨rfl, rfl, rfl⟩ rfl hA' (so_keep hk) σW_none ⟨rfl, rfl, rfl⟩ ok_cellOKeep.1 ok_cellOKeep.2
      (fun _ h ↦ by cases h) hm hpc)


/-- **Back from `Segment::over` to the cell.** -/
theorem overR_cell (hp : On ρ k c) (H : LPre (X c value dst) fr []) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 8 (Out c) NoH overR (PCb (X c value dst) fr c.s) g st) :
    Eventually ρ.tr (AtP k (X c value dst) cell (PCb (X c value dst) fr c.s)) st :=
  hp.walk hA (obs_cut hp hA.p) wOverR ⟨trivial, trivial⟩ ⟨fun _ hl ↦ .done _
    (cell_move H (A := overR) (B := cell) ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ rfl hA rfl
      ok_overRCell.1 ok_overRCell.2 hl.1 hl.2.2), trivial⟩

/-- **From the slot's cell**: kept, given up, or an event `Unwritten(a)` (`ev`). -/
theorem cell_next (hp : On ρ k c) (HL : LPre (X c value dst) fr []) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 8 (Out c) NoH cell (PCb (X c value dst) fr c.s) g st) :
    Eventually ρ.tr (fun st' ↦
      AtP k (X c value dst) obs (OD (X c value dst) fr) st' ∨
      AtP k (X c value dst) ev (OE (X c value dst) fr) st') st := by
  obtain ⟨hg, -, σ2, h2, tb2, hs, -, -, hflag⟩ := hA.p
  have hx := state_load (C := cell) rfl hA
  have hb1 : (cell.envAt k g st.data).base 1 = c.sa :=
    Env.base_eq (by rw [PutKit.regions_eq (k := k) (B := cell) (rest := [(22, 32)]) rfl hg]; rfl)
  have hnx : (c.s.slot (X c value dst).t).2.seg.next = c.s.seg.next :=
    ObsKit.sl_next (X := X c value dst)
  have hS := hs.held.full.seg.next
  rw [hnx] at hS
  have hc : (X c value dst).t < 2 ^ 28 := HL.tlt
  have ht : (X c value dst).t = c.fp + value := rfl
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
      ⟨rfl, rfl, rfl⟩ rfl hA (so_keep (.inr ⟨hcd.2, hcd.1⟩)) σW_none ⟨rfl, rfl, rfl⟩
      ok_cellKeep.1 ok_cellKeep.2.2 (fun _ h ↦ by cases h) hm hpc))
  · -- unwritten, not own: an event
    exact .done _ (.inr (event_leaf HL (A := cell) (B := ev) ⟨rfl, rfl, rfl⟩ rfl cell_dirty
      ⟨rfl, rfl, rfl⟩ rfl hA (evNext_of hcd.1 (.inl hcd.2)) σW_none ⟨rfl, rfl, rfl⟩
      ok_cellEv.1 ok_cellEv.2.2.2 (fun _ h ↦ by cases h) hm hpc))
  · -- written: kept
    have hw : (sl (X c value dst)).1.state = .written := by
      cases h : (sl (X c value dst)).1.state <;> simp_all
    exact .done _ (.inl (keep_leaf HL (A := cell) (B := obs) ⟨rfl, rfl, rfl⟩ rfl cell_dirty
      ⟨rfl, rfl, rfl⟩ rfl hA (so_keep (.inl hw)) σW_none ⟨rfl, rfl, rfl⟩ ok_cellKeep.2.1
      ok_cellKeep.2.2 (fun _ h ↦ by cases h) hm hpc))
  · -- linked, own: given up
    obtain ⟨hok, -, hcov, hw, -⟩ := ok_cellAb
    exact .done _ (.inl (abandon_leaf HL (A := cell) (B := obs) ⟨rfl, rfl, rfl⟩ rfl cell_dirty
      ⟨rfl, rfl, rfl⟩ rfl hA (so_abandon hcd.2.1 (.inl hcd.1)) σW_none ⟨rfl, rfl, rfl⟩ hok
      hcov (fun _ h ↦ by cases h) hw hm hpc))
  · -- linked, not own, below the next segment's first frame: an event
    have hr : inRange c.s.seg.next (c.fp + value) = false :=
      Bool.eq_false_iff.2 fun h ↦ by simp [inRange] at h; omega
    exact .done _ (.inr (event_leaf HL (A := cell) (B := ev) ⟨rfl, rfl, rfl⟩ rfl cell_dirty
      ⟨rfl, rfl, rfl⟩ rfl hA (evNext_of hcd.2.1 (.inr ⟨hcd.2.2.1, hr⟩)) σW_none ⟨rfl, rfl, rfl⟩
      ok_cellEv.2.1 ok_cellEv.2.2.2 (fun _ h ↦ by cases h) hm hpc))
  · -- linked, not own, at or past its end: an event
    have hr : inRange c.s.seg.next (c.fp + value) = false :=
      Bool.eq_false_iff.2 fun h ↦ by simp [inRange] at h; omega
    exact .done _ (.inr (event_leaf HL (A := cell) (B := ev) ⟨rfl, rfl, rfl⟩ rfl cell_dirty
      ⟨rfl, rfl, rfl⟩ rfl hA (evNext_of hcd.2.2.1 (.inr ⟨hcd.2.2.2.1, hr⟩)) σW_none
      ⟨rfl, rfl, rfl⟩ ok_cellEv.2.2.1 ok_cellEv.2.2.2 (fun _ h ↦ by cases h) hm hpc))
  · -- linked, not own, in the next segment's first frame: given up
    obtain ⟨-, hok, hcov, -, hw⟩ := ok_cellAb
    have hr : inRange c.s.seg.next (c.fp + value) = true := by
      simp [inRange]; omega
    exact .done _ (.inl (abandon_leaf HL (A := cell) (B := obs) ⟨rfl, rfl, rfl⟩ rfl cell_dirty
      ⟨rfl, rfl, rfl⟩ rfl hA (so_abandon hcd.2.2.2.1 (.inr ⟨hcd.2.2.1, hr⟩)) σW_none
      ⟨rfl, rfl, rfl⟩ hok hcov (fun _ h ↦ by cases h) hw hm hpc))

/-! ## The event -/

/-- **The event's `Vec`**: room, or `grow_one<Event>`, at `evR`. -/
theorem ev_next (hp : On ρ k c) (hG : GrowOneE ρ ProverAsm.Statement.RawVec.eventGrowOneSym 32 8 c.rt c.S)
    (H : LPre (X c value dst) fr []) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 8 (Out c) NoH ev (OE (X c value dst) fr) g st) :
    Eventually ρ.tr (fun st' ↦
      AtP k (X c value dst) evR (OG (X c value dst) fr) st' ∨ ρ.Stp st') st := by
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
theorem evR_next (hp : On ρ k c) (H : LPre (X c value dst) fr []) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 8 (Out c) NoH evR (OG (X c value dst) fr) g st) :
    Eventually ρ.tr (AtP k (X c value dst) evS (OV (X c value dst) fr)) st :=
  hp.walk hA (obs_cut hp hA.p) wEvR ⟨trivial, trivial⟩ ⟨fun _ hl ↦ .done _
    (evSlot_leaf H (A := evR) (B := evS) ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ rfl rfl hA rfl rfl
      ok_evSlot.1 ok_evSlot.2 hl.1 hl.2.2), trivial⟩

/-- **`Unwritten(a)` pushed**: the observe done at `obs`. -/
theorem evS_next (hp : On ρ k c) (H : LPre (X c value dst) fr []) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k c.m0 8 (Out c) NoH evS (OV (X c value dst) fr) g st) :
    Eventually ρ.tr (AtP k (X c value dst) obs (OD (X c value dst) fr)) st := by
  obtain ⟨hok, hcov, p0, p1, p2⟩ := ok_evPush
  exact hp.walk hA (obs_cut hp hA.p) wEvS ⟨trivial, trivial⟩ ⟨fun _ hl ↦ .done _
    (push_leaf H (A := evS) ⟨rfl, rfl, rfl⟩ rfl ⟨rfl, rfl, rfl⟩ rfl hA hok hcov p0 p1 p2 hl.1
      hl.2.2), trivial⟩

/-- **The observe**: from the own test, the observe done at `obs`, or a stop entry. -/
theorem obs_done (hp : On ρ k c) (hO : OverE ρ c.rt c.S)
    (hG : GrowOneE ρ ProverAsm.Statement.RawVec.eventGrowOneSym 32 8 c.rt c.S)
    (HL : LPre (X c value dst) fr []) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 8 (Out c) NoH own1 (PE c value dst) g st) :
    Eventually ρ.tr (fun st' ↦
      AtP k (X c value dst) obs (OD (X c value dst) fr) st' ∨ ρ.Stp st') st :=
  ObsKit.obs_run (own_run hp hO HL hA)
    (fun C hC _ ⟨_, h⟩ ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
      rcases hC with rfl | rfl | rfl
      · exact (cellO_next hp HL h).monoR fun _ h ↦ .inl h
      · exact cell_next hp HL (at2_withP h h.p.1)
      · exact (overR_cell hp HL (at2_withP h h.p.1)).bindR fun _ ⟨_, h'⟩ ↦ cell_next hp HL h')
    (fun _ ⟨_, h⟩ ↦ ev_next hp hG HL h) (fun _ ⟨_, h⟩ ↦ evR_next hp HL h)
    (fun _ ⟨_, h⟩ ↦ evS_next hp HL h)

end

end ProverX64V3Clmul.Execute.SegWalk.Inverse
