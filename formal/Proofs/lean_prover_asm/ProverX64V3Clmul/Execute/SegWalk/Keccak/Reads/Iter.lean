module

public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Uses
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Reads.Tail
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Reads.Rebase
public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Reads.Model

/-!
# `walk::<Segment>`'s `KECCAK` handler (x86-64), the reads: one read

Before read `i` (`Loop`): the row piece over `KECCAK`'s context at the machine before it
(`st cells c.s i`), at its cut `E` with the cell `cells[i]`; the loop's ghosts (`LoopG`: R12, the
counter, the limbs read so far, the cells, the words the later pieces read); the reads before it
with top limbs zero. One read (`iter_tail`): to `R0`, the piece rebased there (`At.rebase`), the
bump (`from_R0`), to `X` or `W`. The bump's end `X` (`x_next`): the limbs and the count stored, on
to the next read's `E`, the piece rebased again (`Loop (i + 1)`), or after the last to `D`. A
leaf that writes frame bytes off the rows' tables keeps the machine (`seg_write_leaf`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Keccak.Reads

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.RowKit (RC rs0 kitDirty baseWords)
open ProverX64V3Clmul.Execute.SegWalk.RowKit.RC (env_gh)
open ProverX64V3Clmul.Execute.SegWalk.Arith.Reads.RC (gOf_keep)
open ProverX64V3Clmul.Execute.SegWalk.Deref.Read (copyM copyM_fields copyM_fit copyM_slot read_snd)
open ProverX64V3Clmul.Execute.SegWalk.RowKit.Bump (sB)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Execute (maxCells cellBumps)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

/-- A row piece over `KECCAK`'s context. -/
abbrev rcOf (c : OpCtx) (s : SegMem GPow) (m : MachineData) (σ : RtState) (h : SegHdrs)
    (tb : Option GPowHdr) : RC :=
  ⟨c, fw c, s, m, σ, h, tb⟩

/-- **The loop's ghosts before read `i`**: R12 `4 i`, the counter `272 - 16 i`, the limbs of the
reads before it, the cells, the row's counts, the flags' words, `fp`, the flags' shifts, `out`. -/
structure LoopG (c : OpCtx) (out : Nat) (cs : List Nat) (s : SegMem GPow) (i : Nat)
    (g : Nat → BitVec 64) : Prop where
  g55 : g 55 = BitVec.ofNat 64 (4 * i)
  g56 : g 56 = BitVec.ofNat 64 (272 - 16 * i)
  limbs : ∀ j < i, g (limbG j) = (rd cs s j).c0.lane.toBitVec ∧
    g (limbG j + 1) = (rd cs s j).c1.lane.toBitVec
  cells : ∀ j < 17, g (cellG j) = BitVec.ofNat 64 (cs.getD j 0)
  cnts : ∀ j < 30, g (cntG j) = BitVec.ofNat 64 (if j < i then cntR cs s j else 0)
  g50 : (g 50).toNat = opWord c 1 4
  g52 : (g 52).toNat = opWord c 4 4 / 2 ^ 8
  g54 : (g 54).toNat = c.fp
  g57 : (g 57).toNat = opWord c 4 4 / 2 ^ 16
  g58 : (g 58).toNat = opWord c 4 4 / 2 ^ 24
  g59 : (g 59).toNat = out

/-- A leaf's frame range off the rows' tables (region 0's offsets). -/
def FrameOffB (lo hi : Nat) : Bool :=
  decide (hi ≤ 1160 ∨ (1320 ≤ lo ∧ hi ≤ 1432) ∨ (1464 ≤ lo ∧ hi ≤ 2808))

end

public section

/-! ## The loop's ghosts -/

variable {c : OpCtx} {out : Nat} {cells : List Nat} {s : SegMem GPow} {i : Nat}

theorem limbG_mem {j : Nat} (hj : j < 17) : limbG j ∈ keepG ∧ limbG j + 1 ∈ keepG := by
  refine ⟨List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2
    ⟨2 * j, List.mem_range.2 (by omega), rfl⟩))), List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_right _ (List.mem_map.2 ⟨2 * j + 1, List.mem_range.2 (by omega), by
      simp [limbG]; omega⟩)))⟩

theorem cellG_mem {j : Nat} (hj : j < 17) : cellG j ∈ keepG :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩))

theorem cntG_mem {j : Nat} (hj : j < 30) : cntG j ∈ keepG :=
  List.mem_append_right _ (List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩)

/-- **The loop's ghosts are `keepG`'s.** -/
theorem LoopG.of_eq {g g' : Nat → BitVec 64} (h : LoopG c out cells s i g) (hi : i ≤ 17)
    (he : ∀ j ∈ keepG, g' j = g j) : LoopG c out cells s i g' where
  g55 := (he 55 (by decide)).trans h.g55
  g56 := (he 56 (by decide)).trans h.g56
  limbs j hj := ⟨(he _ (limbG_mem (by omega)).1).trans (h.limbs j hj).1,
    (he _ (limbG_mem (by omega)).2).trans (h.limbs j hj).2⟩
  cells j hj := (he _ (cellG_mem hj)).trans (h.cells j hj)
  cnts j hj := (he _ (cntG_mem hj)).trans (h.cnts j hj)
  g50 := by rw [he 50 (by decide)]; exact h.g50
  g52 := by rw [he 52 (by decide)]; exact h.g52
  g54 := by rw [he 54 (by decide)]; exact h.g54
  g57 := by rw [he 57 (by decide)]; exact h.g57
  g58 := by rw [he 58 (by decide)]; exact h.g58
  g59 := by rw [he 59 (by decide)]; exact h.g59

/-- The rebased ghosts are the cut's from `18` on, but the kit's. -/
theorem gE_keep [Kraken.Labels] (r : RC) (g : Nat → BitVec 64) {j : Nat} (h18 : 18 ≤ j)
    (h20 : j ≠ 20) (h27 : j ≠ 27) (h33 : j ≠ 33) : r.gE g j = g j := by
  simp only [RowKit.RC.gE, show ¬ j < 18 by omega, h20, h27, h33, ↓reduceIte]

theorem keepG_gE [Kraken.Labels] (r : RC) (g : Nat → BitVec 64) : ∀ j ∈ keepG, r.gE g j = g j :=
  fun j hj ↦ by
    have : keepG.all (fun j ↦ decide (18 ≤ j) && j != 20 && j != 27 && j != 33) = true := by
      decide
    have h := List.all_eq_true.1 this j hj
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at h
    exact gE_keep r g h.1.1.1 h.1.1.2 h.1.2 h.2

theorem Kq_gE [Kraken.Labels] {w : LeanVM.Parameters.E} {v g : Nat → BitVec 64} (r : RC)
    (h : Kq w v g) : Kq w v (r.gE g) :=
  ⟨⟨(gE_keep r g (by decide) (by decide) (by decide) (by decide)).trans h.1.1,
    (gE_keep r g (by decide) (by decide) (by decide) (by decide)).trans h.1.2.1,
    (gE_keep r g (by decide) (by decide) (by decide) (by decide)).trans h.1.2.2⟩,
    fun j hj ↦ (keepG_gE r g j hj).trans (h.2 j hj)⟩

/-! ## A leaf of frame writes -/

variable [Host] {ρ : RunCfg} {k : Nat} {r : RC}

/-- **A leaf that writes only frame bytes off the rows' tables keeps the machine on its
segment.** -/
theorem seg_write_leaf (P : r.Pre) {A B : Cut2} {more : List (Nat × Nat)}
    (hrs : A.rs = rs0 ++ more) (hrsp : A.S.reg .rsp = some (.ptr 0 8))
    {Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : r.At k A Q g st) {σc : RtState} {hc : SegHdrs} {sc : SegMem GPow}
    {tbc : Option GPowHdr} (hS : r.Seg σc hc sc tbc st.data) {S : SState} {d' : MachineData}
    (hm : Match (A.envAt k g st.data) S d') {σ : List (Nat × Sym)} {p : Nat}
    {lim : List (Nat × Nat × Nat)} (hok : edgeOk2 σ A B p S lim = true)
    (hlim : lim.all (fun q ↦ q.1 == 0 && FrameOffB q.2.1 q.2.2) = true) :
    r.Seg σc hc sc tbc d' := by
  obtain ⟨hg, hdf, -⟩ := hA.p
  obtain ⟨h0, -⟩ := env_gh (k := k) hrs hg (d := st.data)
  have H := hS.step.held
  have hF := (RowKit.RC.Seg.frameOk P hS).1
  have hnwF : NoWrap (r.c.R - 8#64) 2808 := hF.noWrap
  obtain ⟨h8, htop⟩ := Arith.Back.frame_nums P.op
  have e8 : (r.c.R - 8#64).toNat = r.c.R.toNat - 8 :=
    ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 8) h8
  obtain ⟨hk, hso⟩ := RowKit.RC.leaf_same hA hm hok
  have inlim : ∀ a, InLim (A.envAt k g st.data) lim a →
      InRange (frameReg r.c.R).1 (frameReg r.c.R).2 a ∧ ¬ rowsArea r.c.R a := by
    intro a ⟨q, hq, b, sz, hb, h1, h2⟩
    have hq' := List.all_eq_true.1 hlim q hq
    simp only [Bool.and_eq_true, beq_iff_eq, FrameOffB, decide_eq_true_eq] at hq'
    obtain ⟨hq0, hoff⟩ := hq'
    rw [hq0, h0, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    rw [e8] at h1 h2
    have e1152 : (r.c.R + 1152#64).toNat = r.c.R.toNat + 1152 :=
      ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (by omega)
    have e1424 : (r.c.R + 1424#64).toNat = r.c.R.toNat + 1424 :=
      ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (by omega)
    refine ⟨?_, fun hr ↦ ?_⟩
    · show InRange (r.c.R - 8#64) 2808 a
      rw [ProverX64V3Clmul.Runtime.inRange_iff hnwF, e8]
      omega
    · rcases hr with hr | hr
      · rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e1152]; omega), e1152] at hr
        omega
      · rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e1424]; omega), e1424] at hr
        omega
  exact RowKit.RC.Seg.write P hS (RowKit.RC.rsp_at hrs hrsp hA) hdf (X := fun _ ↦ False) hk
    (hso.mono fun a ha ↦ .inr (inlim a ha)) rfl rfl (fun _ h ↦ h.elim)
    (H.agree hk fun a hfoot ↦ hso a fun hin ↦
      foot_not_frame H hF hfoot (inlim a hin).1)

omit [Host] in
/-- **A state matching `S` matches `S` with a register set to its value.** -/
theorem Match.setReg_same [Kraken.Labels] {env : Env} {S : SState} {m : MachineData}
    (hm : Match env S m) (q : Reg64) {u : Sym} (hu : u.eval env = m.regs.get64 q) :
    Match env (S.setReg q (some u)) m :=
  { hm with
    regs := fun q' u' h ↦ by
      rcases S.reg_setReg q q' (some u) h with ⟨rfl, hu'⟩ | ⟨-, hu'⟩
      · cases hu'
        exact hu.symm
      · exact hm.regs q' u' hu' }


/-! ## Before a read -/

/-- **The loop's ghosts after the last read**: the limbs, the row's counts, the words the later pieces read. -/
structure DoneG (c : OpCtx) (out : Nat) (cells : List Nat) (s : SegMem GPow)
    (g : Nat → BitVec 64) : Prop where
  limbs : ∀ j < 17, g (limbG j) = (rd cells s j).c0.lane.toBitVec ∧
    g (limbG j + 1) = (rd cells s j).c1.lane.toBitVec
  cnts : ∀ j < 30, g (cntG j) = BitVec.ofNat 64 (if j < 17 then cntR cells s j else 0)
  g50 : (g 50).toNat = opWord c 1 4
  g52 : (g 52).toNat = opWord c 4 4 / 2 ^ 8
  g54 : (g 54).toNat = c.fp
  g57 : (g 57).toNat = opWord c 4 4 / 2 ^ 16
  g58 : (g 58).toNat = opWord c 4 4 / 2 ^ 24
  g59 : (g 59).toNat = out

/-- **Before read `i`**: the row piece over `KECCAK`'s context at the machine before it, entered
at `m`, at its cut `E` with the cell `cells[i]`; the loop's ghosts; the reads before it with top
limbs zero. -/
structure Loop (k : Nat) (c : OpCtx) (out : Nat) (cells : List Nat) (i : Nat) (m : MachineData)
    (σ : RtState) (h : SegHdrs) (tb : Option GPowHdr) (g : Nat → BitVec 64) (ms : MachineState) :
    Prop where
  pre : (rcOf c (st cells c.s i) m σ h tb).Pre
  atE : (rcOf c (st cells c.s i) m σ h tb).At k E
    ((rcOf c (st cells c.s i) m σ h tb).qE (cells.getD i 0)) g ms
  gv : LoopG c out cells c.s i g
  tops : ∀ j < i, (rd cells c.s j).c2 = 0

omit [Host] in
/-- `σX i` names ghosts `30`, `55`, `56`, read `i`'s limbs and count alone. -/
theorem σX_lookup {i j : Nat} (h30 : j ≠ 30) (h55 : j ≠ 55) (h56 : j ≠ 56) (hl0 : j ≠ limbG i)
    (hl1 : j ≠ limbG i + 1) (hc : j ≠ cntG i) : (σX i).lookup j = none := by
  simp only [σX, List.lookup, beq_false_of_ne h30, beq_false_of_ne h55, beq_false_of_ne h56,
    beq_false_of_ne hl0, beq_false_of_ne hl1, beq_false_of_ne hc]

omit [Host] in
theorem σX_c {i : Nat} (hi : i < 17) :
    (σX i).lookup (cntG i) = some (.un .trunc .W32 (.var 90)) := by
  have h1 : cntG i ≠ 30 := by unfold cntG; omega
  have h2 : cntG i ≠ 55 := by unfold cntG; omega
  have h3 : cntG i ≠ 56 := by unfold cntG; omega
  have h4 : cntG i ≠ limbG i := by unfold cntG limbG; omega
  have h5 : cntG i ≠ limbG i + 1 := by unfold cntG limbG; omega
  simp only [σX, List.lookup, beq_false_of_ne h1, beq_false_of_ne h2, beq_false_of_ne h3,
    beq_false_of_ne h4, beq_false_of_ne h5, beq_self_eq_true]

omit [Host] in
theorem σX_30 (i : Nat) : (σX i).lookup 30 = some (cellS (i + 1)) := rfl

omit [Host] in
theorem σX_55 (i : Nat) : (σX i).lookup 55 = some (.lit (4 * (i + 1))) := by
  simp [σX, List.lookup]

omit [Host] in
theorem σX_56 (i : Nat) : (σX i).lookup 56 = some (.lit (272 - 16 * (i + 1))) := by
  simp [σX, List.lookup]

omit [Host] in
theorem σX_l0 (i : Nat) : (σX i).lookup (limbG i) = some (.var 25) := by
  have h1 : limbG i ≠ 30 := by unfold limbG; omega
  have h2 : limbG i ≠ 55 := by unfold limbG; omega
  have h3 : limbG i ≠ 56 := by unfold limbG; omega
  simp only [σX, List.lookup, beq_false_of_ne h1, beq_false_of_ne h2, beq_false_of_ne h3,
    beq_self_eq_true]

omit [Host] in
theorem σX_l1 (i : Nat) : (σX i).lookup (limbG i + 1) = some (.var 26) := by
  have h1 : limbG i + 1 ≠ 30 := by unfold limbG; omega
  have h2 : limbG i + 1 ≠ 55 := by unfold limbG; omega
  have h3 : limbG i + 1 ≠ 56 := by unfold limbG; omega
  have h4 : limbG i + 1 ≠ limbG i := by omega
  simp only [σX, List.lookup, beq_false_of_ne h1, beq_false_of_ne h2, beq_false_of_ne h3,
    beq_false_of_ne h4, beq_self_eq_true]

omit [Host] in
theorem σD_l0 : σD.lookup (limbG 16) = some (.var 25) := by decide

omit [Host] in
theorem σD_l1 : σD.lookup (limbG 16 + 1) = some (.var 26) := by decide

omit [Host] in
theorem σD_c : σD.lookup (cntG 16) = some (.un .trunc .W32 (.var 90)) := by decide

omit [Host] in
/-- `σD` names the last read's limbs and count alone. -/
theorem σD_lookup {j : Nat} (hl0 : j ≠ limbG 16) (hl1 : j ≠ limbG 16 + 1) (hc : j ≠ cntG 16) :
    σD.lookup j = none := by
  simp only [σD, List.lookup, beq_false_of_ne hl0, beq_false_of_ne hl1, beq_false_of_ne hc]

omit [Host] in
theorem cellS_eval [Kraken.Labels] {env : Env} {j a : Nat} (h : env.vars (cellG j) = BitVec.ofNat 64 a)
    (ha : a < 2 ^ 32) : (cellS j).eval env = BitVec.ofNat 64 a := by
  simp only [cellS, Sym.eval, UnOp.apply, h, Sym.bytesOf]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show a < 2 ^ 64 by omega)]
  simp only [Nat.mul_zero, Nat.pow_zero, Nat.div_one]
  rw [Nat.mod_eq_of_lt (show a < 2 ^ (8 * 4) by omega), Nat.mod_eq_of_lt (by omega)]

/-- **One read to its bump's end**: to `R0`, the piece rebased there, `bump(cells[i])`. -/
theorem iter_tail (hp : Under ρ k c.toHCtx) (hO : OverE ρ c.rt c.S)
    (hG : GrowOneE ρ Arith.Reads.RC.pendGrowLabel 8 4 c.rt c.S) {offs : List Nat}
    (hcells : cellsE c.fp offs = .ok cells) (hroom : CountsFit cellBumps c.s) (hrm : Room ρ c.s 1 18)
    (hnb0 : c.s.seg.nbump = 0) (hi : i < 17) {m : MachineData} {σ : RtState} {h : SegHdrs}
    {tb : Option GPowHdr} {g : Nat → BitVec 64} {ms : MachineState}
    (L : Loop k c out cells i m σ h tb g ms) :
    Eventually ρ.tr (fun ms2 ↦ (∃ m' σ' h' tb',
      (rcOf c (copyM (st cells c.s i) (cells.getD i 0)) m' σ' h' tb').BPre (cells.getD i 0) ∧
      TailGoal ρ k (rcOf c (copyM (st cells c.s i) (cells.getD i 0)) m' σ' h' tb') (cells.getD i 0)
        (rd cells c.s i) g ms2) ∨ ρ.Stp ms2) ms := by
  obtain ⟨hl, hlt, -⟩ := cells_facts hcells
  have ha : cells.getD i 0 < maxCells := by
    have e : cells.getD i 0 = cells[i]'(by omega) := by
      simp [List.getD_eq_getElem?_getD, show i < cells.length by omega]
    rw [e]
    exact hlt _ (List.getElem_mem _)
  have B : (rcOf c (st cells c.s i) m σ h tb).BPre (cells.getD i 0) :=
    ⟨L.pre, ha, fit_st hcells hroom (by omega), by
      show (st cells c.s i).seg.nbump + 1 < 2 ^ 8
      rw [st_nbump, hnb0]
      omega⟩
  obtain ⟨-, -, -, -, rR0, -, -, -, -, -, -, -, -, -, -, -, -, r15R0, -⟩ := rsp_read
  have hrs : Room ρ (st cells c.s i) 1 1 :=
    (hrm.mono le_rfl (by omega : 1 + i ≤ 18)).uses (n := 1) (k := 0) (r := 1) (j := i) (st_uses c.s hlt (by omega))
  have hU := Under.rc (r := rcOf c (st cells c.s i) m σ h tb) hp L.pre (st_ranges _ _ _) hrs
  refine (to_R0 B hU hO L.atE (v := g) (fun _ _ ↦ rfl)).bindR fun ms1 h1 ↦ ?_
  rcases h1 with ⟨g1, hA1⟩ | hs
  · have hQ := hA1.p.2.2
    unfold Q0 at hQ
    obtain ⟨h30, h41, h42, hL, ⟨σc, hc, tbc, hS, -⟩, hv⟩ := hQ
    have P' := B.pre.after rfl rR0 r15R0 (fun w hw ↦ List.mem_append_left _ hw) hA1
      (fun p hp hin ↦ dirty_fw B.pre rfl rfl hA1.p.1 hp hin) hS (copyM_fields _ _).2.2.2.1
    have B' : (rcOf c (copyM (st cells c.s i) (cells.getD i 0)) ms1.data σc hc tbc).BPre
        (cells.getD i 0) :=
      ⟨P', ha, copyM_fit B.fit _, by
        show (copyM (st cells c.s i) (cells.getD i 0)).seg.nbump + 1 < 2 ^ 8
        rw [(copyM_fields _ _).2.2.2.2.1]
        exact B.nbump⟩
    have hA' := At.rebase hA1 P' (by decide +kernel) (by decide +kernel)
      (Q' := (rcOf c (copyM (st cells c.s i) (cells.getD i 0)) ms1.data σc hc tbc).qE
        (cells.getD i 0))
      ⟨(gE_keep _ _ (by decide) (by decide) (by decide) (by decide)).trans h30, σc, hc, tbc,
        RowKit.RC.Loc.seg P'.toLoc, trivial⟩
    have hown : (copyM (st cells c.s i) (cells.getD i 0)).seg.own = (st cells c.s i).seg.own :=
      (copyM_fields _ _).2.1
    obtain ⟨d1, pc1⟩ := ms1
    have hpc1 : pc1 = Host.addrOf (k + R0.i) := hA1.pc
    subst hpc1
    have hU' := Under.rc (r := rcOf c (copyM (st cells c.s i) (cells.getD i 0)) d1 σc hc tbc) hp P' ((st_ranges _ _ _).trans (copyM_ranges _ _)) (hrs.same (Deref.copyM_uses _ ha))
    refine (from_R0 B' hU' hO hG hA' (Kq_gE _ ⟨hL, hv⟩)
      ((gE_keep _ _ (by decide) (by decide) (by decide) (by decide)).trans (by rw [h41, hown]))
      ((gE_keep _ _ (by decide) (by decide) (by decide) (by decide)).trans (by rw [h42, hown]))
      (by rw [Deref.Read.copyM_used]; exact Nat.le_max_right _ _)).monoR fun ms2 h2 ↦ ?_
    exact .inl ⟨d1, σc, hc, tbc, B', h2⟩
  · exact .done _ (.inr hs)

/-- **From the bump's end to the next read**, or after the last to `D`: the limbs and the count
stored; the piece rebased at the next read's `E`. -/
theorem x_next (hp : Under ρ k c.toHCtx) (hi : i < 17) (hrs : Room ρ (st cells c.s i) 1 1) {m' : MachineData} {σ' : RtState}
    {h' : SegHdrs} {tb' : Option GPowHdr}
    (B' : (rcOf c (copyM (st cells c.s i) (cells.getD i 0)) m' σ' h' tb').BPre (cells.getD i 0))
    {g gX : Nat → BitVec 64} {ms2 : MachineState}
    (hX : (rcOf c (copyM (st cells c.s i) (cells.getD i 0)) m' σ' h' tb').At k X
      ((rcOf c (copyM (st cells c.s i) (cells.getD i 0)) m' σ' h' tb').qTag (cells.getD i 0))
      gX ms2)
    (hK : Kq (rd cells c.s i) g gX) (hz : (rd cells c.s i).c2 = 0)
    (hLG : LoopG c out cells c.s i g) (htops : ∀ j < i, (rd cells c.s j).c2 = 0)
    (hcl : ∀ j < 17, cells.getD j 0 < 2 ^ 32) :
    Eventually ρ.tr (fun ms3 ↦
      (i < 16 ∧ ∃ m σ h tb g, Loop k c out cells (i + 1) m σ h tb g ms3) ∨
      (i = 16 ∧ ∃ σ h tb gD, (rcOf c (st cells c.s (i + 1)) ms3.data σ h tb).Pre ∧
        (rcOf c (copyM (st cells c.s i) (cells.getD i 0)) m' σ' h' tb').At k D
          (fun _ _ ↦ True) gD ms3 ∧ DoneG c out cells c.s gD ∧
        ∀ j < i + 1, (rd cells c.s j).c2 = 0) ∨ ρ.Stp ms3) ms2 := by
  set a := cells.getD i 0 with ha
  set r' := rcOf c (copyM (st cells c.s i) a) m' σ' h' tb' with hr'
  have hU : Under ρ k r'.ctx := Under.rc (r := r') hp B'.pre ((st_ranges _ _ _).trans (copyM_ranges _ _)) (hrs.same (Deref.copyM_uses _ B'.2))
  obtain ⟨hg, -, ⟨-, h90⟩, σc, hc, tbc, hS, -⟩ := hX.p
  obtain ⟨-, -, -, -, -, -, -, -, -, -, rX, -, -, -, -, -, rE, -, r15X, -, -, -⟩ := rsp_read
  have rE' : E.S.reg .rsp = some (.ptr 0 8) := rsp_read.1
  have rD : D.S.reg .rsp = some (.ptr 0 8) := rsp_read.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have r15E : E.S.reg .r15 = some (.var 15) := rsp_read.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have r15D : D.S.reg .r15 = some (.var 15) := rsp_read.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  -- the keepG ghosts at `X`
  have hkX : ∀ j ∈ keepG, gX j = g j := hK.2
  have hgv : LoopG c out cells c.s i gX := hLG.of_eq (by omega) hkX
  -- read `i`'s count, in R13
  have hlt : cntR cells c.s i < 2 ^ 32 := by
    have h1 : ((copyM (st cells c.s i) a).slot a).1.count + 1 < 2 ^ 32 := B'.fit a
    rw [copyM_slot] at h1
    show ((st cells c.s i).slot a).1.count < 2 ^ 32
    omega
  have h90' : gX 90 = BitVec.ofNat 64 (cntR cells c.s i) :=
    h90.trans (congrArg (BitVec.ofNat 64) (copyM_slot (st cells c.s i) a a))
  have hcnt : UnOp.apply .trunc .W32 (gX 90) = BitVec.ofNat 64 (cntR cells c.s i) := by
    rw [h90', RowKit.trunc32 hlt]
  set env := X.envAt k gX ms2.data with henv
  have hr12 : ms2.data.regs.get64 .r12 = gX 55 := hX.m.regs .r12 (.var 55) (by decide)
  have hrax : ms2.data.regs.get64 .rax = gX 56 := hX.m.regs .rax (.var 56) (by decide)
  have hm0 : Match env (Xs i) ms2.data :=
    (Match.setReg_same (Match.setReg_same hX.m .r12 (u := .lit (4 * i))
      (by rw [hr12, hgv.g55]; rfl)) .rax (u := .lit (272 - 16 * i))
      (by rw [hrax, hgv.g56]; rfl)).withBound
      (al96_ok B'.pre.align (RowKit.RC.base_gh (k := k) (more := []) rfl hg).1)
  have hx := List.all_eq_true.1 ok_X i (List.mem_range.2 hi)
  generalize hrun : run code jt [E.i, D.i] X.i (Xs i) = res at hx
  obtain ⟨l, rfl⟩ : ∃ l, res = some [l] := by
    match res, hx with
    | some [l], _ => exact ⟨l, rfl⟩
    | none, hx => exact absurd hx (by simp [xChk])
    | some [], hx => exact absurd hx (by simp [xChk])
    | some (_ :: _ :: _), hx => exact absurd hx (by simp [xChk])
  have heq : sB (copyM (st cells c.s i) a) a = st cells c.s (i + 1) := by
    rw [st_succ, read_snd]
    rfl
  have hS' : ∀ {S : SState} {d' : MachineData} {σ : List (Nat × Sym)} {B : Cut2},
      Match env S d' → edgeOk2 σ X B 3 S limX = true →
      r'.Seg σc hc (sB r'.s a) tbc d' := fun hm hok ↦
    seg_write_leaf B'.pre (more := []) rfl rX hX hS hm hok (by decide)
  by_cases hi16 : i < 16
  · -- on to read `i + 1`
    simp only [xChk, hi16, ↓reduceIte] at hx
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hx
    obtain ⟨⟨-, hstop⟩, hok⟩ := hx
    refine hU.walk_then hrun hX.wf (hX.cut0 hU.ok hU.hin rfl RowKit.ro2_mkCut) ⟨by show Stop.RetOk _ k l.stop; rw [hstop]; trivial, trivial⟩
      hX.pc hm0
      ⟨fun ms3 hl3 ↦ ?_, trivial⟩
    obtain ⟨hm3, -, hpc3⟩ := hl3
    rw [hstop] at hpc3
    simp only [RowKit.EdgeChk, Bool.and_eq_true] at hok
    obtain ⟨⟨hok, hcov⟩, hhi⟩ := hok
    have hS3 := hS' hm3 hok
    have hk : ∀ j, j ≠ 30 → j ≠ 55 → j ≠ 56 → j ≠ limbG i → j ≠ limbG i + 1 ∧ j < 200 →
        gOf (σX i) env j = gX j := fun j h1 h2 h3 h4 h5 ↦
      gOf_keep (σX_lookup h1 h2 h3 h4 h5.1 (by unfold cntG; omega))
    have hkc : ∀ j, 200 ≤ j → j ≠ cntG i → gOf (σX i) env j = gX j := fun j h1 h2 ↦
      gOf_keep (σX_lookup (by omega) (by omega) (by omega) (by unfold limbG; omega)
        (by unfold limbG; omega) h2)
    have hcl1 := hcl (i + 1) (by omega)
    have h30 : gOf (σX i) env 30 = BitVec.ofNat 64 (cells.getD (i + 1) 0) := by
      show (sv (σX i) 30).eval env = _
      rw [sv, σX_30, Option.getD_some]
      exact cellS_eval (hgv.cells (i + 1) (by omega)) hcl1
    have hE1 : r'.At k E (fun g d ↦ g 30 = BitVec.ofNat 64 (cells.getD (i + 1) 0) ∧
        r'.SegQ (sB r'.s a) RowKit.anyE d) (gOf (σX i) env) ms3 :=
      RowKit.RC.next (B := E) hX hm3 hpc3 hok hcov hhi
        (List.all_eq_true.2 fun j hj ↦ by
          simp only [RowKit.ghKeys, List.mem_cons, List.not_mem_nil, or_false] at hj
          rw [σX_lookup (by omega) (by omega) (by omega) (by unfold limbG; omega)
            (by unfold limbG; omega) (by unfold cntG; omega)]
          rfl)
        (fresh2_none (by simp [E, RowKit.entryOf, RowKit.mkCut, rs0]))
        (fun q hq ↦ by simp [E, RowKit.entryOf, RowKit.mkCut] at hq) rfl
        ⟨h30, σc, hc, tbc, hS3, trivial⟩
    have P'' := B'.pre.after rfl rE' r15E (fun w hw ↦ List.mem_append_left _ hw) hE1
      (fun p hp hin ↦ dirty_fw B'.pre rfl rfl hE1.p.1 hp hin) hS3 (RowKit.sB_rows _ _)
    have hEr := At.rebase hE1 P'' (by decide +kernel) (by decide +kernel)
      (Q' := (r'.after (sB r'.s a) ms3.data σc hc tbc).qE (cells.getD (i + 1) 0))
      ⟨(gE_keep _ _ (by decide) (by decide) (by decide) (by decide)).trans h30, σc, hc, tbc,
        RowKit.RC.Loc.seg P''.toLoc, trivial⟩
    obtain ⟨d3, pc3⟩ := ms3
    change pc3 = _ at hpc3
    subst hpc3
    refine .done _ (.inl ⟨by omega, d3, σc, hc, tbc,
      (r'.after (sB r'.s a) d3 σc hc tbc).gE (gOf (σX i) env), ?_⟩)
    have hgE := keepG_gE (r'.after (sB r'.s a) d3 σc hc tbc) (gOf (σX i) env)
    refine ⟨by rw [← heq]; exact P'', by rw [← heq]; exact hEr, ?_, fun j hj ↦ ?_⟩
    · refine {
        g55 := ?_, g56 := ?_, limbs := fun j hj ↦ ?_, cells := fun j hj ↦ ?_,
        cnts := fun j hj ↦ ?_,
        g50 := ?_, g52 := ?_, g54 := ?_, g57 := ?_, g58 := ?_, g59 := ?_ }
      · rw [hgE 55 (by decide)]
        show (sv (σX i) 55).eval env = _
        rw [sv, σX_55, Option.getD_some]
        rfl
      · rw [hgE 56 (by decide)]
        show (sv (σX i) 56).eval env = _
        rw [sv, σX_56, Option.getD_some]
        rfl
      · rw [hgE _ (limbG_mem (by omega)).1, hgE _ (limbG_mem (by omega)).2]
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | hj
        · rw [hk _ (by unfold limbG; omega) (by unfold limbG; omega) (by unfold limbG; omega)
            (by unfold limbG; omega) (by unfold limbG; omega),
            hk _ (by unfold limbG; omega) (by unfold limbG; omega) (by unfold limbG; omega)
            (by unfold limbG; omega) (by unfold limbG; omega)]
          exact hgv.limbs j hj
        · rw [hj]
          refine ⟨?_, ?_⟩
          · show (sv (σX i) (limbG i)).eval env = _
            rw [sv, σX_l0, Option.getD_some]
            exact hK.1.1
          · show (sv (σX i) (limbG i + 1)).eval env = _
            rw [sv, σX_l1, Option.getD_some]
            exact hK.1.2.1
      · rw [hgE _ (cellG_mem hj), hk _ (by unfold cellG; omega) (by unfold cellG; omega)
          (by unfold cellG; omega) (by unfold cellG limbG; omega) (by unfold cellG limbG; omega)]
        exact hgv.cells j hj
      · rw [hgE _ (cntG_mem hj)]
        by_cases hji : j = i
        · subst hji
          rw [ite_eq_left (Nat.lt_succ_self _)]
          show (sv (σX j) (cntG j)).eval env = _
          rw [sv, σX_c hi, Option.getD_some]
          exact hcnt
        · rw [hkc _ (by unfold cntG; omega) (by unfold cntG; omega), hgv.cnts j hj]
          exact congrArg _ (if_congr (by omega) rfl rfl)
      · rw [hgE 50 (by decide), hk 50 (by decide) (by decide) (by decide) (by unfold limbG; omega)
          (by unfold limbG; omega)]
        exact hgv.g50
      · rw [hgE 52 (by decide), hk 52 (by decide) (by decide) (by decide) (by unfold limbG; omega)
          (by unfold limbG; omega)]
        exact hgv.g52
      · rw [hgE 54 (by decide), hk 54 (by decide) (by decide) (by decide) (by unfold limbG; omega)
          (by unfold limbG; omega)]
        exact hgv.g54
      · rw [hgE 57 (by decide), hk 57 (by decide) (by decide) (by decide) (by unfold limbG; omega)
          (by unfold limbG; omega)]
        exact hgv.g57
      · rw [hgE 58 (by decide), hk 58 (by decide) (by decide) (by decide) (by unfold limbG; omega)
          (by unfold limbG; omega)]
        exact hgv.g58
      · rw [hgE 59 (by decide), hk 59 (by decide) (by decide) (by decide) (by unfold limbG; omega)
          (by unfold limbG; omega)]
        exact hgv.g59
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | hj
      · exact htops j hj
      · rw [hj]; exact hz
  · -- after the last read, to `D`
    simp only [xChk, hi16, ↓reduceIte] at hx
    have hi' : i = 16 := by omega
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hx
    obtain ⟨⟨-, hstop⟩, hok⟩ := hx
    refine hU.walk_then hrun hX.wf (hX.cut0 hU.ok hU.hin rfl RowKit.ro2_mkCut) ⟨by show Stop.RetOk _ k l.stop; rw [hstop]; trivial, trivial⟩
      hX.pc hm0
      ⟨fun ms3 hl3 ↦ ?_, trivial⟩
    obtain ⟨hm3, -, hpc3⟩ := hl3
    rw [hstop] at hpc3
    simp only [RowKit.EdgeChk, Bool.and_eq_true] at hok
    obtain ⟨⟨hok, hcov⟩, hhi⟩ := hok
    have hS3 := hS' hm3 hok
    have hk : ∀ j, j ≠ limbG 16 → j ≠ limbG 16 + 1 ∧ j ≠ cntG 16 → gOf σD env j = gX j :=
      fun j h1 h2 ↦ gOf_keep (σD_lookup h1 h2.1 h2.2)
    have hD1 : r'.At k D (fun _ _ ↦ True) (gOf σD env) ms3 :=
      RowKit.RC.next (B := D) hX hm3 hpc3 hok hcov hhi (by decide)
        (fresh2_none (by simp [D, RowKit.tagOf, RowKit.mkCut, rs0]))
        (fun q hq ↦ by simp [D, RowKit.tagOf, RowKit.mkCut] at hq) rfl
        trivial
    have P'' := B'.pre.after rfl rD r15D (fun w hw ↦ List.mem_append_left _ hw) hD1
      (fun p hp hin ↦ dirty_fw B'.pre rfl rfl hD1.p.1 hp hin) hS3 (RowKit.sB_rows _ _)
    refine .done _ (.inr (.inl ⟨hi', σc, hc, tbc, gOf σD env, by rw [← heq]; exact P'',
      hD1, ?_, fun j hj ↦ ?_⟩))
    · refine {
        limbs := fun j hj ↦ ?_, cnts := fun j hj ↦ ?_, g50 := ?_, g52 := ?_, g54 := ?_, g57 := ?_, g58 := ?_,
        g59 := ?_ }
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | hj
        · rw [hk _ (by unfold limbG; omega) (by unfold limbG cntG; omega),
            hk _ (by unfold limbG; omega) (by unfold limbG cntG; omega)]
          exact hgv.limbs j (by omega)
        · rw [hj]
          refine ⟨?_, ?_⟩
          · show (sv σD (limbG 16)).eval env = _
            rw [sv, σD_l0, Option.getD_some]
            exact hi' ▸ hK.1.1
          · show (sv σD (limbG 16 + 1)).eval env = _
            rw [sv, σD_l1, Option.getD_some]
            exact hi' ▸ hK.1.2.1
      · by_cases hj16 : j = 16
        · subst hj16
          rw [ite_eq_left (by decide)]
          show (sv σD (cntG 16)).eval env = _
          rw [sv, σD_c, Option.getD_some]
          exact hi' ▸ hcnt
        · rw [hk _ (by unfold cntG limbG; omega) (by unfold cntG limbG; omega), hgv.cnts j hj]
          exact congrArg _ (if_congr (by omega) rfl rfl)
      · rw [hk 50 (by unfold limbG; omega) (by unfold limbG cntG; omega)]; exact hgv.g50
      · rw [hk 52 (by unfold limbG; omega) (by unfold limbG cntG; omega)]; exact hgv.g52
      · rw [hk 54 (by unfold limbG; omega) (by unfold limbG cntG; omega)]; exact hgv.g54
      · rw [hk 57 (by unfold limbG; omega) (by unfold limbG cntG; omega)]; exact hgv.g57
      · rw [hk 58 (by unfold limbG; omega) (by unfold limbG cntG; omega)]; exact hgv.g58
      · rw [hk 59 (by unfold limbG; omega) (by unfold limbG cntG; omega)]; exact hgv.g59
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | hj
      · exact htops j hj
      · rw [hj]; exact hz

end

end ProverX64V3Clmul.Execute.SegWalk.Keccak.Reads
