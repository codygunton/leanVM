module

public import ProverX64V3Clmul.Execute.SegWalk.Callee.Over.Enter

/-!
# `Segment::over` (x86-64): the new cell

`fresh_stage` (`81` or `133` to `158`): the cell the overlay enters for `c` (`SegMem.fresh`), copied
to the frame's `24..48` and XMM0: a seed; `UNWRITTEN` for the next segment's first frame or a foreign
cell; or the page's cell, `UNWRITTEN` past the pages.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Callee.Over

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Segments (foldHash SegMem)
open ProverAsm.Model.Execute (Cell)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Execute.SegRun
open ProverX64V3Clmul.Execute.SegmentOver
open ProverX64V3Clmul.KeccakGkr (toNat_add_of_lt)
open ProverX64V3Clmul.Hints (inRange_off0)

@[expose] public section

/-- **The new cell copied**, at the insert slot's search (`158`). -/
def Fresh [Host] (k : Nat) (c : OCtx) (m0 : MachineData) (σ0 : RtState) (ctrl0 : BitVec 64) (g0 : OverG)
    (s : SegMem GPow) (x : Nat) (ab : Bool) (st : MachineState) : Prop :=
  ∃ σ ctrl g, Run c m0 σ0 ctrl0 g0 s.seg.overlay ab σ ctrl g st.data ∧ 1 ≤ g.growth ∧ Fr c m0 x st.data ∧
    reg st.data .r15 = BitVec.ofNat 64 (foldHash x) ∧ CellFr c.F 24 (s.fresh x) st.data ∧
    st.pc = Host.addrOf (k + 158)

end

public section

variable [Host] {k : Nat} {c : OCtx} {m0 : MachineData} {σ0 σ : RtState} {ctrl0 ctrl : BitVec 64}
  {g0 g : OverG} {s : SegMem GPow} {x : Nat} {sc : BitVec 64}
  {t : ProverAsm.Model.Segments.RawTable Cell} {pg : Nat → BitVec 64} {pgt : BitVec 64} {n : Nat}
  {ab : Bool}

/-- **A leaf that copies the cell at region 2.** -/
theorem copied {m m' : MachineData} {b : BitVec 64} {cell : Cell} {ks : List Reg64} {S : SState}
    (O : OkAt (oenv c.F c.a m [(b, 32)] [2]) true 8 ks [(.mm0, [.load 2 24 8])] [] cellW S m')
    (hC : CellAt m.dmem b cell) : CellFr c.F 24 cell m' := by
  let env := oenv c.F c.a m [(b, 32)] [2]
  have b2 : env.base 2 = b := oenv_base (r := 0) rfl
  have hr0 : env.regions[0]? = some (c.F, 184) := rfl
  have h00 : b + BitVec.ofNat 64 0 = b := BitVec.add_zero b
  have hld : ∀ {o v}, WordAt m.dmem (b + BitVec.ofNat 64 o) 8 v →
      ((Sym.load 2 o 8).eval env).toNat = v := fun {o v} h ↦ by
    rw [ProverX64V3Clmul.Pool.Fixups.load_eval (env := env) (b2.symm ▸ h), BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (lt_of_lt_of_le (ProverX64V3Clmul.Pool.Fixups.wordAt_lt h) (by decide))
  have hl := lane_of_cell (env := env) (r := 2) b2 hC
  have hv : lane64 (m'.zmms.get512 .mm0) 0 = env.load 2 24 8 := O.vr (.mm0, [.load 2 24 8]) (by simp) 0 (by decide)
  refine ⟨?_, ?_, ?_, by rw [hv]; exact hl.1, by rw [hv]; exact hl.2⟩
  · refine word_of_write O.hm hr0 (o := 24) (by decide) (v := .load 2 0 8) (fun i hi ↦ ?_)
      (hld (h00.symm ▸ hC.c0)) (UInt64.toNat_lt _)
    rw [O.mem, cellW, findWrite_cons, ite_eq_right (by dsimp only; omega)]
    exact findWrite_head hi
  · refine word_of_write O.hm hr0 (o := 32) (by decide) (v := .load 2 8 8) (fun i hi ↦ ?_)
      (hld (o := 8) hC.c1) (UInt64.toNat_lt _)
    rw [O.mem]; exact findWrite_head hi
  · refine word_of_write O.hm hr0 (o := 40) (by decide) (v := .load 2 16 8) (fun i hi ↦ ?_)
      (hld (o := 16) hC.c2) (UInt64.toNat_lt _)
    rw [O.mem, cellW]
    repeat rw [findWrite_cons, ite_eq_right (by dsimp only; omega)]
    exact findWrite_head hi

/-- **The page's cell copied** (`152`): the cell at RAX. -/
theorem cell_stage (hE : c.E.Ok) (hp : Placed code k) (Φ : Fix c m0 σ0 ctrl0 g0 s x sc t pg pgt n) {st : MachineState}
    (R : Run c m0 σ0 ctrl0 g0 s.seg.overlay ab σ ctrl g st.data) (hgr : 1 ≤ g.growth)
    (B : Fr c m0 x st.data) (hr15 : reg st.data .r15 = BitVec.ofNat 64 (foldHash x)) {b : BitVec 64}
    (hrax : reg st.data .rax = b) (hC : CellAt m0.dmem b (s.fresh x)) (hnw : NoWrap b 32)
    (hX : ∀ p, InRange b 32 p → c.XR σ0 (ob ctrl0 g0) p) (hpc : st.pc = Host.addrOf (k + 152)) :
    Eventually c.E.tr (Fresh k c m0 σ0 ctrl0 g0 s x ab) st := by
  have G := Φ.G
  have hoff := Φ.off R hnw (by decide) hX
  let env := oenv c.F c.a st.data [(b, 32)] [2]
  have hwf : env.WFRo := oenv_wf (R.base G) (by simpa using hoff) (.inl (by simp))
  have hin : OIn c.E env := oenv_in (R.base G) (by simpa using hoff) (by simp)
  have hmt : Match env cellS st.data :=
    match_body (rs := [(b, 32)]) (ro := [2]) (sizes := [32]) (al := [(.reg .rax, 2, 0)]) ⟨rfl, trivial⟩
      B.rsp B.rdi Φ.al ⟨by
        show reg st.data .rax = env.base 2 + BitVec.ofInt 64 0
        rw [hrax, oenv_base (r := 0) rfl, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero], trivial⟩
  refine walk_exp hE hp walk_cell hwf hin (by simp [cellE, AllOf, Stop.RetOk]) hpc hmt
    ⟨fun S hS st1 hm _ hpc1 ↦ ?_, trivial⟩
  have O := OkAt.of hm hS
  obtain ⟨hk, hs⟩ := leaf_mem hwf hm O.mem (by decide)
  exact .done _ ⟨σ, ctrl, g, R.frame G Φ.h0 hk hs, hgr, B.leaf G O (by simp) (by simp) hs,
    (O.ks _ (by simp)).trans hr15, copied O (Φ.cell R hC hnw hX), hpc1⟩

omit [Host] in
theorem fresh_seed {cell : Cell} (h : seedMap s.seg.seeds x = some cell) : s.fresh x = cell := by
  unfold seedMap at h
  simp only [SegMem.fresh, h]

omit [Host] in
theorem fresh_none (h : seedMap s.seg.seeds x = none) : s.fresh x =
    if ProverAsm.Model.Segments.inRange s.seg.next x || s.foreign x then .unwritten
    else if x / 65536 < s.mem.pages then s.mem.cells x else .unwritten := by
  unfold seedMap at h
  simp only [SegMem.fresh, h]
  rfl

/-- **No seed** (`133`). -/
theorem noSeed_stage (hE : c.E.Ok) (hp : Placed code k) (Φ : Fix c m0 σ0 ctrl0 g0 s x sc t pg pgt n) {st : MachineState}
    (R : Run c m0 σ0 ctrl0 g0 s.seg.overlay ab σ ctrl g st.data) (hgr : 1 ≤ g.growth)
    (B : Body c m0 s x pgt n st.data) (hno : seedMap s.seg.seeds x = none)
    (hpc : st.pc = Host.addrOf (k + 133)) :
    Eventually c.E.tr (Fresh k c m0 σ0 ctrl0 g0 s x ab) st := by
  have G := Φ.G
  have hfr := fresh_none hno
  have hn64 : n < 2 ^ 64 := lt_of_lt_of_le (ProverX64V3Clmul.Pool.Fixups.wordAt_lt Φ.pagesN) (by decide)
  have seg : ∀ {st : MachineState}, Fr c m0 x st.data → Match (oenv c.F c.a st.data [] []) segS st.data :=
    fun B ↦ match_body (rs := []) (sizes := []) (al := []) trivial B.rsp B.rdi Φ.al trivial
  have hwf : (oenv c.F c.a st.data [] []).WFRo := oenv_wf (R.base G) (by simp) (.inl (by simp))
  have hin : OIn c.E (oenv c.F c.a st.data [] []) := oenv_in (R.base G) (by simp) (by simp)
  have hfl := flags_val (env := oenv c.F c.a st.data [] []) B.rbp B.r12
  refine walk_exp hE hp walk_noSeed hwf hin (by simp [noSeedE, AllOf, Stop.RetOk]) hpc (seg B.fr)
    ⟨fun S hS st1 hm hc hpc1 ↦ ?_, fun S hS st1 hm hc hpc1 ↦ ?_, trivial⟩
  · -- A cell of the pages.
    have O := OkAt.of hm hS
    obtain ⟨hk, hs⟩ := leaf_mem hwf hm O.mem rfl
    have h0 := hc.1
    simp only at h0
    rw [hfl, Bool.not_eq_true', Bool.or_eq_false_iff] at h0
    obtain ⟨hnx, hfo⟩ := h0
    rw [hnx, hfo, Bool.or_self, ite_eq_right Bool.false_ne_true, Φ.pageCount] at hfr
    have R1 := R.frame G Φ.h0 hk hs
    have B1 := B.fr.leaf G O (by simp [pageK]) (by simp [pageK]) hs
    have k1 : ∀ r ∈ pageK, reg st1.data r = reg st.data r := O.ks
    have hrbx := (k1 .rbx (by simp [pageK])).trans B.rbx
    have hr11 := (k1 .r11 (by simp [pageK])).trans B.r11
    have hr13 := (k1 .r13 (by simp [pageK])).trans B.r13
    have hr15 := (k1 .r15 (by simp [pageK])).trans B.r15
    clear hS hm O hc hk hs k1
    have hwf1 : (oenv c.F c.a st1.data [] []).WFRo := oenv_wf (R1.base G) (by simp) (.inl (by simp))
    have hin1 : OIn c.E (oenv c.F c.a st1.data [] []) := oenv_in (R1.base G) (by simp) (by simp)
    have hzp := zPage_val (env := oenv c.F c.a st1.data [] []) B1.rsi hr13 hn64
    refine walk_exp hE hp walk_pageT hwf1 hin1 (by simp [pageTE, AllOf, Stop.RetOk]) hpc1 (seg B1)
      ⟨fun S hS st2 hm hc hpc2 ↦ ?_, fun S hS st2 hm hc hpc2 ↦ ?_, trivial⟩
    · -- Past the pages: the static `UNWRITTEN`.
      have O := OkAt.of hm hS
      obtain ⟨hk, hs⟩ := leaf_mem hwf1 hm O.mem rfl
      have h0 := hc.1
      simp only at h0
      rw [hzp, Bool.not_eq_true', decide_eq_false_iff_not] at h0
      rw [ite_eq_right h0] at hfr
      have R2 := R1.frame G Φ.h0 hk hs
      have B2 := B1.leaf G O (by simp [pageK]) (by simp [pageK]) hs
      have hr15' := (O.ks .r15 (by simp [pageK])).trans hr15
      clear hS hm O hc hk hs
      obtain ⟨hz, hznw, hzX⟩ := Φ.zero
      let env := oenv c.F c.a st2.data [(addrOf unwrittenLabel, 32)] [2]
      have hwf2 : env.WFRo := oenv_wf (R2.base G) (by simpa using Φ.off R2 hznw (by decide) hzX)
        (.inl (by simp))
      have hin2 : OIn c.E env := oenv_in (R2.base G) (by simpa using Φ.off R2 hznw (by decide) hzX) (by simp)
      have b2 : env.base 2 = addrOf unwrittenLabel := oenv_base (r := 0) rfl
      have hmt : Match env staticS st2.data := by
        have h := match_ofMachine_ro (m := st2.data) (regions := [(c.F, 184), (c.a, 272),
          (addrOf unwrittenLabel, 32)]) (vars := fun _ ↦ 0) (ret := 0) (ro := [2])
          (sregions := [frameBytes, 272, 32]) (known := body) (labels := [(unwrittenLabel, 2)])
          (bounds := frameAl) (aliases := []) ⟨rfl, rfl, rfl, trivial⟩
          ⟨oenv_rsp B2.rsp, oenv_rdi B2.rdi, trivial⟩ ⟨b2, trivial⟩
          (frameAl_ok (env := env) (by rw [show env.base 0 = c.F from oenv_base0]; exact Φ.al)) trivial
        exact (((h.withVReg .mm0 (vecOk_vreg .mm0)).withVReg .mm1 (vecOk_vreg .mm1)).withVReg .mm2
          (vecOk_vreg .mm2)).withVReg .mm3 (vecOk_vreg .mm3)
      refine walk_exp hE hp walk_static hwf2 hin2 (by simp [staticE, AllOf, Stop.RetOk]) hpc2 hmt
        ⟨fun S hS st3 hm _ hpc3 ↦ ?_, trivial⟩
      have O := OkAt.of hm hS
      obtain ⟨hk, hs⟩ := leaf_mem hwf2 hm O.mem rfl
      exact cell_stage hE hp Φ (R2.frame G Φ.h0 hk hs) hgr (B2.leaf G O (by simp [pageK]) (by simp [pageK]) hs)
        ((O.ks .r15 (by simp [pageK])).trans hr15')
        (O.rv (.rax, .label unwrittenLabel) (by simp)) (hfr ▸ hz) hznw hzX hpc3
    · -- The page's cell.
      have O := OkAt.of hm hS
      obtain ⟨hk, hs⟩ := leaf_mem hwf1 hm O.mem rfl
      have h0 := hc.1
      simp only at h0
      rw [hzp, Bool.not_eq_false', decide_eq_true_eq] at h0
      rw [ite_eq_left h0] at hfr
      have R2 := R1.frame G Φ.h0 hk hs
      have B2 := B1.leaf G O (by simp [pageK]) (by simp [pageK]) hs
      have hr15' := (O.ks .r15 (by simp [pageK])).trans hr15
      have hr11' := (O.ks .r11 (by simp [pageK])).trans hr11
      have hrbx' := (O.ks .rbx (by simp [pageK])).trans hrbx
      have hrcx : reg st2.data .rcx = BitVec.ofNat 64 (x / 65536) := by
        rw [O.rv (.rcx, pageS) (by simp)]; exact page_val B1.rsi
      clear hS hm O hc hk hs
      obtain ⟨hw, hwn, hwX⟩ := Φ.slotX _ h0
      obtain ⟨hC, hCn, hCX⟩ := Φ.cellX h0 hnx hfo
      let env := oenv c.F c.a st2.data [(pgt + BitVec.ofNat 64 (8 * (x / 65536)), 8)] [2]
      have hwf2 : env.WFRo := oenv_wf (R2.base G) (by simpa using Φ.off R2 hwn (by decide) hwX)
        (.inl (by simp))
      have hin2 : OIn c.E env := oenv_in (R2.base G) (by simpa using Φ.off R2 hwn (by decide) hwX) (by simp)
      have b2 : env.base 2 = pgt + BitVec.ofNat 64 (8 * (x / 65536)) := oenv_base (r := 0) rfl
      have hmt : Match env pagePtrS st2.data :=
        match_body (rs := [(pgt + BitVec.ofNat 64 (8 * (x / 65536)), 8)]) (ro := [2]) (sizes := [8])
          (al := [(mkAdd64 (.reg .r11) (mkBin .mul .W64 (.reg .rcx) (.lit 8)), 2, 0)]) ⟨rfl, trivial⟩
          B2.rsp B2.rdi Φ.al ⟨by
            show (mkAdd64 (.reg .r11) (mkBin .mul .W64 (.reg .rcx) (.lit 8))).eval env =
              env.base 2 + BitVec.ofInt 64 0
            rw [eval_mkAdd64, eval_mkBin, b2, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
            show reg st2.data .r11 + BinOp.apply .mul .W64 (reg st2.data .rcx) (BitVec.ofNat 64 8) = _
            rw [hr11', hrcx]
            simp only [BinOp.apply, low_W64, ext_W64]
            rw [← BitVec.ofNat_mul, Nat.mul_comm], trivial⟩
      refine walk_exp hE hp walk_pagePtr hwf2 hin2 (by simp [pagePtrE, AllOf, Stop.RetOk]) hpc2 hmt
        ⟨fun S hS st3 hm _ hpc3 ↦ ?_, trivial⟩
      have O := OkAt.of hm hS
      obtain ⟨hk, hs⟩ := leaf_mem hwf2 hm O.mem rfl
      refine cell_stage hE hp Φ (R2.frame G Φ.h0 hk hs) hgr (B2.leaf G O (by simp [pageK]) (by simp [pageK]) hs)
        ((O.ks .r15 (by simp [pageK])).trans hr15') ?_ (hfr ▸ hC) hCn hCX hpc3
      rw [O.rv (.rax, pcellS) (by simp)]
      exact pcell_val Φ.xlt hrbx' (b2.symm ▸ Φ.word R2 hw hwX)
  · -- `UNWRITTEN`: zeros.
    have O := OkAt.of hm hS
    obtain ⟨hk, hs⟩ := leaf_mem hwf hm O.mem (by decide)
    have h0 := hc.1
    simp only at h0
    rw [hfl, Bool.not_eq_false'] at h0
    rw [h0, ite_eq_left rfl] at hfr
    have hr0 : (oenv c.F c.a st.data [] []).regions[0]? = some (c.F, 184) := rfl
    have hv : lane64 (st1.data.zmms.get512 .mm0) 0 = 0#64 := O.vr (.mm0, [.lit 0, .lit 0]) (by simp) 0 (by decide)
    refine .done _ ⟨σ, ctrl, g, R.frame G Φ.h0 hk hs, hgr, B.fr.leaf G O (by simp) (by simp) hs,
      (O.ks _ (by simp)).trans B.r15, ?_, hpc1⟩
    rw [hfr]
    refine ⟨?_, ?_, ?_, by rw [hv]; rfl, by rw [hv]; rfl⟩
    all_goals
      refine word_of_write hm hr0 (by decide) (v := .lit 0) (fun i hi ↦ ?_) rfl (by decide)
      rw [O.mem]
      repeat rw [findWrite_cons, ite_eq_right (by dsimp only; omega)]
      exact findWrite_head hi

/-- **The seed found** (`109`), copied. -/
theorem seed_stage (hE : c.E.Ok) (hp : Placed code k) (Φ : Fix c m0 σ0 ctrl0 g0 s x sc t pg pgt n) {st0 st : MachineState}
    (R : Run c m0 σ0 ctrl0 g0 s.seg.overlay ab σ ctrl g st0.data) (hgr : 1 ≤ g.growth)
    (B : Body c m0 s x pgt n st0.data) (hA : SeedProbeAt c.E c.F c.a sc t x st0.data) {i : Nat}
    (hf : t.find x = some i) (hH : SeedHit k st0.data i st) :
    Eventually c.E.tr (Fresh k c m0 σ0 ctrl0 g0 s x ab) st := by
  have G := Φ.G
  obtain ⟨hpc, hsame, hr10⟩ := hH
  -- The bucket is full.
  obtain ⟨p, hpm, j, hj, hh, hi⟩ := ProverAsm.Model.Segments.RawTable.probe_some t x _ _ _ _ Nat.and_le_right hf
  have hfull : (t.ctrl i).toNat < 0x80 := by
    simp only [ProverAsm.Model.Segments.RawTable.hit, Bool.and_eq_true, beq_iff_eq] at hh
    rw [hi]
    exact hA.fullOf p hpm j hj (by rw [hh.1]; exact ProverAsm.Model.Segments.RawTable.h2_lt x)
  have him : i ≤ t.mask := hi ▸ Nat.and_le_right
  have hval := (ProverAsm.Model.Segments.RawTable.find_some Φ.seeds.rep hf).2
  have hfr := fresh_seed hval
  have hC := (Φ.seeds.full i him hfull).2
  obtain ⟨hbn, hbX⟩ := Φ.bktX i him hfull
  have hnw : NoWrap (seedBucket sc i + 8#64) 32 := by
    unfold NoWrap at hbn ⊢
    rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, toNat_add_of_lt (by omega)]; omega
  have hX : ∀ q, InRange (seedBucket sc i + 8#64) 32 q → c.XR σ0 (ob ctrl0 g0) q := fun q hq ↦
    hbX q (inRange_part (o := 8) (k := 32) hbn (by decide) hq)
  have R1 := R.same G Φ.h0 hsame.1
  have B1 := B.same hsame (by decide)
  let env := oenv c.F c.a st.data [(seedBucket sc i + 8#64, 32)] [2]
  have hwf : env.WFRo := oenv_wf (R1.base G) (by simpa using Φ.off R1 hnw (by decide) hX) (.inl (by simp))
  have hin : OIn c.E env := oenv_in (R1.base G) (by simpa using Φ.off R1 hnw (by decide) hX) (by simp)
  have b2 : env.base 2 = seedBucket sc i + 8#64 := oenv_base (r := 0) rfl
  have hmt : Match env seedS st.data :=
    match_body (rs := [(seedBucket sc i + 8#64, 32)]) (ro := [2]) (sizes := [32]) (al := [(seedEnd, 2, 32)])
      ⟨rfl, trivial⟩ B1.fr.rsp B1.fr.rdi Φ.al ⟨by
        show (mkAdd64 (.reg .rax) (mkBin .mul .W64 (.reg .r10) (.lit 8))).eval env = env.base 2 + BitVec.ofInt 64 32
        rw [eval_mkAdd64, eval_mkBin, b2]
        show reg st.data .rax + BinOp.apply .mul .W64 (reg st.data .r10) (BitVec.ofNat 64 8) = _
        rw [hr10, (hA.of_same hsame).rax]
        simp only [BinOp.apply, low_W64, ext_W64]
        rw [seed_alias, BitVec.add_assoc]
        rfl, trivial⟩
  refine walk_exp hE hp walk_seed hwf hin (by simp [seedE, AllOf, Stop.RetOk]) hpc hmt
    ⟨fun S hS st1 hm _ hpc1 ↦ ?_, trivial⟩
  have O := OkAt.of hm hS
  obtain ⟨hk, hs⟩ := leaf_mem hwf hm O.mem (by decide)
  exact .done _ ⟨σ, ctrl, g, R1.frame G Φ.h0 hk hs, hgr, B1.fr.leaf G O (by simp) (by simp) hs,
    (O.ks _ (by simp)).trans B1.r15, copied O (Φ.cell R1 (hfr.symm ▸ hC) hnw hX), hpc1⟩

/-- **The new cell.** -/
theorem fresh_stage (hE : c.E.Ok) (hp : Placed code k) (Φ : Fix c m0 σ0 ctrl0 g0 s x sc t pg pgt n) {st : MachineState}
    (h : Ready k c m0 σ0 ctrl0 g0 s x sc t pgt n ab st) :
    Eventually c.E.tr (Fresh k c m0 σ0 ctrl0 g0 s x ab) st := by
  obtain ⟨σ, ctrl, g, R, hgr, B, ⟨hpc, h0⟩ | ⟨hpc, hA, hr8, hrdx⟩⟩ := h
  · exact noSeed_stage hE hp Φ R hgr B (Φ.seeds.rep.items h0 x) hpc
  · obtain ⟨gb, -, hgm, -, hgc, -, -, _, hr, -⟩ := Φ.seedsGen
    refine (seed_find hE hp hA Φ.al hr hgm.symm (fun j ↦ (hgc j).symm) st hpc (SameOn.refl _) hr8 hrdx).bindR
      fun st1 h1 ↦ ?_
    rcases h1 with ⟨i, hf, hH⟩ | ⟨hf, hpc1, hs⟩
    · exact seed_stage hE hp Φ R hgr B hA hf hH
    · refine noSeed_stage hE hp Φ (R.same Φ.G Φ.h0 hs.1) hgr (B.same hs (by decide)) ?_ hpc1
      rcases hv : seedMap s.seg.seeds x with _ | v
      · rfl
      · obtain ⟨i, hi, -⟩ := ProverAsm.Model.Segments.RawTable.find_of_mem Φ.seeds.rep hv
        rw [hf] at hi; cases hi

end

end ProverX64V3Clmul.Execute.SegWalk.Callee.Over
