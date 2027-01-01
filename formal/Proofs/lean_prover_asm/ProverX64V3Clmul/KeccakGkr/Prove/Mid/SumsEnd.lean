module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.SumsLayout
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.SumsKit
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.FreeState
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.OpenJoin
public import ProverAsm.Heavy

/-!
# `Witness::prove`'s sums dispatch: its end (x86-64)

`SumsEnd`: the dispatch's end as both its paths leave it (the pool's and the inline one's), the buffer the model's sums.
`SumsEnd.cut`: with the state at the head (`SumsHead`), the cut `c1153` with `P1153`.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Mle.FillTab (Disp DispAt)
open ProverAsm.Statement.TranscriptTier (Region)
open ProverAsm.Statement (SliceAt F192At KAt)
open ProverX64V3Clmul.KeccakGkr.StepSums (Layout)

@[expose] public section

/-- **The sums dispatch's end** from the head `st0` (the run there with the lines `lines`, the runtime `σc`): memory changed only where a dispatch
writes, in the buffer, where a late worker may write and in the runtime's memory; the buffer the model's sums. -/
structure SumsEnd [Host] (k : Nat) (c : Call) (g : Nat → BitVec 64) (tns : List (BitVec 64 × BitVec 64)) (sps : List (BitVec 64)) (st0 : MachineState)
    (lines : Nat → BitVec 64 × Nat) (σc : RtState) (lines' : Nat → BitVec 64 × Nat) (σ' : RtState) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 1153)
  rsp : rspOf st.data = c.base + 16#64
  rbp : reg st.data .rbp = g 105
  kept : KeptOff (RtMem σc c.X.T lines st0.data.dmem) st0.data.dmem st.data.dmem
  same : SameOutside st0.data.dmem st.data.dmem fun q ↦ DispW kitK2 c st0.data q ∨ InRange (g 82) (48 * nM c) q ∨
    (2 ≤ c.X.T ∧ LateFree σc c.X.wp c.X.T c.X.tbs q) ∨ RtMem σc c.X.T lines st0.data.dmem q
  away : Away k c c1018 (P1018 c) g st0 (fun q ↦ False ∨ InRange c.base 2008 q) lines' (sumsBl c g :: blkF c g tns) σ' st.data
  sums : (layM c g tns sps).sums.size = (layM c g tns sps).N ∧
    ∀ e < (layM c g tns sps).N, F192At (fun _ ↦ True) st.data.dmem ((layM c g tns sps).elA e) ((layM c g tns sps).sums.getD e 0)

/-- The ghosts at `c1153`: `sums`' capacity and length `n`. -/
def sumsG (c : Call) (g : Nat → BitVec 64) (j : Nat) : BitVec 64 := if j = 81 ∨ j = 83 then BitVec.ofNat 64 (nM c) else g j

/-- A frame word of `c1153`, off the lock's slot: a word of `c1018` with a value that `81` and `83` do not enter, or one of `n`'s. -/
def frameWordOk (w : Write) : Bool :=
  decide (w.r = 0 ∧ w.n = 8 ∧ 16 ≤ w.off ∧ w.off + 8 ≤ 2016 ∧ (w.off + 8 ≤ 312 ∨ 320 ≤ w.off)) &&
    ((decide (w ∈ c1018.words) && w.v.ghostOff badS) || decide (w ∈ nWords))

/-- A word of `c1153` in an entry region past the frame. -/
def gotWordOk (w : Write) : Bool :=
  decide (w ∈ c1018.words) && w.v.ghostOff badS && decide (w.r ≠ 0) &&
    match c1018.rs[w.r]? with
    | some p => decide (w.off + w.n ≤ p.2)
    | none => false

end

public section

theorem words1153_ok : c1153.words.all (fun w ↦ frameWordOk w || gotWordOk w) = true := by heavy_decide

theorem rs1018_ok : (c1018.rs.all fun p ↦ decide (p.1 ≠ 81 ∧ p.1 ≠ 83)) = true ∧
    (c1018.labels.all fun p ↦ decide (c1018.labels.lookup p.1 = some p.2)) = true ∧ c1153.bounds.all (fun p ↦ p.1.ghostOff badS) = true := by heavy_decide

variable [Host] {k : Nat} {c : Call}

/-- **What a dispatch from the sums' site does not write**: a byte that is neither shared nor the runtime's, off the frame's lowest bytes, the lock's
slot and the callees' stack. -/
theorem off_disp {lines : Nat → BitVec 64 × Nat} {bl : List Region} {σc : RtState} {d : MachineData} (hr : RunAt c lines bl (sp1 c) σc d)
    {q : BitVec 64} (hS : ¬ c.X.Shared lines d.dmem q) (ho : ¬ σc.own q) (hm : (d.dmem.get? q).isSome) (h16 : ¬ InRange c.base 16 q)
    (hsl : ¬ InRange (c.base + BitVec.ofNat 64 312) 8 q) (hlo : ¬ InRange c.lo (c.S - 8) q) :
    ¬ (DispW kitK2 c d q ∨ (2 ≤ c.X.T ∧ LateFree σc c.X.wp c.X.T c.X.tbs q) ∨ RtMem σc c.X.T lines d.dmem q) := by
  have hdisp := hr.disp
  rintro ((h | h | ⟨s, hs, h⟩ | ⟨hT, h⟩ | h) | ⟨hT, h⟩ | h | h | h)
  · exact hS (.inr (.inl (.inr (.inl (by rw [h]; exact ProverX64V3Clmul.Mle.FillTab.inRange_self _)))))
  · exact h16 h
  · obtain rfl := List.mem_singleton.mp hs
    exact hsl h
  · exact hS (.inl (.inl ⟨hT, .inl h⟩))
  · exact hlo h
  · rcases h with h | ⟨i, -, hi, h⟩
    · exact hS (.inl (.inl ⟨hT, .inr ((Disp.late_iff hdisp.thr).mpr h)⟩))
    · refine hS (.inl (.inl ⟨hT, .inl ⟨hT, .inr (.inl ?_)⟩⟩))
      have hpnw := (ProverX64V3Clmul.Runtime.PoolAt.array (hdisp.pool hT).pool).2
      have h1 := Nat.mul_le_mul_left workerBytes (Nat.succ_le_of_lt hi)
      unfold NoWrap workerBytes at hpnw
      unfold InRange workerBytes at h ⊢
      unfold workerBytes at h1
      bv_omega
  · exact ho h
  · exact not_isNone_of_isSome hm h
  · obtain ⟨i, hi, h⟩ := h
    exact hS (.inl (.inr (.inr ⟨i, hi, h⟩)))

/-- **The cut after the sums' dispatch**: `IN_TASK` cleared (`c1153`), with `P1153`. -/
theorem SumsEnd.cut (he : Entry c) {g : Nat → BitVec 64} {st0 : MachineState}
    (hA : At2 k c.m0 2008 (Out c) NoH c1018 (P1018 c) g st0 (rtRel (RelC c))) {tns : List (BitVec 64 × BitVec 64)} {sps : List (BitVec 64)}
    (H : SumsHead c g tns sps st0.data) {lines lines' : Nat → BitVec 64 × Nat} {σc σ' : RtState}
    (hr : RunAt c lines (sumsBl c g :: blkF c g tns) (sp1 c) σc st0.data) {st : MachineState} (E : SumsEnd k c g tns sps st0 lines σc lines' σ' st) :
    At2 k c.m0 2008 (Out c) NoH c1153 (P1153 c) (sumsG c g) st (rtRel (RelC c)) := by
  have hS := hA.p.p.1
  have hP := hS.p
  have hnle := hS.nle
  obtain ⟨b1, b2, b3, b4, hn, hS0⟩ := he.rsp_toNat
  have hlt := nM_lt he
  have hfr : ∀ i, 16 ≤ i → i < 2016 → (i < 312 ∨ 320 ≤ i) → st.data.dmem.get? (c.base + BitVec.ofNat 64 i) = st0.data.dmem.get? (c.base + BitVec.ofNat 64 i) :=
    fun i h1 h2 h3 ↦ by
      have hst := he.frame_stack (i := i) h2
      have hv : (c.base + BitVec.ofNat 64 i).toNat = c.base.toNat + i := toNat_add_ofNat _ _ (by omega)
      have hv' : (c.base + BitVec.ofNat 64 312).toNat = c.base.toNat + 312 := toNat_add_ofNat _ _ (by omega)
      refine E.same _ fun hx ↦ ?_
      have hno := off_disp hr (hr.stackX _ (.inl hst)) (KeccakGkr.Frame.not_own he.rt hr.frame (fun _ hp ↦ (he.oldLine_off hp).1) hst)
        (hr.stackMapped he hst) (by rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega), hv]; omega)
        (by rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega), hv, hv']; omega) (by rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega), hv]; omega)
      rcases hx with hx | hx | hx
      · exact hno (.inl hx)
      · exact he.block_not_stack hr List.mem_cons_self hx hst
      · exact hno (.inr hx)
  have hap := H.run.2.2
  have hbl : AgreeBl (blkF c g tns) st0.data.dmem st.data.dmem := fun b hb i hi ↦ by
    have hb' : b ∈ sumsBl c g :: blkF c g tns := List.mem_cons_of_mem _ hb
    have hin := inRange_of_lt b.1 hi
    obtain ⟨ho, hm⟩ := hr.block_off hb' hin
    have hns := he.block_not_stack hr hb' hin
    refine E.same _ fun hx ↦ ?_
    have hno := off_disp hr (hr.blOff b hb' _ hin).1 ho hm (fun h ↦ hns (frame_scratch he (by unfold InRange at h ⊢; omega)))
      (fun h ↦ hns (frame_scratch he (by
        obtain ⟨j, hj, e⟩ := eq_add_of_inRange h
        rw [e, add_add_ofNat]
        exact inRange_of_lt _ (by omega)))) fun h ↦ hns (he.out_stack h).1
    rcases hx with hx | hx | hx
    · exact hno (.inl hx)
    · exact ProverX64V3Clmul.Runtime.not_inRange_of_apart ((List.pairwise_cons.mp hap).1 b hb) (hr.blockNw List.mem_cons_self) (hr.blockNw hb') hin hx
    · exact hno (.inr hx)
  have hdf := E.away.df
  have h702 : ∀ b ∈ blk702 c g, b ∈ blkF c g tns := fun b hb ↦ List.mem_append_left _ (List.mem_append_left _ hb)
  have hkp : ∀ b ∈ keptBl c g, b ∈ blkF c g tns := fun b hb ↦ h702 b (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hb)))
  have hmu : AgreeOn st0.data.dmem st.data.dmem (BitVec.ofNat 64 (fr c 1560)) (24 * (firstM c).mu.length) := fun i hi ↦ by
    rw [show (firstM c).mu.length = 16 from muM_length he] at hi
    rw [ofNat_fr, add_add_ofNat]
    exact hfr _ (by omega) (by omega) (.inr (by omega))
  have hK : MidK c g st.data := hP.k.keep (hbl.of_sub hkp) hmu hdf
  have hnt : (BitVec.ofNat 64 (nM c)).toNat = nM c := by rw [BitVec.toNat_ofNat]; omega
  have hnw82 : (g 82).toNat + 48 * nM c ≤ 2 ^ 64 := hr.blockNw (b := sumsBl c g) List.mem_cons_self
  have hg : ∀ j, j ≠ 81 → j ≠ 83 → sumsG c g j = g j := fun j h1 h2 ↦ ite_eq_right (by omega)
  have h81 : sumsG c g 81 = BitVec.ofNat 64 (nM c) := rfl
  have h83 : sumsG c g 83 = BitVec.ofNat 64 (nM c) := rfl
  have hK' : MidK c (sumsG c g) st.data := ⟨hK.1, hK.2, hK.3, hK.4, hK.5, hK.6, hK.7, hK.8, hK.9, hK.10, hK.11, hK.12, hK.13, hK.14, hK.15, hK.16⟩
  have hFT := H.folds.keep hbl
  have hsz : (atM c).sums.size = 2 * nM c := E.sums.1
  have hlen64 : (groupsM c).length < 2 ^ 64 := lt_of_le_of_lt hP.groupsLen.2 (g 100).isLt
  have hFK : FK c (sumsG c g) st.data := {
    k := hK'
    sums := by
      refine ⟨by show (g 82).toNat + 24 * (atM c).sums.size ≤ 2 ^ 64; rw [hsz]; omega, fun i hi ↦ ?_⟩
      have h1 := E.sums.2 i (by rw [hsz] at hi; exact hi)
      show F192At _ _ (BitVec.ofNat 64 ((g 82).toNat + 24 * i)) _
      rw [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      exact h1
    sumsLen := ⟨hsz, rfl, rfl, lt_of_le_of_lt hnle (by decide)⟩
    cw := sliceE_keepCap hP.cw (by simpa using hP.cwLen.2.1) (hbl _ (h702 _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
      List.mem_cons_self)))))
    cwLen := hP.cwLen
    bw := hP.bw
    bwLen := ⟨hP.bwLen, hP.bwPos⟩
    tls := hP.tls
    sumsAl := hS.al }
  have hFH : FoldsH c (sumsG c g) tns st.data := {
    len := hFT.1
    g102 := hP.groupsLen.1
    g107 := hFT.2.1
    buf := hFT.2.2.1
    hdr := fun i hi ↦ by
      have hi' : i < tns.length := by rw [hFT.1]; exact hi
      obtain ⟨f1, f2, -, f3, f4, -⟩ := hFT.2.2.2 i hi hi'
      have e1 : (groupsM c).getD i (0, []) = (groupsM c)[i] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
      have e2 : tns.getD i (0, 0) = tns[i] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']; rfl
      unfold ncM
      rw [e1, e2]
      exact ⟨f1, f2, f3, f4⟩ }
  have hperm : (sumsBl c g :: blkF c g tns).Perm (foldsFrom c tns 0 ++ bl1178 c (sumsG c g)) := by
    have e1 : bl1178 c (sumsG c g) = capBl (g 108) (g 107) 56 ++ (capBl (g 103) (g 104) 8 ++ (capBl (g 105) (g 106) 8 ++ (capBl (g 101) (g 100) 24 ++
        (keptBl c g ++ (g 61, 24 * (g 60).toNat) :: [sumsBl c g])))) := by
      have := capBl_sums (c := c) (g := sumsG c g) rfl rfl (lt_of_le_of_lt hnle (by decide))
      unfold bl1178 bl1184 bl1191 bl1197 baseBlF
      rw [this]
      rfl
    rw [e1]
    unfold foldsFrom blkF blk702
    rw [List.drop_zero, List.perm_iff_count]
    intro a
    simp only [List.count_append, List.count_cons, List.count_nil]
    omega
  have hrun : MidRun c (sumsBl c g :: blkF c g tns) st.data := ⟨⟨lines', σ', E.away.run⟩, H.run.2.1, H.run.2.2⟩
  have hb0 : (c1018.envAt k g st0.data).regions[0]? = some (c.base, 2016) := region0 hA rfl
  obtain ⟨hrs1, hlab1, hbd1⟩ := rs1018_ok
  have hgrs : ∀ p ∈ c1018.rs, sumsG c g p.1 = g p.1 := fun p hp ↦ by
    have := of_decide_eq_true (List.all_eq_true.mp hrs1 p hp)
    exact hg _ this.1 this.2
  have hregs : (c1153.envAt k (sumsG c g) st.data).regions = (c1018.envAt k g st0.data).regions := regions_congr rfl hgrs
  have hvars : ∀ i, badS i = false → (c1153.envAt k (sumsG c g) st.data).vars i = (c1018.envAt k g st0.data).vars i := fun i hi ↦ by
    simp only [badS, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hi
    exact hg i hi.1 hi.2
  have hev : ∀ s : Sym, s.ghostOff badS = true → s.eval (c1153.envAt k (sumsG c g) st.data) = s.eval (c1018.envAt k g st0.data) := fun s hs ↦
    Sym.eval_ghostOff hvars hregs s hs
  have hbase : ∀ r, (c1153.envAt k (sumsG c g) st.data).base r = (c1018.envAt k g st0.data).base r := fun r ↦ by unfold Env.base; rw [hregs]
  have hbase0 : (c1018.envAt k g st0.data).base 0 = c.base := Env.base_eq hb0
  -- A byte of an entry region past the frame is as at the head.
  have hreg : ∀ {p}, InRegs (c1018.envAt k g st0.data) p → ¬ Out c p ∧ (c.m0.dmem.get? p).isSome := regByte he hA ⟨rfl, rfl⟩
  have hmap : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (c1018.envAt k g st0.data).regions[r]? = some (b, n) → Mapped st.data.dmem b n :=
    fun r b n hrb i hi ↦ by
      obtain ⟨hno, hm⟩ := hreg ⟨r, b, n, hrb, inRange_of_lt b hi⟩
      refine E.kept _ (fun hx ↦ ?_) (hA.wf.mapped r b n hrb i hi)
      have h3 : c.σ.own (b + BitVec.ofNat 64 i) ∨ Unm c.m0 (b + BitVec.ofNat 64 i) ∨ oldLine c (b + BitVec.ofNat 64 i) := by
        rcases hx with hx | hx | ⟨w, hw, hx⟩
        · exact hr.born (.inl hx)
        · exact hr.born (.inr hx)
        · exact hr.linesFrom w hw _ hx
      exact (born3_out h3).elim hno (not_unm_of_isSome hm)
  have hword0 := fun {o : Nat} {v : Sym} (h : (⟨0, o, 8, v⟩ : Write) ∈ c1018.words) ↦ At2.wordAt0 hA hb0 h
  have hN : nS.eval (c1018.envAt k g st0.data) = BitVec.ofNat 64 (nM c) := sumsN_eval he hP.k.g31
  refine Away.enter he E.away (B := c1153) E.pc rfl rfl rfl rfl (fun p hp ↦ of_decide_eq_true (List.all_eq_true.mp hlab1 p hp)) hgrs
    (fun j hj ↦ hg j (by omega) (by omega)) rfl rfl rfl (by decide) (fun p hp ↦ ?_) (fun w hw i hi ↦ ?_) (fun p hp ↦ by cases hp) (fun p hp ↦ by cases hp)
    (fun p hp ↦ ?_) hmap ⟨hFK, tns, hFH, hrun.perm1 hperm⟩
  · have hp : p = (.rsp, .ptr 0 16) ∨ p = (.rbp, .var 105) := by simpa [c1153, base] using hp
    rcases hp with rfl | rfl
    · show reg st.data .rsp = (c1153.envAt k (sumsG c g) st.data).base 0 + BitVec.ofInt 64 16
      rw [hbase, hbase0]
      exact E.rsp
    · exact E.rbp
  · have hok := List.all_eq_true.mp words1153_ok w hw
    obtain ⟨r, off, n, v⟩ := w
    simp only at hi
    rw [hbase]
    rcases Bool.or_eq_true_iff.mp hok with hok | hok
    · -- a word of the frame
      simp only [frameWordOk, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at hok
      obtain ⟨⟨rfl, rfl, o1, o2, o3⟩, hok⟩ := hok
      rw [hbase0]
      have hmem := hfr (off + i) (by omega) (by omega) (by omega)
      rw [hmem]
      have hfin : ∀ {v' : Sym}, (⟨0, off, 8, v'⟩ : Write) ∈ c1018.words → v.eval (c1153.envAt k (sumsG c g) st.data) = v'.eval (c1018.envAt k g st0.data) →
          st0.data.dmem.get? (c.base + BitVec.ofNat 64 (off + i)) = some (Sym.byteOf (v.eval (c1153.envAt k (sumsG c g) st.data)) i) := fun {v'} h1 h2 ↦ by
        have := hA.m.known ⟨0, off, 8, v'⟩ h1 i hi
        rw [hbase0] at this
        rw [h2]
        exact this
      rcases hok with ⟨h1, h2⟩ | h1
      · exact hfin h1 (hev v h2)
      · simp only [nWords, List.mem_cons, List.not_mem_nil, or_false, Write.mk.injEq] at h1
        rcases h1 with ⟨-, rfl, -, rfl⟩ | ⟨-, rfl, -, rfl⟩ | ⟨-, rfl, -, rfl⟩
        · exact hfin (v' := nS) (by decide) hN.symm
        · exact hfin (v' := nS) (by decide) hN.symm
        · refine hfin (v' := .bin .shr .W64 nS (.lit 32)) (by decide) ?_
          show BinOp.apply .shr .W64 (BitVec.ofNat 64 (nM c)) _ = BinOp.apply .shr .W64 (nS.eval _) _
          rw [hN]
          rfl
    · -- a word of a region that the function only reads
      simp only [gotWordOk, Bool.and_eq_true, decide_eq_true_eq] at hok
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hok
      rw [hev v h2]
      have hkn := hA.m.known ⟨r, off, n, v⟩ h1 i hi
      refine Eq.trans ?_ hkn
      split at h4
      swap
      · cases h4
      next p hrp =>
      have h4 := of_decide_eq_true h4
      have hrb : (c1018.envAt k g st0.data).regions[r]? = some (g p.1, p.2) := by
        show (c1018.regions g)[r]? = _
        rw [Cut.regions_get, hrp]
        rfl
      have hbr : (c1018.envAt k g st0.data).base r = g p.1 := Env.base_eq hrb
      rw [hbr]
      have hin : InRange (g p.1) p.2 (g p.1 + BitVec.ofNat 64 (off + i)) := inRange_of_lt _ (by omega)
      obtain ⟨hno, hm⟩ := hreg ⟨r, _, _, hrb, hin⟩
      refine E.away.same _ fun hx ↦ ?_
      rcases hx with (hx | hx) | hx | hx
      · exact hx
      · have hap := hA.wf.disjointOf 0 r c.base (g p.1) 2016 p.2 (show 0 ∉ c1018.ro by decide) (Ne.symm h3) hb0 hrb
        exact ProverX64V3Clmul.Runtime.not_inRange_of_apart hap (hA.wf.noWrap 0 _ _ hb0) (hA.wf.noWrap r _ _ hrb) hin
          (Nat.lt_of_lt_of_le hx (by decide))
      · exact hno hx
      · exact not_unm_of_isSome hm hx
  · rw [hev p.1 (List.all_eq_true.mp hbd1 p hp)]
    exact hA.m.bounds p.1 p.2 hp

end

#guard_axioms SumsEnd.cut

end ProverX64V3Clmul.KeccakGkr.Prove
