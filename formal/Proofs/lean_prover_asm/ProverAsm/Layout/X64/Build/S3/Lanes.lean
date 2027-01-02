module

public import ProverAsm.Layout.X64.Build.S3.PadRun
public import ProverAsm.Layout.X64.Build.Callees

/-!
# S3's call (x86-64): `block_lanes_into`, 1828 to 1829
-/

namespace ProverAsm.Layout.X64.Build.S3

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverAsm.Layout.X64.Build.T ProverAsm.Layout.X64.Build.D2
open ProverAsm.Model.Witness.Columns LeanVM.Protocol.Verifier

set_option Elab.async false

public section

section
variable [Host] {rt₀ rt : Runtime} {S Sr : Nat} {σ0 : RtState} {T : Nat} {cold : Option Nat} {pool wp cell tb : BitVec
    64}
    {sc : Scratches}
    {a : BuildArgs} {k cd : Nat}
  {m0 : MachineData} {g : Nat → BitVec 64} {st st1 : MachineState}
  {Stp : MachineState → Prop}

/-- **The facts after `block_lanes_into`** (1829). -/
@[expose] def PL (cold : Option Nat) (rt : Runtime) (S : Nat) (σ0 : RtState) (T : Nat) (pool wp cell : BitVec 64)
    (sc : Scratches)
    (a : BuildArgs) (cd : Nat) (tb : BitVec 64)
    (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  ∃ L, RowsAt a L g ∧ g 215 = BitVec.ofNat 64 (64 - L) ∧ Past3 a L ∧ PV cold rt S σ0 T pool wp cell sc a cd tb m0
    (PadAt σ0 T sc m0 g) g d

/-- **`block_lanes_into`'s call**, from the leaf that calls it. -/
theorem lanes_step (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hSr : Sr + 8 ≤ S)
    (hbl : BlockLanesS Stp rt Sr)
    (hA : AtT cd m0 c1790 (PV cold rt S σ0 T pool wp cell sc a cd tb m0 noX) g st) {lf : Leaf} {t : Tgt}
    (ht : tgtE 1829 = some t)
    (hstop : lf.stop = .call blockLanes 1829) (hok : callT c1790 lim3 t lf.S = true) (ho : oldTo 200 c1790 tgtE lf =
    true)
    (hw : writesWithin lf.S limF = true)
    (hnum : nums (σB t.e lf.S) = true) (hn215 : (σB t.e lf.S).lookup 215 = some clzR)
      (hrsp : lf.S.reg .rsp = some (.ptr 0 0)) (hrdi : lf.S.reg .rdi = some
    (.ptr 0 2200))
    (hrsi : lf.S.reg .rsi = some (.lit 12)) (hrdx : lf.S.reg .rdx = some (.ptr 0 1352)) (hslot : wordS lf.S 0 1352 =
    .lit 0)
    (c1 : lf.conds.contains (eqR, false) = true) (c2 : lf.conds.contains (eqE, false) = true) (c3 : lf.conds.contains
    (pastR, false) = true)
    (hl : lf.Holds (c1790.envAt cd g st.data) cd st1) :
    Eventually (step1 Host.exe) (fun st2 ↦ (∃ g', AtT cd m0 c1829
        (PL cold rt S σ0 T pool wp cell sc a cd tb m0) g' st2 ∧ Kp g st.data.dmem g' st2.data.dmem) ∨
        Stp st2) st1 := by
  obtain rfl := Option.some.inj ht
  have hS8 : 8 ≤ S := by omega
  obtain ⟨hm, hcs, hpc⟩ := hl
  rw [hstop] at hpc
  obtain ⟨_, _, _, _, _, _, _, _, _, hP0, _⟩ := id hA.p
  have h1 := hA.p.keep h hS8 hA rfl hm hw (g' := g) (X' := noX) (fun _ _ ↦ rfl) rfl fun _ _ _ _ _ ↦ trivial
  have hk1 : Kp g st.data.dmem g st1.data.dmem := hA.p.kp h hS8 hA rfl hm hw (fun _ _ ↦ rfl)
  obtain ⟨hB, b, wins, w1, w2, w3, w4, σ, ba, P, hb, -⟩ := h1
  have h58 := steps_fit w1 hb hB.steps.2
  obtain ⟨o1, o2⟩ := oldTo_spec ho (.inr (.inl ⟨_, hstop⟩)) (t :=
      { e := { B := c1829, call := some blockLanes, resM := resBL, clim := [(0, 2200, 2224)] } }) rfl
  simp only [nums, Bool.and_eq_true, beq_iff_eq] at hnum
  obtain ⟨⟨⟨⟨n204, n205⟩, n212⟩, n213⟩, n214⟩ := hnum
  -- the frame's words
  have hF := h.frame
  have hreg0 := Fragment.region0 (size := 2888) hA rfl st.data
  have hb0 : (c1790.envAt cd g st.data).base 0 = Fragment.fragBase m0 := ProverAsm.Commit.X64.Keep.base0 hA rfl _
  have hfb := Fragment.fragBase_toNat (m := m0) hF.1
  have hnwF : (rspOf m0).toNat + 2888 ≤ 2 ^ 64 := hF.2.1
  have hrsp1 : rspOf st1.data = Fragment.fragBase m0 := ProverAsm.Commit.X64.Keep.rsp_frag hA rfl hm hrsp
  have hrdi' : reg st1.data .rdi = Fragment.fragBase m0 + BitVec.ofNat 64 2200 := by
    refine (hm.regs _ _ hrdi).trans ?_
    show (c1790.envAt cd g st.data).base 0 + BitVec.ofInt 64 2200 = _
    rw [hb0]
    rfl
  have hrdx' : reg st1.data .rdx = Fragment.fragBase m0 + BitVec.ofNat 64 1352 := by
    refine (hm.regs _ _ hrdx).trans ?_
    show (c1790.envAt cd g st.data).base 0 + BitVec.ofInt 64 1352 = _
    rw [hb0]
    rfl
  have hrsi' : reg st1.data .rsi = BitVec.ofNat 64 12 := hm.regs _ _ hrsi
  have e2200 : Fragment.fragBase m0 + BitVec.ofNat 64 2200 = off (rspOf m0) 2192 := Fragment.fragBase_add m0 (j := 2200)
      (by omega)
  have e1352 : Fragment.fragBase m0 + BitVec.ofNat 64 1352 = off (rspOf m0) 1344 := Fragment.fragBase_add m0 (j := 1352)
      (by omega)
  have slot : ∀ {o : Nat}, o + 24 ≤ 2888 → ∀ x, InRange (off (rspOf m0) o) 24 x → Fragment.InFrag m0 2888 x :=
      fun ho x hx ↦ hF.inFrag_slot ho hx
  have toN : ∀ o, o < 2888 → (off (rspOf m0) o).toNat = (rspOf m0).toNat + o := fun o ho ↦
      toNat_add_ofNat _ _ (by omega)
  have fr : ∀ {o : Nat}, o + 24 ≤ 2888 → ∀ i < 24, ¬ σ.own (off (rspOf m0) o + BitVec.ofNat 64 i) ∧
      (st1.data.dmem.get? (off (rspOf m0) o + BitVec.ofNat 64 i)).isSome := fun ho i hi ↦
    ⟨(P.inFrag h hS8 (slot ho _ (inR _ hi))).1, (P.inFrag h hS8 (slot ho _ (inR _ hi))).2.2⟩
  have hpre := P.pre h hSr hrsp1
  obtain ⟨htab, hrc, hro⟩ := P.blTables h hS8 hSr hrsp1
  have regOf : ∀ {o : Nat}, o + 24 ≤ 2888 → OffStack st1.data Sr (off (rspOf m0) o) 24 ∧
      (∀ i < 24, ¬ σ.own (off (off (rspOf m0) o) i)) ∧
      GotApart (off (rspOf m0) o) 24 := fun ho ↦
    ⟨hF.offStack h.rtPre.1 hSr hrsp1 (by decide) ho, fun i hi ↦ (fr ho i hi).1, ProverAsm.Commit.X64.Keep.GotApart.sub
        hF.gotApart (slot ho)⟩
  have hpreB : BlockLanesIntoPre rt Sr σ 12 st1.data := by
    refine ⟨hpre, ?_, hB.base.1, by rw [hrsi']; rfl, by decide, by decide, ?_, fun i hi ↦ ?_, fun i hi ↦ ?_, ?_, htab,
        hrc, hro⟩
    · rw [hrsp1, hfb]
      have h16 := h.2.1
      have h8 := hF.1
      omega
    · rw [hrdx']
      have := leaf_word hm hA.wf hreg0 (o := 1352) (by decide)
      rw [hslot] at this
      exact ProverAsm.Bus.X64.usizeAt_of_wordAt this (by decide)
    · rw [hrdx', e1352]
      exact (fr (by decide) i hi).2
    · rw [hrdi', e2200]
      exact (fr (by decide) i hi).2
    · rw [hrdi', hrdx', e2200, e1352]
      refine ⟨fun r hr ↦ ?_, List.pairwise_pair.2 ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact regOf (by decide)
        · exact regOf (by decide)
      · unfold Apart
        rw [toN _ (by decide), toN _ (by decide)]
        omega
  refine (hA.callS (Stp := Stp) (P' := fun g' d ↦ PL cold rt S σ0 T pool wp cell sc a cd tb m0 g' d ∧ Kp g st.data.dmem g' d.dmem) (l := blockLanes)
    (t := { e := { B := c1829, call := some blockLanes, resM := resBL, clim := [(0, 2200, 2224)] } }) hm hok hpc rfl
    (hbl σ 12) hpreB
    fun st2 hq ↦ ?_).mono fun _ hx ↦ hx.imp (fun ⟨g', _, hA'⟩ ↦ ⟨g', hA'.imp hA'.p.1, hA'.p.2⟩) id
  obtain ⟨σ', ptr, cap, hpost, hng, hhole, hlive, hdf2, hvec, hcap, hfresh, hwords⟩ := hq
  generalize hg' : gC (σB { B := c1829, call := some blockLanes, resM := resBL, clim := [(0, 2200, 2224)] } lf.S) []
      resBL (c1790.envAt cd g st.data) st2.data = g'
  have gl : ∀ j, ([206, 207, 208] : List Nat).contains j = false → g' j =
      gOf (σB { B := c1829, call := some blockLanes, resM := resBL, clim := [(0, 2200, 2224)] } lf.S)
          (c1790.envAt cd g st.data) j := fun j hj ↦ by
    rw [← hg']
    exact gC_gok _ _ _ _ st2.data j hj
  have he : ∀ j < 200, g' j = g j := fun j hj ↦ (gl j (by simp; omega)).trans (gOf_low o2 _ hj)
  have hkl : KeepsLive σ σ' := fun b hb ↦ by rw [hlive]; exact List.mem_cons_of_mem _ hb
  have nl0 : ∀ {q}, ¬ LooseF σ0 T sc [] m0 q → ¬ σ.own q := fun hq ho ↦ hq (P.own _ ho)
  have hG : ∀ q, InRange (reg st1.data .rdi) 24 q → Fragment.InFrag m0 2888 q := fun q hq ↦ by
    rw [hrdi', e2200] at hq
    exact slot (by decide) _ hq
  -- the result's words
  obtain ⟨cap', hc', hp', hl', hle, hlt, -, -⟩ := hvec
  have hcc : cap' = cap := by
    have e1 := (ProverAsm.Bus.X64.LayoutTables.Pair.wordAt_of_usizeAt hc').2
    have e2 := (ProverAsm.Bus.X64.LayoutTables.Pair.wordAt_of_usizeAt hcap).2
    exact e1.symm.trans e2
  subst hcc
  have hw206 : g' 206 = BitVec.ofNat 64 cap' := by
    rw [← hg']
    show word st2.data.dmem ((c1790.envAt cd g st.data).base 0 + BitVec.ofNat 64 2200) = _
    rw [hb0, ← hrdi']
    exact ProverAsm.Bus.X64.word_of_usizeAt hcap
  have hw207 : g' 207 = ptr := by
    rw [← hg']
    show word st2.data.dmem ((c1790.envAt cd g st.data).base 0 + BitVec.ofNat 64 2208) = _
    rw [hb0, show Fragment.fragBase m0 + BitVec.ofNat 64 2208 = off (reg st1.data .rdi) 8 by
        rw [hrdi', off, add_ofNat_add],
      ProverAsm.Bus.X64.word_of_usizeAt hp', BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hw208 : g' 208 = BitVec.ofNat 64 (blockLanesWords 12) := by
    rw [← hg']
    show word st2.data.dmem ((c1790.envAt cd g st.data).base 0 + BitVec.ofNat 64 2216) = _
    rw [hb0, show Fragment.fragBase m0 + BitVec.ofNat 64 2216 = off (reg st1.data .rdi) 16 by
        rw [hrdi', off, add_ofNat_add]]
    exact ProverAsm.Bus.X64.word_of_usizeAt hl'
  have hcapN : (g' 206).toNat = cap' := by rw [hw206, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hwords' : blockLanesWords 12 = 25600 := rfl
  -- the bytes the call may change
  have hoff : ∀ {q}, LooseF σ0 T sc [] m0 q → (st1.data.dmem.get? q).isSome → ¬ σ.own q →
      ¬ (σ.own q ∨ scratch st1.data Sr q ∨ InRange (reg st1.data .rdi) 24 q ∨ (st1.data.dmem.get? q).isNone) :=
          fun hq hmq hno hx ↦ by
    have hlo := loose_off (fr := []) h hS8 (fun _ hb ↦ absurd hb List.not_mem_nil) hq
    rcases hx with hx | hx | hx | hx
    · exact hno hx
    · exact hlo.2.2 (Fragment.callee_scratchRet h.rtPre.1 hSr hrsp1 (ProverX64V3Clmul.Trace.scratchRet_of_scratch hx))
    · exact hlo.1 (hG _ hx)
    · rw [Option.isNone_iff_eq_none.mp hx] at hmq
      cases hmq
  have blk : ∀ x ∈ blocksE g ba b, ∀ q, InRange x.1 x.2 q → LooseF σ0 T sc [] m0 q ∧ (st1.data.dmem.get? q).isSome ∧
      ¬ σ.own q := fun x hx q hq ↦ by
    obtain ⟨b1, b2, b3⟩ := hb.byte hx hq
    obtain ⟨j, hj, rfl⟩ := inRange_eq hq
    exact ⟨looseF_own b2, b3, P.rt.1.2.1.1 x b1 j hj⟩
  have hsame : ∀ x ∈ blocksE g ba b, ∀ q, InRange x.1 x.2 q → st2.data.dmem.get? q = st1.data.dmem.get? q :=
      fun x hx q hq ↦ by
    obtain ⟨b1, b2, b3⟩ := blk x hx q hq
    exact hpost.2.2.2.1 q (hoff b1 b2 b3)
  have hkp : Kp g st.data.dmem g' st2.data.dmem := hk1.trans (hb.kp (split_size w1) he fun x hx _ q hq ↦ hsame x hx q hq)
  have kb : ∀ x ∈ keptB g, x ∈ blocksE g ba b := fun x hx ↦ by
    simp only [keptB, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> simp [blocksE]
  have P2 : PastLAt cold rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 sc.lines [] (fun _ ↦ False) σ'
      st2.data :=
    P.call h (fun _ hb ↦ absurd hb List.not_mem_nil) (fun _ hb ↦ hb) hSr hrsp1 hpost (fun q hq ↦ .inl (hG q hq))
        (fun _ hx ↦ hx.elim)
      (fun q hq ↦ (hng q hq).imp_right .inl) (fun b hb hn hf ↦ hkl b (P.live b hb hn hf)) (fun i hi h0 ↦
          hkl _ ((P.tls i hi).2.1 h0))
      (fun b hb hn q hq ↦ by
        rw [hlive] at hb
        rcases List.mem_cons.1 hb with rfl | hb
        · obtain ⟨j, hj, rfl⟩ := inRange_eq hq
          rcases (hfresh.1.2.2 j hj).1 with hx | hx | hx
          · exact .inl hx
          · exact .inr (.inl hx)
          · exact hx.elim
        · exact absurd hb hn) hhole
  refine ⟨fun q ↦ σ.own q ∨ scratch st1.data Sr q ∨ InRange (reg st1.data .rdi) 24 q ∨ (st1.data.dmem.get? q).isNone,
      hpost.2.2.2.1, fun q hq hmq ↦ ?_,
    hpost.1.1, fun i b' n hr j hj hW ↦ ?_, ?_, fun _ hq ↦ absurd hq List.not_mem_nil, fun _ hq ↦
        absurd hq List.not_mem_nil, ?_⟩
  · refine hpost.1.2 q (fun ho ↦ hq ⟨.inl (ho.resolve_right id), fun hin ↦ ?_⟩) hmq
    refine (P.inFrag h hS8 (Fragment.inFrag_of_inLim (Fragment.region0 hA rfl st.data) hF.noWrap (lim :=
        [(0, 2200, 2224)]) (by decide) hin)).1
      (ho.resolve_right id)
  · have hr' : (c1790.regions g)[i]? = some (b', n) := hr
    have hcl := reg_cls hA rfl rfl hA.p.1 hr hj
    have hno : ¬ σ.own (b' + BitVec.ofNat 64 j) ∧ (st1.data.dmem.get? (b' + BitVec.ofNat 64 j)).isSome ∧
        ¬ scratch st1.data Sr (b' + BitVec.ofNat 64 j) := by
      rcases hcl with hx | ⟨x, hx, hin⟩
      · refine ⟨nl0 fun hl ↦ keep_loose h hS8 hx (loose_mono P.sub hl), P.kept _ (fun hl ↦ keep_loose h hS8 hx
          (loose_mono P.sub hl)) (keep_off h hS8 hx).2.1,
          fun hs ↦ (keep_off h hS8 hx).2.2 (Fragment.callee_scratch h.rtPre.1 hSr hrsp1 hs).1⟩
      · obtain ⟨b1, b2, b3⟩ := blk x (kb x hx) _ hin
        exact ⟨b3, b2, fun hs ↦ hoff b1 b2 b3 (.inr (.inl hs))⟩
    rcases hW with hW | hW | hW | hW
    · exact (hno.1 hW).elim
    · exact (hno.2.2 hW).elim
    · rw [hrdi', Sym.inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at hW
      exact ⟨_, List.mem_singleton_self _, _, _, hreg0, by simp only; omega, by simp only; omega⟩
    · rw [Option.isNone_iff_eq_none.mp hW] at hno
      cases hno.2.1
  · exact fresh2_none o1
  · obtain ⟨L, hR, hpast⟩ := rowsAt_of (g' := g') h hB (E := c1790.envAt cd g st.data) rfl h58 hcs c1 c2
      (he 29 (by omega))
      ((gl 205 (by decide)).trans (gOf_some (beq_iff_eq.2 n205))) (keccak_len h hS8 hB.base.2.1 hP0)
      h.args.1.2.2.2.2.2.1.2.2.2.2.2.1.2.1.1 ((gl 212 (by decide)).trans
          (gOf_some (beq_iff_eq.2 n212)))
      ((gl 213 (by decide)).trans (gOf_some (beq_iff_eq.2 n213))) ((gl 214 (by decide)).trans
          (gOf_some (beq_iff_eq.2 n214)))
    have h204 : g' 204 = g 204 := (gl 204 (by decide)).trans (gOf_none (Option.isNone_iff_eq_none.1 n204))
    have hbl' : blocksE g' ba b = blocksE g ba b := by
      unfold blocksE gbOf
      rw [he 22 (by omega), he 26 (by omega), he 98 (by omega), he 99 (by omega), he 173 (by omega)]
    have h215 : g' 215 = BitVec.ofNat 64 (64 - L) := by
      obtain ⟨hn, hs⟩ := blocks_len h hB.base
      exact ((gl 215 (by decide)).trans (gOf_some (beq_iff_eq.2 hn215))).trans
        (rows_eval (E := c1790.envAt cd g st.data) hn hs hR.log).1
    refine ⟨⟨L, hR, h215, (hpast false c3).1 rfl, hB.keep he (hdf2.trans hB.base.1.symm) fun q hq ↦ hsame _
        (by simp [blocksE])
        q hq, b, wins,
      by rw [he 94 (by omega)]; exact w1, w2, w3, by rw [h204, he 95 (by omega)]; exact w4, σ', ba, P2,
      hb.keep he (fun x hx h0 ↦ ⟨hkl _ (hb.fresh x hx h0).1, (P2.rt.1.2.1.2.2 x (hkl _ (hb.fresh x hx h0).1)).1⟩)
          (fun x hx _ ↦ hsame x hx)
        (winsAt_of_eq hb.wins fun q hq ↦ hsame (g 173, 16 * nCols) (by simp [blocksE]) q hq), ?_⟩, hkp⟩
    have hb1 : (g' 207, 8 * (g' 206).toNat) = (ptr, 8 * cap') := by rw [hw207, hcapN]
    refine ⟨by rw [hb1]; exact hfresh.2.1, by rw [hcapN]; exact ⟨hle, hlt⟩, hw208, fun i hi hq ↦ ?_, fun q hq ↦
        ?_, fun x hx q hq hq2 ↦ ?_, fun i hi ↦ ?_⟩
    · rw [hb1] at hq
      refine hfresh.2.2 (hq ▸ (P.tls i hi).2.1 (Nat.pos_of_ne_zero fun hz ↦ ?_))
      have := congrArg Prod.snd hq
      simp only [lineBlock, hz, Nat.mul_zero] at this
      omega
    · have hq : InRange ptr (8 * cap') q := by rw [hw207, hcapN] at hq; exact hq
      obtain ⟨j, hj, rfl⟩ := inRange_eq hq
      rcases (hfresh.1.2.2 j hj).1 with hx | hx | hx
      · exact P.own _ hx
      · exact P.none hx
      · exact hx.elim
    · rw [hbl'] at hx
      have hq2 : InRange ptr (8 * cap') q := by rw [hw207, hcapN] at hq2; exact hq2
      obtain ⟨b1, b2, b3⟩ := blk x hx q hq
      obtain ⟨j, hj, rfl⟩ := inRange_eq hq2
      rcases (hfresh.1.2.2 j hj).1 with hx | hx | hx
      · exact b3 hx
      · rw [Option.isNone_iff_eq_none.mp hx] at b2
        cases b2
      · exact hx.elim
    · rw [hw207]
      exact hwords i hi

end

end

#guard_axioms ProverAsm.Layout.X64.Build.S3.lanes_step

end ProverAsm.Layout.X64.Build.S3
