module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.PolysLoop
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.Binary
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Nums
import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.Keep
import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.FoldEq
import ProverAsm.Heavy

/-!
# `prove_layer`'s weights in the power basis (x86-64)

- `polys_run`: from the binary points' sums (`BinaryCut`, the call of `malloc` before `2253`) to the claim's weights in the power basis (`PolysCut`, `2309`);
- `groups_run`: from there to the groups' weights (`GroupsCut`, `2425`).

Their other ends are refused allocations.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions psSize)
open ProverAsm.Model.KeccakGkr.Stage (LayerState)
open ProverAsm.Model.KeccakGkr.Callees (toF basisAt weightPolys groupPolys)
open ProverAsm.Model.KeccakGkr.Clmul
open ProverX64V3Clmul.Mle.EqTab (frameSize)
open ProverX64V3Clmul.Mle.FillTab (stackFor)
open ProverX64V3Clmul.DispKit hiding eq_add_of_inRange inRange_of_lt
open ProverX64V3Clmul.KeccakGkr.ProverProveLayer
open ProverX64V3Clmul.KeccakGkr.Prove (eq_add_of_inRange inRange_of_lt)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover LeanVM.Prover.KeccakGkr
open ProverX64V3Clmul.KeccakGkr.Rows (LayerArgs lf)

set_option Elab.async false

@[expose] public section

/-- The binary points' sums. -/
abbrev binR : List (Nat × Nat) := [(4928, 5312)]

end

public section

/-- The first byte of a range. -/
theorem in0 (p : BitVec 64) {n : Nat} (h : 0 < n) : InRange p n p := by
  have := inRange_of_lt p h
  rwa [show p + BitVec.ofNat 64 0 = p from BitVec.add_zero _] at this

section
variable [Host] {k S Sl Sc T : Nat} {rt : Runtime} {a : LayerArgs} {d : Nat} {m0 : MachineData} {lines : Nat → BitVec 64 × Nat} {P : Ptrs1} {x : LayerState} {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σc : RtState} {st : MachineState} {Q e p : BitVec 64}

/-- **The claim's weights in the power basis.** -/
theorem polys_run (hp : Placed Rows.layerCode k) (L : Lib (a.call rt S m0) Sl) (he : LEntry (a.call rt S m0)) (N : Nums (a.call rt S m0) T d) (hpc : st.pc = Kraken.label! "malloc") (hret : retOf st.data = Host.addrOf (k + 2253))
    (V : BinaryCut rt S a d m0 lines P Q e x sp pf pv σc st.data) :
    Eventually (step1 Host.exe) (OutL k st fun st' ↦ st'.pc = Host.addrOf (k + 2309) ∧ ∃ p σ', PolysCut rt S a d m0 lines P Q e p x sp pf pv σ' st'.data) st := by
  have hrsp : rspOf st.data = (a.call rt S m0).l + BitVec.ofNat 64 8 := by
    rw [V.rsp]
    show lf (a.call rt S m0).m0 0 - _ = _
    rw [lf_eq]
    show _ + 16#64 - 8#64 = _ + 8#64
    bv_omega
  have H0 : AtCall k (a.call rt S m0) lines (fieldBlocks P Q e) sp pf pv σc "malloc" 2253 st := ⟨⟨hrsp, V.rbp, V.df, V.saved, V.run⟩, hpc, hret⟩
  refine H0.malloc L hp he (.refl _) (i := 2252) (n := 38400) (by rw [V.rdi]; rfl) (by decide) call2252 (by decide) okprf fun st1 σ1 H1 hne K1 _ B1 _ ↦ ?_
  have X1 := (K1.ke []).same (binR ++ fldR ++ wordsVR ++ commonR)
  generalize hP : reg st1.data .rax = p at H1 hne
  have hmQ : (Q, 147456) ∈ (p, 38400) :: fieldBlocks P Q e := by simp [fieldBlocks]
  have hmQ' : (Q, 147456) ∈ fieldBlocks P Q e := by simp [fieldBlocks]
  have f1 := PowerFieldAt.congr V.field (X1.mono fun _ h ↦ h.sub (by decide)) B1.sm
  have w1 : ∀ {o v : Nat}, WordAt st1.data.dmem (lf m0 o) 8 v → WordAt st1.data.dmem ((a.call rt S m0).l + BitVec.ofNat 64 (o + 16)) 8 v := fun {o v} h ↦ by rw [← lf_eq (a.call rt S m0)]; exact h
  have wQ : WordAt st1.data.dmem (lf m0 1560) 8 Q.toNat := by have := Round.word_usize f1.field.1; rwa [show lf m0 1552 + 8#64 = lf m0 1560 from lf_add m0 1552 8] at this
  have w24 : WordAt st1.data.dmem (lf m0 1568) 8 24 := by have := Round.word_usize f1.field.2.1; rwa [show lf m0 1552 + 16#64 = lf m0 1568 from lf_add m0 1552 16] at this
  have q0 : ∀ b : BitVec 64, b + BitVec.ofInt 64 0 = b := fun b ↦ ProverX64V3Clmul.Trace.add_ofInt_zero _
  refine H1.goW hp he [(Q, 147456)] (fun _ ↦ 0) (known := []) okpa ⟨rfl, trivial⟩ rfl ⟨H1.run.block_reg he hmQ, trivial⟩ (ap_one _ _) trivial ⟨?_, w1 (o := 1568) w24, trivial⟩ trivial trivial trivial (nn_rax (by rw [hP]; exact hne)) ⟨ours0 rfl, trivial⟩ ⟨fun st2 H2 W2 ↦ ?_, trivial⟩
  · show WordAt _ _ 8 (Q + BitVec.ofInt 64 0).toNat
    rw [q0]; exact w1 (o := 1560) wQ
  have K2 := W2.kd (rs := [.r13, .r15]) (dr := [(0, 16), (360, 368)]) (D := fun _ ↦ False) rfl (by simp [toPa, same]) (by simp [toPa]) fun _ h ↦ heap0 rfl h
  have X2 := K2.same (binR ++ fldR ++ wordsVR ++ commonR)
  have B2 := K2.blk he H1.run (fun _ h ↦ h) fun _ _ _ _ ↦ ⟨id, id⟩
  have f2 := PowerFieldAt.congr f1 (X2.mono fun _ h ↦ h.sub (by decide)) B2.sm hmQ (by simp [fieldBlocks])
  have F12 := Same.trans X1 X2
  have r13 : reg st2.data .r13 = 1600#64 := (K2.regs .r13 (by simp)).trans ((K1.regs .r13 rfl).trans V.r13)
  have r15 : reg st2.data .r15 = a.pb.1 + 96#64 := (K2.regs .r15 (by simp)).trans ((K1.regs .r15 rfl).trans V.r15)
  have hwl : a.claim.weights.length = 1600 := N.weights
  have I : PsIn lines sp pf pv σ1 (a.call rt S m0) ((p, 38400) :: fieldBlocks P Q e) (basisAt x.s) (fun i ↦ a.claim.weights.getD i 0) Q p a.wb.1 st2 :=
    { memQ := hmQ, memP := List.mem_cons_self .., ne := fun e' ↦ H1.run.head_off he hmQ' (inRange_of_lt Q (show 0 < 147456 by decide)) (by rw [e']; exact inRange_of_lt Q (show 0 < 38400 by decide))
      tab := f2.field.2.2.2.2.1
      wp := W2.fw (o := 360) (v := .reg .rax) (by simp [toPa]) hP
      wu := by rw [← lf_eq (a.call rt S m0) 1072]; exact fwSame F12 (by decide) V.words0.weights
      nw := by have := (H2.run.claim_vec he (b := a.wb) (xs := a.claim.weights) (.inr ⟨rfl, rfl⟩)).2.1; rwa [hwl] at this
      clb := by have := (H2.run.claim_vec he (b := a.wb) (xs := a.claim.weights) (.inr ⟨rfl, rfl⟩)).2.2.2; rwa [hwl] at this
      els := fun R i hi ↦ by
        have := (R.claim_vec he (b := a.wb) (xs := a.claim.weights) (.inr ⟨rfl, rfl⟩)).2.2.1 i (by rw [hwl]; exact hi)
        rw [show a.claim.weights.getD i 0 = a.claim.weights[i]'(by rw [hwl]; exact hi) by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem]; rfl]
        exact elem_words.mpr this
      r13 := r13 }
  refine (ps_loop hp he I H2.run 1599 0 (by decide) st2 ⟨H2, Ke.start he H2 _ (by simp), W2.reg (v := .lit 0) (by simp [toPa]) rfl, W2.reg (v := .ptr 1 16) (by simp [toPa]) rfl, W2.reg (v := .lit 24) (by simp [toPa]) rfl, W2.reg (v := .lit 147456) (by simp [toPa]) rfl,
    fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩).mono fun st3 D ↦ .inl ⟨D.at_.pc, p, σ1, ?_⟩
  have X3 := D.ke.same ((344, 352) :: binR ++ fldR ++ wordsVR ++ commonR)
  have hs : ∀ b ∈ fieldBlocks P Q e, b ∈ (p, 38400) :: fieldBlocks P Q e := fun _ h ↦ List.mem_cons_of_mem _ h
  have B3 := D.ke.blk he H2.run hs fun b hb t ht ↦ ⟨id, H2.run.head_off he hb ht⟩
  have X : Same (FrB m0 (binR ++ fldR ++ wordsVR ++ commonR)) st.data.dmem st3.data.dmem := Same.trans F12 (X3.mono fun _ h ↦ h.sub (by decide))
  have Bl : BlSame (fieldBlocks P Q e) st.data.dmem st3.data.dmem := (B1.trans fun b hb ↦ B2 b (hs b hb)).trans B3
  have Bp : BlSame P.blocks st.data.dmem st3.data.dmem := fun b hb ↦ Bl b (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb))
  exact
    { toCommon := Common.next V.toCommon D.at_.run D.at_.rbp D.at_.df D.at_.saved (X.mono fun _ h ↦ h.sub (by decide)) Bp.sm V.ground V.drive
      rsp := D.at_.rsp.trans (lf_eq (a.call rt S m0) 0).symm
      r13 := (D.ke.regs .r13 (by simp)).trans r13
      r15 := (D.ke.regs .r15 (by simp)).trans r15
      wordsV := V.wordsV.congr (X.mono fun _ h ↦ h.sub (by decide)) Bp.sm
      field := V.field.congr (X.mono fun _ h ↦ h.sub (by decide)) Bl.sm
      binary := elemsFrame X (by decide) V.binary
      polysPtr := by
        refine fwSame X3 (by decide) ?_
        show WordAt _ (lf (a.call rt S m0).m0 344) 8 _
        rw [lf_eq]
        exact W2.fw (o := 360) (v := .reg .rax) (by simp [toPa]) hP
      polys := fun j hj t ht ↦ by
        have := D.out (3 * j + t) (by omega)
        rw [Prove.add_add_ofNat, show 24 * j + 8 * t = 8 * (3 * j + t) by omega]
        have e1 : (weightPolys (basisAt x.s) a.claim).getD j (fun _ ↦ 0) = PowerBasis.toPoly (basisAt x.s) (toF (a.claim.weights.getD j 0)) := by
          have hj' : j < a.claim.weights.length := by rw [hwl]; exact hj
          unfold weightPolys
          rw [Array.getD_eq_getD_getElem?, Array.getElem?_map, List.getElem?_toArray, List.getElem?_eq_getElem hj', List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj']
          rfl
        rw [e1]
        unfold pbF at this
        rw [show (3 * j + t) / 3 = j by omega, show (3 * j + t) % 3 = t by omega] at this
        exact this }

/-- The groups' weights and the calls around them, before the free of `eq_table`'s block. -/
structure GpDone (k : Nat) (c : LCall) (lines : Nat → BitVec 64 × Nat) (bl : List Region) (sp' : Sponge) (pf' : List UInt8) (pv : VecHdr) (σc : RtState) (tb : Nat → Nat → Limbs) (w : Nat → E) (N : Nat) (u g : BitVec 64) (x : E) (s st : MachineState) : Prop where
  at_ : AtL k c lines ((g, 24 * N) :: (u, 24 * N) :: bl) sp' pf' pv σc 2376 st
  fr : Same (FrB c.m0 ((1984, 2008) :: binR ++ fldR ++ (344, 352) :: wordsVR ++ commonR)) s.data.dmem st.data.dmem
  bls : BlSame bl s.data.dmem st.data.dmem
  cap : WordAt st.data.dmem (c.l + BitVec.ofNat 64 49872) 8 N
  rbx : reg st.data .rbx = u
  r12 : reg st.data .r12 = BitVec.ofNat 64 N
  r15 : reg st.data .r15 = g
  out : Arr 8 st.data.dmem g (3 * N) (pbF tb w)

/-- **`eq_table` of the groups, and its entries in the power basis.** -/
theorem gp_run (hp : Placed Rows.layerCode k) (L : Lib (a.call rt S m0) Sl) (he : LEntry (a.call rt S m0)) (N : Nums (a.call rt S m0) T d) (heq : EqTableAbort rt Sc (a.call rt S m0).X) (hSc : 160 ≤ Sc) (hSe : Fits (a.call rt S m0) (frameSize + stackFor (T - 3) Sc))
    {s1 : MachineState} (H1 : AtCall k (a.call rt S m0) lines (polyBlocks P Q e p) sp pf pv σc Field.MultilinearEqTable.entryLabel 2321 s1) (rdi : reg s1.data .rdi = (a.call rt S m0).l + BitVec.ofNat 64 49872) (rsi : reg s1.data .rsi = a.pb.1 + 96#64)
    (rdx : reg s1.data .rdx = BitVec.ofNat 64 (T - 3)) (hf : PowerFieldAt m0 Q e x.s s1.data.dmem) :
    Eventually (step1 Host.exe) (OutL k s1 fun st' ↦ ∃ u g lines' σ', GpDone k (a.call rt S m0) lines' (polyBlocks P Q e p) sp pf pv σ' (basisAt x.s) (fun i ↦ (eqTable (a.claim.point.drop 4)).getD i 0) (2 ^ (T - 3)) u g x.s s1 st') s1 := by
  have hlen : a.claim.point.length = T + 1 := N.point
  have hT := N.low
  have hT' := N.high
  have hx : (a.claim.point.drop 4).length = T - 3 := by rw [List.length_drop, hlen]; omega
  obtain ⟨-, c2, c3, c4⟩ := H1.run.claim_vec he (b := a.pb) (xs := a.claim.point) (.inl ⟨rfl, rfl⟩)
  rw [hlen] at c2 c4
  have hsub : ∀ q, InRange (a.pb.1 + 96#64) (24 * (a.claim.point.drop 4).length) q → ClB (a.call rt S m0) q := fun q hq ↦ c4 q (inRange_sub (p := a.pb.1) (o := 96) hq (by rw [hx]; omega))
  have hw : NoWrap (a.pb.1 + 96#64) (24 * (a.claim.point.drop 4).length) := by
    rw [hx]; unfold NoWrap at c2 ⊢
    rw [show (96#64 : BitVec 64) = BitVec.ofNat 64 96 from rfl, Sym.toNat_add_ofNat _ _ (by omega)]; omega
  refine H1.eqTable heq hSc he (.refl _) (i := 2320) call2320 (xs := a.claim.point.drop 4) (by rw [hx]; omega) (by rw [hx]; exact hSe) (o := 49872) rdi (by decide) (by decide) (a := a.pb.1 + 96#64) rsi (by rw [hx]; exact rdx)
    (H1.run.rs_area he H1.rsp H1.df (by rw [hx]; exact hSe) hw fun q hq ↦ clb_rs (hsub q hq)) ((he.clb_frame (o := 49872) (m := 24) (by decide) (by decide) hsub).imp_right fun h ↦ by omega) (fun i hi ↦ ?_) fun s2 σ2 l2 u H2 K2 w0 w8 w16 hE _ B2 R2 ↦ ?_
  · have hi' : 4 + i < a.claim.point.length := by rw [List.length_drop] at hi; omega
    have := c3 (4 + i) hi'
    rw [List.getElem_drop]
    rwa [show a.pb.1 + 96#64 + BitVec.ofNat 64 (24 * i) = a.pb.1 + BitVec.ofNat 64 (24 * (4 + i)) from by
      rw [show (96#64 : BitVec 64) = BitVec.ofNat 64 96 from rfl, Prove.add_add_ofNat]; congr 2; omega]
  rw [hx] at H2 w0 w16 hE
  have hM0 : 0 < 2 ^ (T - 3) := Nat.two_pow_pos _
  have hM48 : 2 ^ (T - 3) ≤ 2 ^ 48 := Nat.pow_le_pow_right (by decide) (by omega)
  have hE' : ∀ i < 2 ^ (T - 3), ElemAt s2.data.dmem (u + BitVec.ofNat 64 (24 * i)) ((eqTable (a.claim.point.drop 4)).getD i 0) := fun i hi ↦ by
    rw [ProverAsm.Mle.eqTable_getD _ (by rw [hx]; exact hi)]
    exact elem_words.mpr (hE i hi)
  have hM := Nat.lt_of_le_of_lt hM48 (by decide : 2 ^ 48 < 2 ^ 59)
  generalize 2 ^ (T - 3) = M at *
  have tM : (BitVec.ofNat 64 M).toNat = M := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have F2 := (K2.ke []).same ((1984, 2008) :: binR ++ fldR ++ (344, 352) :: wordsVR ++ commonR)
  have hmQ : (Q, 147456) ∈ polyBlocks P Q e p := by simp [polyBlocks, fieldBlocks]
  have f2 := PowerFieldAt.congr hf (F2.mono fun _ h ↦ h.sub (by decide)) B2.sm hmQ (by simp [polyBlocks, fieldBlocks])
  -- the second block
  have ld : ∀ {o : Nat} {vs : Nat → BitVec 64} {rs : List (BitVec 64 × Nat)} {ro : List Nat} {rt' : BitVec 64} {y : BitVec 64}, WordAt s2.data.dmem ((a.call rt S m0).l + BitVec.ofNat 64 o) 8 y.toNat → (lS o).eval (VEnv s2.data (a.call rt S m0).dc rs ro vs rt') = y :=
    fun h ↦ load_ap (b := (a.call rt S m0).l) (sz := 74480) rfl h
  have gm := H2.got he (f := "malloc") (by decide)
  refine H2.go hp he [(gotAddr "malloc", 8)] [1] (fun _ ↦ 0) (Host.addrOf (k + 2329)).toBitVec (known := []) okga ⟨rfl, trivial⟩ ⟨gm.1, trivial⟩ (ap_ro (by simp)) trivial ⟨gm.2, trivial⟩ trivial ⟨got_al "malloc" (r := 1) (by decide) rfl, trivial⟩ ⟨?_, trivial⟩
    ⟨rfl, trivial⟩ ⟨ours0 rfl, trivial⟩ ⟨fun s3 W3 _ ↦ ?_, trivial⟩
  · dsimp only
    rw [ev_cmp, ev_bin, ld (y := BitVec.ofNat 64 M) (by rw [tM]; exact w16), and_self_ap, ev_lit, ProverX64V3Clmul.Trace.eq_apply (by omega) (by decide)]
    simp; omega
  have H3 := W3.call he H2 (ours0 rfl) (l := "malloc") (j := 2329) rfl rfl
  have rdi3 : reg s3.data .rdi = BitVec.ofNat 64 (24 * M) := W3.reg (r := .rdi) (v := .bin .add .W64 (.bin .mul .W64 (lS 49888) (.lit 8)) (.bin .mul .W64 (.bin .mul .W64 (lS 49888) (.lit 8)) (.lit 2))) (by simp [toGa]) (by
    rw [ev_bin, ev_bin, ev_bin, ev_bin, ld (y := BitVec.ofNat 64 M) (by rw [tM]; exact w16), ev_lit, ev_lit, ProverX64V3Clmul.Trace.mul_apply, ProverX64V3Clmul.Trace.mul_apply, ProverX64V3Clmul.Trace.add_apply, ← BitVec.ofNat_add]
    exact congrArg _ (by omega))
  refine H3.malloc L hp he (R2.trans W3.reach) (i := 2328) (n := 24 * M) (by rw [rdi3, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]) (by omega) call2328 (by decide) okgrf fun s4 σ4 H4 hne K4 _ B4 _ ↦ ?_
  generalize hg : reg s4.data .rax = g at H4 hne
  have K34 := W3.andThen rfl (rs := []) (by simp) (K4.ke [])
  have F4 := K34.same ((1984, 2008) :: binR ++ fldR ++ (344, 352) :: wordsVR ++ commonR)
  have B34 := (W3.blocks he H2.run (fun _ h ↦ h) fun _ _ _ _ ↦ heap0 rfl).trans B4
  have hsu : ∀ b ∈ polyBlocks P Q e p, b ∈ (u, 24 * M) :: polyBlocks P Q e p := fun _ h ↦ List.mem_cons_of_mem _ h
  have f4 := PowerFieldAt.congr f2 (F4.mono fun _ h ↦ h.sub (by decide)) (fun q h ↦ (BlSame.sm B34) q h) (hsu _ hmQ) (hsu _ (by simp [polyBlocks, fieldBlocks]))
  have rbx : reg s4.data .rbx = u := (K4.regs .rbx rfl).trans (W3.reg (v := lS 49880) (by simp [toGa]) (ld w8))
  have r12 : reg s4.data .r12 = BitVec.ofNat 64 M := (K4.regs .r12 rfl).trans (W3.reg (v := lS 49888) (by simp [toGa]) (ld (by rw [tM]; exact w16)))
  have hE4 : ∀ i < M, ElemAt s4.data.dmem (u + BitVec.ofNat 64 (24 * i)) ((eqTable (a.claim.point.drop 4)).getD i 0) := fun i hi ↦ elemSame (BlSame.sm B34) (hE' i hi) fun t ht ↦ ⟨_, List.mem_cons_self .., by rw [Prove.add_add_ofNat]; exact inRange_of_lt _ (by show _ < 24 * M; omega)⟩
  have hmQ4 : (Q, 147456) ∈ (g, 24 * M) :: (u, 24 * M) :: polyBlocks P Q e p := List.mem_cons_of_mem _ (hsu _ hmQ)
  have w1 : ∀ {o v : Nat}, WordAt s4.data.dmem (lf m0 o) 8 v → WordAt s4.data.dmem ((a.call rt S m0).l + BitVec.ofNat 64 (o + 16)) 8 v := fun {o v} h ↦ by rw [← lf_eq (a.call rt S m0)]; exact h
  have wQ : WordAt s4.data.dmem (lf m0 1560) 8 Q.toNat := by have := Round.word_usize f4.field.1; rwa [show lf m0 1552 + 8#64 = lf m0 1560 from lf_add m0 1552 8] at this
  have w24 : WordAt s4.data.dmem (lf m0 1568) 8 24 := by have := Round.word_usize f4.field.2.1; rwa [show lf m0 1552 + 16#64 = lf m0 1568 from lf_add m0 1552 16] at this
  refine H4.goW hp he [(Q, 147456)] (fun _ ↦ 0) (known := []) okgi ⟨rfl, trivial⟩ rfl ⟨H4.run.block_reg he hmQ4, trivial⟩ (ap_one _ _) trivial ⟨?_, w1 (o := 1568) w24, trivial⟩ trivial trivial trivial (nn_rax (by rw [hg]; exact hne)) ⟨ours0 rfl, trivial⟩ ⟨fun s5 H5 W5 ↦ ?_, trivial⟩
  · show WordAt _ _ 8 (Q + BitVec.ofInt 64 0).toNat
    rw [ProverX64V3Clmul.Trace.add_ofInt_zero]; exact w1 (o := 1560) wQ
  have K5 := W5.kf (rs := [.rbx, .r12]) (by simp [toGi, same])
  have F5 := K5.same ((1984, 2008) :: binR ++ fldR ++ (344, 352) :: wordsVR ++ commonR)
  have B5 := K5.blk he H4.run (fun _ h ↦ h) fun _ _ _ _ ↦ ⟨id, id⟩
  have f5 := PowerFieldAt.congr f4 (F5.mono fun _ h ↦ h.sub (by decide)) B5.sm hmQ4 (List.mem_cons_of_mem _ (hsu _ (by simp [polyBlocks, fieldBlocks])))
  have offg : ∀ b ∈ (u, 24 * M) :: polyBlocks P Q e p, ∀ t, InRange b.1 b.2 t → ¬InRange g (24 * M) t := fun b hb t ht ↦ H5.run.head_off he hb ht
  have I : GsIn (a.call rt S m0) ((g, 24 * M) :: (u, 24 * M) :: polyBlocks P Q e p) (basisAt x.s) (fun i ↦ (eqTable (a.claim.point.drop 4)).getD i 0) M Q g u s5 :=
    { memQ := hmQ4, memP := List.mem_cons_self .., memU := List.mem_cons_of_mem _ (List.mem_cons_self ..)
      neQ := fun e' ↦ offg _ (hsu _ hmQ) Q (in0 Q (show 0 < 147456 by decide)) (by rw [show g = Q from congrArg Prod.fst e']; exact in0 Q (by omega))
      neU := fun e' ↦ offg _ (List.mem_cons_self ..) u (in0 u (by omega)) (by rw [e']; exact in0 u (by omega))
      tab := f5.field.2.2.2.2.1
      els := fun i hi ↦ elemSame (BlSame.sm B5) (hE4 i hi) fun t ht ↦ ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), by rw [Prove.add_add_ofNat]; exact inRange_of_lt _ (by show _ < 24 * M; omega)⟩
      rbx := (K5.regs .rbx (by simp)).trans rbx
      r12 := (K5.regs .r12 (by simp)).trans r12
      r15 := W5.reg (v := .reg .rax) (by simp [toGi]) hg }
  refine (gs_loop hp he I H5.run (M - 1) 0 (by omega) s5 ⟨H5, Ke.start he H5 _ (by simp), W5.reg (v := .lit 0) (by simp [toGi]) rfl, W5.reg (v := .ptr 1 16) (by simp [toGi]) rfl, W5.reg (v := .lit 147456) (by simp [toGi]) rfl, fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩).mono
    fun s6 D ↦ .inl ⟨u, g, l2, σ4, ?_⟩
  have F6 := D.ke.same ((1984, 2008) :: binR ++ fldR ++ (344, 352) :: wordsVR ++ commonR)
  have B6 := D.ke.blk he H5.run (bl' := polyBlocks P Q e p) (fun _ h ↦ List.mem_cons_of_mem _ (hsu _ h)) fun b hb t ht ↦ ⟨id, offg b (hsu b hb) t ht⟩
  have cap : ∀ {s s' : MachineState} {q : Nat} {X : BitVec 64 → Prop} {σ0 : RtState} {dr : List (Nat × Nat)}, LSt (a.call rt S m0).dc q X dr s.data σ0 s'.data → (dr.all fun ab ↦ decide (ab.2 ≤ 49872) || decide (49880 ≤ ab.1)) = true →
      WordAt s.data.dmem ((a.call rt S m0).l + BitVec.ofNat 64 49872) 8 M → WordAt s'.data.dmem ((a.call rt S m0).l + BitVec.ofNat 64 49872) 8 M := fun {s s' q X σ0 dr} L hd h ↦ h.of_agree fun t ht ↦ by
    rw [Prove.add_add_ofNat]
    refine L.frame _ (by omega) fun ab hab hin ↦ ?_
    have := List.all_eq_true.mp hd ab hab
    simp only [Bool.or_eq_true, decide_eq_true_eq] at this
    omega
  exact
    { at_ := D.at_
      fr := Same.trans F2 (Same.trans F4 (Same.trans F5 F6))
      bls := B2.trans (BlSame.trans (fun b hb ↦ B34 b (hsu b hb)) (BlSame.trans (fun b hb ↦ B5 b (List.mem_cons_of_mem _ (hsu b hb))) B6))
      cap := cap D.ke.lst (by decide) (cap K5.lst (by decide) (cap K34.lst (by decide) w0))
      rbx := (D.ke.regs .rbx (by simp)).trans I.rbx
      r12 := (D.ke.regs .r12 (by simp)).trans I.r12
      r15 := (D.ke.regs .r15 (by simp)).trans I.r15
      out := D.out }

/-- A stretch after a run, with refused allocations. -/
theorem bindR' {A B : MachineState → Prop} {s s1 : MachineState} (h0 : Reaches s s1) (h : Eventually (step1 Host.exe) (OutL k s1 A) s1) (h' : ∀ st, A st → Reaches s1 st → Eventually (step1 Host.exe) (OutL k s B) st) : Eventually (step1 Host.exe) (OutL k s B) s1 :=
  (eventually_reaches h).bind fun st ⟨h1, h2⟩ ↦ h1.elim (fun h1 ↦ h' st h1 h2) fun h ↦ .done _ (.inr (reach_refused h0 h))

/-- **The groups' weights in the power basis.** -/
theorem groups_run (hp : Placed Rows.layerCode k) (L : Lib (a.call rt S m0) Sl) (he : LEntry (a.call rt S m0)) (N : Nums (a.call rt S m0) T d) (heq : EqTableAbort rt Sc (a.call rt S m0).X) (hSc : 160 ≤ Sc) (hSe : Fits (a.call rt S m0) (frameSize + stackFor (T - 3) Sc))
    (hpc : st.pc = Host.addrOf (k + 2309)) (V : PolysCut rt S a d m0 lines P Q e p x sp pf pv σc st.data) :
    Eventually (step1 Host.exe) (OutL k st fun st' ↦ st'.pc = Host.addrOf (k + 2425) ∧ ∃ g lines' σ', GroupsCut rt S a d m0 lines' P Q e p g x sp pf pv σ' st'.data) st := by
  have hlen : a.claim.point.length = T + 1 := N.point
  have hT := N.low
  have hT' := N.high
  have H0 : AtL k (a.call rt S m0) lines (polyBlocks P Q e p) sp pf pv σc 2309 st := ⟨⟨V.rsp.trans (lf_eq (a.call rt S m0) 0), V.rbp, V.df, V.saved, V.run⟩, hpc⟩
  have ld0 : ∀ {o : Nat} {y : BitVec 64}, WordAt st.data.dmem (lf m0 o) 8 y.toNat → (lS (o + 16)).eval (VEnv st.data (a.call rt S m0).dc [] [] (fun _ ↦ 0) (Host.addrOf (k + 2321)).toBitVec) = y := fun {o y} h ↦ load_ap (b := (a.call rt S m0).l) (sz := 74480) rfl (by rw [← lf_eq (a.call rt S m0)]; exact h)
  refine H0.go hp he [] [] (fun _ ↦ 0) (Host.addrOf (k + 2321)).toBitVec (known := []) okeq trivial trivial (fun _ _ _ _ h ↦ by cases h) trivial trivial trivial trivial trivial ⟨rfl, trivial⟩ ⟨ours0 rfl, trivial⟩ ⟨fun s1 W1 _ ↦ ?_, trivial⟩
  have H1 := W1.call he H0 (ours0 rfl) (l := Field.MultilinearEqTable.entryLabel) (j := 2321) rfl rfl
  have F1 := LSt.sameFr (c := a.call rt S m0) (R := binR ++ fldR ++ (344, 352) :: wordsVR ++ commonR) rfl W1.lst (by decide)
  have B1 := W1.blocks he H0.run (fun _ h ↦ h) fun _ _ _ _ ↦ heap0 rfl
  have hmQ : (Q, 147456) ∈ polyBlocks P Q e p := by simp [polyBlocks, fieldBlocks]
  have hmE : (e, 147456) ∈ polyBlocks P Q e p := by simp [polyBlocks, fieldBlocks]
  obtain ⟨s0, s1', s2⟩ := V.wordsV.point.2.1
  have sA : ElemAt s1.data.dmem (lf m0 1984) x.s := by
    rw [show lf m0 1984 = (a.call rt S m0).l + BitVec.ofNat 64 2000 from lf_eq (a.call rt S m0) 1984]
    exact elem_frame.mpr ⟨W1.fw (v := lS 1432) (by simp [toEq]) (ld0 s0), W1.fw (v := lS 1440) (by simp [toEq]) (ld0 (o := 1424) (by rw [← lf_add m0 1416 8]; exact s1')), W1.fw (v := lS 1008) (by simp [toEq]) (ld0 s2)⟩
  refine bindR' W1.reach (gp_run (T := T) (Sc := Sc) hp L he N heq hSc hSe H1 (W1.reg (v := .ptr 0 49872) (by simp [toEq]) rfl) (W1.reg (v := .reg .r15) (by simp [toEq]) V.r15) ?_ (PowerFieldAt.congr V.field (F1.mono fun _ h ↦ h.sub (by decide)) B1.sm hmQ hmE)) fun s2 ⟨u, g, l2, σ2, D⟩ re ↦ ?_
  · refine W1.reg (v := .bin .add .W64 (lS 168) (.lit 18446744073709551612)) (by simp [toEq]) ?_
    rw [ev_bin, ld0 (o := 152) (y := BitVec.ofNat 64 (T + 1)) (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), ← hlen]; exact V.words1.nPoint), ev_lit, ProverX64V3Clmul.Trace.add_apply]
    exact (by
      apply BitVec.eq_of_toNat_eq
      rw [← BitVec.ofNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega)
  have hM0 : 0 < 2 ^ (T - 3) := Nat.two_pow_pos _
  have hM48 : 2 ^ (T - 3) ≤ 2 ^ 48 := Nat.pow_le_pow_right (by decide) (by omega)
  have hng : nGroups a = 2 ^ (T - 3) := by unfold nGroups; rw [hlen, show T + 1 - 4 = T - 3 by omega]
  have hM := Nat.lt_of_le_of_lt hM48 (by decide : 2 ^ 48 < 2 ^ 59)
  have H2 := D.at_
  have f := H2.got he (f := "free") (by decide)
  have tM : (BitVec.ofNat 64 (2 ^ (T - 3))).toNat = 2 ^ (T - 3) := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have F12 : Same (FrB m0 (binR ++ fldR ++ (344, 352) :: wordsVR ++ commonR)) st.data.dmem s2.data.dmem := Same.trans F1 (D.fr.mono fun _ h ↦ h.sub (by decide))
  have ld : ∀ {o : Nat} {vs : Nat → BitVec 64} {rs : List (BitVec 64 × Nat)} {ro : List Nat} {rt' : BitVec 64} {y : BitVec 64}, WordAt s2.data.dmem ((a.call rt S m0).l + BitVec.ofNat 64 o) 8 y.toNat → (lS o).eval (VEnv s2.data (a.call rt S m0).dc rs ro vs rt') = y :=
    fun h ↦ load_ap (b := (a.call rt S m0).l) (sz := 74480) rfl h
  refine H2.go hp he [(gotAddr "free", 8)] [1] (fun _ ↦ 0) (Host.addrOf (k + 2425)).toBitVec (known := []) okgf ⟨rfl, trivial⟩ ⟨f.1, trivial⟩ (ap_ro (by simp)) trivial ⟨f.2, trivial⟩ trivial ⟨got_al "free" (r := 1) (by decide) rfl, trivial⟩ ⟨?_, trivial⟩
    ⟨rfl, trivial⟩ ⟨ours0 rfl, trivial⟩ ⟨fun s3 W3 _ ↦ ?_, trivial⟩
  · dsimp only
    rw [ev_cmp, ld (y := BitVec.ofNat 64 (2 ^ (T - 3))) (by rw [tM]; exact D.cap), ev_lit, ProverX64V3Clmul.Trace.eq_apply (by omega) (by decide)]
    simp
  have H3 := W3.call he H2 (ours0 rfl) (l := "free") (j := 2425) rfl rfl
  have hpw := H3.run.blApart
  have hnd : (u, 24 * 2 ^ (T - 3)) ∉ (g, 24 * 2 ^ (T - 3)) :: polyBlocks P Q e p := fun h ↦ by
    have u0 := in0 u (show 0 < 24 * 2 ^ (T - 3) by omega)
    rcases List.mem_cons.mp h with e' | h
    · have e2 : u = g := congrArg Prod.fst e'
      have hoff := H3.run.head_off he (b' := (u, 24 * 2 ^ (T - 3))) (q := u) (List.mem_cons_self ..) u0
      exact hoff (e2 ▸ u0)
    · exact (List.pairwise_cons.mp (List.pairwise_cons.mp hpw).2).1 _ h |> fun hap ↦ ProverX64V3Clmul.Runtime.not_inRange_of_apart hap (H3.run.block_reg he (b := (u, _)) (by simp)).2.2.1 (H3.run.block_reg he (b := (u, _)) (by simp)).2.2.1 u0 u0
  refine H3.free L he (W1.reach.trans (re.trans W3.reach)) (b := (u, 24 * 2 ^ (T - 3))) (W3.reg (v := .reg .rbx) (by simp [toGf]) D.rbx) (by simp) (bl' := (g, 24 * 2 ^ (T - 3)) :: polyBlocks P Q e p) (.cons_cons _ (.cons _ (.refl _))) hnd fun s4 σ4 H4 K4 B4 _ ↦ .done _ (.inl ⟨H4.pc, g, l2, σ4, ?_⟩)
  have K34 := W3.andThen rfl (rs := []) (by simp) (K4.ke [])
  have F4 := K34.same ((1984, 2008) :: binR ++ fldR ++ (344, 352) :: wordsVR ++ commonR)
  have B34 := (W3.blocks he H2.run (bl' := (g, 24 * 2 ^ (T - 3)) :: polyBlocks P Q e p) (fun b hb ↦ (List.mem_cons.mp hb).elim (fun h ↦ h ▸ List.mem_cons_self ..) fun h ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)) fun _ _ _ _ ↦ heap0 rfl).trans B4
  have X : Same (FrB m0 (binR ++ fldR ++ (344, 352) :: wordsVR ++ commonR)) st.data.dmem s4.data.dmem := Same.trans F12 (F4.mono fun _ h ↦ h.sub (by decide))
  have Bl : BlSame (polyBlocks P Q e p) st.data.dmem s4.data.dmem := (B1.trans D.bls).trans fun b hb ↦ B34 b (List.mem_cons_of_mem _ hb)
  have Bp : BlSame P.blocks st.data.dmem s4.data.dmem := fun b hb ↦ Bl b (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb)))
  have w4 : ∀ {o : Nat} {v : Sym} {y : BitVec 64}, (0, o + 16, v) ∈ toGf.words → v.eval (VEnv s2.data (a.call rt S m0).dc [(gotAddr "free", 8)] [1] (fun _ ↦ 0) (Host.addrOf (k + 2425)).toBitVec) = y → o + 32 ≤ 74480 → WordAt s4.data.dmem (lf m0 o) 8 y.toNat := fun {o v y} h hy ho ↦ by
    have h1 := W3.fw h hy
    rw [show lf m0 o = (a.call rt S m0).l + BitVec.ofNat 64 (o + 16) from lf_eq (a.call rt S m0) o]
    refine h1.of_agree fun t ht ↦ ?_
    rw [Prove.add_add_ofNat]
    exact K4.lst.frame _ (by omega) fun ab hab hin ↦ by obtain rfl := List.mem_singleton.mp hab; dsimp only at hin; omega
  exact
    { toCommon := Common.next V.toCommon (by rw [hng]; exact H4.run) H4.rbp H4.df H4.saved (X.mono fun _ h ↦ h.sub (by decide)) Bp.sm V.ground V.drive
      rsp := H4.rsp.trans (lf_eq (a.call rt S m0) 0).symm
      r13 := (K4.regs .r13 rfl).trans (W3.reg (v := lS 336) (by simp [toGf]) (ld (y := 1600#64) (by rw [← lf_eq (a.call rt S m0) 320]; exact fwSame F12 (by decide) V.words0.nWeights)))
      r14 := (K4.regs .r14 rfl).trans ((W3.reg (v := .ptr 0 49872) (by simp [toGf]) rfl).trans (lf_eq (a.call rt S m0) 49856).symm)
      wordsV := V.wordsV.congr (X.mono fun _ h ↦ h.sub (by decide)) Bp.sm
      field := V.field.congr (X.mono fun _ h ↦ h.sub (by decide)) Bl.sm hmQ hmE
      binary := elemsFrame X (by decide) V.binary
      polysPtr := fwSame X (by decide) V.polysPtr
      polys := fun j hj t ht ↦ (V.polys j hj t ht).of_agree fun i hi ↦ Bl (p, 38400) (List.mem_cons_self ..) _ (by rw [Prove.add_add_ofNat, Prove.add_add_ofNat]; exact inRange_of_lt _ (by show _ < 38400; omega))
      sAt := sA.congr (Same.trans D.fr F4) (by decide)
      groupsVec := by
        rw [hng]
        exact ⟨by have := w4 (o := 2432) (v := .reg .r12) (by simp [toGf]) D.r12 (by decide); rwa [tM] at this, w4 (o := 2440) (v := .reg .r15) (by simp [toGf]) D.r15 (by decide), by have := w4 (o := 2448) (v := .reg .r12) (by simp [toGf]) D.r12 (by decide); rwa [tM] at this⟩
      groups := fun j hj t ht ↦ by
        rw [hng] at hj
        have h1 := D.out (3 * j + t) (by omega)
        have h2 : WordAt s4.data.dmem (g + BitVec.ofNat 64 (8 * (3 * j + t))) 8 _ := h1.of_agree fun i hi ↦ B34 (g, _) (List.mem_cons_self ..) _ (by rw [Prove.add_add_ofNat]; exact inRange_of_lt _ (by show _ < 24 * 2 ^ (T - 3); omega))
        rw [Prove.add_add_ofNat, show 24 * j + 8 * t = 8 * (3 * j + t) by omega]
        unfold pbF at h2
        rw [show (3 * j + t) / 3 = j by omega, show (3 * j + t) % 3 = t by omega] at h2
        exact h2 }

end

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip

#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.polys_run
#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.groups_run
