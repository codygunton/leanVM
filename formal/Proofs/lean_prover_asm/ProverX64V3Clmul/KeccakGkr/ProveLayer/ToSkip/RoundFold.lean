module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.SumFold
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.Sums
import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.Value
import ProverAsm.Heavy

/-!
# A skip round of `prove_layer` (x86-64)

- `round_folded`: from the challenge (`BoundCut`, 3195) to the fold's end (`FoldedCut`, 3405), or a refused allocation;
- `RoundEnd` (2975 or 3418): the round is over, the old sums and the table of `eq` are freed; `folded_end`;
- `RoundEnd.head`: the next round's head; `RoundEnd.skipCut`: the rounds' end;
- `skip_round`, `skip_rounds`: one round, and all four, from `RoundHead 0` to `SkipCut`.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions psSize)
open ProverAsm.Model.KeccakGkr.Stage (LayerState layerAt_length)
open ProverAsm.Model.KeccakGkr.Callees (toF)
open ProverAsm.Model.KeccakGkr.Layer (skipFold getD_skipFold)
open ProverX64V3Clmul.Mle.EqTab (frameSize)
open ProverX64V3Clmul.Mle.FillTab (stackFor)
open ProverX64V3Clmul.DispKit hiding eq_add_of_inRange inRange_of_lt
open ProverX64V3Clmul.KeccakGkr.ProverProveLayer
open ProverX64V3Clmul.KeccakGkr.Prove (eq_add_of_inRange inRange_of_lt)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover LeanVM.Prover.KeccakGkr
open Layer.Bind (bindStack)
open Round (ShortIn)
open ProverX64V3Clmul.KeccakGkr.Rows (LayerArgs lf)

set_option Elab.async false

@[expose] public section

/-- **The next round's sums are made** (3405), at `y`. -/
structure FoldedCut [Kraken.Labels] (rt : Runtime) (S : Nat) (a : LayerArgs) (d i : Nat) (m0 : MachineData) (lines : Nat → BitVec 64 × Nat) (P : Ptrs2) (u y : BitVec 64) (sums : Array E) (x : LayerState) (sp : Sponge)
    (pf : List UInt8) (pv : VecHdr) (σc : RtState) (m : MachineData) : Prop
    extends FoldRun rt S a d i m0 lines P ((y, 24 * 3 ^ (3 - i)) :: (P.point, 24 * a.claim.point.length) :: (u, 24 * 2 ^ (3 - i)) :: (P.sums, 24 * 3 ^ (4 - i)) :: polyBlocks P.toPtrs1 P.basis P.toField P.polys) sums x sp pf pv σc m where
  rsp : rspOf m = lf m0 0
  rbx : reg m .rbx = P.sums
  r13 : reg m .r13 = BitVec.ofNat 64 (3 ^ (3 - i))
  round : FW m0 m 64 (i + 1)
  next : FW m0 m 832 y.toNat
  eqVec : FW m0 m 5312 (2 ^ (3 - i)) ∧ FW m0 m 5320 u.toNat
  sumsAt : ElemsAt m.dmem y (3 ^ (3 - i)) fun j ↦ sums.getD j 0

/-- **Skip round `i` is over** (2975, or 3418 after the last one): `3 ^ (3 - i)` sums are left. -/
structure RoundEnd [Kraken.Labels] (rt : Runtime) (S : Nat) (a : LayerArgs) (d i : Nat) (m0 : MachineData) (lines : Nat → BitVec 64 × Nat) (P : Ptrs2) (sums : Array E) (x : LayerState) (sp : Sponge)
    (pf : List UInt8) (pv : VecHdr) (σc : RtState) (m : MachineData) : Prop
    extends FoldRun rt S a d i m0 lines P ((P.point, 24 * a.claim.point.length) :: (P.sums, 24 * 3 ^ (3 - i)) :: polyBlocks P.toPtrs1 P.basis P.toField P.polys) sums x sp pf pv σc m where
  rsp : rspOf m = lf m0 0
  r15 : reg m .r15 = BitVec.ofNat 64 (i + 1)
  rdi : reg m .rdi = lf m0 5312
  rbx : reg m .rbx = P.sums
  r13 : reg m .r13 = 1600#64
  r14 : reg m .r14 = P.sums
  nSums : FW m0 m 312 (3 ^ (3 - i))
  sumsAt : ElemsAt m.dmem P.sums (3 ^ (3 - i)) fun j ↦ sums.getD j 0

end

public section

section
variable [Kraken.Labels] {rt : Runtime} {S d i : Nat} {a : LayerArgs} {m0 m : MachineData} {lines : Nat → BitVec 64 × Nat} {P : Ptrs2} {sums : Array E} {x : LayerState} {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σc : RtState}

/-- **The head of the next round.** -/
theorem RoundEnd.head (H : RoundEnd rt S a d i m0 lines P sums x sp pf pv σc m) (hi : i < 3) : RoundHead rt S a d (i + 1) m0 lines P sums x sp pf pv σc m := by
  have e : 4 - (i + 1) = 3 - i := by omega
  have R := H.run
  have hs := H.sumsOf
  have hn := H.nSums
  have hE := H.sumsAt
  rw [← e] at R hs hn hE
  exact
    { run := R, rbp := H.rbp, df := H.df, saved := H.saved, words0 := H.words0, words1 := H.words1, words2 := H.words2, ground := H.ground, drive := H.drive
      rsp := H.rsp, range := by omega, r15 := H.r15, rdi := H.rdi, rbx := H.rbx, wordsR := H.wordsR, field := H.field, polysPtr := H.polysPtr, polys := H.polys, nSums := hn, sumsAt := hE, sumsOf := hs
      pointVec := H.pointVec, point := H.point }

end

section
variable [Host] {rt : Runtime} {S Sl Sb Sc k d i T : Nat} {a : LayerArgs} {m0 : MachineData} {lines : Nat → BitVec 64 × Nat} {P : Ptrs2} {u y : BitVec 64} {sums : Array E} {ch : E} {x : LayerState} {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σc : RtState}
  {st : MachineState}

/-- **The skip rounds are done.** -/
theorem RoundEnd.skipCut (H : RoundEnd rt S a d 3 m0 lines P sums x sp pf pv σc st.data) (hlen : 4 ≤ a.claim.point.length) : SkipCut rt S a d m0 lines P x sp pf pv σc st.data := by
  have hrs : x.rs.length = 4 := layerAt_length hlen H.drive
  refine
    { body := ⟨H.rsp, H.rbp, H.df, H.saved, H.run.perm ?_⟩
      r13 := H.r13, r14 := H.r14, words0 := H.words0, words1 := H.words1, words2 := H.words2
      words3 :=
        { packW := H.wordsR.packW, sumsCap := H.nSums, polys := H.polysPtr
          basis := ⟨H.field.cap, ?_⟩
          toField := ⟨H.field.toField.1, H.field.toField.2.1⟩
          s := H.wordsR.point
          pointCap := H.pointVec.1, point := H.pointVec.2.1
          nRs := by rw [hrs]; exact H.pointVec.2.2
          rs := by rw [hrs]; exact H.point }
      field := ⟨H.field.field, H.field.toField.2.2.1, H.field.toField.2.2.2, fun j hj ↦ ?_⟩
      kappa := H.wordsR.kappa, value := H.wordsR.value, drive := H.drive }
  · exact (List.perm_append_comm (l₁ := [(P.point, 24 * a.claim.point.length), (P.sums, 24), (P.polys, 38400), (P.toField, 147456), (P.basis, 147456)]) (l₂ := P.toPtrs1.blocks)).trans (List.Perm.append_left _ (List.reverse_perm _).symm)
  · have h := H.field.field.1
    rw [show lf m0 1552 + 8#64 = lf m0 1560 from lf_add m0 1552 8] at h
    exact Round.word_usize h
  · exact H.polys j hj

/-- **The fold of a round**, or a refused allocation. -/
theorem round_folded (hp : Placed Rows.layerCode k) (L : Lib (a.call rt S m0) Sl) (he : LEntry (a.call rt S m0)) (N : Nums (a.call rt S m0) T d) (hsz : sums.size = 3 ^ (4 - i)) (hpc : st.pc = Host.addrOf (k + 3195))
    (V : BoundCut rt S a d i m0 lines P u sums ch x sp pf pv σc st.data) :
    Eventually (step1 Host.exe) (OutL k st fun st' ↦ st'.pc = Host.addrOf (k + 3405) ∧ ∃ y σ', FoldedCut rt S a d i m0 lines P u y (skipFold sums ch) x sp pf pv σ' st'.data) st := by
  have hi := V.range
  have hT := N.low
  have hl : a.claim.point.length = T + 1 := N.point
  have h3 : 3 ^ (4 - i) = 3 * 3 ^ (3 - i) := by rw [show 4 - i = (3 - i) + 1 by omega, Nat.pow_succ]; omega
  have hM : 3 ^ (3 - i) ≤ 27 := Nat.pow_le_pow_right (n := 3) (by decide) (show 3 - i ≤ 3 by omega)
  have hM0 : 0 < 3 ^ (3 - i) := Nat.pow_pos (by decide)
  set M := 3 ^ (3 - i) with hMd
  have H0 : AtL k (a.call rt S m0) lines ((P.point, 24 * a.claim.point.length) :: (u, 24 * 2 ^ (3 - i)) :: (P.sums, 24 * 3 ^ (4 - i)) :: polyBlocks P.toPtrs1 P.basis P.toField P.polys) sp pf pv σc 3195 st :=
    ⟨⟨V.rsp.trans (lf_eq (a.call rt S m0) 0), V.rbp, V.df, V.saved, V.run⟩, hpc⟩
  have wn : WordAt st.data.dmem ((a.call rt S m0).l + BitVec.ofNat 64 328) 8 (3 ^ (4 - i)) := by rw [← lf_eq (a.call rt S m0) 312]; exact V.nSums
  have gm := H0.got he (f := "malloc") (by decide)
  -- the next sums' block
  refine H0.go hp he [(gotAddr "malloc", 8)] [1] (fun _ ↦ 0) (Host.addrOf (k + 3218)).toBitVec (known := []) (walkOk.ex (List.all_eq_true.mp okfa i (List.mem_range.mpr hi))) ⟨rfl, trivial⟩ ⟨gm.1, trivial⟩ (ap_ro (by simp)) trivial ⟨gm.2, ?_, trivial⟩ trivial
    ⟨got_al "malloc" (r := 1) (by decide) rfl, trivial⟩ trivial ⟨rfl, trivial⟩ ⟨ours0 rfl, trivial⟩ ⟨fun s1 W1 _ ↦ ?_, trivial⟩
  · show WordAt _ _ 8 (BitVec.ofNat 64 _).toNat
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact wn
  have H1 := W1.call he H0 (ours0 rfl) (l := "malloc") (j := 3218) rfl rfl
  refine H1.malloc L hp he W1.reach (i := 3217) (n := 24 * M) (by rw [W1.reg (r := .rdi) (v := .lit (24 * 3 ^ (3 - i))) (x := BitVec.ofNat 64 (24 * M)) (by simp [toFa]) rfl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]) (by omega) call3217 (by decide) okfr fun s2 σ2 H2 hne K2 _ B2 re2 ↦ ?_
  generalize hq : reg s2.data .rax = q at H2 hne
  have K12 := W1.andThen rfl (rs := [.rbx]) (by simp [toFa, same]) (K2.ke [.rbx])
  have F2 : Same (FrB m0 ((5312, 5336) :: (49856, 49880) :: foldR)) st.data.dmem s2.data.dmem := K12.same _ (by show offR _ [(0, 16), (80, 88), (0, 16)] = true; decide)
  have B12 := (W1.blocks he H0.run (fun _ h ↦ h) fun _ _ _ _ ↦ heap0 rfl).trans B2
  have r13 : reg s2.data .r13 = BitVec.ofNat 64 M := (K2.regs .r13 rfl).trans (W1.reg (v := .lit (3 ^ (3 - i))) (by simp [toFa]) rfl)
  have w80 : WordAt s2.data.dmem ((a.call rt S m0).l + BitVec.ofNat 64 80) 8 (BitVec.ofNat 64 (i + 1)).toNat := by
    refine (W1.fw (o := 80) (v := .reg .r15) (by simp [toFa]) V.r15).of_agree fun t ht ↦ ?_
    rw [Prove.add_add_ofNat]
    exact K2.lst.frame _ (by omega) fun ab hab hin ↦ by obtain rfl := List.mem_singleton.mp hab; dsimp only at hin; omega
  have chA := V.challenge.congr F2 (by decide)
  rw [show lf m0 49856 = _ from lf_eq (a.call rt S m0) 49856] at chA
  obtain ⟨c0, c1, c2⟩ := elem_frame.mp chA
  -- the challenge and `c ^ 2 + c`
  obtain ⟨t1, t2, t3, t4⟩ := H2.run.tab he
  refine H2.goW hp he [(addrOf ".LCPI228_3", 16)] (elV [ch]) (known := []) okfc ⟨rfl, trivial⟩ rfl ⟨t1, trivial⟩ (ap_ro (by simp)) trivial ⟨?_, ?_, c0, c1, c2, trivial⟩ ⟨(ProverX64V3Clmul.Trace.add_ofInt_zero _).symm, trivial⟩ trivial
    ⟨frAl_ok he, al_ok (r := 0) rfl t4, trivial⟩ (nn_rax (by rw [hq]; exact hne)) ⟨ours0 rfl, trivial⟩ ⟨fun s3 H3 W3 ↦ ?_, trivial⟩
  · show WordAt _ _ 8 (BitVec.ofNat 64 ProverAsm.Field.Lanes.tab0).toNat
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt tab_bytes.2.2.1]
    exact t2
  · show WordAt _ _ 8 (BitVec.ofNat 64 ProverAsm.Field.Lanes.tab1).toNat
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt tab_bytes.2.2.2]
    exact t3
  have hz : (P.sums, 72 * M) ∈ (P.point, 24 * a.claim.point.length) :: (u, 24 * 2 ^ (3 - i)) :: (P.sums, 24 * 3 ^ (4 - i)) :: polyBlocks P.toPtrs1 P.basis P.toField P.polys := by
    rw [show 72 * M = 24 * 3 ^ (4 - i) by omega]; simp
  have K3 := W3.kd (rs := [.rbx, .r13]) (dr := [(0, 16), (848, 856)]) (D := fun _ ↦ False) rfl (by simp [toFc, same]) (by simp [toFc]) fun _ h ↦ heap0 rfl h
  have B3 := K3.blk he H2.run (fun _ h ↦ List.mem_cons_of_mem _ h) fun _ _ _ _ ↦ ⟨id, id⟩
  have B13 := B12.trans B3
  have rbx3 : reg s3.data .rbx = P.sums := (K3.regs .rbx (by simp)).trans ((K12.regs .rbx (by simp)).trans V.rbx)
  have E3 : ElemsAt s3.data.dmem P.sums (3 * M) fun j ↦ sums.getD j 0 := by rw [← h3]; exact els_keep B13 (R := (P.sums, 24 * 3 ^ (4 - i))) (by simp) (fun t ht ↦ inRange_of_lt _ ht) V.sumsAt
  have P0 : FuAt k (a.call rt S m0) lines ((P.point, 24 * a.claim.point.length) :: (u, 24 * 2 ^ (3 - i)) :: (P.sums, 24 * 3 ^ (4 - i)) :: polyBlocks P.toPtrs1 P.basis P.toField P.polys) sp pf pv σ2 q P.sums M ch (fun j ↦ (skipFold sums ch).getD j 0) s3 3307 0 s3 :=
    ⟨H3, Ke.start he H3 _ (by simp), W3.reg (v := .bin .add .W64 (.reg .rbx) (.lit 64)) (by simp [toFc]) (by rw [ev_bin, ev_reg, env_reg, ev_lit, (K12.regs .rbx (by simp)).trans V.rbx, ProverX64V3Clmul.Trace.add_apply]),
      W3.reg (v := .bin .add .W64 (.lit 16) (.reg .rax)) (by simp [toFc]) (by rw [ev_bin, ev_reg, env_reg, ev_lit, hq, ProverX64V3Clmul.Trace.add_apply, BitVec.add_comm]), W3.reg (v := .reg .r13) (by simp [toFc]) r13,
      fuV_xors (x := ch) rfl rfl rfl (W3.xors (T := toFc) rfl), fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩
  refine (fu_loop hp he hM hz H3.run E3 (fun b hb ↦ getD_skipFold sums ch (by rw [hsz, h3, Nat.mul_div_cancel_left _ (by decide)]; exact hb)) (M - 1) 0 (by omega) s3 P0).mono fun s4 P4 ↦ .inl ⟨P4.at_.pc, q, σ2, ?_⟩
  have H4 := P4.at_
  have X : Same (FrB m0 ((5312, 5336) :: foldR)) st.data.dmem s4.data.dmem := Same.trans (F2.mono fun _ h ↦ h.sub (by decide)) (Same.trans (K3.same _) (P4.ke.same _))
  have B := B13.trans (P4.ke.blk he H3.run (fun _ h ↦ List.mem_cons_of_mem _ h) fun b hb t ht ↦ ⟨id, H3.run.head_off he hb ht⟩)
  have X3 : Same (FrB m0 [(64, 72)]) s2.data.dmem s4.data.dmem := Same.trans (K3.same _) (P4.ke.same _)
  exact
    { toFoldRun := V.toFoldRun.next (by omega) H4.run H4.rbp H4.df H4.saved (X.mono fun _ h ↦ h.sub (by decide)) (BlSame.sm fun b hb ↦ B b (by simp only [stayBlocks, List.mem_cons] at hb ⊢; rcases hb with h | h <;> simp [h]))
      rsp := H4.rsp.trans (lf_eq (a.call rt S m0) 0).symm
      rbx := (P4.ke.regs .rbx (by simp)).trans rbx3
      r13 := (P4.ke.regs .r13 (by simp)).trans ((K3.regs .r13 (by simp)).trans r13)
      round := fwSame X3 (by decide) (by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at w80
        show WordAt _ (lf m0 64) 8 _
        rw [show lf m0 64 = _ from lf_eq (a.call rt S m0) 64]
        exact w80)
      next := fwSame (P4.ke.same [(832, 840)]) (by decide) (by
        show WordAt _ (lf m0 832) 8 _
        rw [show lf m0 832 = _ from lf_eq (a.call rt S m0) 832]
        exact W3.fw (o := 848) (v := .reg .rax) (by simp [toFc]) hq)
      eqVec := ⟨fwSame X (by decide) V.eqVec.1, fwSame X (by decide) V.eqVec.2⟩
      sumsAt := P4.out }

/-- **The old sums and the table of `eq` go back.** -/
theorem folded_end (hp : Placed Rows.layerCode k) (L : Lib (a.call rt S m0) Sl) (he : LEntry (a.call rt S m0)) (N : Nums (a.call rt S m0) T d) (hpc : st.pc = Host.addrOf (k + 3405)) (V : FoldedCut rt S a d i m0 lines P u y sums x sp pf pv σc st.data) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + if i = 3 then 3418 else 2975) ∧ ∃ σ', RoundEnd rt S a d i m0 lines { P with sums := y } sums x sp pf pv σ' st'.data) st := by
  have hi := V.range
  have hT := N.low
  have hl : a.claim.point.length = T + 1 := N.point
  have hM0 : 0 < 3 ^ (3 - i) := Nat.pow_pos (by decide)
  have hN : 2 ^ (3 - i) ≤ 2 ^ 3 := Nat.pow_le_pow_right (by decide) (by omega)
  have hN0 : 0 < 2 ^ (3 - i) := Nat.two_pow_pos _
  have hZ0 : 0 < 3 ^ (4 - i) := Nat.pow_pos (by decide)
  have H0 : AtL k (a.call rt S m0) lines ([(y, 24 * 3 ^ (3 - i)), (P.point, 24 * a.claim.point.length), (u, 24 * 2 ^ (3 - i))] ++ (P.sums, 24 * 3 ^ (4 - i)) :: polyBlocks P.toPtrs1 P.basis P.toField P.polys) sp pf pv σc 3405 st :=
    ⟨⟨V.rsp.trans (lf_eq (a.call rt S m0) 0), V.rbp, V.df, V.saved, V.run⟩, hpc⟩
  have g := H0.got he (f := "free") (by decide)
  have w : ∀ {o v : Nat}, FW m0 st.data o v → WordAt st.data.dmem ((a.call rt S m0).l + BitVec.ofNat 64 (o + 16)) 8 v := fun {o v} h ↦ by rw [← lf_eq (a.call rt S m0)]; exact h
  refine H0.go hp he [(gotAddr "free", 8)] [1] (fun _ ↦ 0) (Host.addrOf (k + 3411)).toBitVec (known := []) okfg ⟨rfl, trivial⟩ ⟨g.1, trivial⟩ (ap_ro (by simp)) trivial ⟨g.2, trivial⟩ trivial ⟨got_al "free" (r := 1) (by decide) rfl, trivial⟩ trivial
    ⟨rfl, trivial⟩ ⟨ours0 rfl, trivial⟩ ⟨fun s1 W1 _ ↦ ?_, trivial⟩
  have H1 := W1.call he H0 (ours0 rfl) (l := "free") (j := 3411) rfl rfl
  refine H1.freeMid L he W1.reach (W1.reg (v := .reg .rbx) (by simp [toFg]) V.rbx) fun s2 σ2 H2 K2 B2 ↦ ?_
  have K12 := W1.andThen rfl (rs := [.r13]) (by simp [toFg, same]) (K2.ke [.r13])
  have B1 := W1.blocks he H0.run (bl' := [(y, 24 * 3 ^ (3 - i)), (P.point, 24 * a.claim.point.length), (u, 24 * 2 ^ (3 - i))] ++ polyBlocks P.toPtrs1 P.basis P.toField P.polys) (fun b hb ↦ by
    rcases List.mem_append.mp hb with h | h
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)) fun _ _ _ _ ↦ heap0 rfl
  have B12 := B1.trans B2
  have F2 : Same (FrB m0 ((5312, 5336) :: foldR)) st.data.dmem s2.data.dmem := K12.same _
  have r14 : reg s2.data .r14 = y := (K2.regs .r14 rfl).trans (W1.reg (v := lS 848) (by simp [toFg]) (load_ap (b := (a.call rt S m0).l) (sz := 74480) rfl (w V.next)))
  have r15 : reg s2.data .r15 = BitVec.ofNat 64 (i + 1) := (K2.regs .r15 rfl).trans (W1.reg (v := lS 80) (by simp [toFg]) (load_ap (b := (a.call rt S m0).l) (sz := 74480) rfl (by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact w V.round)))
  have r12 : reg s2.data .r12 = (Kraken.Labels.label! "free").toBitVec := (K2.regs .r12 rfl).trans (W1.reg (v := .label "free") (by simp [toFg]) rfl)
  have w2 : ∀ {o v : Nat}, FW m0 st.data o v → inR ((5312, 5336) :: foldR) o 8 = true → WordAt s2.data.dmem ((a.call rt S m0).l + BitVec.ofNat 64 (o + 16)) 8 v := fun {o v} h ho ↦ by rw [← lf_eq (a.call rt S m0)]; exact fwSame F2 ho h
  refine H2.go hp he [] [] (fun _ ↦ 0) (Host.addrOf (k + 3417)).toBitVec (known := [(.r12, .label "free")]) (walkOk.ex (List.all_eq_true.mp okfe i (List.mem_range.mpr hi))) trivial trivial (fun _ _ _ _ h ↦ by cases h) ⟨r12, trivial⟩ ⟨?_, trivial⟩ trivial trivial trivial
    ⟨rfl, trivial⟩ ⟨ours0 rfl, trivial⟩ ⟨fun s3 W3 _ ↦ ?_, trivial⟩
  · show WordAt _ _ 8 (BitVec.ofNat 64 _).toNat
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact w2 (o := 5312) V.eqVec.1 (by decide)
  have H3 := W3.call he H2 (ours0 rfl) (l := "free") (j := 3417) rfl rfl
  have H3' : AtCall k (a.call rt S m0) lines ([(y, 24 * 3 ^ (3 - i)), (P.point, 24 * a.claim.point.length)] ++ (u, 24 * 2 ^ (3 - i)) :: polyBlocks P.toPtrs1 P.basis P.toField P.polys) sp pf pv σ2 "free" 3417 s3 := H3
  refine H3'.freeMid L he W3.reach (W3.reg (v := lS 5336) (by simp [toFe]) (load_ap (b := (a.call rt S m0).l) (sz := 74480) rfl (w2 (o := 5320) V.eqVec.2 (by decide)))) fun s4 σ4 H4 K4 B4 ↦ ?_
  have K34 := W3.andThen rfl (rs := [.r14, .r15]) (by simp [toFe, same]) (K4.ke [.r14, .r15])
  have B3 := W3.blocks he H2.run (bl' := [(y, 24 * 3 ^ (3 - i)), (P.point, 24 * a.claim.point.length)] ++ polyBlocks P.toPtrs1 P.basis P.toField P.polys) (fun b hb ↦ by
    simp only [List.cons_append, List.nil_append, List.mem_cons] at hb ⊢
    tauto) fun _ _ _ _ ↦ heap0 rfl
  have F4 : Same (FrB m0 foldR) s2.data.dmem s4.data.dmem := K34.same _
  have n312 : FW m0 s4.data 312 (3 ^ (3 - i)) := by
    have h := W3.fw (o := 328) (v := .reg .r13) (by simp [toFe]) ((K12.regs .r13 (by simp)).trans V.r13)
    have : 3 ^ (3 - i) ≤ 3 ^ 3 := Nat.pow_le_pow_right (by decide) (by omega)
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h
    refine fwSame ((K4.ke []).same [(312, 320)]) (by decide) ?_
    show WordAt _ (lf m0 312) 8 _
    rw [show lf m0 312 = _ from lf_eq (a.call rt S m0) 312]
    exact h
  have l336 : WordAt s4.data.dmem ((a.call rt S m0).l + BitVec.ofNat 64 336) 8 (1600#64).toNat := by
    have := fwSame (Same.trans (F2.mono fun _ h ↦ h.sub (by decide)) F4) (by decide) V.words0.nWeights
    rw [show lf m0 320 = _ from lf_eq (a.call rt S m0) 320] at this
    exact this
  refine H4.go hp he [] [] (fun _ ↦ 0) 0 (known := [(.r15, .lit (i + 1))]) (walkOk.ex (List.all_eq_true.mp okff i (List.mem_range.mpr hi))) trivial trivial (fun _ _ _ _ h ↦ by cases h) ⟨(K34.regs .r15 (by simp)).trans r15, trivial⟩ trivial trivial trivial trivial
    ⟨trivial, trivial⟩ ⟨ours0 rfl, trivial⟩ ⟨fun s5 W5 _ ↦ .done _ ?_, trivial⟩
  have H5 := W5.at he H4 (ours0 rfl) (.inl rfl) rfl
  have F5 : Same (FrB m0 ((312, 320) :: foldR)) s4.data.dmem s5.data.dmem := LSt.sameFr (c := a.call rt S m0) rfl W5.lst (by show offR _ [(0, 16)] = true; decide)
  have B5 := W5.blocks he H4.run (fun _ h ↦ h) fun _ _ _ _ ↦ heap0 rfl
  have X : Same (FrB m0 foldR) st.data.dmem s5.data.dmem := Same.trans (F2.mono fun _ h ↦ h.sub (by decide)) (Same.trans F4 (F5.mono fun _ h ↦ h.sub (by decide)))
  have B : BlSame ([(y, 24 * 3 ^ (3 - i)), (P.point, 24 * a.claim.point.length)] ++ polyBlocks P.toPtrs1 P.basis P.toField P.polys) st.data.dmem s5.data.dmem :=
    (B12.sub fun b hb ↦ by
      simp only [List.cons_append, List.nil_append, List.mem_cons] at hb ⊢
      tauto).trans ((B3.trans B4).trans B5)
  have r14' : reg s5.data .r14 = y := W5.sam ((K34.regs .r14 (by simp)).trans r14) (by simp [toFf, same])
  have R := V.toFoldRun.next (by omega) (H5.run.perm (List.Perm.swap _ _ _)) H5.rbp H5.df H5.saved X (BlSame.sm fun b hb ↦ B b (by simp only [stayBlocks, List.mem_cons, List.cons_append, List.nil_append] at hb ⊢; rcases hb with h | h <;> simp [h]))
  exact ⟨H5.pc, σ4,
    { run := R.run, rbp := R.rbp, df := R.df, saved := R.saved, words0 := R.words0, words1 := R.words1, words2 := R.words2, ground := R.ground, drive := R.drive
      range := R.range, wordsR := R.wordsR, field := R.field, polysPtr := R.polysPtr, polys := R.polys, sumsOf := R.sumsOf, pointVec := R.pointVec, point := R.point
      rsp := H5.rsp.trans (lf_eq (a.call rt S m0) 0).symm
      r15 := W5.reg (v := .lit (i + 1)) (by simp [toFf]) rfl
      rdi := (W5.reg (v := .ptr 0 5328) (by simp [toFf]) rfl).trans (lf_eq (a.call rt S m0) 5312).symm
      rbx := W5.reg (v := .reg .r14) (by simp [toFf]) ((K34.regs .r14 (by simp)).trans r14)
      r13 := W5.reg (v := lS 336) (by simp [toFf]) (load_ap (b := (a.call rt S m0).l) (sz := 74480) rfl l336)
      r14 := r14'
      nSums := fwSame F5 (by decide) n312
      sumsAt := els_keep B (R := (y, 24 * 3 ^ (3 - i))) (by simp) (fun t ht ↦ inRange_of_lt _ ht) V.sumsAt }⟩

/-- **One skip round**, from its head to the next one's place, or a refused allocation. -/
theorem skip_round (hp : Placed Rows.layerCode k) (L : Lib (a.call rt S m0) Sl) (he : LEntry (a.call rt S m0)) (N : Nums (a.call rt S m0) T d) (heq : EqTableAbort rt Sc (a.call rt S m0).X) (hSc : 160 ≤ Sc)
    (hSe : ∀ j ≤ 3, Fits (a.call rt S m0) (frameSize + stackFor j Sc)) (hbind : BindAt rt Sb) (hSb : Fits (a.call rt S m0) (bindStack Sb)) (hF : ShortIn a) (hpc : st.pc = Host.addrOf (k + 2975)) (V : RoundHead rt S a d i m0 lines P sums x sp pf pv σc st.data) :
    Eventually (step1 Host.exe) (OutL k st fun st' ↦ st'.pc = Host.addrOf (k + if i = 3 then 3418 else 2975) ∧ ∃ lines' P' sums' x' sp' pf' pv' σ', RoundEnd rt S a d i m0 lines' P' sums' x' sp' pf' pv' σ' st'.data ∧ P'.point = P.point) st :=
  bindR (round_eq hp he N heq hSc hSe hpc V) fun _ ⟨p1, _, _, _, V1⟩ _ ↦ bindR (round_bind hbind hSb hp he N hF p1 V1) fun _ ⟨p2, _, _, _, _, _, V2⟩ _ ↦
    bindR (round_folded hp L he N V.sumsOf.size p2 V2) fun _ ⟨p3, _, _, V3⟩ _ ↦ (folded_end hp L he N p3 V3).mono fun _ ⟨p4, _, V4⟩ ↦ .inl ⟨p4, _, _, _, _, _, _, _, _, V4, rfl⟩

/-- **The skip rounds**, from the first one's head to `SkipCut`, or a refused allocation. -/
theorem skip_rounds (hp : Placed Rows.layerCode k) (L : Lib (a.call rt S m0) Sl) (he : LEntry (a.call rt S m0)) (N : Nums (a.call rt S m0) T d) (heq : EqTableAbort rt Sc (a.call rt S m0).X) (hSc : 160 ≤ Sc)
    (hSe : ∀ j ≤ 3, Fits (a.call rt S m0) (frameSize + stackFor j Sc)) (hbind : BindAt rt Sb) (hSb : Fits (a.call rt S m0) (bindStack Sb)) (hF : ShortIn a) (hpc : st.pc = Host.addrOf (k + 2975)) (V : RoundHead rt S a d 0 m0 lines P sums x sp pf pv σc st.data) :
    Eventually (step1 Host.exe) (OutL k st fun st' ↦ st'.pc = Host.addrOf (k + 3418) ∧ ∃ lines' P' x' sp' pf' pv' σ', SkipCut rt S a d m0 lines' P' x' sp' pf' pv' σ' st'.data ∧ P'.point = P.point) st := by
  have hT := N.low
  have hl : a.claim.point.length = T + 1 := N.point
  have all : ∀ n i, n + i = 3 → ∀ {lines P sums x sp pf pv σc} {st : MachineState}, st.pc = Host.addrOf (k + 2975) → RoundHead rt S a d i m0 lines P sums x sp pf pv σc st.data →
      Eventually (step1 Host.exe) (OutL k st fun st' ↦ st'.pc = Host.addrOf (k + 3418) ∧ ∃ lines' P' x' sp' pf' pv' σ', SkipCut rt S a d m0 lines' P' x' sp' pf' pv' σ' st'.data ∧ P'.point = P.point) st := by
    intro n
    induction n with
    | zero =>
      intro i hi lines P sums x sp pf pv σc st hpc V
      obtain rfl : i = 3 := by omega
      exact (skip_round hp L he N heq hSc hSe hbind hSb hF hpc V).mono fun _ h ↦ h.imp_left fun ⟨p1, _, _, _, _, _, _, _, _, V1, e⟩ ↦ ⟨p1, _, _, _, _, _, _, _, V1.skipCut (by omega), e⟩
    | succ n ih =>
      intro i hi lines P sums x sp pf pv σc st hpc V
      refine bindR (skip_round hp L he N heq hSc hSe hbind hSb hF hpc V) fun _ ⟨p1, _, _, _, _, _, _, _, _, V1, e⟩ _ ↦ ?_
      rw [ite_eq_right (by omega)] at p1
      exact (ih (i + 1) (by omega) p1 (V1.head (by omega))).mono fun _ h ↦ h.imp_left fun ⟨p2, _, _, _, _, _, _, _, V2, e2⟩ ↦ ⟨p2, _, _, _, _, _, _, _, V2, e2.trans e⟩
  exact all 3 0 rfl hpc V

end

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip

#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.round_folded
#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.folded_end
#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.skip_rounds
