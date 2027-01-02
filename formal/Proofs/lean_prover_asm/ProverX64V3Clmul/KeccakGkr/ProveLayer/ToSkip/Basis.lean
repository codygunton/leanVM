module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.Tables
public import ProverAsm.Model.KeccakGkr.Callees.BasisNew
public meta import ProverX64V3Clmul.KeccakGkr.ProveLayer.Groups
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.ProverProveLayer
import ProverAsm.Heavy

/-!
# `prove_layer` makes the power basis (x86-64)

`basis_run`: from the claim's value at the point (`ValueCut`, the call of `calloc` before `1417`) to the tables of `to_poly` (`BasisCut`, `1661`), or a refused allocation. The panic for a row without a pivot
does not occur, as the powers of a layer point are independent (`point_basis`).
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions psSize)
open ProverAsm.Model.KeccakGkr.Stage (LayerState layerAt packLog)
open ProverAsm.Model.KeccakGkr.Callees (toF basisAt)
open ProverAsm.Model.KeccakGkr.Clmul
open ProverX64V3Clmul.DispKit hiding eq_add_of_inRange inRange_of_lt
open ProverX64V3Clmul.KeccakGkr.ProverProveLayer
open ProverX64V3Clmul.KeccakGkr.Prove (drive drive_bind eq_add_of_inRange inRange_of_lt)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover LeanVM.Prover.KeccakGkr
open ProverX64V3Clmul.KeccakGkr.Rows (LayerArgs lf)

set_option Elab.async false

@[expose] public section

def toMl : To where
  stop := .call "malloc" 1602
  rsp := 8
  regs := same [.rbx, .r12] ++ [(.rdi, .lit 147456)]
  words := [(0, 1016, .reg .r13)]
  fr := [(1016, 1024)]

/-- The frame's ranges that the piece keeps, from its start on. -/
abbrev bsR : List (Nat × Nat) := (640, 648) :: (1888, 1912) :: pointR ++ commonR

end

public section

sym_walk kml := run Rows.layerCode jumpTargets [] 1598 (libS "malloc")
theorem okml : ∃ lv, run Rows.layerCode jumpTargets [] 1598 (libS "malloc") = some lv ∧ lv.all (fun lf ↦ deadLf [] lf || [toMl].any (·.ok lf)) = true := ⟨_, kml, by heavy_decide⟩

/-- **The elimination finds every pivot**: the point of a layer's state is a layer point. -/
theorem point_basis {a : LayerArgs} {d r : Nat} {sp : Sponge} {pf : List UInt8} {x : LayerState} (h : drive (a.at_ d r) a.sponge a.proof = some (x, sp, pf)) : (PowerBasis.new (toF x.s)).isSome := by
  have h : drive (layerAt a.word (packLog a.steps) d a.claim r) a.sponge a.proof = some (x, sp, pf) := h
  unfold layerAt at h
  rw [drive_bind] at h
  obtain ⟨⟨_, sp1, pf1⟩, -, h⟩ := Option.bind_eq_some_iff.1 h
  rw [drive_bind] at h
  obtain ⟨⟨t, sp2, pf2⟩, -, h⟩ := Option.bind_eq_some_iff.1 h
  rw [drive_bind] at h
  obtain ⟨⟨_, sp3, pf3⟩, -, h⟩ := Option.bind_eq_some_iff.1 h
  cases h
  exact ProverAsm.Model.KeccakGkr.Callees.layerPointsHaveBasis t

theorem Same.trans {X : BitVec 64 → Prop} {d d1 d2 : DataMem} (h : Same X d d1) (h' : Same X d1 d2) : Same X d d2 := fun q hq ↦ (h' q hq).trans (h q hq)

section
variable [Host] {k S Sl : Nat} {rt : Runtime} {a : LayerArgs} {d : Nat} {m0 : MachineData} {lines : Nat → BitVec 64 × Nat} {P : Ptrs1} {x : LayerState} {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σc : RtState} {st : MachineState}

/-- What a stretch keeps of the frame. -/
theorem _root_.ProverX64V3Clmul.KeccakGkr.ProveLayer.Ke.same {c : LCall} {rs : List Reg64} {dr : List (Nat × Nat)} {G D : BitVec 64 → Prop} {σ0 σ1 : RtState} {s0 s1 : MachineState} (h : Ke c rs dr G D σ0 σ1 s0 s1) (R : List (Nat × Nat))
    (hR : (R.all fun ab ↦ decide (ab.2 + 16 ≤ 74480) && dr.all fun cd ↦ decide (ab.2 + 16 ≤ cd.1) || decide (cd.2 ≤ ab.1 + 16)) = true := by decide) : Same (FrB c.m0 R) s0.data.dmem s1.data.dmem := LSt.sameFr rfl h.lst hR

omit [Host] in
theorem _root_.ProverX64V3Clmul.KeccakGkr.ProveLayer.BlSame.sm {bl : List Region} {d d' : DataMem} (h : BlSame bl d d') : Same (BlB bl) d d' := fun q ⟨b, hb, hq⟩ ↦ h b hb q hq

/-- **The elimination is done** (`1598`), after a run from `s`, where the claim's value is known. -/
structure ColsDone [Host] (k : Nat) (c : LCall) (lines : Nat → BitVec 64 × Nat) (bl : List Region) (sp' : Sponge) (pf' : List UInt8) (pv : VecHdr) (σc : RtState) (packW q : BitVec 64) (cols : Nat → Column) (z : E) (s st : MachineState) : Prop where
  at_ : AtL k c lines ((q, 9216) :: bl) sp' pf' pv σc 1598 st
  rbx : reg st.data .rbx = q
  r12 : reg st.data .r12 = 9223372036854775808#64
  r13 : reg st.data .r13 = (toF (kappaOf z)).c2
  arr : Arr 8 st.data.dmem q 1152 (colF cols)
  low : LowAt st.data.dmem (lf c.m0 1648) (kappaOf z)
  w8 : WordAt st.data.dmem (lf c.m0 8) 8 packW.toNat
  fr : Same (FrB c.m0 bsR) s.data.dmem st.data.dmem
  bls : BlSame bl s.data.dmem st.data.dmem

/-- The instance weights' sum and the elimination. -/
theorem cols_run (hp : Placed Rows.layerCode k) (L : Lib (a.call rt S m0) Sl) (he : LEntry (a.call rt S m0)) (hpc : st.pc = Kraken.label! "calloc") (hret : retOf st.data = Host.addrOf (k + 1417)) (V : ValueCut rt S a d m0 lines P x sp pf pv σc st.data)
    {cs : Nat → Nat → Column} (cs0 : cs 0 = initColumns (toF x.s)) (cstep : ∀ r < 192, ∃ p, pivot (cs r) r = some p ∧ cs (r + 1) = eliminate (swapCols (cs r) r p) r) :
    Eventually (step1 Host.exe) (OutL k st fun st' ↦ ∃ q σ', ColsDone k (a.call rt S m0) lines P.blocks sp pf pv σ' P.packW q (cs 192) x.s st st') st := by
  have hrsp : rspOf st.data = (a.call rt S m0).l + BitVec.ofNat 64 8 := by
    rw [V.rsp]
    show lf (a.call rt S m0).m0 0 - _ = _
    rw [lf_eq]
    show _ + 16#64 - 8#64 = _ + 8#64
    bv_omega
  have H0 : AtCall k (a.call rt S m0) lines P.blocks sp pf pv σc "calloc" 1417 st := ⟨⟨hrsp, V.rbp, V.df, V.saved, V.run⟩, hpc, hret⟩
  refine H0.calloc L hp he (.refl _) (i := 1416) (n := 9216) (by rw [V.args.1, V.args.2]; rfl) (by decide) call1416 (by decide) okrf1417 fun st1 σ1 H1 hne K1 _ B1 _ ↦ ?_
  have F1 := (K1.ke []).same bsR
  generalize hq : reg st1.data .rax = q at H1 hne
  have hmq : (q, 9216) ∈ (q, 9216) :: P.blocks := List.mem_cons_self ..
  have hPb : ∀ b ∈ P.blocks, b ∈ (q, 9216) :: P.blocks := fun _ h ↦ List.mem_cons_of_mem _ h
  have sv := K1.regs
  have hmu : Same (FrB m0 muR) st.data.dmem st1.data.dmem := (K1.ke []).same muR (by decide +kernel)
  have inm : ∀ i < 12, inR muR (muSlots.getD i (0, 0)).1 8 = true ∧ inR muR ((muSlots.getD i (0, 0)).1 + 8) 8 = true ∧ inR muR (muSlots.getD i (0, 0)).2 8 = true := by decide +kernel
  have inl : ∀ i < 4, inR muR (muLast.getD i 0) 8 = true ∧ inR muR (muLast.getD i 0 + 8) 8 = true := by decide +kernel
  refine kappa_run (s := x.s) hp he H1 (by rw [hq]; exact hne) ((sv .r15 rfl).trans V.r15) (fun i hi ↦ (V.mu i hi).congr hmu (inm i hi).1 (inm i hi).2.1 (inm i hi).2.2) (fun i hi ↦ (V.muLow i hi).congr hmu (inl i hi).1 (inl i hi).2)
    ((sv .r13 rfl).trans V.muHigh.1) ((sv .r12 rfl).trans V.muHigh.2.1) (fwSame hmu (by decide +kernel) V.muHigh.2.2.1) (fwSame hmu (by decide +kernel) V.muHigh.2.2.2) (V.point.1.congr F1 (by decide))
    fun st2 H2 K2 rbx r13 k01 w8 rax rcx rdx r15 v0 v1 fx ↦ ?_
  have F2 := K2.same bsR
  have B2 := K2.blk he H1.run hPb fun _ _ _ _ ↦ ⟨id, id⟩
  rw [hq] at rbx
  refine (powers_run hp he hmq (z := toF x.s) 191 0 (by decide) st2 ⟨H2, Ke.start he H2 _ (by simp), rbx, rax, rcx, rdx, r15, v0, v1, fx, fun _ h ↦ absurd h (by omega)⟩).bind fun st3 P3 ↦ ?_
  refine (elim_run hp he hmq cstep P3.at_ P3.rbx (by rw [cs0]; exact P3.arr)).mono fun st4 P4 ↦ .inl ⟨q, σ1, ?_⟩
  have K4 : Ke (a.call rt S m0) [.rbx, .r13] [(0, 16), (11472, 11520)] (fun _ ↦ False) (InRange q 9216) σ1 σ1 st2 st4 := (P3.ke.mono (fun _ h ↦ h) (by simp) (fun _ h ↦ h) fun _ h ↦ h).tt P4.ke
  have F4 := K4.same ((8, 16) :: (1648, 1664) :: bsR)
  exact ⟨P4.at_, P4.rbx, P4.r12, (K4.regs .r13 (by simp)).trans r13, P4.arr, k01.congr F4 (by decide) (by decide), fwSame F4 (by decide) (by rw [show reg st1.data .r14 = P.packW from (sv .r14 rfl).trans V.r14] at w8; exact w8), Same.trans (Same.trans F1 F2) (F4.mono fun _ h ↦ h.sub (by decide)),
    (B1.trans B2).trans (K4.blk he H2.run hPb fun b hb t ht ↦ ⟨id, H2.run.head_off he hb ht⟩)⟩

/-- **The power basis.** -/
theorem basis_run (hp : Placed Rows.layerCode k) (L : Lib (a.call rt S m0) Sl) (he : LEntry (a.call rt S m0)) (hpc : st.pc = Kraken.label! "calloc") (hret : retOf st.data = Host.addrOf (k + 1417)) (V : ValueCut rt S a d m0 lines P x sp pf pv σc st.data) :
    Eventually (step1 Host.exe) (OutL k st fun st' ↦ st'.pc = Host.addrOf (k + 1661) ∧ ∃ Q σ', BasisCut rt S a d m0 lines P Q x sp pf pv σ' st'.data) st := by
  have hs := point_basis V.drive
  obtain ⟨cs, cs0, cstep, cend⟩ := steps_of_some hs
  refine bindR (cols_run hp L he hpc hret V cs0 cstep) fun st4 ⟨q, σ1, C⟩ _ ↦ ?_
  have hPb : ∀ b ∈ P.blocks, b ∈ (q, 9216) :: P.blocks := fun _ h ↦ List.mem_cons_of_mem _ h
  have g := C.at_.got he (f := "malloc") (by decide)
  refine C.at_.go hp he [(gotAddr "malloc", 8)] [1] (fun _ ↦ 0) (Host.addrOf (k + 1602)).toBitVec (known := []) okml ⟨rfl, trivial⟩ ⟨g.1, trivial⟩ (ap_ro (by simp)) trivial ⟨g.2, trivial⟩ trivial ⟨got_al "malloc" (r := 1) (by decide) rfl, trivial⟩ trivial
    ⟨rfl, trivial⟩ ⟨ours0 rfl, trivial⟩ ⟨fun st5 W5 _ ↦ ?_, trivial⟩
  have H5 := W5.call he C.at_ (ours0 rfl) (l := "malloc") (j := 1602) rfl rfl
  refine H5.malloc L hp he W5.reach (i := 1601) (n := 147456) (by rw [W5.reg (r := .rdi) (v := .lit 147456) (by simp [toMl]) rfl]; rfl) (by decide) call1601 (by decide) okrf1602 fun st6 σ6 H6 hne6 K6 _ B6 R6 ↦ ?_
  have K56 := W5.andThen rfl (rs := [.rbx, .r12]) (by simp [toMl, same]) (K6.ke [.rbx, .r12])
  have w1000 : WordAt st6.data.dmem (lf m0 1000) 8 (toF (kappaOf x.s)).c2.toNat := by
    refine fwSame ((K6.ke []).same [(1000, 1008)]) (by decide) ?_
    show WordAt _ (lf (a.call rt S m0).m0 1000) 8 _
    rw [lf_eq]
    exact W5.fw (o := 1016) (v := .reg .r13) (by simp [toMl]) C.r13
  have F6 := K56.same ((8, 16) :: (1648, 1664) :: bsR)
  have B46 := (W5.blocks he C.at_.run (fun _ h ↦ h) fun _ _ _ _ ↦ heap0 rfl).trans B6
  generalize hQ : reg st6.data .rax = Q at H6 hne6
  refine H6.goW hp he [] (fun _ ↦ 0) oktb0 trivial rfl trivial (fun _ _ _ _ h ↦ by cases h) trivial trivial trivial trivial trivial (nn_rax (by rw [hQ]; exact hne6)) ⟨ours0 rfl, trivial⟩ ⟨fun st7 H7 W7 ↦ ?_, trivial⟩
  have K7 := W7.kd (rs := [.rbx, .r12]) (dr := [(0, 16), (112, 120)]) (D := fun _ ↦ False) rfl (by simp [toTb0, same]) (by simp [toTb0]) fun _ h ↦ heap0 rfl h
  have F7 := K7.same ((1000, 1008) :: (8, 16) :: (1648, 1664) :: bsR)
  have hq7 : (q, 9216) ∈ (Q, 147456) :: (q, 9216) :: P.blocks := List.mem_cons_of_mem _ (List.mem_cons_self ..)
  have A7 : Arr 8 st7.data.dmem q 1152 (colF (cs 192)) :=
    Arr.ke (C.arr.agree fun j hj ↦ B46 (q, 9216) (List.mem_cons_self ..) _ (inRange_of_lt _ (by omega))) he H6.run hq7 K7
  refine (tables_run hp L he H7 hq7 (List.mem_cons_self ..) ((K7.regs .r12 (by simp)).trans ((K56.regs .r12 (by simp)).trans C.r12)) ((K7.regs .rbx (by simp)).trans ((K56.regs .rbx (by simp)).trans C.rbx)) A7
    (fun p hp ↦ by obtain rfl := List.mem_singleton.mp hp; exact W7.fw (o := 112) (v := .reg .rax) (by simp [toTb0]) hQ)).bind fun st8 ⟨H8, P8⟩ ↦ ?_
  have F8 := P8.ke.same ((96, 104) :: (1000, 1008) :: (8, 16) :: (1648, 1664) :: bsR)
  have hPb8 : ∀ b ∈ P.blocks, b ∈ (Q, 147456) :: (q, 9216) :: P.blocks := fun _ h ↦ List.mem_cons_of_mem _ (hPb _ h)
  have B78 := P8.ke.blk he H7.run hPb8 fun b hb t ht ↦ ⟨id, H7.run.head_off he (hPb b hb) ht⟩
  -- the columns' block goes back
  have f := H8.got he (f := "free") (by decide)
  have rbx8 : reg st8.data .rbx = q := (P8.ke.regs .rbx (by simp)).trans ((K7.regs .rbx (by simp)).trans ((K56.regs .rbx (by simp)).trans C.rbx))
  refine H8.go hp he [(gotAddr "free", 8)] [1] (fun _ ↦ 0) (Host.addrOf (k + 1661)).toBitVec (known := []) oktbF ⟨rfl, trivial⟩ ⟨f.1, trivial⟩ (ap_ro (by simp)) trivial ⟨f.2, trivial⟩ trivial ⟨got_al "free" (r := 1) (by decide) rfl, trivial⟩ trivial
    ⟨rfl, trivial⟩ ⟨ours0 rfl, trivial⟩ ⟨fun st9 W9 _ ↦ ?_, trivial⟩
  have H9 := W9.call he H8 (ours0 rfl) (l := "free") (j := 1661) rfl rfl
  have hnd : (q, 9216) ∉ (Q, 147456) :: P.blocks := fun h ↦ (List.mem_cons.mp h).elim (fun e ↦ by cases e) fun h ↦ C.at_.run.head_off he h (inRange_of_lt q (show 0 < 9216 by decide)) (inRange_of_lt q (show 0 < 9216 by decide))
  refine H9.free L he W9.reach (b := (q, 9216)) (W9.reg (v := .reg .rbx) (by simp [toTbF]) rbx8) hq7 (bl' := (Q, 147456) :: P.blocks) (.cons_cons _ (.cons _ (.refl _))) hnd fun st10 σ10 H10 K10 B10 _ ↦ ?_
  have F10 := (W9.andThen rfl (rs := []) (by simp) (K10.ke [])).same ((96, 104) :: (1000, 1008) :: (8, 16) :: (1648, 1664) :: bsR)
  have F810 := Same.trans F8 F10
  have hmQ : (Q, 147456) ∈ (Q, 147456) :: P.blocks := List.mem_cons_self ..
  have B9 := W9.blocks he H8.run (bl' := (Q, 147456) :: P.blocks) (fun b hb ↦ (List.mem_cons.mp hb).elim (fun h ↦ h ▸ List.mem_cons_self ..) (hPb8 b)) fun _ _ _ _ ↦ heap0 rfl
  have F : Same (FrB m0 bsR) st.data.dmem st10.data.dmem := Same.trans C.fr (Same.trans (F6.mono fun _ h ↦ h.sub (by decide)) (Same.trans (F7.mono fun _ h ↦ h.sub (by decide)) (F810.mono fun _ h ↦ h.sub (by decide))))
  have B : BlSame P.blocks st.data.dmem st10.data.dmem := C.bls.trans (BlSame.trans (fun b hb ↦ B46 b (hPb b hb)) ((K7.blk he H6.run hPb8 fun _ _ _ _ ↦ ⟨id, id⟩).trans (B78.trans fun b hb ↦ (B9.trans B10) b (List.mem_cons_of_mem _ hb))))
  have G : Same (FrB m0 ((8, 16) :: (1648, 1664) :: bsR)) st4.data.dmem st10.data.dmem := Same.trans F6 (Same.trans (F7.mono fun _ h ↦ h.sub (by decide)) (F810.mono fun _ h ↦ h.sub (by decide)))
  have hE : basisAt x.s = table (cs 192) := by
    show ((List.foldl elimStep (some (initColumns (toF x.s))) (List.range 192)).map table).getD _ = _
    rw [cend]
    rfl
  refine .done _ (.inl ⟨H10.pc, Q, σ10, ?_⟩)
  exact
    { run := H10.run, rbp := H10.rbp, df := H10.df, saved := H10.saved
      words0 := V.words0.congr (F.mono fun _ h ↦ h.sub (by decide)), words1 := V.words1.congr (F.mono fun _ h ↦ h.sub (by decide))
      words2 := Words2.congr V.words2 (F.mono fun _ h ↦ h.sub (by decide)) B.sm
      ground := V.ground, drive := V.drive
      rsp := H10.rsp.trans (lf_eq (a.call rt S m0) 0).symm
      wordsV :=
        { packW := fwSame G (by decide) C.w8
          limit := fwSame F (by decide) V.limit
          point := ⟨V.point.1.congr F (by decide), V.point.2.1.congr F (by decide) (by decide) (by decide), V.point.2.2.congr F (by decide)⟩
          value := V.value.congr F (by decide)
          kappa := ⟨(C.low.congr G (by decide) (by decide)).1, (C.low.congr G (by decide) (by decide)).2, fwSame (Same.trans F7 (F810.mono fun _ h ↦ h.sub (by decide))) (by decide) w1000⟩
          perPack := PerPackAt.congr V.perPack B.sm }
      basisPtr := by
        refine fwSame F810 (by decide) ?_
        show WordAt _ (lf (a.call rt S m0).m0 96) 8 _
        rw [lf_eq]
        exact W7.fw (o := 112) (v := .reg .rax) (by simp [toTb0]) hQ
      tables := ⟨(H10.run.block_reg he hmQ).2.2.1, fun j hj ↦ by
        beta_reduce
        rw [hE, ← Nat.mod_mod_of_dvd j (show 3 ∣ 768 by decide)]
        exact (P8.arr.agree fun t ht ↦ (B9.trans B10) _ hmQ _ (inRange_of_lt _ (by show t < 147456; omega))) j hj⟩
      basis := hs }

end

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip

#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.basis_run
