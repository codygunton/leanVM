module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.FieldDiv
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.FieldPoly
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.PolyCall
import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.FoldEq
import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.ZeroAdd
import ProverAsm.Heavy

/-!
# `prove_layer` makes the field (x86-64)

`field_run`: from the tables of `to_poly` (`BasisCut`, `1661`) to the `PowerField` at `1552(%rsp)` (`FieldCut`, `2036`), or a refused allocation inside `PolyEval::new`.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.FieldE (F192 mul)
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions psSize)
open ProverAsm.Model.KeccakGkr.Stage (LayerState)
open ProverAsm.Model.KeccakGkr.Callees (toF basisAt fieldOf toPolyWords)
open ProverAsm.Model.KeccakGkr.Clmul
open ProverAsm.Model.KeccakGkr.Power
open ProverX64V3Clmul.DispKit hiding eq_add_of_inRange inRange_of_lt
open ProverX64V3Clmul.KeccakGkr.ProverProveLayer
open ProverX64V3Clmul.KeccakGkr.Prove (eq_add_of_inRange inRange_of_lt)
open ProverX64V3Clmul.Field.Powers (powersFrame)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover LeanVM.Prover.KeccakGkr
open ProverX64V3Clmul.KeccakGkr.Rows (LayerArgs lf)

set_option Elab.async false

public section

/-- The powers of the loops are the field's. -/
theorem toF_pow (s : E) (n : Nat) : toF (s ^ n) = pw (toF s) n := by
  have h : ∀ n, (pw (toF s) n).toE = s ^ n := fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih => rw [pw, ProverAsm.FieldE.toE_mul, ih, pow_succ]; rfl
  rw [← h n]
  rfl

theorem call2020 : (2020, some PolyEvalNew.entryLabel) ∈ callsIn Rows.layerCode 0 Rows.layerCode.length := by decide +kernel

section
variable [Host] {k S Si : Nat} {rt : Runtime} {a : LayerArgs} {d : Nat} {m0 : MachineData} {lines : Nat → BitVec 64 × Nat} {P : Ptrs1} {x : LayerState} {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σc : RtState} {st : MachineState} {Q : BitVec 64}

/-- The modulus. -/
@[expose] def modOf (s : E) : Nat := modulusNat (toPolyWords (basisAt s) (s ^ 192))

omit [Host] in
theorem modOf_word (s : E) : (∀ j < 3, wOf (modOf s) j = PowerBasis.toPoly (basisAt s) (pw (toF s) 192) j) ∧ ∀ j, 3 ≤ j → wOf (modOf s) j = 0 := by
  have h := wOf_mod (m := toPolyWords (basisAt s) (s ^ 192)) fun k _ ↦ (PowerBasis.toPoly (basisAt s) (toF (s ^ 192)) k).isLt
  refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
  · rw [modOf, h j, ite_eq_left hj, ← toF_pow]
    exact BitVec.ofNat_toNat ..
  · rw [modOf, h j, ite_eq_right (by omega)]

/-- The numbers of the field are made (`2016`), after a run from `s`. -/
structure DivDone (k : Nat) (c : LCall) (lines : Nat → BitVec 64 × Nat) (bl : List Region) (sp' : Sponge) (pf' : List UInt8) (pv : VecHdr) (σc : RtState) (x15 x13 : BitVec 64) (z : E) (s st : MachineState) : Prop where
  at_ : AtL k c lines bl sp' pf' pv σc 2016 st
  ke : Ke c [] [(0, 16), (5328, 5352), (11472, 11528)] (fun _ ↦ False) (fun _ ↦ False) σc σc s st
  r15 : reg st.data .r15 = x15
  r13 : reg st.data .r13 = x13
  r14 : reg st.data .r14 = wOf (modOf z) 0
  r12 : reg st.data .r12 = wOf (modOf z) 1
  rbx : reg st.data .rbx = wOf (modOf z) 2
  quo : Arr 8 st.data.dmem (c.l + BitVec.ofNat 64 5328) 3 fun n ↦ (fieldOf (basisAt z) z).barrett n

/-- The modulus and Barrett's constant. -/
theorem nums_run (hp : Placed Rows.layerCode k) (he : LEntry (a.call rt S m0)) (hpc : st.pc = Host.addrOf (k + 1661)) (B : BasisCut rt S a d m0 lines P Q x sp pf pv σc st.data) :
    Eventually (step1 Host.exe) (DivDone k (a.call rt S m0) lines ((Q, 147456) :: P.blocks) sp pf pv σc a.pb.1 1600#64 x.s st) st := by
  have H0 : AtL k (a.call rt S m0) lines ((Q, 147456) :: P.blocks) sp pf pv σc 1661 st := ⟨⟨B.rsp.trans (lf_eq (a.call rt S m0) 0), B.rbp, B.df, B.saved, B.run⟩, hpc⟩
  have hmQ : (Q, 147456) ∈ (Q, 147456) :: P.blocks := List.mem_cons_self ..
  refine (sq_run hp he H0 B.wordsV.point.1).bind fun st1 S1 ↦ ?_
  have F1 := S1.ke.same ((96, 104) :: commonR)
  have B1 := S1.ke.blk he H0.run (fun _ h ↦ h) fun _ _ _ _ ↦ ⟨id, id⟩
  have fw1 : ∀ {o : Nat} {y : BitVec 64}, inR ((96, 104) :: commonR) o 8 = true → FW m0 st.data o y.toNat → WordAt st1.data.dmem ((a.call rt S m0).l + BitVec.ofNat 64 (o + 16)) 8 y.toNat := fun {o y} h w ↦ by
    have := fwSame F1 h w
    rw [← lf_eq (a.call rt S m0)]; exact this
  have ht : Layer.RoundAdd.WordsAt st1.data.dmem Q (3 * 256 * 24) fun n ↦ (basisAt x.s (n / 768) (n % 768 / 3) (n % 3)).toNat :=
    ⟨B.tables.1, fun j hj ↦ Arr.agree (w := 8) (n := 18432) B.tables.2 (fun t ht ↦ B1 _ hmQ _ (inRange_of_lt _ (by show t < 147456; omega))) j hj⟩
  refine (poly_run hp he S1.at_ hmQ S1.rbx S1.rcx S1.rax (fw1 (o := 96) (by decide) B.basisPtr) ht (fw1 (o := 560) (y := a.pb.1) (by decide) B.words1.point) (fw1 (o := 320) (y := 1600#64) (by decide) B.words0.nWeights)).bind
    fun st2 ⟨H2, K2, r15, r13, rcx, rax, ⟨r14, r12, rbx⟩, v0, rem, quo⟩ ↦ ?_
  obtain ⟨hM, hM3⟩ := modOf_word x.s
  rw [← hM 0 (by decide)] at r14 v0
  rw [← hM 1 (by decide)] at r12 v0
  rw [← hM 2 (by decide)] at rbx
  have w6 : ∀ n < 7, (wOf (2 ^ 384) n).toNat = if n = 6 then 1 else 0 := by decide +kernel
  refine (div_run hp he hM3 192 (by decide) (2 ^ 384, 0) st2 ⟨H2, Ke.start he H2 _ (by simp), rcx, rax, r14, r12, rbx, v0, fun n hn ↦ ?_, fun n hn ↦ ?_⟩).mono fun st3 D ↦
    ⟨D.at_, (S1.ke.mono (fun _ h ↦ h) (by simp) (fun _ h ↦ h) fun _ h ↦ h).tt (K2.tt (D.ke.mono (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ h) (fun _ h ↦ h) fun _ h ↦ h)), (D.ke.regs .r15 (by simp)).trans r15, (D.ke.regs .r13 (by simp)).trans r13, D.r14, D.r12, D.rbx, fun n hn ↦ ?_⟩
  · dsimp only
    rw [w6 n hn]; exact rem n hn
  · have : (wOf 0 n).toNat = 0 := by rw [wOf, Nat.zero_shiftRight]; rfl
    dsimp only
    rw [this]; exact quo n hn
  · have := D.quo n hn
    dsimp only at this ⊢
    rw [fieldOf, barrett_wOf]; exact this

/-- **The field is made.** -/
theorem field_run (hp : Placed Rows.layerCode k) (he : LEntry (a.call rt S m0)) (hev : PolyEvalAt rt Si) (hSi : Fits (a.call rt S m0) (Si + PolyEval.frameBytes + powersFrame)) (hpc : st.pc = Host.addrOf (k + 1661))
    (B : BasisCut rt S a d m0 lines P Q x sp pf pv σc st.data) :
    Eventually (step1 Host.exe) (OutL k st fun st' ↦ st'.pc = Host.addrOf (k + 2036) ∧ ∃ e σ', FieldCut rt S a d m0 lines P Q e x sp pf pv σ' st'.data) st := by
  refine (eventually_reaches (nums_run hp he hpc B)).bind fun st1 ⟨D, R1⟩ ↦ ?_
  have H0 := B.run
  refine D.at_.go hp he [] [] (fun _ ↦ 0) (Host.addrOf (k + 2021)).toBitVec (known := []) okpe trivial trivial (fun _ _ _ _ h ↦ by cases h) trivial trivial trivial trivial trivial ⟨rfl, trivial⟩ ⟨ours0 rfl, trivial⟩ ⟨fun st2 W2 _ ↦ ?_, trivial⟩
  have H2 := W2.call he D.at_ (ours0 rfl) (l := PolyEvalNew.entryLabel) (j := 2021) rfl rfl
  have F1 := D.ke.same ((96, 104) :: wordsVR ++ commonR)
  have F2 := LSt.sameFr (c := a.call rt S m0) (R := [(3008, 3032)]) rfl W2.lst (by decide)
  have B12 := (D.ke.blk he H0 (fun _ h ↦ h) fun _ _ _ _ ↦ ⟨id, id⟩).trans (W2.blocks he D.at_.run (fun _ h ↦ h) fun _ _ _ _ ↦ heap0 rfl)
  have hx : ElemAt st2.data.dmem ((a.call rt S m0).l + BitVec.ofNat 64 3024) x.s := by
    have := (B.wordsV.point.2.2.congr F1 (by decide)).congr F2 (by decide)
    rw [← lf_eq (a.call rt S m0) 3008]; exact this
  refine H2.run.polyEval hev hSi he H2.rsp H2.df H2.pc (o := 49872) (p := 3024) (W2.reg (v := .ptr 0 49872) (by simp [toPe]) rfl) (W2.reg (v := .ptr 0 3024) (by simp [toPe]) rfl) (W2.reg (v := .lit 24) (by simp [toPe]) rfl) (by decide) (by decide) (by decide) hx
    (fun st' h1 h2 ↦ .inr (.inl (stop_sub (mem_subs call2020 (by decide +kernel)) (R1.trans W2.reach) H2.pc h2 h1))) fun st3 σ3 e pc3 sv3 R3 L3 c0 c1 c2 hE ↦ ?_
  have H3 := H2.back he pc3 sv3 L3 (fun _ h ↦ (h.elim id id).elim) R3
  have K3 : Kp (a.call rt S m0) σc [(0, 16), (49872, 49896)] (fun _ ↦ False) (fun _ ↦ False) σ3 st2 st3 := ⟨sv3, L3⟩
  have B3 := K3.bl he H2.run (fun _ h ↦ h) fun _ _ _ _ ↦ ⟨id, id⟩
  have K23 := W2.andThen rfl (rs := [.rbx, .r12, .r13, .r14, .r15]) (by simp [toPe, same]) (K3.ke [.rbx, .r12, .r13, .r14, .r15])
  have F13 := Same.trans F1 (K23.same ((96, 104) :: wordsVR ++ commonR))
  -- the copies to the field's place
  have ld : ∀ {o : Nat} {y : BitVec 64}, WordAt st3.data.dmem ((a.call rt S m0).l + BitVec.ofNat 64 o) 8 y.toNat → (lS o).eval (VEnv st3.data (a.call rt S m0).dc [] [] fun _ ↦ 0) = y := fun {o y} h ↦ load_ap (b := (a.call rt S m0).l) (sz := 74480) rfl h
  have q3 := D.quo.fr K23.lst (by decide) (by decide)
  have hv : ∀ n < 3, (fieldOf (basisAt x.s) x.s).barrett n < 2 ^ 64 := fun n _ ↦ Nat.mod_lt _ (by decide)
  have qb : ∀ n < 3, (lS (5328 + 8 * n)).eval (VEnv st3.data (a.call rt S m0).dc [] [] fun _ ↦ 0) = BitVec.ofNat 64 ((fieldOf (basisAt x.s) x.s).barrett n) := fun n hn ↦ ld (by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hv n hn), ← Prove.add_add_ofNat]; exact q3 n hn)
  have bp : (lS 112).eval (VEnv st3.data (a.call rt S m0).dc [] [] fun _ ↦ 0) = Q := ld (by
    rw [← lf_eq (a.call rt S m0) 96]; exact fwSame F13 (by decide) B.basisPtr)
  refine H3.goW hp he [] (fun _ ↦ 0) (known := []) okfld trivial rfl trivial (fun _ _ _ _ h ↦ by cases h) trivial trivial trivial trivial ⟨frAl_ok he, trivial⟩ trivial ⟨ours0 rfl, trivial⟩ ⟨fun st4 H4 W4 ↦ .done _ (.inl ⟨H4.pc, e, σ3, ?_⟩), trivial⟩
  have K4 := W4.kd (rs := []) (dr := [(0, 16), (1568, 1664)]) (D := fun _ ↦ False) rfl (by simp) (by simp [toField]) fun _ h ↦ heap0 rfl h
  have F4 := K4.same (wordsVR ++ commonR)
  have B4 := K4.blk he H3.run (bl' := (e, 147456) :: (Q, 147456) :: P.blocks) (fun _ h ↦ h) fun _ _ _ _ ↦ ⟨id, id⟩
  have F : Same (FrB m0 (wordsVR ++ commonR)) st.data.dmem st4.data.dmem := Same.trans (F13.mono fun _ h ↦ h.sub (by decide)) F4
  have Bl : BlSame ((Q, 147456) :: P.blocks) st.data.dmem st4.data.dmem := (B12.trans B3).trans fun b hb ↦ B4 b (List.mem_cons_of_mem _ hb)
  have Bp : BlSame P.blocks st.data.dmem st4.data.dmem := fun b hb ↦ Bl b (List.mem_cons_of_mem _ hb)
  have w : ∀ {o : Nat} {v : Sym} {y : BitVec 64}, (0, o + 16, v) ∈ toField.words → v.eval (VEnv st3.data (a.call rt S m0).dc [] [] fun _ ↦ 0) = y → WordAt st4.data.dmem (lf m0 o) 8 y.toNat := fun {o v y} h hy ↦ by
    show WordAt _ (lf (a.call rt S m0).m0 o) 8 _
    rw [lf_eq]; exact W4.fw h hy
  have rg : ∀ r ∈ [Reg64.rbx, .r12, .r13, .r14, .r15], reg st3.data r = reg st1.data r := fun r h ↦ K23.regs r h
  have mw : ∀ j < 3, (wOf (modOf x.s) j).toNat = (fieldOf (basisAt x.s) x.s).modulus j := fun j hj ↦ by rw [(modOf_word x.s).1 j hj, ← toF_pow]; rfl
  exact
    { toCommon := Common.next B.toCommon H4.run H4.rbp H4.df H4.saved (F.mono fun _ h ↦ h.sub (by decide)) Bp.sm B.ground B.drive
      rsp := H4.rsp.trans (lf_eq (a.call rt S m0) 0).symm
      r13 := W4.sam ((rg .r13 (by simp)).trans D.r13) (by simp [toField, same])
      r15 := W4.sam ((rg .r15 (by simp)).trans D.r15) (by simp [toField, same])
      wordsV := B.wordsV.congr (F.mono fun _ h ↦ h.sub (by decide)) Bp.sm
      field :=
        { field := by
            refine ⟨?_, ?_, ⟨?_, fun j hj ↦ ?_⟩, ?_, ⟨(H4.run.block_reg he (b := (Q, 147456)) (List.mem_cons_of_mem _ (List.mem_cons_self ..))).2.2.1, fun j hj ↦ ?_⟩, fun j hj ↦ ?_, hv 2 (by decide)⟩
            · rw [show lf m0 1552 + 8#64 = lf m0 1560 from lf_add m0 1552 8]
              exact Round.usize_word (w (v := lS 112) (by simp [toField]) bp)
            · rw [show lf m0 1552 + 16#64 = lf m0 1568 from lf_add m0 1552 16]
              exact Round.usize_word (w (o := 1568) (v := .lit 24) (by simp [toField]) rfl)
            · rw [show lf m0 1552 + 48#64 = lf m0 1600 from lf_add m0 1552 48, show lf m0 1600 = (a.call rt S m0).l + BitVec.ofNat 64 1616 from lf_eq (a.call rt S m0) 1600]
              exact fr_nw he (by decide)
            · rw [show lf m0 1552 + 48#64 = lf m0 1600 from lf_add m0 1552 48, lf_add, ← mw j hj]
              interval_cases j
              · exact w (o := 1600) (v := .reg .r14) (by simp [toField]) ((rg .r14 (by simp)).trans D.r14)
              · exact w (o := 1608) (v := .reg .r12) (by simp [toField]) ((rg .r12 (by simp)).trans D.r12)
              · exact w (o := 1616) (v := .reg .rbx) (by simp [toField]) ((rg .rbx (by simp)).trans D.rbx)
            · rw [show lf m0 1552 + 88#64 = lf m0 1640 from lf_add m0 1552 88]
              have := w (o := 1640) (v := lS 5344) (by simp [toField]) (qb 2 (by decide))
              rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hv 2 (by decide))] at this
            · exact (Arr.agree (w := 8) (n := 18432) B.tables.2 (fun t ht ↦ Bl _ (List.mem_cons_self ..) _ (inRange_of_lt _ (by show t < 147456; omega)))) j hj
            · rw [← mw j hj]; exact BitVec.isLt _
          cap := w (o := 1552) (v := .lit 24) (by simp [toField]) rfl
          toField := ⟨w (o := 1576) (v := lS 49872) (by simp [toField]) (ld (y := 24#64) c0), w (o := 1584) (v := lS 49880) (by simp [toField]) (ld c1), w (o := 1592) (v := lS 49888) (by simp [toField]) (ld (y := 24#64) c2),
            elemsSame (B4.sm) hE fun i hi ↦ ⟨(e, 147456), List.mem_cons_self .., inRange_of_lt _ (by show i < 147456; omega)⟩⟩
          basis := B.basis } }

end

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip

#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.field_run
