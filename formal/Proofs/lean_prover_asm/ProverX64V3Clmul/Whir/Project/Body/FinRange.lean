module

public import ProverX64V3Clmul.Whir.Project.Body.FinClaim
import all ProverX64V3Clmul.Whir.Project.Body.FinWalks
import all ProverX64V3Clmul.Whir.Project.Body.FinChecks

/-!
# The closure of `Terms::project`: a claim's range in the finish

`cl_walk`: the code cuts the claim's range to the projection's. An empty one adds nothing; else the places of `gamma`'s entries and of the dots are found, and their number. None of the six panics is reached.
-/

namespace ProverX64V3Clmul.Whir.Project.Body.Fin

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters ProverAsm.Runtime ProverX64V3Clmul.Whir.Project.Walk
open ProverX64V3Clmul.Whir.ChunkWalk
open ProverAsm.Model.Whir.StackOpen (Projection)

/-- The range's ends, and the place of the claim's entries, as the code has them. -/
local macro "LOt" : term => `(Sym.ite (.and (.not (.cmp .ult .W64 (.var 62) (.var 98))) (.not (.cmp .eq .W64 (.var 62) (.var 98)))) (.var 62) (.var 98))
local macro "HIt" : term => `(Sym.ite (.cmp .ult .W64 (.var 63) (.var 99)) (.var 63) (.var 99))
local macro "SHt" : term => `(Sym.bin .shl .W64 (.var 96) (.var 94))
local macro "Mt" : term => `(Sym.bin .sub .W64 HIt LOt)
local macro "M2t" : term => `(Sym.bin .sub .W64 (.bin .sub .W64 HIt (.var 62)) (.bin .sub .W64 LOt (.var 62)))
local macro "MIt" : term => `(Sym.ite (.not (.cmp .ult .W64 (.bin .shr .W64 M2t (.lit 3)) (.bin .shr .W64 Mt (.lit 3)))) (.bin .shr .W64 Mt (.lit 3)) (.bin .shr .W64 M2t (.lit 3)))

public section

variable [Host] {x : Fx} {k kf ka kd : Nat} {y : Project.Lay} {t : Nat} {o : BitVec 64} {b : Pt} {Q : Projection} {p i : Nat} {R : Array E} {g : Nat → BitVec 64} {st : MachineState}

omit [Host] in
theorem v4193 : (rv E4193.S7 .r8 = .bin .add .W64 (.bin .add .W64 (.var 48) (.bin .mul .W64 (.bin .add .W64 SHt (.bin .mul .W64 SHt (.lit 2))) (.lit 8))) (.bin .mul .W64 (.bin .add .W64 LOt (.bin .mul .W64 LOt (.lit 2))) (.lit 8)) ∧
    rv E4193.S7 .r9 = .bin .add .W64 (.var 200) (.bin .mul .W64 (.bin .add .W64 (.bin .sub .W64 LOt (.var 62)) (.bin .mul .W64 (.bin .sub .W64 LOt (.var 62)) (.lit 2))) (.lit 8)) ∧
    rv E4193.S7 .r11 = Mt ∧ rv E4193.S7 .r10 = M2t) ∧ (rv E4193.S8 .r8 = rv E4193.S7 .r8 ∧ rv E4193.S8 .r9 = rv E4193.S7 .r9 ∧ rv E4193.S8 .r11 = rv E4193.S7 .r11 ∧ rv E4193.S8 .r10 = rv E4193.S7 .r10) ∧
    rv E4193.S8 .rbp = MIt ∧ keepsG [93, 94, 195, 196, 201, 95, 200, 96] (f4193 E4193.S7) = true ∧ keepsG [93, 94, 195, 196, 201, 95, 200, 96] f4193b = true := by decide +kernel

omit [Host] in
theorem lo_nv [Kraken.Labels] {E : Env} {a l : Nat} (h62 : (E.vars 62).toNat = l) (h98 : (E.vars 98).toNat = a) : nv E LOt = max a l := by
  unfold nv; split <;> rename_i h <;> rw [nbP_iff] at h <;> simp only [nbP, nv, h62, h98] at h ⊢ <;> rw [Nat.max_def] <;> split <;> omega
omit [Host] in
theorem hi_nv [Kraken.Labels] {E : Env} {a l : Nat} (h63 : (E.vars 63).toNat = l) (h99 : (E.vars 99).toNat = a) : nv E HIt = min a l := by
  unfold nv; split <;> rename_i h <;> rw [nbP_iff] at h <;> simp only [nbP, nv, h63, h99] at h ⊢ <;> rw [Nat.min_def] <;> split <;> omega

set_option hygiene false in
local macro "numc_at " h:ident : tactic => `(tactic| simp only [↓eL, ↓eH, ↓eS, nbP, nv, nb, ok, okB, env_vars, Nat.reduceLeDiff, Nat.reduceSub, Nat.reducePow, ite_true, ite_false, Nat.reduceLT, true_and, and_true,
  false_implies, true_implies, implies_true, forall_const, Nat.not_lt_zero, v62, v63, v64, v49, v51, v53, v93, v96] at $h:ident)
set_option hygiene false in
local macro "numc" : tactic => `(tactic| simp only [↓eL, ↓eH, ↓eS, ↓oL, ↓oH, ↓oS, nbP, nv, nb, ok, okB, env_vars, Nat.reduceLeDiff, Nat.reduceSub, Nat.reducePow, ite_true, ite_false, Nat.reduceLT, true_and, and_true,
  false_implies, true_implies, implies_true, forall_const, Nat.not_lt_zero, v62, v63, v64, v49, v51, v53, v93, v96])

/-- **The claim's range, cut to the projection's.** -/
theorem cl_walk (T : Tk x k kf ka kd y t o) (H : HAt x k c4193 (six y t b) (AtRn y t o b Q p i (rowC y Q p i)) g st) :
    Eventually (x.c.tr (six y t b ++ x.old)) (fun st' ↦ (∃ g', HAt x k c4189 (six y t b) (AtCl y t o b Q p i (rowC y Q p (i + 1))) g' st') ∨
      (nM y Q (clm y p i) / 8 = 0 ∧ ∃ g', HAt x k c4429 (six y t b) (AtDn y t o b Q p i 0) g' st') ∨ ∃ g', HAt x k c4249p (six y t b) (AtEi y t o b Q p i 0) g' st') st := by
  have n := T.nums
  have A := H.p
  have hp := A.cl.hp
  have hi := A.cl.hi
  have S := Sh.of T A.cl.f.pj
  have hc : clm y p i < y.T.ranges.length := S.clm p hp _ (by unfold clm; rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi)
  obtain ⟨ha, hb⟩ := Tk.rngLt T hc
  have V := A.cl.f.gh.nv n
  obtain ⟨nL, hSh⟩ := T.sh
  have v62 := V.v62; have v63 := V.v63; have v64 := V.v64; have v49 := V.v49; have v51 := V.v51; have v53 := V.v53; have v93 := A.cl.kp.v93
  have n1 := n.lohi; have n2 := n.hiB; have n3 := n.gam; have n4 := n.rg; have n5 := n.nT; have n6 := S.gam; have n7 := n.PB
  have hlen : Body.hi y t = lo y t + Body.len y t := by unfold Body.len; omega
  have hB : nB y < 2 ^ 58 := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _ n.P0) n.PB
  have hcB : clm y p i * nB y + nB y ≤ y.T.gamma.size := by rw [n6, ← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hc
  have v96 : (g 96).toNat = clm y p i := by rw [A.v96]; exact ChunkWalk.toNat_ofNat_of (by omega)
  have v98 : (g 98).toNat = (y.T.ranges.getD (clm y p i) (0, 0)).1 := by rw [A.v98]; exact ChunkWalk.toNat_ofNat_of ha
  have v99 : (g 99).toNat = (y.T.ranges.getD (clm y p i) (0, 0)).2 := by rw [A.v99]; exact ChunkWalk.toNat_ofNat_of hb
  have dL : cLo y Q (clm y p i) = max (y.T.ranges.getD (clm y p i) (0, 0)).1 (lo y t) := by unfold cLo; rw [S.start]
  have dH : cHi y Q (clm y p i) = min (y.T.ranges.getD (clm y p i) (0, 0)).2 (Body.hi y t) := by unfold cHi; rw [S.start, S.len, hlen]
  have oL : ok (c4193.envAt k g st.data) LOt = True := eq_true (by num_simp; omega)
  have oH : ok (c4193.envAt k g st.data) HIt = True := eq_true (by num_simp; omega)
  have eL : nv (c4193.envAt k g st.data) LOt = cLo y Q (clm y p i) := by
    rw [dL]; exact lo_nv v62 v98
  have eH : nv (c4193.envAt k g st.data) HIt = cHi y Q (clm y p i) := by
    rw [dH]; exact hi_nv v63 v99
  have vS : (SHt).eval (c4193.envAt k g st.data) = BitVec.ofNat 64 (clm y p i * nB y) := by
    show BinOp.apply .shl .W64 (g 96) (g 94) = _
    have h10 : 2 ^ (y.T.laneVars - 10) = nB y := by show _ = 2 ^ (y.T.laneVars - y.T.lowVars); rw [hSh.low]
    rw [A.cl.kp.v94, shl64 _ (by have := n.lv; omega), A.v96, Kernels.nshl, h10]
  have eS : nv (c4193.envAt k g st.data) SHt = clm y p i * nB y := by
    have : nv (c4193.envAt k g st.data) SHt = ((SHt).eval (c4193.envAt k g st.data)).toNat := by unfold nv; rfl
    rw [this, vS]; exact ChunkWalk.toNat_ofNat_of (by omega)
  have oS : ok (c4193.envAt k g st.data) SHt = True := eq_true (by unfold ok; unfold nv; rfl)
  generalize hL : cLo y Q (clm y p i) = LL at *
  generalize hH : cHi y Q (clm y p i) = HH at *
  have hord : ∀ v, (SBool.or (.cmp .ult .W64 HIt LOt) (.cmp .eq .W64 HIt LOt)).eval (c4193.envAt k g st.data) = v → (v = true ↔ HH ≤ LL) := fun v h ↦ by
    have hok : okB (c4193.envAt k g st.data) (.or (.cmp .ult .W64 HIt LOt) (.cmp .eq .W64 HIt LOt)) := by numc; omega
    cases v with
    | true => have c := condT h hok; numc_at c; exact ⟨fun _ ↦ by omega, fun _ ↦ rfl⟩
    | false => have c := condF h hok; numc_at c; exact ⟨fun h ↦ (by cases h), fun _ ↦ absurd ‹_› (by omega)⟩
  have hs := claimStep_eq (y := y) (Q := Q) (p := p) (c := clm y p i) (rowC y Q p i) (by rw [Nat.succ_mul]; exact hcB) (by rw [S.start, S.len]; show _ ≤ nB y; omega)
    (by rw [S.qs, S.len]; exact Nat.mul_le_mul_right _ hp)
  rw [hL, hH, ← show rowC y Q p (i + 1) = claimStep y Q p (rowC y Q p i) (clm y p i) from rowC_succ hi] at hs
  have hM : nM y Q (clm y p i) = HH - LL := by unfold nM; rw [hL, hH]
  have hz : ∀ j, j < 6 → (Sym.lit 0).eval (c4193.envAt k g st.data) = acW (cF y Q (clm y p i)) (cG y Q p (clm y p i)) 0 j := fun j hj ↦ (acW_zero _ _ hj).symm
  have places : LL < HH → (rv E4193.S7 .r8).eval (c4193.envAt k g st.data) = y.gp + BitVec.ofNat 64 (24 * gA y Q (clm y p i)) ∧
      (rv E4193.S7 .r9).eval (c4193.envAt k g st.data) = b.q + BitVec.ofNat 64 (24 * qA y t Q p (clm y p i)) ∧
      ((rv E4193.S7 .r11).eval (c4193.envAt k g st.data)).toNat = nM y Q (clm y p i) ∧ ((rv E4193.S7 .r10).eval (c4193.envAt k g st.data)).toNat = nM y Q (clm y p i) := fun h ↦ by
    have g48 : (g 48) = y.gp := A.cl.f.gh 48 (by decide) (by decide)
    obtain ⟨e1, e2, e3, e4⟩ := v4193.1
    rw [e1, e2, e3, e4, hM]
    unfold gA qA
    rw [hL]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [nv_eval _ (by numc), ← g48]; numc
      adr
    · show BinOp.apply .add .W64 (g 200) (Sym.eval _ (.bin .mul .W64 _ _)) = _
      rw [add64, nv_eval _ (by numc; omega), A.cl.v200]; numc
      rw [shift_add]; congr 2; omega
    · rw [nv_eval _ (by numc; omega)]; numc
      rw [BitVec.toNat_ofNat]; omega
    · rw [nv_eval _ (by numc; omega)]; numc
      rw [BitVec.toNat_ofNat]; omega
  have hMI : LL < HH → ok (c4193.envAt k g st.data) MIt ∧ nv (c4193.envAt k g st.data) MIt = (HH - LL) / 8 := fun h ↦ by
    have a1 : nv (c4193.envAt k g st.data) (.bin .shr .W64 Mt (.lit 3)) = (HH - LL) / 8 := by numc
    have a2 : nv (c4193.envAt k g st.data) (.bin .shr .W64 M2t (.lit 3)) = (HH - LL) / 8 := by numc; congr 1; omega
    exact ⟨by numc; omega, nv_same a1 a2⟩
  refine H.walk T.ok T.pc E4193 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun st' hl ↦ ?_, fun st' hl ↦ ?_, fun st' hl ↦ ?_, fun st' hl ↦ ?_, fun st' hl ↦ ?_, fun st' hl ↦ ?_, fun st' hl ↦ ?_, fun st' hl ↦ ?_, fun st' hl ↦ ?_, fun st' hl ↦ ?_, trivial⟩
  · have c := condT hl.2.1.1 (by numc; omega)
    numc_at c; omega
  · have c := (hord _ hl.2.1.1).1 rfl
    rw [ite_eq_right (by omega)] at hs
    refine .done _ (.inl ⟨_, H.to T.ok (gd0 T (L.cut_shape _ _ _ _ _ _ _ _ _) rfl fun _ _ h ↦ h.f.gh) T.F hl g4193n fun _ hs' ↦ A.cl.to (fun _ _ ↦ rfl) ?_⟩)
    rw [hs]; exact A.cl.f.calm (fun _ _ _ ↦ rfl) hs'
  · have c := condT hl.2.1.1 (by numc; omega)
    numc_at c; omega
  · have c := condT hl.2.1.1 (by numc; omega)
    numc_at c; omega
  · have c := condT hl.2.1.1 (by numc; omega)
    numc_at c; omega
  · have h := mt (hord _ hl.2.1.2.2.2.2.1).2 (by decide)
    have c := condT hl.2.1.1 (by numc; omega)
    numc_at c; omega
  · have h := mt (hord _ hl.2.1.2.2.2.2.2.1).2 (by decide)
    have c := condT hl.2.1.1 (by numc; omega)
    numc_at c; omega
  · have c := condT hl.2.1.1 (by numc; omega)
    numc_at c; omega
  · have h : LL < HH := Nat.lt_of_not_le (mt (hord _ hl.2.1.2.2.2.2.2.2.2.1).2 (by decide))
    obtain ⟨m1, m2⟩ := hMI h
    have c := zero_of (condT hl.2.1.2.1 (ok_zero m1 m2 (by omega))) m2
    obtain ⟨p1, p2, p3, p4⟩ := places h
    have k4 := v4193.2.2.2.1
    refine .done _ (.inr (.inl ⟨by rw [hM]; exact c, _, H.to T.ok (gd0 T (L.cut_shape _ _ _ _ _ _ _ _ _) rfl fun _ _ h ↦ h.cl.f.gh) T.F hl g4193z fun _ hs' ↦
      ⟨A.cl.to (fun j hj ↦ keepsG_out k4 (.inr (by revert hj; simp; omega))) (A.cl.f.calm (keep_lo k4) hs'), by rw [keepsG_out k4 (.inr (by simp))]; exact A.v96, by rw [hL, hH]; exact h, p1, p2, p3, p4, fun j hj ↦ ?_⟩⟩))
    interval_cases j <;> exact hz _ (by decide)
  · have h : LL < HH := Nat.lt_of_not_le (mt (hord _ hl.2.1.2.2.2.2.2.2.1).2 (by decide))
    obtain ⟨m1, m2⟩ := hMI h
    have c := mt (zero_iff m2).2 (condF hl.2.1.1 (ok_zero m1 m2 (by omega)))
    obtain ⟨p1, p2, p3, p4⟩ := places h
    obtain ⟨⟨r1, r2, r3, r4⟩, r5, -, k4⟩ := v4193.2
    refine .done _ (.inr (.inr ⟨_, H.to T.ok (gd0 T (L.cut_shape _ _ _ _ _ _ _ _ _) rfl fun _ _ h ↦ h.dn.cl.f.gh) T.F hl g4193b fun _ hs' ↦
      ⟨⟨A.cl.to (fun j hj ↦ keepsG_out k4 (.inr (by revert hj; simp; omega))) (A.cl.f.calm (keep_lo k4) hs'), by rw [keepsG_out k4 (.inr (by simp))]; exact A.v96, by rw [hL, hH]; exact h,
        (congrArg (Sym.eval _) r1).trans p1, (congrArg (Sym.eval _) r2).trans p2, (congrArg (fun s ↦ (Sym.eval _ s).toNat) r3).trans p3, (congrArg (fun s ↦ (Sym.eval _ s).toNat) r4).trans p4, fun j hj ↦ ?_⟩,
        by rw [hM]; omega, rfl, ?_⟩⟩))
    · interval_cases j <;> exact hz _ (by decide)
    · show (Sym.eval _ (rv E4193.S8 .rbp)).toNat = _
      rw [r5, nv_eval _ m1, m2, hM, BitVec.toNat_ofNat]; omega

end

end ProverX64V3Clmul.Whir.Project.Body.Fin
