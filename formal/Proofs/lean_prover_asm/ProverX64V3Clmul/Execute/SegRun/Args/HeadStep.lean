module

public import ProverX64V3Clmul.Execute.SegRun.Args.Loop1

/-!
# `Prediction::args` (x86-64): the steps into and at the loop's head

- `argEdge`: an edge into a cut whose only window is argument `i`'s 48 bytes (region 7, alias
  `argS`): `At2.step7` with the window's facts;
- `rehashed_step`: after `reserve_rehash`, on to argument 0;
- `head_step`: at argument `i`, the power done at `k = 2`, else `F64::pow`'s loop.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Args

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.FieldE
open ProverX64V3Clmul.Execute.PredictionArgs (code)
open ProverAsm.Runtime.HashTable (RawTable)
open ProverAsm.Model.Execute (Cell)

public section

variable {c : Call} [Host] {k : Nat}

/-- **An edge into a cut whose only window is argument `i`'s bytes**, from a leaf with writes in the frame and in heap
windows. -/
theorem argEdgeL (he : Entry c) {A B : Cut2} {mA : List (Nat × Nat)}
    (hrsA : A.rs = baseRs ++ mA) (hrsB : B.rs = baseRs ++ [(26, 48)])
    (hroB : B.ro = baseRo ++ [7]) (hbornB : B.born = []) (hbdB : B.bounds = baseBounds)
    (halB : B.aliases = [(argS, 7, 0)])
    (hdA : A.dirty = [(0, 0, frameSize)]) (hdB : B.dirty = [(0, 0, frameSize)])
    {j j' : Nat} {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st st' : MachineState} (hA : At2 k c.m0 frameSize (Out c) (heap c j) A P g st)
    (hbA : BaseG c g) {S : SState} (hm : Match (A.envAt k g st.data) S st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i)) {σ : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)}
    (hok : edgeOk2 σ A B 7 S lim = true) (hσ : ∀ q ∈ σ, 22 ≤ q.1)
    (hl : ∀ q ∈ lim, q = (0, 0, frameSize) ∨ ∀ b n, (A.envAt k g st.data).regions[q.1]? = some (b, n) →
      q.2.2 ≤ n ∧ ∀ i < n, Heapish c (b + BitVec.ofNat 64 i))
    {i : Nat} (hi : i < c.nArgs) (h22 : gOf σ (A.envAt k g st.data) 22 = c.ha.ptr)
    (h25 : gOf σ (A.envAt k g st.data) 25 = BitVec.ofNat 64 i)
    (h26 : gOf σ (A.envAt k g st.data) 26 = argAddr c i)
    (hP : P' (gOf σ (A.envAt k g st.data)) st'.data) :
    At2 k c.m0 frameSize (Out c) (heap c j') B P' (gOf σ (A.envAt k g st.data)) st' := by
  set g' := gOf σ (A.envAt k g st.data) with hg'
  have hbB : BaseG c g' := hbA.gOf hσ rfl
  obtain ⟨hcl, hf, ho, ht⟩ := argWin he hi
  have hnw := args_noWrap he
  have h48 : 48 * i < 2 ^ 64 := by
    have : argBytes = 48 := rfl; rw [this] at hnw; simp only [Call.nArgs] at hi; omega
  have hk : Kept c.m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hreg : ∀ r, 7 ≤ r → ∀ b n, (B.regions g')[r]? = some (b, n) → r = 7 ∧ b = argAddr c i ∧ n = 48 :=
    fun r hr b n hb => by
      rw [regions_tail hrsB hbB hr] at hb
      rcases Nat.lt_or_ge r 8 with h | h
      · have : r = 7 := by omega
        subst this
        simp only [List.map_cons, List.map_nil, Nat.sub_self, List.getElem?_cons_zero,
          Option.some.injEq, Prod.mk.injEq] at hb
        exact ⟨rfl, hb.1 ▸ h26, hb.2.symm⟩
      · rw [List.getElem?_eq_none (by simp; omega)] at hb
        cases hb
  have hro7 : ∀ r < 7, r ∈ B.ro ↔ r ∈ baseRo := fun r hr => by
    rw [hroB, List.mem_append, List.mem_singleton]
    exact ⟨fun h => h.resolve_right (by omega), .inl⟩
  refine At2.step7 he hrsA hrsB hro7 (fun q hq => List.mem_singleton.mp (hdA ▸ hq)) hdB hA hbA hm hpc
    hok hσ hl (fun r hr b n hb => ?_)
    (fun r r2 hr hr2 hne b n b2 n2 hb hb2 _ => ?_) (fun q hq => ?_) (fun q hq => .inl (hbdB ▸ hq)) hP
  · obtain ⟨rfl, rfl, rfl⟩ := hreg r hr b n hb
    exact ⟨fun q hq => hk _ (hcl.2.1 q hq), hcl.1, by decide,
      Or.inl ⟨hcl, hf, ho, by rw [hroB]; simp, by rw [hbornB]; simp⟩⟩
  · exact absurd ((hreg r hr b n hb).1.trans (hreg r2 hr2 b2 n2 hb2).1.symm) hne
  · rw [halB, List.mem_singleton] at hq
    subst hq
    have hb7 : (B.envAt k g' st'.data).regions[7]? = some (argAddr c i, 48) := by
      show (B.regions g')[7]? = _
      rw [regions_tail hrsB hbB (le_refl _)]
      simp [h26]
    rw [Env.base_eq hb7, show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero]
    exact eval_argS h22 h25 h48

/-- **An edge into a cut whose only window is argument `i`'s bytes**, from a leaf that writes only the frame. -/
theorem argEdge (he : Entry c) {A B : Cut2} {mA : List (Nat × Nat)}
    (hrsA : A.rs = baseRs ++ mA) (hrsB : B.rs = baseRs ++ [(26, 48)])
    (hroB : B.ro = baseRo ++ [7]) (hbornB : B.born = []) (hbdB : B.bounds = baseBounds)
    (halB : B.aliases = [(argS, 7, 0)])
    (hdA : A.dirty = [(0, 0, frameSize)]) (hdB : B.dirty = [(0, 0, frameSize)])
    {j j' : Nat} {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st st' : MachineState} (hA : At2 k c.m0 frameSize (Out c) (heap c j) A P g st)
    (hbA : BaseG c g) {S : SState} (hm : Match (A.envAt k g st.data) S st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i)) {σ : List (Nat × Sym)}
    (hok : edgeOk2 σ A B 7 S [(0, 0, frameSize)] = true) (hσ : ∀ q ∈ σ, 22 ≤ q.1)
    {i : Nat} (hi : i < c.nArgs) (h22 : gOf σ (A.envAt k g st.data) 22 = c.ha.ptr)
    (h25 : gOf σ (A.envAt k g st.data) 25 = BitVec.ofNat 64 i)
    (h26 : gOf σ (A.envAt k g st.data) 26 = argAddr c i)
    (hP : P' (gOf σ (A.envAt k g st.data)) st'.data) :
    At2 k c.m0 frameSize (Out c) (heap c j') B P' (gOf σ (A.envAt k g st.data)) st' :=
  argEdgeL he hrsA hrsB hroB hbornB hbdB halB hdA hdB hA hbA hm hpc hok hσ
    (fun _ hq => .inl (List.mem_singleton.mp hq)) hi h22 h25 h26 hP

/-! ## The steps -/

omit [Host] in
theorem ofNat_toNat_lt {x : Nat} (hx : x < 2 ^ 64) : (BitVec.ofNat 64 x).toNat = x := by
  simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hx

/-- **After `reserve_rehash`**: on to argument 0. -/
theorem rehashed_step (he : Entry c) (hp : Placed code k) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 frameSize (Out c) (heap c 1) rehashed (Pr c) g st) : Goal k c 1 g st := by
  obtain ⟨hok, -⟩ := ok_rehashed
  have hP := hA.p
  have hbg : BaseG c g := BaseG.of (more := []) rfl rfl hA
  obtain ⟨t, σ', htb⟩ := hP.tbl
  refine At2.walk hp hA wRehashed ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  set E := rehashed.envAt k g st.data with hE
  have hm : Match E wRehashed.S0 st'.data := hm
  have hpc : st'.pc = Host.addrOf (k + head.i) := hpc
  have hW := edgeOk2_within hok
  have hkp := gOf_keeps (σ := σStart) (js := [22, 23, 24, 34, 35, 36, 37]) rfl E
  have h22 : gOf σStart E 22 = c.ha.ptr := (hkp 22 (by decide)).trans hP.base.g22
  have h25 : gOf σStart E 25 = BitVec.ofNat 64 0 := rfl
  have h26 : gOf σStart E 26 = argAddr c 0 := by
    show E.vars 22 = _; rw [show E.vars 22 = g 22 from rfl, hP.base.g22]; simp [argAddr]
  have hit : Iter c (gOf σStart E) st'.data 0 t σ' :=
    ⟨hP.base.keep (fun j hj => hkp j (by simp at hj ⊢; omega)) (hm.df.trans hP.base.df), h25,
      hP.pos, Tbl.leaf he (more := []) rfl hA hm hW htb fun j hj => hkp j (by simp at hj ⊢; omega)⟩
  have hB := argEdge (B := head) (j' := 2) he (mA := []) rfl rfl rfl rfl rfl rfl rfl rfl hA hbg hm hpc hok
    (by decide) hP.pos h22 h25 h26 (P' := Ph c) ⟨0, t, σ', hit, h26⟩
  refine .done _ (.inr ⟨2, _, hB, ?_⟩)
  show (c.nArgs - (gOf σStart E 25).toNat) * itW + 6 * phW < (c.nArgs + 1) * itW
  rw [h25, show (BitVec.ofNat 64 0).toNat = 0 from rfl, Nat.sub_zero, Nat.add_mul, Nat.one_mul]
  have : 6 * phW < itW := by rw [itW_eq]; have := phW_big; omega
  omega

/-- **At argument `i`**: the power `1` at `k = 2`, else `F64::pow`'s loop. -/
theorem head_step (he : Entry c) (hp : Placed code k) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 frameSize (Out c) (heap c 2) head (Ph c) g st) : Goal k c 2 g st := by
  obtain ⟨hok1, -, hok2, -⟩ := ok_head
  obtain ⟨i, t, σ', hit, h26⟩ := hA.p
  have hbg : BaseG c g := BaseG.of (more := [(26, 48)]) rfl rfl hA
  have hk2 : 2 ≤ c.kk := he.k2
  have hkk : c.kk < 2 ^ 64 := (reg c.m0 .rdx).isLt
  have h3 : g Reg64.rdx.idx = reg c.m0 .rdx := hA.fixed.regs .rdx
  refine At2.walk hp hA wHead ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  all_goals
    set E := head.envAt k g st.data with hE
    have hk2E : k2S.eval E = BitVec.ofNat 64 (c.kk - 2) := eval_k2 h3 hk2
    have hz : (SBool.cmp .eq .W64 (.bin .and .W64 k2S k2S) (.lit 0)).eval E =
        decide (c.kk - 2 = 0) := by
      simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self,
        hk2E]
      rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj,
        ofNat_toNat_lt (by omega)]
      rfl
  · -- `k = 2`: the power is `1`
    have hm : Match E wHead.S0 st'.data := hm
    have hpc : st'.pc = Host.addrOf (k + cell.i) := hpc
    have hc1 : (SBool.cmp .eq .W64 (.bin .and .W64 k2S k2S) (.lit 0)).eval E = true := hc.1
    have h0 : c.kk - 2 = 0 := by rw [hz] at hc1; simpa using hc1
    have hW := edgeOk2_within hok1
    have hkp := gOf_keeps (σ := σPow1) (js := [22, 23, 24, 25, 26, 34, 35, 36, 37]) rfl E
    have hit' := Iter.leaf he (more := [(26, 48)]) rfl hA hm hW hit
      (g' := gOf σPow1 E) fun j hj => hkp j (by simp at hj ⊢; omega)
    have hB := argEdge (B := cell) (j' := 5) he (mA := [(26, 48)]) rfl rfl rfl rfl rfl rfl rfl rfl hA hbg hm hpc
      hok1 (by decide) hit.lt ((hkp 22 (by decide)).trans hit.base.g22)
      ((hkp 25 (by decide)).trans hit.g25) ((hkp 26 (by decide)).trans h26) (P' := Pc c)
      ⟨i, t, σ', hit', (hkp 26 (by decide)).trans h26, by
        show kOf 1#64 = _; rw [h0, pow_zero]; rfl⟩
    refine .done _ (.inr ⟨5, _, hB, ?_⟩)
    show (c.nArgs - (gOf σPow1 E 25).toNat) * itW + 4 * phW <
      (c.nArgs - (g 25).toNat) * itW + 6 * phW
    rw [hkp 25 (by decide)]
    have := phW_big
    exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right (by decide) (by omega)) _
  · -- `F64::pow`'s loop from `1`, the ratio and `k - 2`
    have hm : Match E wHead.S1 st'.data := hm
    have hpc : st'.pc = Host.addrOf (k + powMul.i) := hpc
    have hc1 : (SBool.cmp .eq .W64 (.bin .and .W64 k2S k2S) (.lit 0)).eval E = false := hc.1
    have h1 : 1 ≤ c.kk - 2 := by rw [hz] at hc1; simp at hc1; omega
    have hW := edgeOk2_within hok2
    have hkp := gOf_keeps (σ := σPow) (js := [22, 23, 24, 25, 26, 34, 35, 36, 37]) rfl E
    have hit' := Iter.leaf he (more := [(26, 48)]) rfl hA hm hW hit
      (g' := gOf σPow E) fun j hj => hkp j (by simp at hj ⊢; omega)
    have h7 : E.base 7 = argAddr c i := by
      have hb7 : E.regions[7]? = some (g 26, 48) := by
        show (head.regions g)[7]? = _
        rw [regions_tail (more := [(26, 48)]) rfl hbg (le_refl _)]; rfl
      rw [Env.base_eq hb7, h26]
    have h31 : gOf σPow E 31 = (ratio c i).lane.toBitVec :=
      load_ratio he (more := [(26, 48)]) rfl rfl hA hbg hit.lt h7
    have h32 : gOf σPow E 32 = BitVec.ofNat 64 (c.kk - 2) := hk2E
    have hB := argEdge (B := powMul) (j' := 3) he (mA := [(26, 48)]) rfl rfl rfl rfl rfl rfl rfl rfl hA hbg hm hpc
      hok2 (by decide) hit.lt ((hkp 22 (by decide)).trans hit.base.g22)
      ((hkp 25 (by decide)).trans hit.g25) ((hkp 26 (by decide)).trans h26) (P' := Pp c)
      ⟨i, t, σ', hit', (hkp 26 (by decide)).trans h26,
        ⟨by rw [h32, ofNat_toNat_lt (by omega)]; exact h1, rfl, by
          rw [h31, h32, ofNat_toNat_lt (by omega), kOf_lane]
          show kOf 1#64 * _ = _; rw [show kOf 1#64 = 1 from rfl, one_mul]⟩⟩
    refine .done _ (.inr ⟨3, _, hB, ?_⟩)
    show (c.nArgs - (gOf σPow E 25).toNat) * itW + 5 * phW + 2 * (gOf σPow E 32).toNat + 2 <
      (c.nArgs - (E.vars 25).toNat) * itW + 6 * phW
    rw [hkp 25 (by decide), h32]
    have := (BitVec.ofNat 64 (c.kk - 2)).isLt
    have := phW_big
    omega

end

end ProverX64V3Clmul.Execute.SegRun.Args
