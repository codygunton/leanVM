module

public import ProverX64V3Clmul.Whir.BasisTerms.RingSeg
public import ProverX64V3Clmul.Whir.BasisTerms.RingLook

/-!
# `Terms::lift`'s blocks: the products of a block of `64`

- `bk_next`: the numbers of a block of `64` elements of a segment: it has `32` or `64`.
- `Q4`, `M4`: four products at a time, those before in the rows' array. `g4_g5`: four products reduced. `g5_next`: their store. `prods`: all of them.
-/

namespace ProverX64V3Clmul.Whir.BasisTerms

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters ProverAsm.Runtime ProverX64V3Clmul.Whir.Chunks ProverX64V3Clmul.Whir.ChunkWalk
  ProverX64V3Clmul.Whir.Kernels
open ProverX64V3Clmul.Whir.BasisTermsClosure02 (code)
open ProverAsm.Statement.Whir (EsAt)
open ProverAsm.Field.Lanes (red)

@[expose] public section

/-- The place of element `x` of block `b` of the segment, in the low factor. -/
def loP (A : BasisTermsAt) (D : Dat) (h i d b x : Nat) : BitVec 64 := A.lp i + BitVec.ofNat 64 (24 * (segCol (rg D i) h d + 64 * b + x))

/-- **A block of `64`** of the segment. -/
def Qbk (A : BasisTermsAt) (D : Dat) (h i d b : Nat) (g : Nat → BitVec 64) : Prop := Qs A D h i d b lM g ∧ 64 * b < segL (rg D i)

/-- **The four products `t`** of the block. -/
def Q4 (A : BasisTermsAt) (D : Dat) (m : MachineData) (h i d b t : Nat) (g : Nat → BitVec 64) : Prop :=
  Qbk A D h i d b g ∧ 4 * t < segN (rg D i) b ∧ g 107 = loP A D h i d b (4 * t) ∧ g 108 = BitVec.ofNat 64 (96 * t) ∧ g 111 = lc m (1968 + 96 * t)
def Q5 (A : BasisTermsAt) (D : Dat) (m : MachineData) (h i d b t : Nat) (g : Nat → BitVec 64) : Prop :=
  Q4 A D m h i d b t g ∧ ∀ e < 4, ∀ l < 3, g (200 + 3 * e + l) = limb (prodE (rg D i) h d b (4 * t + e)) l

/-- The words of the products. -/
def prodW (D : Dat) (h i d b : Nat) (x l : Nat) : BitVec 64 := limb (prodE (rg D i) h d b x) l

/-- **The first `n` products** are in the rows' array. -/
def M4 (m : MachineData) (D : Dat) (h i d b n : Nat) (_ : Nat → BitVec 64) (d' : DataMem) : Prop := Arr m d' 1968 3 0 n (prodW D h i d b)

abbrev T4 (t : Nat) : List Part := [(42, 1448, 0), (111, 96, 1968 + 96 * t)]

end

public section

variable [Host] {tr : MachineState → (MachineState → Prop) → Prop} {rt : Runtime} {k : Nat} {A : BasisTermsAt} {D : Dat} {nB : Nat} {N : New} {c : Claim}
  {m : MachineData} {S h i d b t a e n : Nat} {dT : DataMem} {B : Cut2} {Q : (Nat → BitVec 64) → Prop} {M : (Nat → BitVec 64) → DataMem → Prop} {g : Nat → BitVec 64}
  {st st' : MachineState}

omit [Host] in
/-- The low factor in memory. -/
theorem lo_at [Kraken.Labels] {d' : DataMem} (hs : (jobN A D nB N).Src d') (hi : i < D.rings.length) : EsAt d' (A.lp i) (rg D i).lo := by
  obtain ⟨h1, h2⟩ := hs.2.1 _ (mem_rblk (A := A) hi (List.mem_cons_self ..))
  have hl : ((rg D i).lo.flatMap E.toBytes).length = 24 * (rg D i).lo.length := by simp [List.length_flatMap, length_eBytes, Nat.mul_comm]
  simp only [hl] at h1
  exact ⟨h1, h2⟩

theorem rx_lo (R : Rn tr rt k A D nB N c m S) (hh : h < c.stop) (hs : Seg D h i d) (hb : 64 * b + 4 * t + 4 ≤ segL (rg D i)) (hg : g 107 = loP A D h i d b (4 * t)) :
    ∀ p ∈ [(107, 96)], RdReg (Xc A D nB N c m S) (g p.1) p.2 := fun p hp ↦ by
  obtain rfl := List.mem_singleton.mp hp
  have hc := (seg_nums R hh hs).col
  simp only [hg]
  have hl : ((rg D i).lo.flatMap E.toBytes).length = 24 * (rg D i).lo.length := by simp [List.length_flatMap, length_eBytes, Nat.mul_comm]
  exact blk_reg R.h (mem_rblk hs.ix (List.mem_cons_self ..)) (by rw [hl]; omega) (by decide)

omit [Host] in
theorem parts4 (h42 : g 42 = locP m) (h111 : g 111 = lc m (1968 + 96 * t)) (ht : 4 * t < 64) : Parts m (T4 t) g := by
  refine ⟨fun u hu ↦ ?_, ?_⟩
  · simp only [T4, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl
    · exact (parts_loc h42).at_ _ (List.mem_singleton_self _)
    · exact ⟨Nat.zero_lt_succ _, by show 1968 + 96 * t + 96 ≤ 6064; omega, h111⟩
  · simp only [T4, List.pairwise_cons, List.mem_singleton, forall_eq, List.not_mem_nil, false_implies, implies_true, List.Pairwise.nil, and_true]
    left; omega

omit [Host] in
theorem al4 [Kraken.Labels] {env : Env} (h1 : env.vars 107 = env.base 13) (h2 : env.base 14 = lc m 0) (h3 : env.vars 108 = BitVec.ofNat 64 (96 * t)) (h4 : env.base 15 = lc m (1968 + 96 * t)) :
    ∀ q ∈ [((.var 107 : Sym), 13, (0 : Int)), (add (.ptr 14 8) (.var 108), 15, -1960)], q.1.eval env = env.base q.2.1 + BitVec.ofInt 64 q.2.2 := fun q hq ↦ by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact h1.trans (BitVec.add_zero _).symm
  · show BinOp.apply .add .W64 (env.base 14 + BitVec.ofInt 64 8) (env.vars 108) = env.base 15 + BitVec.ofInt 64 (-1960)
    rw [h2, h3, h4, add64, lc, lc]
    bv_omega

/-! ## The block's numbers -/

omit [Host] in
theorem sub_le (hb : 64 * b < segL (rg D i)) : segRem (rg D i) b = segL (rg D i) - 64 * b ∧ segN (rg D i) b ≤ segRem (rg D i) b ∧ segN (rg D i) b ≤ 64 ∧
    64 * b + segN (rg D i) b ≤ segL (rg D i) := by
  unfold segN segRem; omega

/-- **The first four products of a block of `64`.** -/
theorem bk_next (R : Rn tr rt k A D nB N c m S) (hh : h < c.stop) (hb : 64 * b < segL (rg D i)) (hA : At k A D nB N c m S cBk dT a e (Qs A D h i d b lBk) noM g st) :
    Eventually tr (fun st' ↦ ∃ g', At k A D nB N c m S cG4 dT a e (Q4 A D m h i d b 0) (M4 m D h i d b 0) g' st') st := by
  obtain ⟨hq, hsg⟩ := hA.p.1.q
  have hT := parts_loc (g42 hA)
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩ := seg_nums R hh hsg
  have hr := ring_shape R.h.inv.src hsg.ix
  have hN := segN_or hr hb
  obtain ⟨r1, r2, r3, r4⟩ := sub_le hb
  have hNn : segN (rg D i) b = 32 ∨ segN (rg D i) b = 64 := hN.imp (·.1) (·.1)
  have v : ∀ {j x : Nat}, j ∈ lBk → W A D h i d b j = BitVec.ofNat 64 x → x < 2 ^ 64 → Nm (cBk.envAt k g st.data) (.var j) x := fun hj e hx ↦ ⟨(hq _ hj).trans e, hx⟩
  have n85 := v (j := 85) (x := segL (rg D i)) (by decide) rfl (by omega)
  have n94 := v (j := 94) (x := b) (by decide) rfl (by omega)
  have n95 := v (j := 95) (x := segRem (rg D i) b) (by decide) rfl (by omega)
  have h92 : g 92 = A.lp i + BitVec.ofNat 64 (24 * segCol (rg D i) h d) := hq 92 (by decide)
  have s6 := (n94.shl (k := 6) (by decide) (by omega)).of (y := 64 * b) (by omega)
  have s9 : Nm (cBk.envAt k g st.data) (x3 (shl (.var 94) 9)) (1536 * b) := ⟨(x3_eval (shl_eval (k := 9) (by decide) n94.1)).trans (congrArg _ (by
    rw [show (2 : Nat) ^ 9 = 512 by decide]; omega)), by omega⟩
  have sr := (n85.sub s6 (by omega)).of r1.symm
  have L1 := Nm.lit (env := cBk.envAt k g st.data) 1 (by decide)
  have L64 := Nm.lit (env := cBk.envAt k g st.data) 64 (by decide)
  have sn := (Nm.ite (sr.ult L64) sr L64).of (y := segN (rg D i) b) (by unfold segN; split <;> omega)
  have sq := (Nm.ite (n95.ult L64) n95 L64).of (y := segN (rg D i) b) (by unfold segN; split <;> omega)
  have hc := ev32_shr sn.1 hNn
  refine walkT (T := P0) R ⟨rfl, rfl, rfl, rfl⟩ hA hT (by simp) wBk ⟨trivial, trivial, trivial⟩ ⟨fun st' ⟨_, hcd, _⟩ ↦ absurd (hc.symm.trans hcd.1) Bool.false_ne_true,
    fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  obtain ⟨-, -, -, -, -, -, -, t8, t24⟩ := n32 sn.1 hNn
  obtain ⟨q7, -⟩ := n32 sq.1 hNn
  have s1 := (n95.add (Nm.ite (n95.ult L1) L1 (Nm.lit 0 (by decide))) (by split <;> omega)).of (y := segRem (rg D i) b) (by rw [ite_eq_right (by omega), Nat.add_zero])
  have s101 := (Nm.ite (ev_not (s1.ult L64)) L64 s1).of (y := segN (rg D i) b) (by unfold segN; split <;> omega)
  have e8 : (x3 (.un .trunc .W32 (mul (.ite (.cmp .ult .W64 (.bin .sub .W64 (.var 85) (shl (.var 94) 6)) (.lit 64)) (.bin .sub .W64 (.var 85) (shl (.var 94) 6)) (.lit 64)) 8))).eval
      (cBk.envAt k g st.data) = BitVec.ofNat 64 (24 * segN (rg D i) b) := (x3_eval t8).trans (by congr 1; omega)
  have e106 : BinOp.apply .add .W64 (g 92) ((x3 (shl (.var 94) 9)).eval (cBk.envAt k g st.data)) = A.lp i + BitVec.ofNat 64 (24 * (segCol (rg D i) h d + 64 * b)) := by
    rw [s9.1, h92, add64, add_ofNat_add]; congr 2; omega
  have hQ' : Q4 A D m h i d b 0 (gOf σBG (cBk.envAt k g st.data)) := by
    refine ⟨⟨⟨St.app (l := lBk) (l' := [96, 97, 101, 102, 103, 104, 105, 106, 109, 110, 135]) (hq.keep (env := cBk.envAt k g st.data) (by decide))
      (.cons sn.1 (.cons sr.1 (.cons s101.1 (.cons s6.1 (.cons ?_ (.cons e8 (.cons ?_ (.cons e106 (.cons ?_ (.cons s9.1 (.cons sq.1 .nil))))))))))), hsg⟩, hb⟩,
      by omega, e106, rfl, ?_⟩
    · show BinOp.apply .mulhi .W64 (BitVec.ofNat 64 _) (BinOp.apply .sub .W64 (BitVec.ofNat 64 1512) ((x3 _).eval (cBk.envAt k g st.data))) = _
      rw [e8, sub64]; rfl
    · show BinOp.apply .add .W64 (BinOp.apply .add .W64 (g 92) ((x3 (shl (.var 94) 9)).eval (cBk.envAt k g st.data))) _ = _
      rw [e106]
      refine (congrArg (BinOp.apply .add .W64 _) t24).trans ?_
      rw [add64, add_ofNat_add]; show _ + _ = _ + _
      congr 2; omega
    · exact ite_zero q7
    · exact congrArg (· + BitVec.ofInt 64 1968) (g42 hA)
  refine .done _ ⟨_, goT (T := P0) (T' := T4 0) (M' := M4 m D h i d b 0) R ⟨rfl, rfl, rfl, rfl⟩ (Lay.cutL_shape ..) hA hT hm hpc eBG (parts4 (by have h := g42 hA; exact h) hQ'.2.2.2.2 (by decide))
    (rx_lo R hh hsg (t := 0) (by omega) hQ'.2.2.1) (al4 (t := 0) rfl ((show _ = g 42 from rfl).trans ((g42 hA).trans (BitVec.add_zero _).symm)) hQ'.2.2.2.1 hQ'.2.2.2.2)
    (fun q hq ↦ by obtain rfl := List.mem_singleton.mp hq; exact tab_ok R (g := gOf σBG (cBk.envAt k g st.data)) (hA.p.1.con 18 (by decide) (by decide)) rfl) hQ' Arr.nil⟩

/-! ## Four products -/

/-- **Four products, reduced.** -/
theorem g4_g5 (R : Rn tr rt k A D nB N c m S) (hh : h < c.stop) (hA : At k A D nB N c m S cG4 dT a e (Q4 A D m h i d b t) (M4 m D h i d b (4 * t)) g st) :
    Eventually tr (fun st' ↦ ∃ g', At k A D nB N c m S cG5 dT a e (Q5 A D m h i d b t) (M4 m D h i d b (4 * t)) g' st') st := by
  have hQ := hA.p.1.q
  obtain ⟨⟨⟨hq, hsg⟩, hb⟩, ht, h107, h108, h111⟩ := hA.p.1.q
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩ := seg_nums R hh hsg
  have hr := ring_shape R.h.inv.src hsg.ix
  have hNn : segN (rg D i) b = 32 ∨ segN (rg D i) b = 64 := (segN_or hr hb).imp (·.1) (·.1)
  obtain ⟨r1, r2, r3, r4⟩ := sub_le hb
  have hT := parts4 (g42 hA) h111 (by omega)
  have hrx := rx_lo (t := t) R hh hsg (by omega) h107
  have n108 : Nm (cG4.envAt k g st.data) (.var 108) (96 * t) := ⟨h108, by omega⟩
  have hz := (n108.add (Nm.lit 96 (by decide)) (by omega)).eq (Nm.lit 1632 (by decide))
  have kp : ∀ j < 200, gOf σG45 (cG4.envAt k g st.data) j = g j := fun j hj ↦ by
    show (sv σG45 j).eval _ = _
    rw [keepG45 j hj]; rfl
  refine walkT (T := T4 t) R ⟨rfl, rfl, rfl, rfl⟩ hA hT hrx wG4 ⟨trivial, trivial, trivial⟩ ⟨fun st' ⟨_, hcd, _⟩ ↦ absurd (of_decide_eq_true (hz.symm.trans hcd.1)) (by omega),
    fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  have hlo := lo_at hA.p.1.inv.src hsg.ix
  have hQ' : Q5 A D m h i d b t (gOf σG45 (cG4.envAt k g st.data)) := by
    refine ⟨⟨⟨⟨fun j hj ↦ (kp j (by
      have : ∀ j ∈ lM, j < 200 := by decide
      exact this j hj)).trans (hq j hj), hsg⟩, hb⟩, ht, (kp 107 (by decide)).trans h107, (kp 108 (by decide)).trans h108, (kp 111 (by decide)).trans h111⟩, fun e he l hl ↦ ?_⟩
    have h1 := deepEq_eval (env := cG4.envAt k g st.data) _ _ _ (outG5 e he l hl)
    have hsh : (sh4 (hiL e l) (laneL e l)).eval (cG4.envAt k g st.data) = ProverAsm.Field.Lanes.spill (((net l ch (loW e) hiW).eval (cG4.envAt k g st.data)) >>> 60) := by
      have hlane : laneL e l < 4 := by unfold laneL; omega
      unfold hiL
      rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2) with rfl | rfl | rfl <;> rcases (by omega : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3) with rfl | rfl | rfl | rfl <;> exact sh4_eval hlane
    rw [outV_eval hsh, net_red (R := (rg D i).lo.getD (segCol (rg D i) h d + 64 * b + 4 * t + e) 0) (D := (rg D i).hi.getD (segRow (rg D i) h d) 0) (fun l hl ↦ ?_) (fun l hl ↦ ?_) hl] at h1
    · have h1 : g 99 ^^^ (sv σG45 (200 + 3 * e + l)).eval (cG4.envAt k g st.data) = g 99 ^^^ _ := h1
      rw [BitVec.xor_right_inj] at h1
      refine h1.trans ?_
      rw [prodE, Nat.add_assoc (segCol (rg D i) h d + 64 * b)]
    · exact load_limb hlo (r := 13) (j := segCol (rg D i) h d + 64 * b + 4 * t) (i := e) (show (cG4.envAt k g st.data).base 13 = _ from h107.trans (by rw [loP])) (by omega) hl
    · rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2) with rfl | rfl | rfl
      exacts [hq 87 (by decide), hq 88 (by decide), hq 89 (by decide)]
  refine .done _ ⟨_, goT (T := T4 t) (T' := T4 t) (M' := M4 m D h i d b (4 * t)) R ⟨rfl, rfl, rfl, rfl⟩ (Lay.cutL_shape ..) hA hT hm hpc eG45 (parts4 ((kp 42 (by decide)).trans (g42 hA)) hQ'.1.2.2.2.2 (by omega))
    (rx_lo R hh hsg (t := t) (by omega) hQ'.1.2.2.1) (al4 (t := t) rfl (((kp 42 (by decide)).trans (g42 hA)).trans (BitVec.add_zero _).symm) hQ'.1.2.2.2.1 hQ'.1.2.2.2.2)
    (fun _ hq ↦ by cases hq) hQ' (Arr.keep hA.p.2 fun x h1 h2 ↦ keep_at (T := T4 t) (ex := []) R hA ⟨rfl, rfl, rfl, rfl⟩ hT (by simp) hm eG45 (by omega) fun u hu ↦ ?_)⟩
  simp only [T4, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl
  · exact .inr (by show 0 + 1448 ≤ x; omega)
  · exact .inl (by show x < 1968 + 96 * t; omega)

/-- **The store of four products**: to the next four, or to the rows' bytes. -/
theorem g5_next (R : Rn tr rt k A D nB N c m S) (hh : h < c.stop) (hA : At k A D nB N c m S cG5 dT a e (Q5 A D m h i d b t) (M4 m D h i d b (4 * t)) g st) :
    Eventually tr (fun st' ↦ ∃ g', (4 * (t + 1) < segN (rg D i) b ∧ At k A D nB N c m S cG4 dT a e (Q4 A D m h i d b (t + 1)) (M4 m D h i d b (4 * (t + 1))) g' st') ∨
      At k A D nB N c m S cF7 dT a e (Qbk A D h i d b) (M4 m D h i d b (segN (rg D i) b)) g' st') st := by
  obtain ⟨⟨hQm, ht, h107, h108, h111⟩, hv⟩ := hA.p.1.q
  obtain ⟨⟨hq, hsg⟩, hb⟩ := hQm
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩ := seg_nums R hh hsg
  have hr := ring_shape R.h.inv.src hsg.ix
  have hNn : segN (rg D i) b = 32 ∨ segN (rg D i) b = 64 := (segN_or hr hb).imp (·.1) (·.1)
  obtain ⟨r1, r2, r3, r4⟩ := sub_le hb
  have hT := parts4 (g42 hA) h111 (by omega)
  have hrx := rx_lo (t := t) R hh hsg (by omega) h107
  have e107 : BinOp.apply .add .W64 (BitVec.ofNat 64 96) (g 107) = loP A D h i d b (4 * (t + 1)) := by
    rw [h107, add64, BitVec.add_comm, loP, loP, add_ofNat_add]; congr 2
  have h105 : g 105 = loP A D h i d b (segN (rg D i) b) := hq 105 (by decide)
  have hz : (SBool.not (.cmp .eq .W64 (.bin .add .W64 (.lit 96) (.var 107)) (.var 105))).eval (cG5.envAt k g st.data) = decide (¬ 4 * (t + 1) = segN (rg D i) b) := by
    refine ev_not ?_
    rw [ev_eq]
    show decide (BinOp.apply .add .W64 (BitVec.ofNat 64 96) (g 107) = g 105) = _
    rw [e107, h105]
    exact decide_eq_decide.mpr ⟨fun h ↦ by have := ofNat_inj (by omega) (by omega) ((BitVec.add_right_inj _).mp h); omega, fun h ↦ by rw [h]⟩
  -- what the store leaves
  have hM : ∀ {st' : MachineState}, Match (cG5.envAt k g st.data) wG5.S0 st'.data → M4 m D h i d b (4 * (t + 1)) g st'.data.dmem := fun {st'} hm ↦ by
    refine Arr.app (mid := 4 * t) (Arr.keep hA.p.2 fun x h1 h2 ↦ keep_at (T := T4 t) (ex := []) R hA ⟨rfl, rfl, rfl, rfl⟩ hT (by simp) hm eG5G (by omega) fun u hu ↦ ?_)
      (Arr.of_bytes (n := 3) (p := g 111) (N := 96) (F := fun j ↦ (oS (j / 3) (j % 3)).eval (cG5.envAt k g st.data)) (fun i hi ↦ stored_get hm storeG5 (N := 96) rfl (Nat.le_refl _) hi)
        (by rw [h111]; congr 1; omega) (by omega) fun x h1 h2 l hl ↦ ?_)
    · simp only [T4, List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl
      · exact .inr (by show 0 + 1448 ≤ x; omega)
      · exact .inl (by show x < 1968 + 96 * t; omega)
    · show g (200 + 3 * ((3 * (x - 4 * t) + l) / 3) + (3 * (x - 4 * t) + l) % 3) = _
      rw [show (3 * (x - 4 * t) + l) / 3 = x - 4 * t by omega, show (3 * (x - 4 * t) + l) % 3 = l by omega, hv _ (by omega) l hl, show 4 * t + (x - 4 * t) = x by omega]
      rfl
  refine walkT (T := T4 t) R ⟨rfl, rfl, rfl, rfl⟩ hA hT hrx wG5 ⟨trivial, trivial, trivial⟩ ⟨fun st' ⟨hm, hcd, hpc⟩ ↦ ?_, fun st' ⟨hm, hcd, hpc⟩ ↦ ?_, trivial⟩
  · have h0 := of_decide_eq_true (hz.symm.trans hcd.1)
    have ht' : 4 * (t + 1) < segN (rg D i) b := by omega
    have hQ' : Q4 A D m h i d b (t + 1) (gOf σG5G (cG5.envAt k g st.data)) := by
      refine ⟨⟨⟨hq.keep (env := cG5.envAt k g st.data) (by decide), hsg⟩, hb⟩, ht', e107, ?_, ?_⟩
      · show BinOp.apply .add .W64 (g 108) (BitVec.ofNat 64 96) = _
        rw [h108, add64, nadd]; congr 1
      · show BinOp.apply .add .W64 (g 111) (BitVec.ofNat 64 96) = _
        rw [h111, add64, lc, add_ofNat_add, lc]; congr 2
    exact .done _ ⟨_, .inl ⟨ht', goT (T := T4 t) (T' := T4 (t + 1)) (M' := M4 m D h i d b (4 * (t + 1))) R ⟨rfl, rfl, rfl, rfl⟩ (Lay.cutL_shape ..) hA hT hm hpc eG5G
      (parts4 (by have h := g42 hA; exact h) hQ'.2.2.2.2 (by omega)) (rx_lo R hh hsg (t := t + 1) (by omega) hQ'.2.2.1)
      (al4 (t := t + 1) rfl ((show _ = g 42 from rfl).trans ((g42 hA).trans (BitVec.add_zero _).symm)) hQ'.2.2.2.1 hQ'.2.2.2.2)
      (fun q hq ↦ by obtain rfl := List.mem_singleton.mp hq; exact tab_ok R (g := gOf σG5G (cG5.envAt k g st.data)) (hA.p.1.con 18 (by decide) (by decide)) rfl) hQ' (hM hm)⟩⟩
  · have h0 : 4 * (t + 1) = segN (rg D i) b := Decidable.not_not.mp (of_decide_eq_false (hz.symm.trans hcd.1))
    exact .done _ ⟨_, .inr (goT (T := T4 t) (T' := P0) (M' := M4 m D h i d b (segN (rg D i) b)) R ⟨rfl, rfl, rfl, rfl⟩ (Lay.cutL_shape ..) hA hT hm hpc eG57
      (parts_loc (by have h := g42 hA; exact h)) (by simp) (fun _ hq ↦ by cases hq) (fun _ hq ↦ by cases hq) ⟨⟨hq, hsg⟩, hb⟩ (h0 ▸ hM hm))⟩

/-- **All products of the block.** -/
theorem prods (R : Rn tr rt k A D nB N c m S) (hh : h < c.stop) : ∀ (r t : Nat) (g : Nat → BitVec 64) (st : MachineState), segN (rg D i) b ≤ 4 * (t + r) →
    At k A D nB N c m S cG4 dT a e (Q4 A D m h i d b t) (M4 m D h i d b (4 * t)) g st →
    Eventually tr (fun st' ↦ ∃ g', At k A D nB N c m S cF7 dT a e (Qbk A D h i d b) (M4 m D h i d b (segN (rg D i) b)) g' st') st
  | 0, t, g, st, hr, hA => by have := hA.p.1.q.2.1; omega
  | r + 1, t, g, st, hr, hA => (g4_g5 R hh hA).bindR fun _ ⟨_, h1⟩ ↦ (g5_next R hh h1).bindR fun _ ⟨_, h2⟩ ↦ by
    rcases h2 with ⟨-, h2⟩ | h2
    · exact prods R hh r (t + 1) _ _ (by omega) h2
    · exact .done _ ⟨_, h2⟩

end

end ProverX64V3Clmul.Whir.BasisTerms
