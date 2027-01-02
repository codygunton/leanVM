module

public import ProverX64V3Clmul.Whir.BasisTerms.RingStart

/-!
# `Terms::lift`'s blocks: a segment up to its blocks of `64`

- `s_c`: a segment's row and its place in the row, by a division. `c_c0`: its length and its entry of the high factor.
- `c0_bk`: the `memset`s of the arrays, and the segment's first block of `64`. Nothing of the arrays is used before the block writes it.
-/

namespace ProverX64V3Clmul.Whir.BasisTerms

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters ProverAsm.Runtime ProverX64V3Clmul.Whir.Chunks ProverX64V3Clmul.Whir.ChunkWalk
  ProverX64V3Clmul.Whir.Kernels
open ProverX64V3Clmul.Whir.BasisTermsClosure02 (code)
open ProverAsm.Statement.Whir (EsAt)

public section

variable [Host] {tr : MachineState → (MachineState → Prop) → Prop} {rt : Runtime} {k : Nat} {A : BasisTermsAt} {D : Dat} {nB : Nat} {N : New} {c : Claim}
  {m : MachineData} {S h i d b a e : Nat} {dT : DataMem} {C C' : Cut2} {Q : (Nat → BitVec 64) → Prop} {M M' : (Nat → BitVec 64) → DataMem → Prop}
  {g : Nat → BitVec 64} {st st' : MachineState} {U : SState}

/-! ## The numbers of a segment -/

/-- **Bounds of a ring** in whose window the block `h` is. -/
structure Nums (D : Dat) (h i d : Nat) : Prop where
  lo : 24 * (rg D i).lo.length < 2 ^ 64
  hi : 24 * (rg D i).hi.length < 2 ^ 64
  lo0 : 0 < (rg D i).lo.length
  x : 24 * (winX (rg D i) h + 1024) < 2 ^ 64
  ht : 24 * (1024 * h) < 2 ^ 64
  row : segRow (rg D i) h d < (rg D i).hi.length
  col : segCol (rg D i) h d + segL (rg D i) ≤ (rg D i).lo.length
  end_ : d + segL (rg D i) ≤ 1024
  len : (if ¬ (1024 - d < (rg D i).lo.length - segCol (rg D i) h d) then (rg D i).lo.length - segCol (rg D i) h d else 1024 - d) = segL (rg D i)
  pos : 32 ≤ segL (rg D i)
  le : segL (rg D i) ≤ 1024

theorem seg_nums (R : Rn tr rt k A D nB N c m S) (hh : h < c.stop) (hs : Seg D h i d) : Nums D h i d := by
  obtain ⟨a1, -, -, a4⟩ := nums R.h hh
  have hr := ring_shape R.h.inv.src hs.ix
  have hf := hr.fits
  have ht := hr.tile
  have w1 := hs.win.lo
  have w2 := hs.win.hi
  obtain ⟨s1, s2, s3, s4⟩ := seg_ok hr hs.win hs.dvd hs.lt
  obtain ⟨-, d2, d3, d4, -⟩ := segL_dvd hr
  have hh0 : 0 < (rg D i).hi.length := Nat.zero_lt_of_lt s1
  have l1 := Nat.le_mul_of_pos_right (rg D i).lo.length hh0
  have l2 := Nat.le_mul_of_pos_left (rg D i).hi.length hr.lo0
  rw [ht] at l1 l2
  exact ⟨by omega, by omega, hr.lo0, by unfold winX; omega, by omega, s1, s2, s3, s4, Nat.le_of_dvd d3 d2, d4⟩

omit [Host] in
theorem or_shr {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) (h : (BitVec.ofNat 64 x ||| BitVec.ofNat 64 y) >>> 32 = BitVec.ofNat 64 0) : x < 2 ^ 32 ∧ y < 2 ^ 32 := by
  have h := congrArg BitVec.toNat h
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_or, toNat_ofNat_of hx, toNat_ofNat_of hy, Nat.shiftRight_eq_div_pow] at h
  have h1 : x ≤ x ||| y := Nat.left_le_or
  have h2 : y ≤ x ||| y := Nat.right_le_or
  have h : (x ||| y) / 2 ^ 32 = 0 := h
  have h3 := Nat.div_add_mod (x ||| y) (2 ^ 32)
  omega

/-- **After the division**: the entry of the high factor is a region. -/
@[expose] def Qc (A : BasisTermsAt) (D : Dat) (h i d : Nat) (g : Nat → BitVec 64) : Prop :=
  Qs A D h i d 0 lP g ∧ g 45 = A.hp i + BitVec.ofNat 64 (24 * segRow (rg D i) h d)

/-- The division of the segment's place, and the step to its two cuts' common end. -/
theorem d_c (R : Rn tr rt k A D nB N c m S) (hh : h < c.stop) (b32 : Bool)
    (h32 : b32 = true → winX (rg D i) h + d < 2 ^ 32 ∧ (rg D i).lo.length < 2 ^ 32)
    (hA : At k A D nB N c m S (cSD b32) dT a e (fun g ↦ Qs A D h i d 0 lD g ∧ g 47 = BitVec.ofNat 64 (winX (rg D i) h + d)) noM g st) :
    Eventually tr (fun st' ↦ ∃ g', At k A D nB N c m S cSC dT a e (Qc A D h i d) noM g' st') st := by
  have hQ := hA.p.1.q
  have hn := seg_nums R hh hQ.1.2
  have hlt := hQ.1.2.lt
  refine (divStepG R.hp R.hl R.h (con_ok R.h) (A := cSD b32) (B := cSQ b32) (ws := loc) (Lay.cutL_shape ..) (Lay.cutL_shape ..) (own_loc R.h R.hS (g42 hA)) (by decide) (by decide) (by decide) rfl rfl
    (by cases b32 <;> rfl) (iN := 47) (iD := 71) (by decide) (by decide) (divS b32) hn.lo0 (by have := hn.lo; omega) (N := winX (rg D i) h + d) (by have := hn.x; omega)
    (fun h ↦ ⟨(h32 h).2, (h32 h).1⟩) (fun g j v hj hq ↦ ⟨⟨fun j' hj' ↦ (setG_ne (by
      rintro rfl
      rcases hj with rfl | rfl <;> exact absurd hj' (by decide))).trans (hq.1.1 j' hj'), hq.1.2⟩, (setG_ne (by omega)).trans hq.2⟩) hQ.2 (hQ.1.1 71 (by decide)) (forget hA hA.p.1)).bindR
    fun st1 ⟨g1, h1⟩ ↦ ?_
  have h1 : At k A D nB N c m S (cSQ b32) dT a e (fun g ↦ (Qs A D h i d 0 lD g ∧ g 47 = BitVec.ofNat 64 (winX (rg D i) h + d)) ∧
      g 60 = BitVec.ofNat 64 (segRow (rg D i) h d) ∧ g 61 = BitVec.ofNat 64 (segCol (rg D i) h d)) noM g1 st1 := forget h1 ⟨h1.p, trivial⟩
  -- from the common end
  have fin : ∀ {g1 : Nat → BitVec 64} {st1 : MachineState}, At k A D nB N c m S (cSQ true) dT a e (fun g ↦ (Qs A D h i d 0 lD g ∧ g 47 = BitVec.ofNat 64 (winX (rg D i) h + d)) ∧
      g 60 = BitVec.ofNat 64 (segRow (rg D i) h d) ∧ g 61 = BitVec.ofNat 64 (segCol (rg D i) h d)) noM g1 st1 →
      Eventually tr (fun st' ↦ ∃ g', At k A D nB N c m S cSC dT a e (Qc A D h i d) noM g' st') st1 := by
    intro g1 st1 h1
    obtain ⟨⟨⟨q1, q2⟩, -⟩, h60, h61⟩ := h1.p.1.q
    have hT := parts_loc (g42 h1)
    refine walkT (T := P0) R ⟨rfl, rfl, rfl, rfl⟩ h1 hT (by simp) wSR ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
    have e45 : gOf σSRC ((cSQ true).envAt k g1 st1.data) 45 = A.hp i + BitVec.ofNat 64 (24 * segRow (rg D i) h d) := by
      show BinOp.apply .add .W64 (g1 72) ((mul (x3 (.var 60)) 8).eval ((cSQ true).envAt k g1 st1.data)) = _
      rw [mul_eval (x3_eval (show (Sym.var 60).eval ((cSQ true).envAt k g1 st1.data) = _ from h60)), show g1 72 = _ from q1 72 (by decide), add64]
      show _ + _ = _
      congr 2; omega
    refine .done _ ⟨_, goT (T := P0) (T' := P0) (M' := noM) R ⟨rfl, rfl, rfl, rfl⟩ (Lay.cutL_shape ..) h1 hT hm hpc eSRC (parts_loc (by have h := g42 h1; exact h)) (fun p hp ↦ ?_) (fun q hq ↦ ?_)
      (fun _ hq ↦ by cases hq) ⟨⟨St.app (l := lD) (l' := [48, 49]) (q1.keep (env := (cSQ true).envAt k g1 st1.data) (by decide)) (.cons h60 (.cons h61 .nil)), q2⟩, e45⟩ trivial⟩
    · obtain rfl := List.mem_singleton.mp hp
      simp only [e45]
      have hl : ((rg D i).hi.flatMap E.toBytes).length = 24 * (rg D i).hi.length := by simp [List.length_flatMap, length_eBytes, Nat.mul_comm]
      exact blk_reg R.h (mem_rblk q2.ix (List.mem_cons_of_mem _ (List.mem_cons_self ..))) (by rw [hl]; have := hn.row; omega) (by decide)
    · obtain rfl := List.mem_singleton.mp hq
      exact (BitVec.add_zero _).symm
  cases b32
  · have hT := parts_loc (g42 h1)
    refine walkT (T := P0) R ⟨rfl, rfl, rfl, rfl⟩ h1 hT (by simp) wSQ ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
    exact fin (goT (T := P0) (T' := P0) (M' := noM) R ⟨rfl, rfl, rfl, rfl⟩ (Lay.cutL_shape ..) h1 hT hm hpc eSQR (parts_loc (by have h := g42 h1; exact h)) (by simp) (fun _ hq ↦ by cases hq)
      (fun _ hq ↦ by cases hq) h1.p.1.q trivial)
  · exact fin h1

/-- **A segment's row, and its place in the row.** -/
theorem s_c (R : Rn tr rt k A D nB N c m S) (hh : h < c.stop) (hA : At k A D nB N c m S cS dT a e (Qs A D h i d 0 lD) noM g st) :
    Eventually tr (fun st' ↦ ∃ g', At k A D nB N c m S cSC dT a e (Qc A D h i d) noM g' st') st := by
  have hQ := hA.p.1.q
  have hn := seg_nums R hh hQ.2
  have hlt := hQ.2.lt
  have hT := parts_loc (g42 hA)
  have hx := hn.x
  have hl := hn.lo
  have n84 : Nm (cS.envAt k g st.data) (.var 84) d := ⟨hQ.1 84 (by decide), by omega⟩
  have n80 : Nm (cS.envAt k g st.data) (.var 80) (winX (rg D i) h) := ⟨hQ.1 80 (by decide), by omega⟩
  have n47 := (n84.add n80 (by omega)).of (Nat.add_comm _ _)
  have hz : (SBool.cmp .eq .W64 (.bin .shr .W64 (.bin .or .W64 (.bin .add .W64 (.var 84) (.var 80)) (.var 71)) (.lit 32)) (.lit 0)).eval (cS.envAt k g st.data) =
      decide ((BitVec.ofNat 64 (winX (rg D i) h + d) ||| BitVec.ofNat 64 (rg D i).lo.length) >>> 32 = BitVec.ofNat 64 0) := by
    rw [ev_eq]
    show decide (BinOp.apply .shr .W64 (BinOp.apply .or .W64 ((Sym.bin .add .W64 (.var 84) (.var 80)).eval (cS.envAt k g st.data)) (g 71)) (BitVec.ofNat 64 32) = _) = _
    rw [n47.1, show g 71 = _ from hQ.1 71 (by decide), or64, shr64 _ (by decide)]; rfl
  have hQ' : ∀ σ, σ = [(47, add (.var 84) (.var 80))] → (fun g ↦ Qs A D h i d 0 lD g ∧ g 47 = BitVec.ofNat 64 (winX (rg D i) h + d)) (gOf σ (cS.envAt k g st.data)) := fun σ hσ ↦ by
    subst hσ
    exact ⟨⟨hQ.1.keep (env := cS.envAt k g st.data) (by decide), hQ.2⟩, n47.1⟩
  refine walkT (T := P0) R ⟨rfl, rfl, rfl, rfl⟩ hA hT (by simp) wS ⟨trivial, trivial, trivial⟩ ⟨fun st' ⟨hm, hcd, hpc⟩ ↦ ?_, fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  · have h0 := or_shr (by omega) (by omega) (of_decide_eq_true (hz.symm.trans hcd.1))
    exact d_c R hh true (fun _ ↦ h0) (goT (T := P0) (T' := P0) (M' := noM) R ⟨rfl, rfl, rfl, rfl⟩ (Lay.cutL_shape ..) hA hT hm hpc eSD1 (parts_loc (by have h := g42 hA; exact h)) (by simp)
      (fun _ hq ↦ by cases hq) (fun _ hq ↦ by cases hq) (hQ' _ rfl) trivial)
  · exact d_c R hh false (fun h ↦ by cases h) (goT (T := P0) (T' := P0) (M' := noM) R ⟨rfl, rfl, rfl, rfl⟩ (Lay.cutL_shape ..) hA hT hm hpc eSD0 (parts_loc (by have h := g42 hA; exact h)) (by simp)
      (fun _ hq ↦ by cases hq) (fun _ hq ↦ by cases hq) (hQ' _ rfl) trivial)

omit [Host] in
/-- **A sum that does not overflow.** -/
theorem Nm.noCarry [Kraken.Labels] {env : Env} {s t : Sym} {x y : Nat} (h : Nm env s x) (h' : Nm env t y) (hlt : x + y < 2 ^ 64) : (SBool.cmp .addC .W64 s t).eval env = false := by
  show CmpOp.apply .addC .W64 (s.eval env) (t.eval env) = false
  rw [h.1, h'.1]
  simp only [CmpOp.apply, low_W64, BitVec.unsigned]
  rw [BitVec.toNat_add, toNat_ofNat_of h.2, toNat_ofNat_of h'.2, Nat.mod_eq_of_lt hlt]
  simp

/-- **The segment's length, and its entry of the high factor.** -/
theorem c_c0 (R : Rn tr rt k A D nB N c m S) (hh : h < c.stop) (hA : At k A D nB N c m S cSC dT a e (Qc A D h i d) noM g st) :
    Eventually tr (fun st' ↦ ∃ g', At k A D nB N c m S cC0 dT a e (Qs A D h i d 0 lG) noM g' st') st := by
  obtain ⟨⟨hq, hsg⟩, h45⟩ := hA.p.1.q
  have hn := seg_nums R hh hsg
  have hlt := hsg.lt
  have hT := parts_loc (g42 hA)
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩ := hn
  have hsrc := hA.p.1.inv.src
  have hi1 : EsAt (cSC.envAt k g st.data).mem0 (A.hp i) (rg D i).hi := by
    obtain ⟨h1, h2⟩ := hsrc.2.1 _ (mem_rblk (A := A) hsg.ix (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have hl : ((rg D i).hi.flatMap E.toBytes).length = 24 * (rg D i).hi.length := by simp [List.length_flatMap, length_eBytes, Nat.mul_comm]
    simp only [hl] at h1
    exact ⟨h1, h2⟩
  have hl : ∀ l < 3, (cSC.envAt k g st.data).load 13 (8 * l) 8 = limb ((rg D i).hi.getD (segRow (rg D i) h d) 0) l := fun l hl ↦ by
    have := load_limb hi1 (r := 13) (j := segRow (rg D i) h d) (i := 0) (show (cSC.envAt k g st.data).base 13 = _ from h45) b6 hl
    rwa [Nat.mul_zero, Nat.zero_add] at this
  have v : ∀ {j x : Nat}, j ∈ lP → W A D h i d 0 j = BitVec.ofNat 64 x → x < 2 ^ 64 → Nm (cSC.envAt k g st.data) (.var j) x := fun hj e hx ↦ ⟨(hq _ hj).trans e, hx⟩
  have n48 := v (j := 48) (x := segRow (rg D i) h d) (by decide) rfl (by omega)
  have n49 := v (j := 49) (x := segCol (rg D i) h d) (by decide) rfl (by omega)
  have n73 := v (j := 73) (x := (rg D i).hi.length) (by decide) rfl (by omega)
  have n71 := v (j := 71) (x := (rg D i).lo.length) (by decide) rfl (by omega)
  have n83 := v (j := 83) (x := 1024) (by decide) rfl (by omega)
  have n84 := v (j := 84) (x := d) (by decide) rfl (by omega)
  have s1 := n83.sub n84 (by omega)
  have s2 := n71.sub n49 (by omega)
  have n85 := (Nm.ite (ev_not (s1.ult s2)) s2 s1).of b9
  have n86 := n84.add n85 (by omega)
  have c1 := ev_not (n48.ult n73)
  have c2 := (n85.add n49 (by omega)).gt n71
  have c3 := n84.noCarry n85 (by omega)
  have c4 := n86.gt n83
  refine walkT (T := P0) R ⟨rfl, rfl, rfl, rfl⟩ hA hT (fun p hp ↦ ?_) wSC ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun st' ⟨_, hcd, _⟩ ↦ absurd b6 (of_decide_eq_true (c1.symm.trans hcd.1)), fun st' ⟨_, hcd, _⟩ ↦ absurd (of_decide_eq_true (c2.symm.trans hcd.1)) (by omega),
      fun st' ⟨_, hcd, _⟩ ↦ absurd (c3.symm.trans hcd.1) Bool.false_ne_true, fun st' ⟨_, hcd, _⟩ ↦ absurd (of_decide_eq_true (c4.symm.trans hcd.1)) (by omega),
      fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  · obtain rfl := List.mem_singleton.mp hp
    simp only [h45]
    have hl : ((rg D i).hi.flatMap E.toBytes).length = 24 * (rg D i).hi.length := by simp [List.length_flatMap, length_eBytes, Nat.mul_comm]
    exact blk_reg R.h (mem_rblk hsg.ix (List.mem_cons_of_mem _ (List.mem_cons_self ..))) (by rw [hl]; omega) (by decide)
  · exact .done _ ⟨_, goT (T := P0) (T' := P0) (M' := noM) R ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩ hA hT hm hpc eSC0 (parts_loc (by have h := g42 hA; exact h)) (by simp)
      (fun _ hq ↦ by cases hq) (fun _ hq ↦ by cases hq) ⟨St.app (l := lP) (l' := [85, 86, 87, 88, 89]) (hq.keep (env := cSC.envAt k g st.data) (by decide)) (.cons n85.1 (.cons n86.1 (.cons (hl 0 (by decide))
        (.cons (hl 1 (by decide)) (.cons (hl 2 (by decide)) .nil))))), hsg⟩ trivial⟩

/-! ## The arrays are cleared -/

/-- **A call of `memset`** on the `n` bytes of the locals from byte `y`, above the part of the cuts. -/
theorem msO (R : Rn tr rt k A D nB N c m S) (hsC : ShapeL L [] loc C) (hsC' : ShapeL L [] loc C') (hA : At k A D nB N c m S C dT a e Q M g st)
    (hm : Match (C.envAt k g st.data) U st'.data) {j : Nat} (hpc : Stop.Ok (C.envAt k g st.data) k st' (.call "memset" j)) (hi : C'.i = j)
    (hok : memsetOkO L [] 42 locN C C' U = true) {y n : Nat} (hrdi : reg st'.data .rdi = lc m y) (hrdx : reg st'.data .rdx = BitVec.ofNat 64 n) (hy : 1448 ≤ y)
    (hn : y + n ≤ 6064) (hal : C'.aliases = []) (hbd : ∀ d, ∀ q ∈ C'.bounds, (q.1.eval (C'.envAt k g d)).toNat < q.2)
    (hM : ∀ d, (∀ x, 1448 ≤ x → x < 6064 → x < y ∨ y + n ≤ x → d.get? (lc m x) = st.data.dmem.get? (lc m x)) → M' g d) :
    Eventually tr (fun st2 ↦ At k A D nB N c m S C' dT a e Q M' g st2) st' := by
  have h42 := g42 hA
  have hb : rt.budget ≤ S := by have := R.hS; omega
  obtain ⟨e1, p2, p1⟩ := lc_nat R.h R.hS (x := y) (by omega)
  have h16 := R.h.rule.align
  have e0 : (g 42).toNat = (locP m).toNat := by rw [h42]
  refine memsetO (M := M') R.h (con_ok R.h) R.hms hA hA.p.1 hsC hsC' (by simp) (own_loc R.h R.hS h42) (by rw [e0]; exact p1) (by rw [e0]; show _ = _; have : (rspOf m).toNat % 16 = 8 := h16; omega)
    hm hpc hi hok hrdi (by rw [hrdx, toNat_ofNat_of (by omega)]) (by rw [e0, e1]; show _ + 1448 ≤ _; omega) (by rw [e1]; show _ + n + 48 ≤ (rspOf m).toNat; omega)
    (fun d q hq ↦ by rw [hal] at hq; cases hq) hbd fun d hd ↦ hM d fun x h1 h2 h3 ↦ ?_
  have ex := (lc_nat R.h R.hS (x := x) (by omega)).1
  refine hd _ (by rw [e0, ex]; show _ + 1448 ≤ _; omega) (by rw [ex]; show _ + 48 < (rspOf m).toNat; omega) fun hr ↦ ?_
  rw [inRange_iff (by rw [e1]; have := (rspOf m).isLt; omega), e1, ex] at hr
  omega

omit [Host] in
theorem align_at [Kraken.Labels] {env : Env} {r o : Nat} (h : (env.base r + BitVec.ofNat 64 o).toNat % 16 = 0) : ((alignFactAt r o 16).1.eval env).toNat < (alignFactAt r o 16).2 := by
  show (BinOp.apply .and .W64 ((Sym.ptr r o).eval env) (BitVec.ofNat 64 15)).toNat < 1
  rw [and64, ev_ptr, BitVec.toNat_and, toNat_ofNat_of (by decide), show (15 : Nat) = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, h]
  decide

/-- **From the calls that clear the arrays to the segment's first block of `64`.** -/
theorem c0_bk (R : Rn tr rt k A D nB N c m S) (hh : h < c.stop) (hA : At k A D nB N c m S cC0 dT a e (Qs A D h i d 0 lG) noM g st) :
    Eventually tr (fun st' ↦ ∃ g', At k A D nB N c m S cBk dT a e (Qs A D h i d 0 lBk) noM g' st') st := by
  obtain ⟨⟨a1, a1'⟩, ⟨a2, a2'⟩, ⟨a3, a3'⟩, -⟩ := argsC
  have pt : ∀ {C : Cut2} {g : Nat → BitVec 64} {st : MachineState} {o : Nat}, g 42 = locP m → (C.envAt k g st.data).base 13 = g 42 → (Sym.ptr 13 (o : Int)).eval (C.envAt k g st.data) = lc m o :=
    fun h42 hb ↦ by rw [ev_ptr, hb, h42]; rfl
  refine walkT (T := P0) R ⟨rfl, rfl, rfl, rfl⟩ hA (parts_loc (g42 hA)) (by simp) wC0 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  refine (msO (C' := cC1) (M' := noM) (y := 1968) (n := 1536) R ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩ hA hm hpc rfl cC01 ((hm.regs _ _ a1).trans (pt (g42 hA) rfl)) (hm.regs _ _ a1') (by decide)
    (by decide) rfl (fun _ _ hq ↦ by cases hq) fun _ _ ↦ trivial).bindR fun st1 hA ↦ ?_
  refine walkT (T := P0) R ⟨rfl, rfl, rfl, rfl⟩ hA (parts_loc (g42 hA)) (by simp) wC1 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  refine (msO (C' := cC2) (M' := noM) (y := 3504) (n := 1536) R ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩ hA hm hpc rfl cC12 ((hm.regs _ _ a2).trans (pt (g42 hA) rfl)) (hm.regs _ _ a2') (by decide)
    (by decide) rfl (fun _ _ hq ↦ by cases hq) fun _ _ ↦ trivial).bindR fun st1 hA ↦ ?_
  refine walkT (T := P0) R ⟨rfl, rfl, rfl, rfl⟩ hA (parts_loc (g42 hA)) (by simp) wC2 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  have tb : ∀ {C : Cut2} {g : Nat → BitVec 64} {d : MachineData}, g 18 = addrOf ".LCPI668_0" → (C.envAt k g d).base 11 = g 18 →
      ((alignFact 11 32).1.eval (C.envAt k g d)).toNat < (alignFact 11 32).2 := fun h hb ↦ tab_ok R h hb
  refine (msO (C' := cC3) (M' := noM) (y := 5040) (n := 1024) R ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩ hA hm hpc rfl cC23 ((hm.regs _ _ a3).trans (pt (g42 hA) rfl)) (hm.regs _ _ a3') (by decide)
    (by decide) rfl (fun _ q hq ↦ by obtain rfl := List.mem_singleton.mp hq; exact tb (hA.p.1.con 18 (by decide) (by decide)) rfl) fun _ _ ↦ trivial).bindR fun st1 hA ↦ ?_
  have hT1 : Parts m [(42, 1960, 0)] g := ⟨fun t ht ↦ by obtain rfl := List.mem_singleton.mp ht; exact ⟨by decide, by decide, (g42 hA).trans (BitVec.add_zero _).symm⟩, List.pairwise_singleton ..⟩
  refine walkT (T := P0) R ⟨rfl, rfl, rfl, rfl⟩ hA (parts_loc (g42 hA)) (by simp) wC3 ⟨trivial, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  have al : ∀ o, o % 16 = 8 → o < 2000 → (g 42 + BitVec.ofNat 64 o).toNat % 16 = 0 := fun o h1 h2 ↦ by
    obtain ⟨e1, p2, -⟩ := lc_nat R.h R.hS (x := o) (by omega)
    have h16 : (rspOf m).toNat % 16 = 8 := R.h.rule.align
    rw [g42 hA]; show (lc m o).toNat % 16 = 0
    omega
  have h5 : At k A D nB N c m S cC5 dT a e (Qs A D h i d 0 lG) noM g st1 := goT (T := P0) (T' := [(42, 1960, 0)]) (M' := noM) (σ := []) R ⟨rfl, rfl, rfl, rfl⟩ (Lay.cutL_shape ..) hA (parts_loc (g42 hA)) hm hpc
    eC35 hT1 (by simp) (fun _ hq ↦ by cases hq) (fun q hq ↦ by
      simp only [cC5, Lay.cutL, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · exact tb (g := g) (hA.p.1.con 18 (by decide) (by decide)) rfl
      · exact align_at (al 248 (by decide) (by decide))
      · exact align_at (al 232 (by decide) (by decide))
      · exact align_at (al 216 (by decide) (by decide))) hA.p.1.q trivial
  clear hA
  obtain ⟨hq, hsg⟩ := h5.p.1.q
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩ := seg_nums R hh hsg
  have v : ∀ {j x : Nat}, j ∈ lG → W A D h i d 0 j = BitVec.ofNat 64 x → x < 2 ^ 64 → Nm (cC5.envAt k g st1.data) (.var j) x := fun hj e hx ↦ ⟨(hq _ hj).trans e, hx⟩
  have n85 := v (j := 85) (x := segL (rg D i)) (by decide) rfl (by omega)
  have n84 := v (j := 84) (x := d) (by decide) rfl (by have := hsg.lt; omega)
  have n49 := v (j := 49) (x := segCol (rg D i) h d) (by decide) rfl (by omega)
  have hz := n85.eq (Nm.lit 0 (by decide))
  refine walkT (T := [(42, 1960, 0)]) R ⟨rfl, rfl, rfl, rfl⟩ h5 hT1 (by simp) wC5 ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun st' ⟨_, hcd, _⟩ ↦ absurd (of_decide_eq_true (hz.symm.trans hcd.2.1)) (by omega), fun st' ⟨_, hcd, _⟩ ↦ absurd (of_decide_eq_true (hz.symm.trans hcd.2.1)) (by omega),
      fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  have e1 := mul_eval (k := 8) (x3_eval n84.1)
  have e2 := mul_eval (k := 8) (x3_eval n49.1)
  refine .done _ ⟨_, goT (T := [(42, 1960, 0)]) (T' := P0) (M' := noM) R ⟨rfl, rfl, rfl, rfl⟩ (Lay.cutL_shape ..) h5 hT1 hm hpc eC5B (parts_loc (by have h := g42 h5; exact h)) (by simp)
    (fun _ hq ↦ by cases hq) (fun _ hq ↦ by cases hq) ⟨St.app (l := lK) (l' := [93, 94, 95]) (St.app (l := lG) (l' := [90, 91, 92]) (hq.keep (env := cC5.envAt k g st1.data) (by decide))
      (.cons ?_ (.cons ?_ (.cons ?_ .nil)))) (.cons ?_ (.cons rfl (.cons n85.1 .nil))), hsg⟩ trivial⟩
  · show BinOp.apply .shr .W64 (BinOp.apply .add .W64 (g 85) (BitVec.ofNat 64 63)) (BitVec.ofNat 64 6) = _
    rw [show g 85 = _ from n85.1, add64, nadd, shr64 _ (by decide), nshr 6 (by omega)]; rfl
  · show BinOp.apply .add .W64 (g 81) ((mul (x3 (.var 84)) 8).eval (cC5.envAt k g st1.data)) = _
    rw [e1, show g 81 = _ from hq 81 (by decide), add64]; show ent A _ + _ = ent A _
    rw [ent, ent, add_ofNat_add]; congr 2; omega
  · show BinOp.apply .add .W64 (g 70) ((mul (x3 (.var 49)) 8).eval (cC5.envAt k g st1.data)) = _
    rw [e2, show g 70 = _ from hq 70 (by decide), add64]; show _ + _ = _ + _
    congr 2; omega
  · show BinOp.apply .add .W64 (g 82) ((mul (x3 (.var 84)) 8).eval (cC5.envAt k g st1.data)) = _
    rw [e1, show g 82 = _ from hq 82 (by decide), add64]; show ent A _ + _ + _ = ent A _ + _
    rw [ent, ent, add_ofNat_add, add_ofNat_add, add_ofNat_add]; congr 2; omega

end

end ProverX64V3Clmul.Whir.BasisTerms
