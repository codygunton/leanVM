module

public import ProverX64V3Clmul.Whir.Project.Body.Facts

/-!
# The closure of `Terms::project`: the loops that fill a new block with zeros

`Vec`'s zeros are written eight elements a turn (`a8`), then one a turn (`a1`), and the last one apart (`aE`). The same loops fill the dots, the pending dots (only the tags) and the row; `FillCode`
is what the code of one of them gives by computation, `FillCode.run` the run up to the last element.
-/

namespace ProverX64V3Clmul.Whir.Project.Body

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters ProverAsm.Runtime ProverX64V3Clmul.Whir.Project.Walk

@[expose] public section

/-- The numbers and conditions of an expression, by its ghosts' numbers. -/
macro "num_simp" : tactic => `(tactic| simp only [nv, nb, ok, okB, env_vars, Nat.reduceLeDiff, Nat.reduceSub, Nat.reducePow, ite_true, ite_false, Nat.reduceLT, true_and, and_true,
  false_implies, true_implies, implies_true, forall_const, Nat.not_lt_zero, Nat.and_self, decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_true', Bool.not_eq_false', Nat.le_refl])

def c8 : SBool := .not (.cmp .eq .W64 (.bin .add .W64 (.lit 18446744073709551608) (.var 111)) (.lit 0))
def cz : SBool := .cmp .eq .W64 (.bin .and .W64 (.var 112) (.var 112)) (.lit 0)
def c1 : SBool := .not (.cmp .eq .W64 (.bin .sub .W64 (.var 112) (.lit 1)) (.lit 0))

def σ8 (s : Nat) : List (Nat × Sym) := [(110, .bin .add .W64 (.lit (8 * s)) (.var 110)), (111, .bin .add .W64 (.lit 18446744073709551608) (.var 111))]
def σ1 (s : Nat) : List (Nat × Sym) := [(110, .bin .add .W64 (.lit s) (.var 110)), (112, .bin .sub .W64 (.var 112) (.lit 1))]

/-- The walk wrote the first `z` words of the `n` elements of `s` bytes as zero. -/
def zeros (S : SState) (s z n : Nat) : Bool := wal S 33 && (List.range n).all fun i ↦ (List.range z).all fun w ↦ wok S 33 (s * i + 8 * w) && wat S 33 (s * i + 8 * w) == .lit 0

/-- **The code of a loop that fills**, elements of `s` bytes, `z` words each. -/
structure FillCode (s z : Nat) (W : List Write) (a8 a1 aE : Cut2) where
  S80 : SState
  S8E : SState
  S81 : SState
  S11 : SState
  S1E : SState
  w8 : run ProjectClosure0.code (jumpTable ProjectClosure0.code) cutsS a8.i a8.S = some [⟨[(c8, true)], S80, .at a8.i⟩, ⟨[(cz, true), (c8, false)], S8E, .at aE.i⟩, ⟨[(cz, false), (c8, false)], S81, .at a1.i⟩]
  w1 : run ProjectClosure0.code (jumpTable ProjectClosure0.code) cutsS a1.i a1.S = some [⟨[(c1, true)], S11, .at a1.i⟩, ⟨[(c1, false)], S1E, .at aE.i⟩]
  s8 : Walk.Shape { L0 with words := W } [] [] [(110, 8 * s)] a8
  s1 : Walk.Shape { L0 with words := W } [] [] [(110, s)] a1
  sE : Walk.Shape { L0 with words := W } [] [] [(110, s)] aE
  al : a8.aliases = [(.var 110, 33, 0)] ++ jobA ∧ a1.aliases = [(.var 110, 33, 0)] ++ jobA ∧ aE.aliases = [(.var 110, 33, 0)] ++ jobA
  e : edgeC 11984 (σ8 s) a8 a8 S80 [(33, 0, 8 * s)] = true ∧ edgeC 11984 (σ8 s) a8 aE S8E [(33, 0, 8 * s)] = true ∧ edgeC 11984 (σ8 s) a8 a1 S81 [(33, 0, 8 * s)] = true ∧
    edgeC 11984 (σ1 s) a1 a1 S11 [(33, 0, s)] = true ∧ edgeC 11984 (σ1 s) a1 aE S1E [(33, 0, s)] = true
  o : zeros S80 s z 8 = true ∧ zeros S8E s z 8 = true ∧ zeros S81 s z 8 = true ∧ zeros S11 s z 1 = true ∧ zeros S1E s z 1 = true
  sz : 8 * z ≤ s ∧ s % 8 = 0 ∧ 0 < s ∧ s ≤ 32

/-- **The first `i` elements of `N` are zero**, and what else holds of memory. -/
structure Zs (Q : DataMem → Prop) (s z : Nat) (p : BitVec 64) (i : Nat) (d : DataMem) : Prop where
  z : ∀ j < i, ∀ w < z, W8 d (p + BitVec.ofNat 64 (s * j + 8 * w)) 0
  q : Q d

end

public section

theorem and8 {n : Nat} (h : n < 2 ^ 64) : n &&& 18446744073709551608 = n / 8 * 8 := by
  have := Nat.and_two_pow_sub_one_eq_mod n 3
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, show n / 8 * 8 = 2 ^ 3 * (n / 2 ^ 3) by omega, Nat.testBit_two_pow_mul, Nat.testBit_div_two_pow]
  by_cases h1 : 64 ≤ i
  · have e : n.testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) h1))
    rw [e, Bool.false_and]
    by_cases h2 : 3 ≤ i
    · rw [Nat.sub_add_cancel h2, e, Bool.and_false]
    · omega
  · have : ∀ i < 64, (18446744073709551608 : Nat).testBit i = decide (3 ≤ i) := by decide
    rw [this i (by omega)]
    by_cases h2 : 3 ≤ i
    · rw [Nat.sub_add_cancel h2, Bool.and_comm]
    · simp [h2]

theorem trunc7 (n : Nat) : n % 4294967296 &&& 7 = n % 8 := by
  have := Nat.and_two_pow_sub_one_eq_mod (n % 4294967296) 3
  rw [show (7 : Nat) = 2 ^ 3 - 1 by decide, this]; omega

section
variable [Host] {x : Fx} {k kf ka kd : Nat} {y : Project.Lay} {t : Nat} {o : BitVec 64} {b : Pt}

/-- A cut whose only written region is part of a block, at ghost `j`. -/
theorem Tk.good1 (T : Tk x k kf ka kd y t o) {new : List (BitVec 64 × Nat)} {B : Cut2} {W : List Write} {j n : Nat} (hs : Walk.Shape { L0 with words := W } [] [] [(j, n)] B)
    (ha : B.aliases = [(.var j, 33, 0)] ++ jobA) {P : (Nat → BitVec 64) → MachineData → Prop} (h : ∀ g d, P g d → Gh y t o b g ∧ Bl new (g j) n) : Good x k B new P := fun g d hP hp ↦ by
  obtain ⟨hg, hb⟩ := h g d hP
  refine ⟨T.regs hg hs hp (by simp) (fun p hp ↦ by obtain rfl := List.mem_singleton.mp hp; exact hb) (List.pairwise_singleton _ _), ali_ok hg (rest := [(j, n)]) (by rw [hs.rs]; rfl) ha fun q hq ↦ ?_⟩
  obtain rfl := List.mem_singleton.mp hq
  rw [show (B.envAt k g d).base 33 = g j from rs_base (p := (j, n)) (by rw [hs.rs]; rfl)]
  exact (BitVec.add_zero _).symm

theorem zeros_at {S : SState} {s z n : Nat} (h : zeros S s z n = true) (hs : 8 * z ≤ s ∧ s % 8 = 0 ∧ 0 < s ∧ s ≤ 32) {env : Env} {m : MachineData} (hm : Match env S m) {p : BitVec 64} {N : Nat}
    (hb : env.regions[33]? = some (p, N)) (hN : s * n ≤ N) : ∀ i < n, ∀ w < z, W8 m.dmem (p + BitVec.ofNat 64 (s * i + 8 * w)) 0 := fun i hi w hw ↦ by
  simp only [zeros, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  obtain ⟨h1, h2⟩ := h
  obtain ⟨h3, h4⟩ := h2 i hi w hw
  have hl : s * i + s ≤ s * n := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hi
  have h8 : (s * i + 8 * w) % 8 = 0 := by
    have : s * i % 8 = 0 := by rw [Nat.mul_mod, hs.2.1]; simp
    omega
  have := wrote8 hm hb (o := s * i + 8 * w) (by omega) h8 h1 h3
  rw [h4] at this
  exact this

/-- **The bytes that a turn of a fill keeps.** -/
theorem Zs.next {Q : DataMem → Prop} {s z i n N : Nat} {p : BitVec 64} {new : List (BitVec 64 × Nat)} {d d' : DataMem} {X : BitVec 64 → Prop} (h : Zs Q s z p i d) (hs : 8 * z ≤ s)
    (hbl : (p, s * N) ∈ new) (hw : NoWrap p (s * N)) (hin : i + n ≤ N) (hsm : Same x new d d' X) (hX : ∀ q, X q → InRange (p + BitVec.ofNat 64 (s * i)) (s * n) q)
    (hQ : ∀ d d', Q d → (∀ q, Live x new q → ¬ InRange p (s * N) q → d'.get? q = d.get? q) → Q d')
    (hz : ∀ j < n, ∀ w < z, W8 d' (p + BitVec.ofNat 64 (s * i) + BitVec.ofNat 64 (s * j + 8 * w)) 0) : Zs Q s z p (i + n) d' := by
  have hle : s * i + s * n ≤ s * N := by rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ hin
  have tb : n = 0 ∨ 0 < n := Nat.eq_zero_or_pos n
  have rg : ∀ {q}, X q → (p.toNat + s * i ≤ q.toNat ∧ q.toNat < p.toNat + s * i + s * n) := fun {q} hq ↦ by
    have h1 := hX q hq
    unfold NoWrap at hw
    by_cases h0 : s * i + s * n = s * N ∧ s * n = 0
    · rw [h0.2] at h1; exact absurd h1 (Nat.not_lt_zero _)
    · by_cases h1' : s * i < s * N
      · have e : (p + BitVec.ofNat 64 (s * i)).toNat = p.toNat + s * i := ChunkWalk.toNat_off hw h1'
        rw [inRange_iff (by rw [e]; omega), e] at h1
        exact h1
      · have : s * n = 0 := by omega
        rw [this] at h1; exact absurd h1 (Nat.not_lt_zero _)
  refine ⟨fun j hj w hw' ↦ ?_, hQ _ _ h.q fun q hl hn ↦ hsm q hl fun hx ↦ hn ?_⟩
  · by_cases hj' : j < i
    · refine (h.z j hj' w hw').same fun u hu ↦ ?_
      have hl : s * j + s ≤ s * i := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hj'
      rw [shift_add]
      refine hsm _ (.inr (.inr ⟨_, hbl, sub_range hw (by omega)⟩)) fun hx ↦ ?_
      have := rg hx
      rw [ChunkWalk.toNat_off hw (by omega)] at this
      omega
    · have := hz (j - i) (by omega) w hw'
      rw [shift_add] at this
      rwa [show s * i + (s * (j - i) + 8 * w) = s * j + 8 * w by rw [← Nat.add_assoc, ← Nat.mul_add, Nat.add_sub_cancel' (by omega)]] at this
  · rw [inRange_iff hw]
    have := rg hx
    omega

/-- **The run of a fill**, from its eight-element loop with `i` elements done, or from its one-element loop, up to the last element. -/
theorem FillCode.run {s z : Nat} {W : List Write} {a8 a1 aE : Cut2} (F : FillCode s z W a8 a1 aE) (T : Tk x k kf ka kd y t o) {new : List (BitVec 64 × Nat)} {p : BitVec 64} {N : Nat}
    (hbl : (p, s * N) ∈ new) (hN : N < 2 ^ 58) {Q : DataMem → Prop} (hQ : ∀ d d', Q d → (∀ q, Live x new q → ¬ InRange p (s * N) q → d'.get? q = d.get? q) → Q d') :
    (∀ r i (g : Nat → BitVec 64) st, i + 8 * (r + 1) + (N - 1) % 8 = N - 1 → HAt x k a8 new (fun g d ↦ Gh y t o b g ∧ g 110 = p + BitVec.ofNat 64 (s * i) ∧ (g 111).toNat = 8 * (r + 1) ∧
        (g 112).toNat = (N - 1) % 8 ∧ Zs Q s z p i d.dmem) g st →
      Eventually (x.c.tr (new ++ x.old)) (fun st' ↦ ∃ g', HAt x k aE new (fun g d ↦ Gh y t o b g ∧ g 110 = p + BitVec.ofNat 64 (s * (N - 1)) ∧ Zs Q s z p (N - 1) d.dmem) g' st') st) ∧
    ∀ r i (g : Nat → BitVec 64) st, i + (r + 1) = N - 1 → HAt x k a1 new (fun g d ↦ Gh y t o b g ∧ g 110 = p + BitVec.ofNat 64 (s * i) ∧ (g 112).toNat = r + 1 ∧ Zs Q s z p i d.dmem) g st →
      Eventually (x.c.tr (new ++ x.old)) (fun st' ↦ ∃ g', HAt x k aE new (fun g d ↦ Gh y t o b g ∧ g 110 = p + BitVec.ofNat 64 (s * (N - 1)) ∧ Zs Q s z p (N - 1) d.dmem) g' st') st := by
  obtain ⟨S80, S8E, S81, S11, S1E, w8, w1, s8, s1, sE, ⟨al8, al1, alE⟩, ⟨e1, e2, e3, e4, e5⟩, ⟨o1, o2, o3, o4, o5⟩, hz, hs8, hs0, hs32⟩ := F
  have part : ∀ {i n : Nat}, i + n ≤ N → 0 < n → Bl new (p + BitVec.ofNat 64 (s * i)) (s * n) := fun {i n} h h0 ↦
    ⟨_, hbl, s * i, rfl, by show _ ≤ s * N; rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ h, Nat.mul_pos hs0 h0⟩
  have G8 : ∀ i r, Good x k a8 new (fun g d ↦ Gh y t o b g ∧ g 110 = p + BitVec.ofNat 64 (s * i) ∧ (g 111).toNat = 8 * (r + 1) ∧ (g 112).toNat = (N - 1) % 8 ∧ Zs Q s z p i d.dmem ∧ i + 8 ≤ N) :=
    fun i r ↦ T.good1 s8 al8 fun g d h ↦ ⟨h.1, by rw [h.2.1, Nat.mul_comm 8 s]; exact part h.2.2.2.2.2 (by decide)⟩
  have G1 : ∀ i r, Good x k a1 new (fun g d ↦ Gh y t o b g ∧ g 110 = p + BitVec.ofNat 64 (s * i) ∧ (g 112).toNat = r + 1 ∧ Zs Q s z p i d.dmem ∧ i + 1 ≤ N) :=
    fun i r ↦ T.good1 s1 al1 fun g d h ↦ ⟨h.1, by have := part (i := i) (n := 1) h.2.2.2.2 (by decide); rw [Nat.mul_one] at this; rw [h.2.1]; exact this⟩
  have GE : 0 < N → Good x k aE new (fun g d ↦ Gh y t o b g ∧ g 110 = p + BitVec.ofNat 64 (s * (N - 1)) ∧ Zs Q s z p (N - 1) d.dmem) :=
    fun h0 ↦ T.good1 sE alE fun g d h ↦ ⟨h.1, by have := part (i := N - 1) (n := 1) (by omega) (by decide); rw [Nat.mul_one] at this; rw [h.2.1]; exact this⟩
  -- the region of a turn
  have hlim : ∀ {A : Cut2} {g : Nat → BitVec 64} {d : MachineData} {n i : Nat} {h : DataMem → Prop} {new' : List (BitVec 64 × Nat)}, Walk.Shape { L0 with words := W } [] [] [(110, s * n)] A → g 110 = p + BitVec.ofNat 64 (s * i) →
      Hp x new d → i + n ≤ N → 0 < n → ∀ q, InLim (A.envAt k g d) [(33, 0, s * n)] q → InRange (p + BitVec.ofNat 64 (s * i)) (s * n) q := fun {A g d n i _ _} hA hg hp hin hn q hq ↦ by
    obtain ⟨t', ht, bb, sz, hh, e1, e2⟩ := hq
    obtain rfl := List.mem_singleton.mp ht
    have : (A.envAt k g d).regions[33]? = some (g 110, s * n) := by show (A.regions g)[33]? = _; rw [Cut.regions_get, hA.rs]; rfl
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (this.symm.trans hh))
    rw [hg] at e1 e2
    have hw := (Bl.byte hp (part hin hn)).1
    exact (inRange_iff hw).2 ⟨by simpa only [Nat.add_zero] using e1, e2⟩
  have R1 : ∀ r i (g : Nat → BitVec 64) st, i + (r + 1) = N - 1 → HAt x k a1 new (fun g d ↦ Gh y t o b g ∧ g 110 = p + BitVec.ofNat 64 (s * i) ∧ (g 112).toNat = r + 1 ∧ Zs Q s z p i d.dmem) g st →
      Eventually (x.c.tr (new ++ x.old)) (fun st' ↦ ∃ g', HAt x k aE new (fun g d ↦ Gh y t o b g ∧ g 110 = p + BitVec.ofNat 64 (s * (N - 1)) ∧ Zs Q s z p (N - 1) d.dmem) g' st') st := by
    intro r
    induction r with
    | zero =>
      intro i g st hi h
      obtain ⟨hg, h110, h112, hZ⟩ := h.p
      have hw := h.hp.noWrap hbl
      have hc : c1.eval (a1.envAt k g st.data) = false := by rw [nb_eval _ (by unfold c1; num_simp; omega)]; unfold c1; num_simp; omega
      refine h.walk T.ok T.pc w1 ⟨trivial, trivial, trivial⟩ ⟨fun st' ⟨_, hcd, _⟩ ↦ absurd (hc.symm.trans hcd.1) (by decide), fun st' hl ↦ .done _ ⟨gOf (σ1 s) (a1.envAt k g st.data), ?_⟩, trivial⟩
      refine h.to T.ok (GE (by omega)) T.F hl e5 fun hp' hsm ↦ ?_
      have e110 : gOf (σ1 s) (a1.envAt k g st.data) 110 = p + BitVec.ofNat 64 (s * (i + 1)) := by
        show BinOp.apply .add .W64 (BitVec.ofNat 64 s) (g 110) = _
        rw [ChunkWalk.add64, h110, BitVec.add_comm, shift_add, Nat.mul_succ]
      have hiN : i + 1 = N - 1 := by omega
      refine ⟨hg.next rfl (by intro p hp h93; simp only [σ1, List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> omega), by rw [e110, hiN], ?_⟩
      rw [← hiN]
      have hL := hlim (A := a1) (n := 1) (h := Q) (new' := new) (d := st.data) (by rw [Nat.mul_one]; exact s1) h110 h.hp (by omega) (by decide)
      rw [Nat.mul_one] at hL
      refine hZ.next hz hbl hw (by omega) hsm (by rw [Nat.mul_one]; exact hL) hQ ?_
      have := zeros_at o5 ⟨hz, hs8, hs0, hs32⟩ hl.1 (show (a1.envAt k g st.data).regions[33]? = some (g 110, s) from by show (a1.regions g)[33]? = _; rw [Cut.regions_get, s1.rs]; rfl) (by omega)
      rwa [h110] at this
    | succ r ih =>
      intro i g st hi h
      obtain ⟨hg, h110, h112, hZ⟩ := h.p
      have hw := h.hp.noWrap hbl
      have hc : c1.eval (a1.envAt k g st.data) = true := by rw [nb_eval _ (by unfold c1; num_simp; omega)]; unfold c1; num_simp; omega
      refine h.walk T.ok T.pc w1 ⟨trivial, trivial, trivial⟩ ⟨fun st' hl ↦ ?_, fun st' ⟨_, hcd, _⟩ ↦ absurd (hc.symm.trans hcd.1) (by decide), trivial⟩
      have e110 : gOf (σ1 s) (a1.envAt k g st.data) 110 = p + BitVec.ofNat 64 (s * (i + 1)) := by
        show BinOp.apply .add .W64 (BitVec.ofNat 64 s) (g 110) = _
        rw [ChunkWalk.add64, h110, BitVec.add_comm, shift_add, Nat.mul_succ]
      have e112 : (gOf (σ1 s) (a1.envAt k g st.data) 112).toNat = r + 1 := by
        show (Sym.eval (a1.envAt k g st.data) (.bin .sub .W64 (.var 112) (.lit 1))).toNat = _
        rw [nv_eval _ (by num_simp; omega)]
        num_simp
        rw [BitVec.toNat_ofNat]; omega
      refine ih (i + 1) _ st' (by omega) ((h.to T.ok (G1 (i + 1) r) T.F hl e4 fun hp' hsm ↦ ?_).imp fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩)
      refine ⟨hg.next rfl (by intro p hp h93; simp only [σ1, List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> omega), e110, e112, ?_, by omega⟩
      have hL := hlim (A := a1) (n := 1) (h := Q) (new' := new) (d := st.data) (by rw [Nat.mul_one]; exact s1) h110 h.hp (by omega) (by decide)
      rw [Nat.mul_one] at hL
      refine hZ.next hz hbl hw (by omega) hsm (by rw [Nat.mul_one]; exact hL) hQ ?_
      have := zeros_at o4 ⟨hz, hs8, hs0, hs32⟩ hl.1 (show (a1.envAt k g st.data).regions[33]? = some (g 110, s) from by show (a1.regions g)[33]? = _; rw [Cut.regions_get, s1.rs]; rfl) (by omega)
      rwa [h110] at this
  refine ⟨fun r ↦ ?_, R1⟩
  have step : ∀ (r i : Nat) (g : Nat → BitVec 64) (st st' : MachineState) (h : HAt x k a8 new (fun g d ↦ Gh y t o b g ∧ g 110 = p + BitVec.ofNat 64 (s * i) ∧ (g 111).toNat = 8 * (r + 1) ∧
        (g 112).toNat = (N - 1) % 8 ∧ Zs Q s z p i d.dmem) g st) (hi : i + 8 * (r + 1) + (N - 1) % 8 = N - 1) (S : SState) (hm : Match (a8.envAt k g st.data) S st'.data) (hoz : zeros S s z 8 = true)
        (hsm : Same x new st.data.dmem st'.data.dmem (InLim (a8.envAt k g st.data) [(33, 0, 8 * s)])),
      Gh y t o b (gOf (σ8 s) (a8.envAt k g st.data)) ∧ gOf (σ8 s) (a8.envAt k g st.data) 110 = p + BitVec.ofNat 64 (s * (i + 8)) ∧ (gOf (σ8 s) (a8.envAt k g st.data) 111).toNat = 8 * r ∧
        (gOf (σ8 s) (a8.envAt k g st.data) 112).toNat = (N - 1) % 8 ∧ Zs Q s z p (i + 8) st'.data.dmem := by
    intro r i g st st' h hi S hm hoz hsm
    obtain ⟨hg, h110, h111, h112, hZ⟩ := h.p
    have hw := h.hp.noWrap hbl
    refine ⟨hg.next rfl (by intro p hp h93; simp only [σ8, List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> omega), ?_, ?_, h112, ?_⟩
    · show BinOp.apply .add .W64 (BitVec.ofNat 64 (8 * s)) (g 110) = _
      rw [ChunkWalk.add64, h110, BitVec.add_comm, shift_add, Nat.mul_add, Nat.mul_comm 8 s]
    · show (Sym.eval (a8.envAt k g st.data) (.bin .add .W64 (.lit 18446744073709551608) (.var 111))).toNat = _
      rw [nv_eval _ (by num_simp; omega)]
      num_simp
      rw [BitVec.toNat_ofNat]; omega
    · have hL := hlim (A := a8) (n := 8) (h := Q) (new' := new) (d := st.data) (by rw [Nat.mul_comm s 8]; exact s8) h110 h.hp (by omega) (by decide)
      refine hZ.next hz hbl hw (by omega) hsm (by rw [Nat.mul_comm s 8] at hL ⊢; exact hL) hQ ?_
      have := zeros_at hoz ⟨hz, hs8, hs0, hs32⟩ hm (show (a8.envAt k g st.data).regions[33]? = some (g 110, 8 * s) from by show (a8.regions g)[33]? = _; rw [Cut.regions_get, s8.rs]; rfl) (by omega)
      rwa [h110] at this
  induction r with
  | zero =>
    intro i g st hi h
    obtain ⟨hg, h110, h111, h112, hZ⟩ := h.p
    have hc : c8.eval (a8.envAt k g st.data) = false := by rw [nb_eval _ (by unfold c8; num_simp; omega)]; unfold c8; num_simp; omega
    have hcz : cz.eval (a8.envAt k g st.data) = decide ((N - 1) % 8 = 0) := by rw [nb_eval _ (by unfold cz; num_simp; omega)]; unfold cz; num_simp; rw [h112]
    refine h.walk T.ok T.pc w8 ⟨trivial, trivial, trivial, trivial⟩ ⟨fun st' ⟨_, hcd, _⟩ ↦ absurd (hc.symm.trans hcd.1) (by decide), fun st' hl ↦ ?_, fun st' hl ↦ ?_, trivial⟩
    · have h0 : (N - 1) % 8 = 0 := of_decide_eq_true (hcz.symm.trans hl.2.1.1)
      refine .done _ ⟨_, h.to T.ok (GE (by omega)) T.F hl e2 fun hp' hsm ↦ ?_⟩
      obtain ⟨a1, a2, -, -, a5⟩ := step 0 i g st st' h hi _ hl.1 o2 hsm
      rw [show i + 8 = N - 1 by omega] at a2 a5
      exact ⟨a1, a2, a5⟩
    · have h0 : ¬ (N - 1) % 8 = 0 := of_decide_eq_false (hcz.symm.trans hl.2.1.1)
      refine R1 ((N - 1) % 8 - 1) (i + 8) _ st' (by omega) ((h.to T.ok (G1 (i + 8) ((N - 1) % 8 - 1)) T.F hl e3 fun hp' hsm ↦ ?_).imp fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩)
      obtain ⟨a1, a2, -, a4, a5⟩ := step 0 i g st st' h hi _ hl.1 o3 hsm
      exact ⟨a1, a2, by rw [a4]; omega, a5, by omega⟩
  | succ r ih =>
    intro i g st hi h
    obtain ⟨hg, h110, h111, h112, hZ⟩ := h.p
    have hc : c8.eval (a8.envAt k g st.data) = true := by rw [nb_eval _ (by unfold c8; num_simp; omega)]; unfold c8; num_simp; omega
    refine h.walk T.ok T.pc w8 ⟨trivial, trivial, trivial, trivial⟩ ⟨fun st' hl ↦ ?_, fun st' ⟨_, hcd, _⟩ ↦ absurd (hc.symm.trans hcd.2.1) (by decide),
      fun st' ⟨_, hcd, _⟩ ↦ absurd (hc.symm.trans hcd.2.1) (by decide), trivial⟩
    refine ih (i + 8) _ st' (by omega) ((h.to T.ok (G8 (i + 8) r) T.F hl e1 fun hp' hsm ↦ ?_).imp fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩)
    obtain ⟨a1, a2, a3, a4, a5⟩ := step (r + 1) i g st st' h hi _ hl.1 o1 hsm
    exact ⟨a1, a2, a3, a4, a5, by omega⟩

end

end

end ProverX64V3Clmul.Whir.Project.Body
