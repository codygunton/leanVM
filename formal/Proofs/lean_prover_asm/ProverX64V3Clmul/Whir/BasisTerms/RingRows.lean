module

public import ProverX64V3Clmul.Whir.BasisTerms.RingProd

/-!
# `Terms::lift`'s blocks: the values of a block of `64`

- `f7_63`, `split_next`, `splits`: each product's bytes, the first `16` to one array and the last `8` to another.
- `look_next`, `looks`: each row's value by the byte tables.
- `c72_91`: the `memset` of the values that a block of `32` does not fill. So the block's values are complete (`Qv9`, `Mv`).
-/

namespace ProverX64V3Clmul.Whir.BasisTerms

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters ProverAsm.Runtime ProverX64V3Clmul.Whir.Chunks ProverX64V3Clmul.Whir.ChunkWalk
  ProverX64V3Clmul.Whir.Kernels
open ProverX64V3Clmul.Whir.BasisTermsClosure02 (code)
open ProverAsm.Statement.Whir (EsAt)
open ProverAsm.Model.Whir.StackOpen (RingWeight)
open ProverAsm.Contract.Whir (lookupTables)

@[expose] public section

/-- The word of a product that the tail holds, and a row's value. -/
def tailW (D : Dat) (h i d b : Nat) (x _ : Nat) : BitVec 64 := limb (prodE (rg D i) h d b x) 2
def valE (D : Dat) (h i d b x : Nat) : E := (⟨(rg D i).w, []⟩ : RingWeight).apply (prodE (rg D i) h d b x)
def valW (D : Dat) (h i d b : Nat) (x l : Nat) : BitVec 64 := limb (valE D h i d b x) l

/-- The place and the size of the values that a block of `32` does not fill. -/
def Qf (D : Dat) (m : MachineData) (i b : Nat) (g : Nat → BitVec 64) : Prop :=
  g 116 = lc m (3504 + 24 * segN (rg D i) b) ∧ (segN (rg D i) b = 32 → g 117 = BitVec.ofNat 64 768)

/-- **The rows `2 t` and `2 t + 1`** are next to split. -/
def Q63 (A : BasisTermsAt) (D : Dat) (m : MachineData) (h i d b t : Nat) (g : Nat → BitVec 64) : Prop :=
  Qbk A D h i d b g ∧ Qf D m i b g ∧ 2 * t < segN (rg D i) b ∧ g 115 = BitVec.ofNat 64 (segN (rg D i) b) ∧ g 112 = BitVec.ofNat 64 (2 * t) ∧ g 113 = lc m (2008 + 48 * t) ∧
    g 114 = lc m (5056 + 32 * t) ∧ g 122 = lc m (1968 + 48 * t) ∧ g 123 = lc m (5040 + 32 * t) ∧ g 124 = lc m (1448 + 16 * t)
def M63 (m : MachineData) (D : Dat) (h i d b t : Nat) (_ : Nat → BitVec 64) (d' : DataMem) : Prop :=
  Arr m d' 1968 3 (2 * t) (segN (rg D i) b) (prodW D h i d b) ∧ Arr m d' 5040 2 0 (2 * t) (prodW D h i d b) ∧ Arr m d' 1448 1 0 (2 * t) (tailW D h i d b)
abbrev T63 (t : Nat) : List Part := [(42, 1448, 0), (122, 48, 1968 + 48 * t), (123, 32, 5040 + 32 * t), (124, 16, 1448 + 16 * t)]

/-- **The row `r`** is next to look up. -/
def Q69 (A : BasisTermsAt) (D : Dat) (m : MachineData) (h i d b r : Nat) (g : Nat → BitVec 64) : Prop :=
  Qbk A D h i d b g ∧ Qf D m i b g ∧ g 125 = BitVec.ofNat 64 (segN (rg D i) b / 8) ∧ r < segN (rg D i) b ∧ g 119 = BitVec.ofNat 64 r ∧ g 120 = lc m (5055 + 16 * r) ∧
    g 121 = lc m (3520 + 24 * r) ∧ g 122 = lc m (3504 + 24 * r) ∧ g 123 = lc m (5040 + 16 * r) ∧ g 124 = lc m (1448 + 8 * r)
def M69 (m : MachineData) (D : Dat) (h i d b r : Nat) (_ : Nat → BitVec 64) (d' : DataMem) : Prop :=
  Arr m d' 5040 2 r (segN (rg D i) b) (prodW D h i d b) ∧ Arr m d' 1448 1 r (segN (rg D i) b) (tailW D h i d b) ∧ Arr m d' 3504 3 0 r (valW D h i d b)
abbrev T69 (r : Nat) : List Part := [(42, 1448, 0), (123, 16, 5040 + 16 * r), (124, 8, 1448 + 8 * r), (122, 24, 3504 + 24 * r)]

/-- **The values are complete.** -/
def Mv (m : MachineData) (D : Dat) (h i d b : Nat) (_ : Nat → BitVec 64) (d' : DataMem) : Prop := Arr m d' 3504 3 0 (segN (rg D i) b) (valW D h i d b)
def Qv8 (A : BasisTermsAt) (D : Dat) (m : MachineData) (h i d b : Nat) (g : Nat → BitVec 64) : Prop :=
  Qbk A D h i d b g ∧ Qf D m i b g ∧ g 125 = BitVec.ofNat 64 (segN (rg D i) b / 8) ∧ segN (rg D i) b = 32
def Qv9 (A : BasisTermsAt) (D : Dat) (h i d b : Nat) (g : Nat → BitVec 64) : Prop :=
  Qbk A D h i d b g ∧ g 125 = BitVec.ofNat 64 (segN (rg D i) b / 8) ∧ g 130 = 0#64 ∧ g 131 = BitVec.ofNat 64 (segN (rg D i) b)

end

public section

variable [Host] {tr : MachineState → (MachineState → Prop) → Prop} {rt : Runtime} {k : Nat} {A : BasisTermsAt} {D : Dat} {nB : Nat} {N : New} {c : Claim}
  {m : MachineData} {S h i d b t r a e n : Nat} {dT : DataMem} {B : Cut2} {Q : (Nat → BitVec 64) → Prop} {M : (Nat → BitVec 64) → DataMem → Prop} {g : Nat → BitVec 64}
  {st st' : MachineState}

omit [Host] in
theorem parts63 (h42 : g 42 = locP m) (ht : 2 * t < 64) (h1 : g 122 = lc m (1968 + 48 * t)) (h2 : g 123 = lc m (5040 + 32 * t)) (h3 : g 124 = lc m (1448 + 16 * t)) : Parts m (T63 t) g := by
  refine ⟨fun u hu ↦ ?_, ?_⟩
  · simp only [T63, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact (parts_loc h42).at_ _ (List.mem_singleton_self _)
    · exact ⟨Nat.zero_lt_succ _, by show 1968 + 48 * t + 48 ≤ 6064; omega, h1⟩
    · exact ⟨Nat.zero_lt_succ _, by show 5040 + 32 * t + 32 ≤ 6064; omega, h2⟩
    · exact ⟨Nat.zero_lt_succ _, by show 1448 + 16 * t + 16 ≤ 6064; omega, h3⟩
  · simp only [T63, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, false_implies, implies_true, List.Pairwise.nil, and_true]
    omega

omit [Host] in
theorem parts69 (h42 : g 42 = locP m) (ht : r < 64) (h1 : g 122 = lc m (3504 + 24 * r)) (h2 : g 123 = lc m (5040 + 16 * r)) (h3 : g 124 = lc m (1448 + 8 * r)) : Parts m (T69 r) g := by
  refine ⟨fun u hu ↦ ?_, ?_⟩
  · simp only [T69, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact (parts_loc h42).at_ _ (List.mem_singleton_self _)
    · exact ⟨Nat.zero_lt_succ _, by show 5040 + 16 * r + 16 ≤ 6064; omega, h2⟩
    · exact ⟨Nat.zero_lt_succ _, by show 1448 + 8 * r + 8 ≤ 6064; omega, h3⟩
    · exact ⟨Nat.zero_lt_succ _, by show 3504 + 24 * r + 24 ≤ 6064; omega, h1⟩
  · simp only [T69, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, false_implies, implies_true, List.Pairwise.nil, and_true]
    omega

omit [Host] in
theorem al63 [Kraken.Labels] {env : Env} (hq : Q63 A D m h i d b t env.vars) (b13 : env.base 13 = lc m 0) (b14 : env.base 14 = env.vars 122) (b15 : env.base 15 = env.vars 123) (b16 : env.base 16 = env.vars 124) :
    ∀ q ∈ [((.var 113 : Sym), 14, (40 : Int)), (.var 114, 15, 16), (add (.ptr 13 8) (mul (.var 112) 8), 16, -1440)], q.1.eval env = env.base q.2.1 + BitVec.ofInt 64 q.2.2 := fun q hq' ↦ by
  obtain ⟨-, -, -, -, h112, h113, h114, h122, h123, h124⟩ := hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
  rcases hq' with rfl | rfl | rfl
  · show env.vars 113 = env.base 14 + BitVec.ofNat 64 40
    rw [h113, b14, h122, lc, lc, add_ofNat_add]; congr 2; omega
  · show env.vars 114 = env.base 15 + BitVec.ofNat 64 16
    rw [h114, b15, h123, lc, lc, add_ofNat_add]; congr 2; omega
  · show BinOp.apply .add .W64 (env.base 13 + BitVec.ofInt 64 8) ((mul (.var 112) 8).eval env) = env.base 16 + BitVec.ofInt 64 (-1440)
    rw [mul_eval (show (Sym.var 112).eval env = _ from h112), b13, b16, h124, add64, lc, lc]
    bv_omega

omit [Host] in
theorem al69 [Kraken.Labels] {env : Env} (hq : Q69 A D m h i d b r env.vars) (b13 : env.base 13 = env.vars 74) (b14 : env.base 14 = env.vars 75) (b15 : env.base 15 = lc m 0)
    (b16 : env.base 16 = env.vars 123) (b17 : env.base 17 = env.vars 124) (b18 : env.base 18 = env.vars 122) :
    ∀ q ∈ tablesA 13 ++ [(.var 120, 16, 15), (.var 121, 18, 16), (add (.ptr 15 8) (mul (.var 119) 8), 17, -1440)], q.1.eval env = env.base q.2.1 + BitVec.ofInt 64 q.2.2 := fun q hq' ↦ by
  obtain ⟨-, -, -, -, h119, h120, h121, h122, h123, h124⟩ := hq
  have T : ∀ (v s n : Nat), env.base s = env.vars v → (add (.var v) (.lit n)).eval env = env.base s + BitVec.ofInt 64 (n : Int) := fun v s n hb ↦ by
    show BinOp.apply .add .W64 (env.vars v) (BitVec.ofNat 64 n) = _
    rw [add64, hb, BitVec.ofInt_natCast]
  simp only [tablesA, List.mem_append, List.mem_cons, List.mem_map, List.not_mem_nil, or_false] at hq'
  rcases hq' with ((rfl | rfl | ⟨j, -, rfl⟩) | ⟨j, -, rfl⟩) | rfl | rfl | rfl
  · exact b13.symm.trans (BitVec.add_zero _).symm
  · exact b14.symm.trans (BitVec.add_zero _).symm
  · exact T _ _ _ b13
  · exact T _ _ _ b14
  · show env.vars 120 = env.base 16 + BitVec.ofNat 64 15
    rw [h120, b16, h123, lc, lc, add_ofNat_add]; congr 2; omega
  · show env.vars 121 = env.base 18 + BitVec.ofNat 64 16
    rw [h121, b18, h122, lc, lc, add_ofNat_add]; congr 2; omega
  · show BinOp.apply .add .W64 (env.base 15 + BitVec.ofInt 64 8) ((mul (.var 119) 8).eval env) = env.base 17 + BitVec.ofInt 64 (-1440)
    rw [mul_eval (show (Sym.var 119).eval env = _ from h119), b15, b17, h124, add64, lc, lc]
    bv_omega

/-- The byte tables in memory. -/
theorem tabs_at {d' : DataMem} (hs : (jobN A D nB N).Src d') (hi : i < D.rings.length) :
    EsAt d' (A.t0 i) (lookupTables ((rg D i).w.extract 0 128)) ∧ EsAt d' (A.t1 i) (lookupTables ((rg D i).w.extract 128 192)) := by
  have H : ∀ {p : BitVec 64} {xs : List E}, (p, xs.flatMap E.toBytes) ∈ ringBlks A (rg D i) i → EsAt d' p xs := fun {p xs} h ↦ by
    obtain ⟨h1, h2⟩ := hs.2.1 _ (mem_rblk (A := A) hi h)
    have hl : (xs.flatMap E.toBytes).length = 24 * xs.length := by simp [List.length_flatMap, length_eBytes, Nat.mul_comm]
    simp only [hl] at h1
    exact ⟨h1, h2⟩
  exact ⟨H (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))), H (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))⟩

theorem rx_tab (R : Rn tr rt k A D nB N c m S) (hi : i < D.rings.length) (h0 : g 74 = A.t0 i) (h1 : g 75 = A.t1 i) :
    ∀ p ∈ [(74, 99456), (75, 49728)], RdReg (Xc A D nB N c m S) (g p.1) p.2 := fun p hp ↦ by
  have hw := (ring_shape R.h.inv.src hi).w
  have H : ∀ {p : BitVec 64} {xs : List E} {n : Nat}, (p, xs.flatMap E.toBytes) ∈ ringBlks A (rg D i) i → 24 * xs.length = n → 0 < n → RdReg (Xc A D nB N c m S) p n := fun {p xs n} h hn h0 ↦ by
    have hl : (xs.flatMap E.toBytes).length = 24 * xs.length := by simp [List.length_flatMap, length_eBytes, Nat.mul_comm]
    have := blk_reg R.h (mem_rblk (A := A) hi h) (o := 0) (n := n) (by rw [hl]; omega) h0
    rwa [BitVec.add_zero] at this
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · simp only [h0]
    exact H (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) (by rw [lookup_len, Array.size_extract, hw]; decide) (by decide)
  · simp only [h1]
    exact H (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))) (by rw [lookup_len, Array.size_extract, hw]; decide) (by decide)

/-! ## The rows' bytes -/

omit [Host] in
theorem Qf.keep [Kraken.Labels] {env : Env} {σ : List (Nat × Sym)} (hq : Qf D m i b env.vars) (hσ : free σ [116, 117] = true) : Qf D m i b (gOf σ env) := by
  have h : ∀ j ∈ [116, 117], gOf σ env j = env.vars j := fun j hj ↦ gOf_none (Option.isNone_iff_eq_none.mp (List.all_eq_true.mp hσ j hj))
  exact ⟨(h 116 (by decide)).trans hq.1, fun e ↦ (h 117 (by decide)).trans (hq.2 e)⟩

/-- **From the products to their bytes.** -/
theorem f7_63 (R : Rn tr rt k A D nB N c m S) (hh : h < c.stop) (hA : At k A D nB N c m S cF7 dT a e (Qbk A D h i d b) (M4 m D h i d b (segN (rg D i) b)) g st) :
    Eventually tr (fun st' ↦ ∃ g', At k A D nB N c m S c63 dT a e (Q63 A D m h i d b 0) (M63 m D h i d b 0) g' st') st := by
  obtain ⟨⟨hq, hsg⟩, hb⟩ := hA.p.1.q
  have hT := parts_loc (g42 hA)
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩ := seg_nums R hh hsg
  have hr := ring_shape R.h.inv.src hsg.ix
  have hN := segN_or hr hb
  have hNn : segN (rg D i) b = 32 ∨ segN (rg D i) b = 64 := hN.imp (·.1) (·.1)
  obtain ⟨r1, r2, r3, r4⟩ := sub_le hb
  have v : ∀ {j x : Nat}, j ∈ lM → W A D h i d b j = BitVec.ofNat 64 x → x < 2 ^ 64 → Nm (cF7.envAt k g st.data) (.var j) x := fun hj e hx ↦ ⟨(hq _ hj).trans e, hx⟩
  have n85 := v (j := 85) (x := segL (rg D i)) (by decide) rfl (by omega)
  have n95 := v (j := 95) (x := segRem (rg D i) b) (by decide) rfl (by omega)
  have n102 := v (j := 102) (x := 64 * b) (by decide) rfl (by omega)
  have n96 := v (j := 96) (x := segN (rg D i) b) (by decide) rfl (by omega)
  have n101 := v (j := 101) (x := segN (rg D i) b) (by decide) rfl (by omega)
  have n104 := v (j := 104) (x := 24 * segN (rg D i) b) (by decide) rfl (by omega)
  have c1 := ev_not (n95.ult (Nm.lit 2 (by decide)))
  have c2 := ev_not (n85.eq n102)
  have c3 := ev32_and n96.1 hNn
  refine walkT (T := P0) R ⟨rfl, rfl, rfl, rfl⟩ hA hT (by simp) wF7 ⟨trivial, trivial, trivial, trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ ?_,
    fun st' ⟨_, hcd, _⟩ ↦ absurd (show ¬ segRem (rg D i) b < 2 by omega) (of_decide_eq_false (c1.symm.trans hcd.1)),
    fun st' ⟨_, hcd, _⟩ ↦ absurd (show ¬ segL (rg D i) = 64 * b by omega) (of_decide_eq_false (c2.symm.trans hcd.1)), fun st' ⟨_, hcd, _⟩ ↦ absurd (c3.symm.trans hcd.1).symm Bool.false_ne_true, trivial⟩
  have pt : ∀ o : Nat, (Sym.ptr 13 (o : Int)).eval (cF7.envAt k g st.data) = lc m o := fun o ↦ by
    rw [ev_ptr]; exact congrArg (· + BitVec.ofNat 64 o) (g42 hA)
  have hQ' : Q63 A D m h i d b 0 (gOf σF63 (cF7.envAt k g st.data)) := by
    refine ⟨⟨⟨hq.keep (env := cF7.envAt k g st.data) (by decide), hsg⟩, hb⟩, ⟨?_, fun h32 ↦ ?_⟩, by omega, (n32 n101.1 hNn).2.2.2.2.1, rfl, pt 2008, pt 5056, pt 1968, pt 5040, pt 1448⟩
    · show BinOp.apply .add .W64 (BitVec.ofNat 64 3496) (BinOp.apply .add .W64 ((Sym.ptr 13 (8 : Nat)).eval (cF7.envAt k g st.data)) (g 104)) = _
      rw [pt 8, show g 104 = _ from n104.1, add64, add64, lc, lc, add_ofNat_add, BitVec.add_comm, add_ofNat_add]; congr 2; omega
    · have h103 : g 103 = _ := hq 103 (by decide)
      simp only [W, h32] at h103
      show (add (mul (x3 (.bin .shr .W64 (.var 103) (.lit 4))) 8) (.lit 24)).eval (cF7.envAt k g st.data) = _
      simp only [add, mul, x3, Sym.eval, show (cF7.envAt k g st.data).vars 103 = _ from h103]
      decide
  exact .done _ ⟨_, goT (T := P0) (T' := T63 0) (M' := M63 m D h i d b 0) R ⟨rfl, rfl, rfl, rfl⟩ (Lay.cutL_shape ..) hA hT hm hpc eF63
    (parts63 (by have h := g42 hA; exact h) (by decide) hQ'.2.2.2.2.2.2.2.1 hQ'.2.2.2.2.2.2.2.2.1 hQ'.2.2.2.2.2.2.2.2.2) (by simp)
    (al63 (env := c63.envAt k (gOf σF63 (cF7.envAt k g st.data)) st'.data) hQ' ((show _ = g 42 from rfl).trans ((g42 hA).trans (BitVec.add_zero _).symm)) rfl rfl rfl) (fun _ hq ↦ by cases hq) hQ'
    ⟨Arr.keep hA.p.2 fun x h1 h2 ↦ keep_at (T := P0) (ex := []) R hA ⟨rfl, rfl, rfl, rfl⟩ hT (by simp) hm eF63 (by omega) fun u hu ↦ by
      obtain rfl := List.mem_singleton.mp hu; exact .inr (by show 0 + 1448 ≤ x; omega), Arr.nil, Arr.nil⟩⟩

/-- **Two rows are split**: the next two, or the rows' values. -/
theorem split_next (R : Rn tr rt k A D nB N c m S) (hh : h < c.stop) (hA : At k A D nB N c m S c63 dT a e (Q63 A D m h i d b t) (M63 m D h i d b t) g st) :
    Eventually tr (fun st' ↦ ∃ g', (2 * (t + 1) < segN (rg D i) b ∧ At k A D nB N c m S c63 dT a e (Q63 A D m h i d b (t + 1)) (M63 m D h i d b (t + 1)) g' st') ∨
      At k A D nB N c m S c69 dT a e (Q69 A D m h i d b 0) (M69 m D h i d b 0) g' st') st := by
  have hQ := hA.p.1.q
  obtain ⟨⟨⟨hq, hsg⟩, hb⟩, hf, ht, h115, h112, h113, h114, h122, h123, h124⟩ := hA.p.1.q
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩ := seg_nums R hh hsg
  have hr := ring_shape R.h.inv.src hsg.ix
  have hNn : segN (rg D i) b = 32 ∨ segN (rg D i) b = 64 := (segN_or hr hb).imp (·.1) (·.1)
  obtain ⟨r1, r2, r3, r4⟩ := sub_le hb
  have hT := parts63 (g42 hA) (by omega) h122 h123 h124
  have v : ∀ {j x : Nat}, j ∈ lM → W A D h i d b j = BitVec.ofNat 64 x → x < 2 ^ 64 → Nm (c63.envAt k g st.data) (.var j) x := fun hj e hx ↦ ⟨(hq _ hj).trans e, hx⟩
  have n132 := v (j := 132) (x := 16) (by decide) rfl (by omega)
  have n133 := v (j := 133) (x := 8) (by decide) rfl (by omega)
  have n101 := v (j := 101) (x := segN (rg D i) b) (by decide) rfl (by omega)
  have n135 := v (j := 135) (x := segN (rg D i) b) (by decide) rfl (by omega)
  have n115 : Nm (c63.envAt k g st.data) (.var 115) (segN (rg D i) b) := ⟨h115, by omega⟩
  have n112 : Nm (c63.envAt k g st.data) (.var 112) (2 * t) := ⟨h112, by omega⟩
  have n2 := (Nm.lit (env := c63.envAt k g st.data) 2 (by decide)).add n112 (by omega)
  have c0 := ev_not (n115.eq n2)
  have c1 := ev_not (n132.eq (Nm.lit 16 (by decide)))
  have c2 := ev_not (n133.eq (Nm.lit 8 (by decide)))
  have c3 := ev8 n101.1 hNn
  -- what the stores leave
  have hM : ∀ {st' : MachineState} {U : SState} {σ : List (Nat × Sym)} {B : Cut2}, Match (c63.envAt k g st.data) U st'.data → splitOk U = true →
      edgeS L [] (loc ++ [(122, 48), (123, 32), (124, 16)]) σ c63 B U = true → M63 m D h i d b (t + 1) g st'.data.dmem := fun {st' U σ B} hm hsp hok ↦ by
    obtain ⟨m1, m2, m3⟩ := hA.p.2
    simp only [splitOk, Bool.and_eq_true] at hsp
    have ld : ∀ y < 2, ∀ l < 3, (c63.envAt k g st.data).load 14 (24 * y + 8 * l) 8 = prodW D h i d b (2 * t + y) l := fun y hy l hl ↦
      Arr.load (env := c63.envAt k g st.data) m1 (r := 14) (p := 1968 + 48 * t) h122 (by omega) (by omega) hl (by omega)
    have kp : ∀ x, x < 6064 → (∀ u ∈ T63 t, x < u.2.2 ∨ u.2.2 + u.2.1 ≤ x) → st'.data.dmem.get? (lc m x) = st.data.dmem.get? (lc m x) := fun x hx hn ↦
      keep_at (T := T63 t) (ex := []) R hA ⟨rfl, rfl, rfl, rfl⟩ hT (by simp) hm hok hx hn
    have four : ∀ {x : Nat}, 1448 ≤ x → (x < 1968 + 48 * t ∨ 2016 + 48 * t ≤ x) → (x < 5040 + 32 * t ∨ 5072 + 32 * t ≤ x) → (x < 1448 + 16 * t ∨ 1464 + 16 * t ≤ x) →
        ∀ u ∈ T63 t, x < u.2.2 ∨ u.2.2 + u.2.1 ≤ x := fun h1 h2 h3 h4 u hu ↦ by
      simp only [T63, List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl <;> simp only <;> omega
    refine ⟨Arr.keep (m1.sub (by omega) (Nat.le_refl _)) fun x h1 h2 ↦ kp x (by omega) (four (by omega) (by omega) (by omega) (by omega)),
      Arr.app (mid := 2 * t) (Arr.keep m2 fun x h1 h2 ↦ kp x (by omega) (four (by omega) (by omega) (by omega) (by omega)))
        (Arr.of_bytes (n := 2) (p := g 123) (N := 32) (F := fun j ↦ (c63.envAt k g st.data).load 14 (24 * (j / 2) + 8 * (j % 2)) 8)
          (fun i hi ↦ stored_get hm hsp.1 (N := 32) rfl (Nat.le_refl _) hi) (by rw [h123]; congr 1; omega) (by omega) fun x h1 h2 l hl ↦ ?_),
      Arr.app (mid := 2 * t) (Arr.keep m3 fun x h1 h2 ↦ kp x (by omega) (four (by omega) (by omega) (by omega) (by omega)))
        (Arr.of_bytes (n := 1) (p := g 124) (N := 16) (F := fun j ↦ (c63.envAt k g st.data).load 14 (24 * j + 16) 8)
          (fun i hi ↦ stored_get hm hsp.2 (N := 16) rfl (Nat.le_refl _) hi) (by rw [h124]; congr 1; omega) (by omega) fun x h1 h2 l hl ↦ ?_)⟩
    · rw [show (2 * (x - 2 * t) + l) / 2 = x - 2 * t by omega, show (2 * (x - 2 * t) + l) % 2 = l by omega, ld _ (by omega) l (by omega), show 2 * t + (x - 2 * t) = x by omega]
    · obtain rfl : l = 0 := by omega
      rw [show 24 * (1 * (x - 2 * t) + 0) + 16 = 24 * (x - 2 * t) + 8 * 2 by omega, ld _ (by omega) 2 (by decide), show 2 * t + (x - 2 * t) = x by omega]
      rfl
  have pt : ∀ o : Nat, (Sym.ptr 13 (o : Int)).eval (c63.envAt k g st.data) = lc m o := fun o ↦ by
    rw [ev_ptr]; exact congrArg (· + BitVec.ofNat 64 o) (g42 hA)
  refine walkT (T := T63 t) R ⟨rfl, rfl, rfl, rfl⟩ hA hT (by simp) wc63 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩ ⟨fun st' ⟨hm, hcd, hpc⟩ ↦ ?_,
    fun st' ⟨_, hcd, _⟩ ↦ absurd rfl (of_decide_eq_true (c1.symm.trans hcd.1)), fun st' ⟨_, hcd, _⟩ ↦ absurd rfl (of_decide_eq_true (c2.symm.trans hcd.1)),
    fun st' ⟨hm, hcd, hpc⟩ ↦ ?_, fun st' ⟨_, hcd, _⟩ ↦ absurd (c3.symm.trans hcd.1).symm Bool.false_ne_true, trivial⟩
  · have h0 := of_decide_eq_true (c0.symm.trans hcd.1)
    have ht' : 2 * (t + 1) < segN (rg D i) b := by omega
    have ad : ∀ {j x n : Nat}, g j = lc m x → BinOp.apply .add .W64 (g j) (BitVec.ofNat 64 n) = lc m (x + n) := fun hj ↦ by rw [hj, add64, lc, add_ofNat_add, lc]
    have ad' : ∀ {j x n : Nat}, g j = lc m x → BinOp.apply .add .W64 (BitVec.ofNat 64 n) (g j) = lc m (x + n) := fun hj ↦ by rw [hj, add64, BitVec.add_comm, lc, add_ofNat_add, lc]
    have hQ' : Q63 A D m h i d b (t + 1) (gOf σB6363 (c63.envAt k g st.data)) :=
      ⟨⟨⟨hq.keep (env := c63.envAt k g st.data) (by decide), hsg⟩, hb⟩, hf.keep (env := c63.envAt k g st.data) (by decide), ht', h115, n2.1.trans (by congr 1; omega),
        (ad' h113).trans (by congr 1), (ad' h114).trans (by congr 1), (ad h122).trans (by congr 1), (ad h123).trans (by congr 1), (ad h124).trans (by congr 1)⟩
    exact .done _ ⟨_, .inl ⟨ht', goT (T := T63 t) (T' := T63 (t + 1)) (M' := M63 m D h i d b (t + 1)) R ⟨rfl, rfl, rfl, rfl⟩ (Lay.cutL_shape ..) hA hT hm hpc eB6363
      (parts63 (by have h := g42 hA; exact h) (by omega) hQ'.2.2.2.2.2.2.2.1 hQ'.2.2.2.2.2.2.2.2.1 hQ'.2.2.2.2.2.2.2.2.2) (by simp)
      (al63 (env := c63.envAt k (gOf σB6363 (c63.envAt k g st.data)) st'.data) hQ' ((show _ = g 42 from rfl).trans ((g42 hA).trans (BitVec.add_zero _).symm)) rfl rfl rfl) (fun _ hq ↦ by cases hq) hQ'
      (hM hm storeSplit.1 eB6363)⟩⟩
  · have h0 : segN (rg D i) b = 2 * (t + 1) := (Decidable.not_not.mp (of_decide_eq_false (c0.symm.trans hcd.2.2.2.1))).trans (by omega)
    obtain ⟨-, m2, m3⟩ := hM hm storeSplit.2 eB6369
    rw [← h0] at m2 m3
    have hQ' : Q69 A D m h i d b 0 (gOf σB6369 (c63.envAt k g st.data)) :=
      ⟨⟨⟨hq.keep (env := c63.envAt k g st.data) (by decide), hsg⟩, hb⟩, hf.keep (env := c63.envAt k g st.data) (by decide), (n32 n135.1 hNn).2.2.2.2.2.2.1, by omega, rfl, pt 5055, pt 3520, pt 3504,
        pt 5040, pt 1448⟩
    exact .done _ ⟨_, .inr (goT (T := T63 t) (T' := T69 0) (M' := M69 m D h i d b 0) R ⟨rfl, rfl, rfl, rfl⟩ (Lay.cutL_shape ..) hA hT hm hpc eB6369
      (parts69 (by have h := g42 hA; exact h) (by decide) hQ'.2.2.2.2.2.2.2.1 hQ'.2.2.2.2.2.2.2.2.1 hQ'.2.2.2.2.2.2.2.2.2) (rx_tab R hsg.ix (hq 74 (by decide)) (hq 75 (by decide)))
      (al69 (env := c69.envAt k (gOf σB6369 (c63.envAt k g st.data)) st'.data) hQ' rfl rfl ((show _ = g 42 from rfl).trans ((g42 hA).trans (BitVec.add_zero _).symm)) rfl rfl rfl) idx_lt hQ'
      ⟨m2, m3, Arr.nil⟩)⟩

/-- **All rows are split.** -/
theorem splits (R : Rn tr rt k A D nB N c m S) (hh : h < c.stop) : ∀ (r t : Nat) (g : Nat → BitVec 64) (st : MachineState), segN (rg D i) b ≤ 2 * (t + r) →
    At k A D nB N c m S c63 dT a e (Q63 A D m h i d b t) (M63 m D h i d b t) g st →
    Eventually tr (fun st' ↦ ∃ g', At k A D nB N c m S c69 dT a e (Q69 A D m h i d b 0) (M69 m D h i d b 0) g' st') st
  | 0, t, g, st, hr, hA => by have := hA.p.1.q.2.2.1; omega
  | r + 1, t, g, st, hr, hA => (split_next R hh hA).bindR fun _ ⟨_, h1⟩ ↦ by
    rcases h1 with ⟨-, h1⟩ | h1
    · exact splits R hh r (t + 1) _ _ (by omega) h1
    · exact .done _ ⟨_, h1⟩

/-! ## The rows' values -/

/-- **A row's value**: the next row, or the block's values are complete. -/
theorem look_next (R : Rn tr rt k A D nB N c m S) (hh : h < c.stop) (hA : At k A D nB N c m S c69 dT a e (Q69 A D m h i d b r) (M69 m D h i d b r) g st) :
    Eventually tr (fun st' ↦ ∃ g', (r + 1 < segN (rg D i) b ∧ At k A D nB N c m S c69 dT a e (Q69 A D m h i d b (r + 1)) (M69 m D h i d b (r + 1)) g' st') ∨
      At k A D nB N c m S c72 dT a e (Qv8 A D m h i d b) (Mv m D h i d b) g' st' ∨ At k A D nB N c m S c91 dT a e (Qv9 A D h i d b) (Mv m D h i d b) g' st') st := by
  obtain ⟨⟨⟨hq, hsg⟩, hb⟩, hf, h125, hlt, h119, h120, h121, h122, h123, h124⟩ := hA.p.1.q
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩ := seg_nums R hh hsg
  have hr := ring_shape R.h.inv.src hsg.ix
  have hN := segN_or hr hb
  have hNn : segN (rg D i) b = 32 ∨ segN (rg D i) b = 64 := hN.imp (·.1) (·.1)
  obtain ⟨r1, r2, r3, r4⟩ := sub_le hb
  have hT := parts69 (g42 hA) (by omega) h122 h123 h124
  have hrx := rx_tab R hsg.ix (g := g) (hq 74 (by decide)) (hq 75 (by decide))
  have v : ∀ {j x : Nat}, j ∈ lM → W A D h i d b j = BitVec.ofNat 64 x → x < 2 ^ 64 → Nm (c69.envAt k g st.data) (.var j) x := fun hj e hx ↦ ⟨(hq _ hj).trans e, hx⟩
  have n96 := v (j := 96) (x := segN (rg D i) b) (by decide) rfl (by omega)
  have n97 := v (j := 97) (x := segRem (rg D i) b) (by decide) rfl (by omega)
  have n119 : Nm (c69.envAt k g st.data) (.var 119) r := ⟨h119, by omega⟩
  have n1 := n119.add (Nm.lit 1 (by decide)) (by omega)
  have c0 := ev_not (n96.eq n1)
  have c1 := n97.ult (Nm.lit 64 (by decide))
  have hsrc := hA.p.1.inv.src
  obtain ⟨t0, t1⟩ := tabs_at (A := A) hsrc hsg.ix
  have hv : ∀ l < 3, (rowS l).eval (c69.envAt k g st.data) = valW D h i d b r l := fun l hl ↦ by
    obtain ⟨m1, m2, -⟩ := hA.p.2
    refine row_val (env := c69.envAt k g st.data) hr.w (by rw [show (c69.envAt k g st.data).base 13 = _ from hq 74 (by decide)]; exact t0)
      (by rw [show (c69.envAt k g st.data).base 14 = _ from hq 75 (by decide)]; exact t1) (fun j hj ↦ byteS_eval ?_) (fun j hj ↦ byteS_eval ?_) hl
    · rw [show (c69.envAt k g st.data).base 16 = _ from h123, lc, add_ofNat_add]
      have := m1 r (Nat.le_refl _) hlt (j / 8) (by omega) (j % 8) (by omega)
      rwa [lc, show 5040 + 8 * (2 * r + j / 8) + j % 8 = 5040 + 16 * r + j by omega] at this
    · rw [show (c69.envAt k g st.data).base 17 = _ from h124, lc, add_ofNat_add]
      have := m2 r (Nat.le_refl _) hlt 0 (by omega) j hj
      rw [lc, show 1448 + 8 * (1 * r + 0) + j = 1448 + 8 * r + j by omega] at this
      refine this.trans ?_
      rw [tailW, show (16 + j) / 8 = 2 by omega, show (16 + j) % 8 = j by omega]
  have hM : ∀ {st' : MachineState} {U : SState} {σ : List (Nat × Sym)} {B : Cut2}, Match (c69.envAt k g st.data) U st'.data → storedD 3 U 18 24 rowS = true →
      edgeS L [(74, 99456), (75, 49728)] (loc ++ [(123, 16), (124, 8), (122, 24)]) σ c69 B U = true → M69 m D h i d b (r + 1) g st'.data.dmem := fun {st' U σ B} hm hsp hok ↦ by
    obtain ⟨m1, m2, m3⟩ := hA.p.2
    have kp : ∀ x, x < 6064 → (∀ u ∈ T69 r, x < u.2.2 ∨ u.2.2 + u.2.1 ≤ x) → st'.data.dmem.get? (lc m x) = st.data.dmem.get? (lc m x) := fun x hx hn ↦
      keep_at (T := T69 r) (ex := []) R hA ⟨rfl, rfl, rfl, rfl⟩ hT (by simp) hm hok hx hn
    have four : ∀ {x : Nat}, 1448 ≤ x → (x < 5040 + 16 * r ∨ 5056 + 16 * r ≤ x) → (x < 1448 + 8 * r ∨ 1456 + 8 * r ≤ x) → (x < 3504 + 24 * r ∨ 3528 + 24 * r ≤ x) →
        ∀ u ∈ T69 r, x < u.2.2 ∨ u.2.2 + u.2.1 ≤ x := fun h1 h2 h3 h4 u hu ↦ by
      simp only [T69, List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl <;> simp only <;> omega
    refine ⟨Arr.keep (m1.sub (by omega) (Nat.le_refl _)) fun x h1 h2 ↦ kp x (by omega) (four (by omega) (by omega) (by omega) (by omega)),
      Arr.keep (m2.sub (by omega) (Nat.le_refl _)) fun x h1 h2 ↦ kp x (by omega) (four (by omega) (by omega) (by omega) (by omega)),
      Arr.app (mid := r) (Arr.keep m3 fun x h1 h2 ↦ kp x (by omega) (four (by omega) (by omega) (by omega) (by omega)))
        (Arr.of_bytes (n := 3) (p := g 122) (N := 24) (F := fun j ↦ (rowS j).eval (c69.envAt k g st.data))
          (fun i hi ↦ storedD_get hm hsp (N := 24) rfl (Nat.le_refl _) (by decide) hi) (by rw [h122]; congr 1; omega) (by omega) fun x h1 h2 l hl ↦ ?_)⟩
    obtain rfl : x = r := by omega
    rw [Nat.sub_self, Nat.mul_zero, Nat.zero_add, hv l hl]
  refine walkT (T := T69 r) R ⟨rfl, rfl, rfl, rfl⟩ hA hT hrx wc69 ⟨trivial, trivial, trivial, trivial⟩ ⟨fun st' ⟨hm, hcd, hpc⟩ ↦ ?_, fun st' ⟨hm, hcd, hpc⟩ ↦ ?_, fun st' ⟨hm, hcd, hpc⟩ ↦ ?_, trivial⟩
  · have h0 := of_decide_eq_true (c0.symm.trans hcd.1)
    have ht' : r + 1 < segN (rg D i) b := by omega
    have ad : ∀ {j x n : Nat}, g j = lc m x → BinOp.apply .add .W64 (g j) (BitVec.ofNat 64 n) = lc m (x + n) := fun hj ↦ by rw [hj, add64, lc, add_ofNat_add, lc]
    have ad' : ∀ {j x n : Nat}, g j = lc m x → BinOp.apply .add .W64 (BitVec.ofNat 64 n) (g j) = lc m (x + n) := fun hj ↦ by rw [hj, add64, BitVec.add_comm, lc, add_ofNat_add, lc]
    have hQ' : Q69 A D m h i d b (r + 1) (gOf σB6969 (c69.envAt k g st.data)) :=
      ⟨⟨⟨hq.keep (env := c69.envAt k g st.data) (by decide), hsg⟩, hb⟩, hf.keep (env := c69.envAt k g st.data) (by decide), h125, ht', n1.1,
        (ad' h120).trans (by congr 1), (ad' h121).trans (by congr 1), (ad h122).trans (by congr 1), (ad h123).trans (by congr 1), (ad h124).trans (by congr 1)⟩
    exact .done _ ⟨_, .inl ⟨ht', goT (T := T69 r) (T' := T69 (r + 1)) (M' := M69 m D h i d b (r + 1)) R ⟨rfl, rfl, rfl, rfl⟩ (Lay.cutL_shape ..) hA hT hm hpc eB6969
      (parts69 (by have h := g42 hA; exact h) (by omega) hQ'.2.2.2.2.2.2.2.1 hQ'.2.2.2.2.2.2.2.2.1 hQ'.2.2.2.2.2.2.2.2.2) (rx_tab R hsg.ix (hq 74 (by decide)) (hq 75 (by decide)))
      (al69 (env := c69.envAt k (gOf σB6969 (c69.envAt k g st.data)) st'.data) hQ' rfl rfl ((show _ = g 42 from rfl).trans ((g42 hA).trans (BitVec.add_zero _).symm)) rfl rfl rfl) idx_lt hQ'
      (hM hm storeRow eB6969)⟩⟩
  · have h0 : segN (rg D i) b = r + 1 := Decidable.not_not.mp (of_decide_eq_false (c0.symm.trans hcd.2.1))
    have h1 := of_decide_eq_true (c1.symm.trans hcd.1)
    have h32 : segN (rg D i) b = 32 := by rcases hN with h | h <;> omega
    exact .done _ ⟨_, .inr (.inl (goT (σ := []) (T := T69 r) (T' := P0) (M' := Mv m D h i d b) R ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩ hA hT hm hpc eB6972
      (parts_loc (by have h := g42 hA; exact h)) (by simp) (fun _ hq ↦ by cases hq) (fun _ hq ↦ by cases hq) ⟨⟨⟨hq, hsg⟩, hb⟩, hf, h125, h32⟩
      (by have := (hM hm storeRow1 eB6972).2.2; rw [← h0] at this; exact this)))⟩
  · have h0 : segN (rg D i) b = r + 1 := Decidable.not_not.mp (of_decide_eq_false (c0.symm.trans hcd.2.1))
    obtain ⟨o1, -, -, o2, -⟩ := n32 n96.1 hNn
    exact .done _ ⟨_, .inr (.inr (goT (T := T69 r) (T' := P0) (M' := Mv m D h i d b) R ⟨rfl, rfl, rfl, rfl⟩ (Lay.cutL_shape ..) hA hT hm hpc eB6991
      (parts_loc (by have h := g42 hA; exact h)) (by simp) (fun _ hq ↦ by cases hq) (fun _ hq ↦ by cases hq)
      ⟨⟨⟨hq.keep (env := c69.envAt k g st.data) (by decide), hsg⟩, hb⟩, h125, o1, o2⟩ (by have := (hM hm storeRow2 eB6991).2.2; rw [← h0] at this; exact this)))⟩

/-- **The rest of the values is cleared** for a block of `32`. -/
theorem c72_91 (R : Rn tr rt k A D nB N c m S) (hA : At k A D nB N c m S c72 dT a e (Qv8 A D m h i d b) (Mv m D h i d b) g st) :
    Eventually tr (fun st' ↦ ∃ g', At k A D nB N c m S c91 dT a e (Qv9 A D h i d b) (Mv m D h i d b) g' st') st := by
  obtain ⟨⟨⟨hq, hsg⟩, hb⟩, hf, h125, h32⟩ := hA.p.1.q
  obtain ⟨-, -, -, a1, a2⟩ := argsC
  have h116 : g 116 = lc m 4272 := hf.1.trans (by rw [h32])
  refine walkT (T := P0) R ⟨rfl, rfl, rfl, rfl⟩ hA (parts_loc (g42 hA)) (by simp) wc72 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  refine (msO (C' := cC4) (M' := Mv m D h i d b) (y := 4272) (n := 768) R ⟨rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩ hA hm hpc rfl cC724 ((hm.regs _ _ a1).trans h116) ((hm.regs _ _ a2).trans (hf.2 h32))
    (by decide) (by decide) rfl (fun _ q hq ↦ by
      obtain rfl := List.mem_singleton.mp hq; exact tab_ok R (g := g) (hA.p.1.con 18 (by decide) (by decide)) rfl)
    fun d' hd ↦ Arr.keep hA.p.2 fun x h1 h2 ↦ hd x (by omega) (by omega) (by omega)).bindR fun st1 h1 ↦ ?_
  clear hA
  have v : ∀ {j x : Nat}, j ∈ lM → W A D h i d b j = BitVec.ofNat 64 x → x < 2 ^ 64 → Nm (cC4.envAt k g st1.data) (.var j) x := fun hj e hx ↦ ⟨(hq _ hj).trans e, hx⟩
  have hr : segRem (rg D i) b = 32 := by
    have := segN_or (ring_shape R.h.inv.src hsg.ix) hb; omega
  have n97 := v (j := 97) (x := segRem (rg D i) b) (by decide) rfl (by omega)
  have n96 := v (j := 96) (x := segN (rg D i) b) (by decide) rfl (by omega)
  have c1 := n97.ult (Nm.lit 8 (by decide))
  have hT := parts_loc (g42 h1)
  refine walkT (T := P0) R ⟨rfl, rfl, rfl, rfl⟩ h1 hT (by simp) wC4 ⟨trivial, trivial, trivial⟩ ⟨fun st' ⟨_, hcd, _⟩ ↦ absurd (of_decide_eq_true (c1.symm.trans hcd.1)) (by omega),
    fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  exact .done _ ⟨_, goT (T := P0) (T' := P0) (M' := Mv m D h i d b) R ⟨rfl, rfl, rfl, rfl⟩ (Lay.cutL_shape ..) h1 hT hm hpc eC491 (parts_loc (by have h := g42 h1; exact h)) (by simp)
    (fun _ hq ↦ by cases hq) (fun _ hq ↦ by cases hq)
    ⟨⟨⟨hq.keep (env := cC4.envAt k g st1.data) (by decide), hsg⟩, hb⟩, h125, (n32 n96.1 (.inl h32)).1, (n32' (n96.1.trans (by rw [h32]))).trans (by rw [h32])⟩
    (Arr.keep h1.p.2 fun x h1' h2 ↦ keep_at (T := P0) (ex := []) R h1 ⟨rfl, rfl, rfl, rfl⟩ hT (by simp) hm eC491 (by omega) fun u hu ↦ by
      obtain rfl := List.mem_singleton.mp hu; exact .inr (by show 0 + 1448 ≤ x; omega))⟩

/-- **The values of a block of `64`**, from its row `r` on. -/
theorem looks (R : Rn tr rt k A D nB N c m S) (hh : h < c.stop) : ∀ (n r : Nat) (g : Nat → BitVec 64) (st : MachineState), segN (rg D i) b ≤ r + n →
    At k A D nB N c m S c69 dT a e (Q69 A D m h i d b r) (M69 m D h i d b r) g st →
    Eventually tr (fun st' ↦ ∃ g', At k A D nB N c m S c91 dT a e (Qv9 A D h i d b) (Mv m D h i d b) g' st') st
  | 0, r, g, st, hr, hA => by have := hA.p.1.q.2.2.2.1; omega
  | n + 1, r, g, st, hr, hA => (look_next R hh hA).bindR fun _ ⟨_, h1⟩ ↦ by
    rcases h1 with ⟨-, h1⟩ | h1 | h1
    · exact looks R hh n (r + 1) _ _ (by omega) h1
    · exact c72_91 R h1
    · exact .done _ ⟨_, h1⟩

/-- **From a block of `64` to its values.** -/
theorem bk_91 (R : Rn tr rt k A D nB N c m S) (hh : h < c.stop) (hb : 64 * b < segL (rg D i)) (hA : At k A D nB N c m S cBk dT a e (Qs A D h i d b lBk) noM g st) :
    Eventually tr (fun st' ↦ ∃ g', At k A D nB N c m S c91 dT a e (Qv9 A D h i d b) (Mv m D h i d b) g' st') st := by
  have hN := (sub_le hb).2.2.1
  exact (bk_next R hh hb hA).bindR fun _ ⟨_, h1⟩ ↦ (prods R hh 16 0 _ _ (by omega) h1).bindR fun _ ⟨_, h2⟩ ↦ (f7_63 R hh h2).bindR fun _ ⟨_, h3⟩ ↦
    (splits R hh 32 0 _ _ (by omega) h3).bindR fun _ ⟨_, h4⟩ ↦ looks R hh 64 0 _ _ (by omega) h4

end

end ProverX64V3Clmul.Whir.BasisTerms
