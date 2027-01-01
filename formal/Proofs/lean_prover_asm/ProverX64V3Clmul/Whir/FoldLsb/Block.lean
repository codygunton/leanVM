module

public import ProverX64V3Clmul.Whir.FoldLsb.Facts
public import ProverX64V3Clmul.Whir.Kernels.Num

/-!
# `fold_lsb`'s job: eight pairs at a time

From a block's start (`cV`) the code computes the products (`v_p`), the folds (`p_o`) and writes them (`o_next`); `blocks` is the loop: from the chunk's
bounds to its last pairs, with the folds of all blocks in memory.
-/

namespace ProverX64V3Clmul.Whir.FoldLsb

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters ProverAsm.Runtime ProverX64V3Clmul.Whir.Chunks ProverX64V3Clmul.Whir.ChunkWalk
  ProverX64V3Clmul.Whir.Kernels
open ProverAsm.Statement.Whir (EsAt)
open ProverAsm.Field.Lanes (red)
open ProverX64V3Clmul.Whir.Closure0Closure0Closure0

@[expose] public section

/-- **A run of the trampoline's code**: where the code is, the step relation takes the claim's steps, and what the claim found. -/
structure Rn [Host] (tr : MachineState → (MachineState → Prop) → Prop) (k : Nat) (A : FoldLsbAt) (xs : List E) (r : E) (n : Nat) (c : Claim)
    (m : MachineData) (S : Nat) : Prop where
  hp : Placed code k
  hl : ∀ s P, step1Acc (Ctx.Rd (Xc A xs r n c m S)) (Ctx.Wr (Xc A xs r n c m S)) Host.exe s P → tr s P
  h : Ok L.F (Xc A xs r n c m S)

/-- **At cut `B`**: the elements `a` to `b` are made since memory was `dT`, and the ghosts meet `Q`. -/
abbrev At [Host] (k : Nat) (A : FoldLsbAt) (xs : List E) (r : E) (n : Nat) (c : Claim) (m : MachineData) (S : Nat) (B : Cut2) (dT : DataMem) (a b : Nat)
    (Q : (Nat → BitVec 64) → Prop) (g : Nat → BitVec 64) (st : MachineState) : Prop :=
  At2 k m L.F ((Xc A xs r n c m S).Out L.F) noH B (PB (Xc A xs r n c m S) L.N (G A xs r n) dT a b Q) g st

end

public section

variable [Host] {tr : MachineState → (MachineState → Prop) → Prop} {k : Nat} {A : FoldLsbAt} {xs : List E} {r : E} {n : Nat} {c : Claim} {m : MachineData}
  {S t b e a : Nat} {dT : DataMem} {B : Cut2} {Q : (Nat → BitVec 64) → Prop} {g : Nat → BitVec 64} {st : MachineState}

omit [Host] in
theorem edgeB_all {L : Lay} {σ : List (Nat × Sym)} {A B : Cut2} {S : SState} (h : edgeB L σ A B S = true) : σ.all (fun q ↦ Nat.ble L.N q.1) = true := by
  simp only [edgeB, Bool.and_eq_true] at h
  exact h.1.2

omit [Host] in
theorem edgeW_all {L : Lay} {σ : List (Nat × Sym)} {A B : Cut2} {S : SState} {r n : Nat} (h : edgeW L σ A B S r n = true) :
    σ.all (fun q ↦ Nat.ble L.N q.1) = true := by
  simp only [edgeW, Bool.and_eq_true] at h
  exact h.1.2

/-- **The alignments after an edge.** -/
theorem bdsN (R : Rn tr k A xs r n c m S) (hA : At k A xs r n c m S B dT a b Q g st) {σ : List (Nat × Sym)} (hσ : σ.all (fun q ↦ Nat.ble L.N q.1) = true)
    {env : Env} (e0 : env.base 0 = gOf σ (B.envAt k g st.data) 17) (e7 : env.base 7 = gOf σ (B.envAt k g st.data) 18)
    (e8 : env.base 8 = gOf σ (B.envAt k g st.data) 19) : ∀ q ∈ tabB, (q.1.eval env).toNat < q.2 :=
  bds R.h (hA.fixed.of_low fun j hj ↦ gOf_low hσ _ (Nat.lt_trans hj (by decide)))
    (fun j h1 h2 ↦ (gOf_low hσ _ h2).trans (hA.p.con j h1 h2)) e0 e7 e8

/-! ## The places of a block -/

theorem in_reg (R : Rn tr k A xs r n c m S) {j i : Nat} (hj : 2 * j + i ≤ xs.length) (hi : 0 < i) :
    RdReg (Xc A xs r n c m S) (A.xp + BitVec.ofNat 64 (24 * (2 * j))) (24 * i) :=
  es_reg (x := Xc A xs r n c m S) R.h.inv.src.2.2.2.2.2.1 (fun _ hp ↦ .inr (.inr (.inr (.inr (.inl hp))))) hj hi

theorem to_reg (R : Rn tr k A xs r n c m S) (hst : c.start ≤ t) (ht : t < c.stop) {j i : Nat} (hj : 2048 * t ≤ j) (hj' : j + i ≤ 2048 * t + cnt n t) (hi : 0 < i) :
    WrReg (Xc A xs r n c m S) (A.base + BitVec.ofNat 64 (24 * j)) (24 * i) := by
  obtain ⟨-, a2, a3, -⟩ := nums R.h ht
  exact out_reg (x := Xc A xs r n c m S) rfl R.h.inv.fits hst ht (by rw [a2]; exact hj) (by rw [a3]; exact hj') hi

/-- The code's ways to a block's places. -/
theorem alV {env : Env} (hx : env.vars 28 = A.xp) (hQ : Qv A n t b env.vars) (h9 : env.base 9 = env.vars 56) (h10 : env.base 10 = env.vars 57) :
    ∀ q ∈ blockA, q.1.eval env = env.base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  obtain ⟨⟨⟨-, h51⟩, -, h53⟩, -, -, h55, h56, h57⟩ := hQ
  intro q hq
  simp only [blockA, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · show BinOp.apply .add .W64 (BinOp.apply .add .W64 (env.vars 28) (env.vars 51)) (BinOp.apply .mul .W64 (env.vars 55) (BitVec.ofNat 64 2)) =
      env.base 9 + BitVec.ofNat 64 368
    rw [h9, hx, h51, h55, h56, add64, add64, mul64, nmul, BitVec.add_assoc, BitVec.add_assoc, nadd, nadd]
    congr 2; omega
  · show BinOp.apply .add .W64 (env.vars 53) (env.vars 55) = env.base 10 + BitVec.ofNat 64 184
    rw [h10, h53, h55, h57, add64, BitVec.add_assoc, BitVec.add_assoc, nadd, nadd]
    congr 2; omega

/-! ## The values -/

/-- **The limbs of a walk's pairs and of their products.** -/
theorem prods_of {env : Env} {σ : List (Nat × Sym)} {j k : Nat} (hr : ∀ l < 3, env.vars (31 + l) = limb r l)
    (hL : ∀ i < 2 * k, ∀ l < 3, env.load 9 (24 * i + 8 * l) 8 = limb (xs.getD (2 * j + i) 0) l)
    (s1 : ∀ i < 2 * k, ∀ l < 3, sv σ (100 + 3 * i + l) = .load 9 (24 * i + 8 * l) 8)
    (s2 : ∀ e < k, ∀ l < 3, acEq 3 (sv σ (150 + 6 * e + 2 * l)) (net l cl rS (dS e)) = true ∧
      acEq 3 (sv σ (150 + 6 * e + 2 * l + 1)) (net l ch rS (dS e)) = true) : Prods xs r j k (gOf σ env) := by
  refine ⟨fun i hi l hl ↦ ?_, fun e he l hl ↦ ?_⟩
  · show (sv σ _).eval env = _
    rw [s1 i hi l hl]; exact hL i hi l hl
  · show red ((sv σ _).eval env) ((sv σ _).eval env) = _
    rw [acEq_eval _ _ _ (s2 e he l hl).1, acEq_eval _ _ _ (s2 e he l hl).2]
    refine net_red (r := rS) (d := dS e) hr (fun l hl ↦ ?_) hl
    show BinOp.apply .xor .W64 (env.load 9 (48 * e + 8 * l) 8) (env.load 9 (48 * e + 24 + 8 * l) 8) = _
    rw [xor64, limb_add, show 48 * e + 8 * l = 24 * (2 * e) + 8 * l by omega, show 48 * e + 24 + 8 * l = 24 * (2 * e + 1) + 8 * l by omega,
      hL _ (by omega) l hl, hL _ (by omega) l hl, show 2 * (j + e) = 2 * j + 2 * e by omega]
    rfl

/-- The scalar's limbs are ghosts of every cut. -/
theorem r_limbs (hA : At k A xs r n c m S B dT a b Q g st) : ∀ l < 3, g (31 + l) = limb r l := fun l hl ↦ by
  rw [hA.p.con _ (by omega) (show 31 + l < 40 by omega)]
  rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2) with rfl | rfl | rfl <;> rfl

/-- The loads of the inputs at region `9`. -/
theorem loads_of (hA : At k A xs r n c m S B dT a b Q g st) {j K : Nat} (h9 : (B.envAt k g st.data).base 9 = A.xp + BitVec.ofNat 64 (24 * (2 * j)))
    (hj : 2 * j + K ≤ xs.length) : ∀ i < K, ∀ l < 3, (B.envAt k g st.data).load 9 (24 * i + 8 * l) 8 = limb (xs.getD (2 * j + i) 0) l := fun i hi l hl ↦
  load_limb hA.p.inv.src.2.2.2.2.2.1 h9 (by omega) hl

/-! ## The steps -/

/-- The regions of block `b`. -/
theorem regV (R : Rn tr k A xs r n c m S) (hst : c.start ≤ t) (ht : t < c.stop) (hQ : Qv A n t b g) :
    (∀ p ∈ [(56, 384)], RdReg (Xc A xs r n c m S) (g p.1) p.2) ∧ ∀ p ∈ some (57, 192), WrReg (Xc A xs r n c m S) (g p.1) p.2 := by
  obtain ⟨-, hb, -, -, h56, h57⟩ := hQ
  obtain ⟨-, -, -, a4, -, -, -, a8⟩ := nums R.h ht
  refine ⟨fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · rw [List.mem_singleton] at hp; subst hp
    simp only [h56]
    exact in_reg R (i := 16) (by omega) (by decide)
  · cases hp
    simp only [h57]
    exact to_reg R hst ht (i := 8) (by omega) (by omega) (by decide)

/-- **A block's products.** -/
theorem v_p (R : Rn tr k A xs r n c m S) (hst : c.start ≤ t) (ht : t < c.stop) (hA : At k A xs r n c m S cV dT a e (Qv A n t b) g st) :
    Eventually tr (fun st' ↦ ∃ g', At k A xs r n c m S cP dT a e (Qp A xs r n t b) g' st') st := by
  have hQ := hA.p.q
  obtain ⟨-, hb, -, -, h56, -⟩ := hA.p.q
  obtain ⟨-, -, -, a4, -, -, -, a8⟩ := nums R.h ht
  obtain ⟨rx, rw⟩ := regV R hst ht hQ
  have kp : ∀ j < 100, gOf σV (cV.envAt k g st.data) j = g j := fun j hj ↦ by
    show (sv σV j).eval _ = _
    rw [keepV j hj]; rfl
  have hQ' : Qv A n t b (gOf σV (cV.envAt k g st.data)) := by
    simp only [Qv, Qk, Qt, Qj, kp 50 (by decide), kp 51 (by decide), kp 52 (by decide), kp 53 (by decide), kp 54 (by decide), kp 55 (by decide),
      kp 56 (by decide), kp 57 (by decide)]
    exact hQ
  obtain ⟨rx', rw'⟩ := regV R hst ht hQ'
  refine walk R.hl R.hp R.h (con_ok R.h) (Lay.cut_shape ..) hA rx rw wV ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  exact .done _ ⟨_, step R.h (con_ok R.h) hA (Lay.cut_shape ..) (Lay.cut_shape ..) hm hpc eV rx' rw'
    (alV ((kp 28 (by decide)).trans (hA.p.con 28 (by decide) (by decide))) hQ' rfl rfl) (bdsN R hA (edgeB_all eV) rfl rfl rfl)
    ⟨hQ', prods_of (r_limbs hA) (loads_of hA (K := 16) h56 (by omega)) loadV netV⟩⟩

/-- **A block's folds.** -/
theorem p_o (R : Rn tr k A xs r n c m S) (hst : c.start ≤ t) (ht : t < c.stop) (hA : At k A xs r n c m S cP dT a e (Qp A xs r n t b) g st) :
    Eventually tr (fun st' ↦ ∃ g', At k A xs r n c m S cO dT a e (Qo A xs r n t b) g' st') st := by
  obtain ⟨hQ, hx, hp⟩ := hA.p.q
  obtain ⟨rx, rw⟩ := regV R hst ht hQ
  have kp : ∀ j < 200, gOf σP (cP.envAt k g st.data) j = g j := fun j hj ↦ by
    show (sv σP j).eval _ = _
    rw [keepP j hj]; rfl
  have hQ' : Qv A n t b (gOf σP (cP.envAt k g st.data)) := by
    simp only [Qv, Qk, Qt, Qj, kp 50 (by decide), kp 51 (by decide), kp 52 (by decide), kp 53 (by decide), kp 54 (by decide), kp 55 (by decide),
      kp 56 (by decide), kp 57 (by decide)]
    exact hQ
  obtain ⟨-, rw'⟩ := regV R hst ht hQ'
  have al := alV (A := A) (env := cV.envAt k (gOf σP (cP.envAt k g st.data)) st.data)
    ((kp 28 (by decide)).trans (hA.p.con 28 (by decide) (by decide))) hQ' rfl rfl
  refine walk R.hl R.hp R.h (con_ok R.h) (Lay.cut_shape ..) hA rx rw wP ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  refine .done _ ⟨_, step R.h (con_ok R.h) hA (Lay.cut_shape ..) (Lay.cut_shape ..) hm hpc eP (by simp) rw' (fun q hq ↦ ?_)
    (bdsN R hA (edgeB_all eP) rfl rfl rfl) ⟨hQ', fun e he l hl ↦ ?_⟩⟩
  · obtain rfl : q = (add (.var 53) (.var 55), 9, 184) := List.mem_singleton.mp hq
    exact al _ (.tail _ (.head _))
  · show (sv σP _).eval _ = _
    rw [acEq_eval _ _ _ (outP e he l hl), outV_eval]
    · show g (100 + 3 * (2 * e) + l) ^^^ red (g (150 + 6 * e + 2 * l + 0)) (g (150 + 6 * e + 2 * l + 1)) = _
      rw [hx _ (by omega) l hl, Nat.add_zero, hp e he l hl, out, interp_limb, show 2 * (2048 * t + 8 * b + e) = 2 * (2048 * t + 8 * b) + 2 * e by omega]
    · rw [sh4_eval (Nat.mod_lt _ (by decide))]
      congr 2
      have h4 := Nat.div_add_mod e 4
      rcases (by omega : e % 4 = 0 ∨ e % 4 = 1 ∨ e % 4 = 2 ∨ e % 4 = 3) with h | h | h | h <;> rw [h] at h4 ⊢ <;>
        simp only [List.getD_cons_zero, List.getD_cons_succ] <;> congr 1 <;> simp only [pS, Nat.add_zero] at h4 ⊢ <;> rw [h4]

/-- **A block's store**: the next block, or the chunk's last pairs. -/
theorem o_next (R : Rn tr k A xs r n c m S) (hst : c.start ≤ t) (ht : t < c.stop) (ha : a ≤ 2048 * t + 8 * b)
    (hA : At k A xs r n c m S cO dT a (2048 * t + 8 * b) (Qo A xs r n t b) g st) :
    Eventually tr (fun st' ↦ ∃ g', (b + 1 < cnt n t / 8 ∧ At k A xs r n c m S cV dT a (2048 * t + 8 * (b + 1)) (Qv A n t (b + 1)) g' st') ∨
      (b + 1 = cnt n t / 8 ∧ At k A xs r n c m S cT dT a (2048 * t + 8 * (b + 1)) (Qk A n t) g' st')) st := by
  obtain ⟨hQ, ho⟩ := hA.p.q
  obtain ⟨-, rw⟩ := regV R hst ht hQ
  obtain ⟨hk, hb, h54, h55, h56, h57⟩ := hQ
  obtain ⟨-, -, -, a4, -, a6, -, -⟩ := nums R.h ht
  have hc : cnt n t ≤ 2048 := Nat.min_le_right _ _
  have h54' : BinOp.apply .sub .W64 (g 54) (BitVec.ofNat 64 1) = BitVec.ofNat 64 (cnt n t / 8 - (b + 1)) := by
    rw [sub64, h54, nsub (by omega)]; rfl
  have hz : (SBool.cmp .eq .W64 (.bin .sub .W64 (.var 54) (.lit 1)) (.lit 0)).eval (cO.envAt k g st.data) = decide (b + 1 = cnt n t / 8) := by
    rw [ev_eq]
    show decide (BinOp.apply .sub .W64 (g 54) (BitVec.ofNat 64 1) = BitVec.ofNat 64 0) = _
    rw [h54']
    refine decide_eq_decide.mpr ⟨fun h ↦ ?_, fun h ↦ by rw [h, Nat.sub_self]⟩
    have := ofNat_inj (by omega) (by decide) h
    omega
  have hnew : ∀ {st' : MachineState}, Match (cO.envAt k g st.data) wO.S0 st'.data → ∀ i < 192, st'.data.dmem.get? (g 57 + BitVec.ofNat 64 i) =
      some ((foldLsbJob A xs r n).new st.data.dmem (2048 * t + 8 * b + i / 24) (i % 24)) := fun hm i hi ↦
    elem_bytes (k := 8) (v := fun j ↦ g (200 + 3 * (j / 3) + j % 3)) (y := fun e ↦ out xs r (2048 * t + 8 * b + e)) (fun i hi ↦ stored_get hm storeO (N := 192) rfl (Nat.le_refl _) hi) (fun e he l hl ↦ by
      show g (200 + 3 * ((3 * e + l) / 3) + (3 * e + l) % 3) = _
      rw [show (3 * e + l) / 3 = e by omega, show (3 * e + l) % 3 = l by omega]
      exact ho e he l hl) hi
  refine walk R.hl R.hp R.h (con_ok R.h) (Lay.cut_shape ..) hA (by simp) rw wO ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hcd, hpc⟩ ↦ ?_, fun st' ⟨hm, hcd, hpc⟩ ↦ ?_, trivial⟩
  · have h1 : ¬ b + 1 = cnt n t / 8 := by
      have h0 : (!SBool.eval (cO.envAt k g st.data) (SBool.cmp .eq .W64 (.bin .sub .W64 (.var 54) (.lit 1)) (.lit 0))) = true := hcd.1
      rw [hz] at h0
      simpa using h0
    have hQ' : Qv A n t (b + 1) (gOf σO (cO.envAt k g st.data)) := by
      refine ⟨hk, by omega, h54', ?_, ?_, ?_⟩
      · show BinOp.apply .add .W64 (BitVec.ofNat 64 192) (g 55) = _
        rw [add64, h55, nadd]; congr 1; omega
      · show BinOp.apply .add .W64 (g 56) (BitVec.ofNat 64 384) = _
        rw [add64, h56, BitVec.add_assoc, nadd]; congr 2
      · show BinOp.apply .add .W64 (g 57) (BitVec.ofNat 64 192) = _
        rw [add64, h57, BitVec.add_assoc, nadd]; congr 2
    obtain ⟨rx', rw'⟩ := regV R hst ht hQ'
    exact .done _ ⟨_, .inl ⟨by omega, stepW R.h (con_ok R.h) hA (Lay.cut_shape ..) rfl (Lay.cut_shape ..) hm hpc eOV (by omega)
      (show 2048 * t + 8 * (b + 1) ≤ n by omega) h57 (by show 192 = 24 * _; omega) (rw _ rfl).2.2 (hnew hm) rx' rw'
      (alV (hA.p.con 28 (by decide) (by decide)) hQ' rfl rfl) (bdsN R hA (edgeW_all eOV) rfl rfl rfl) hQ'⟩⟩
  · have h1 : b + 1 = cnt n t / 8 := by
      have h0 : (!SBool.eval (cO.envAt k g st.data) (SBool.cmp .eq .W64 (.bin .sub .W64 (.var 54) (.lit 1)) (.lit 0))) = false := hcd.1
      rw [hz] at h0
      simpa using h0
    exact .done _ ⟨_, .inr ⟨h1, stepW R.h (con_ok R.h) hA (Lay.cut_shape ..) rfl (Lay.cut_shape ..) hm hpc eOT (by omega)
      (show 2048 * t + 8 * (b + 1) ≤ n by omega) h57 (by show 192 = 24 * _; omega) (rw _ rfl).2.2 (hnew hm) (by simp) (by simp)
      (fun _ hq ↦ by cases hq) (bdsN R hA (edgeW_all eOT) rfl rfl rfl) hk⟩⟩

/-- **The loop over the blocks.** -/
theorem blocks (R : Rn tr k A xs r n c m S) (hst : c.start ≤ t) (ht : t < c.stop) : ∀ (f b : Nat) (g : Nat → BitVec 64) (st : MachineState),
    b + f = cnt n t / 8 → At k A xs r n c m S cV dT (2048 * t) (2048 * t + 8 * b) (Qv A n t b) g st →
    Eventually tr (fun st' ↦ ∃ g', At k A xs r n c m S cT dT (2048 * t) (tl n t) (Qk A n t) g' st') st
  | 0, b, g, st, hf, hA => by have := hA.p.q.2.1; omega
  | f + 1, b, g, st, hf, hA =>
    (v_p R hst ht hA).bindR fun _ ⟨_, h1⟩ ↦ (p_o R hst ht h1).bindR fun _ ⟨_, h2⟩ ↦ (o_next R hst ht (by omega) h2).bindR fun _ ⟨_, h3⟩ ↦ by
      rcases h3 with ⟨-, h3⟩ | ⟨h1, h3⟩
      · exact blocks R hst ht f (b + 1) _ _ (by omega) h3
      · rw [h1] at h3; exact .done _ ⟨_, h3⟩

end

end ProverX64V3Clmul.Whir.FoldLsb
