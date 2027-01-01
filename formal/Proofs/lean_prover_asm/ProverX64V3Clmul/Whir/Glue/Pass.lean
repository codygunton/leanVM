module

public import ProverX64V3Clmul.Whir.Glue.Facts

/-!
# `glue`'s job: one pass over a chunk

Pass `τ` adds `s_τ · b_τ[j]` to each entry `j` of the chunk. `a_next`: to the blocks of eight entries (`v_p`, `p_o`, `o_next`, and their loop `blocks`) or to the
last entries (`t_next`, `s_m`, `m_next`, and their loop `tails`). `pass`: the whole pass.
-/

namespace ProverX64V3Clmul.Whir.Glue

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters ProverAsm.Runtime ProverX64V3Clmul.Whir.Chunks ProverX64V3Clmul.Whir.ChunkWalk
  ProverX64V3Clmul.Whir.Kernels
open ProverAsm.Field.Lanes (red)
open ProverX64V3Clmul.Whir.WhirGlueClosure0

@[expose] public section

/-- **A run of the trampoline's code**: where the code is, the step relation takes the claim's steps, and what the claim found. -/
structure Rn [Host] (tr : MachineState → (MachineState → Prop) → Prop) (k : Nat) (N : DataMem → Nat → Nat → UInt8) (A : GlueAt) (b : Fin 2 → List E)
    (s : Fin 2 → E) (w n : Nat) (c : Claim) (m : MachineData) (S : Nat) : Prop where
  hp : Placed code k
  hl : ∀ s' P, step1Acc (Ctx.Rd (Xc N A b s w n c m S)) (Ctx.Wr (Xc N A b s w n c m S)) Host.exe s' P → tr s' P
  h : Ok L.F (Xc N A b s w n c m S)

/-- **At cut `B`**: the entries `a` to `e` are made since memory was `dT`, and the ghosts meet `Q`. -/
abbrev At [Host] (k : Nat) (N : DataMem → Nat → Nat → UInt8) (A : GlueAt) (b : Fin 2 → List E) (s : Fin 2 → E) (w n : Nat) (c : Claim) (m : MachineData)
    (S : Nat) (B : Cut2) (dT : DataMem) (a e : Nat) (Q : (Nat → BitVec 64) → Prop) (g : Nat → BitVec 64) (st : MachineState) : Prop :=
  At2 k m L.F ((Xc N A b s w n c m S).Out L.F) noH B (PB (Xc N A b s w n c m S) L.N (G A b s w n) dT a e Q) g st

end

public section

variable [Host] {tr : MachineState → (MachineState → Prop) → Prop} {k : Nat} {N : DataMem → Nat → Nat → UInt8} {A : GlueAt} {b : Fin 2 → List E}
  {s : Fin 2 → E} {w n : Nat} {c : Claim} {m : MachineData} {S t q i e a : Nat} {τ : Fin 2} {dT : DataMem} {B : Cut2} {Q : (Nat → BitVec 64) → Prop}
  {g : Nat → BitVec 64} {st : MachineState}

/-- **The alignments after an edge.** -/
theorem bdsN (R : Rn tr k N A b s w n c m S) (hA : At k N A b s w n c m S B dT a e Q g st) {σ : List (Nat × Sym)}
    (hσ : σ.all (fun q ↦ Nat.ble L.N q.1) = true) {env : Env} (e0 : env.base 0 = gOf σ (B.envAt k g st.data) 17)
    (e7 : env.base 10 = gOf σ (B.envAt k g st.data) 18) (e8 : env.base 11 = gOf σ (B.envAt k g st.data) 19) : ∀ q ∈ tabB, (q.1.eval env).toNat < q.2 :=
  bds R.h (hA.fixed.of_low fun j hj ↦ gOf_low hσ _ (Nat.lt_trans hj (by decide)))
    (fun j h1 h2 ↦ (gOf_low hσ _ h2).trans (hA.p.con j h1 h2)) e0 e7 e8

/-! ## The places of a block -/

theorem in_reg (R : Rn tr k N A b s w n c m S) (τ : Fin 2) {j i : Nat} (hj : j + i ≤ n) (hi : 0 < i) :
    RdReg (Xc N A b s w n c m S) (A.bp τ + BitVec.ofNat 64 (24 * j)) (24 * i) :=
  es_reg (x := Xc N A b s w n c m S) (weight R.h τ).1 (fun _ hp ↦ .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨τ, hp⟩)))))))))
    (Nat.le_trans hj (weight R.h τ).2.1) hi

theorem to_reg (R : Rn tr k N A b s w n c m S) (hst : c.start ≤ t) (ht : t < c.stop) {j i : Nat} (hj : w * t ≤ j) (hj' : j + i ≤ w * t + cnt w n t) (hi : 0 < i) :
    WrReg (Xc N A b s w n c m S) (ent A j) (24 * i) := by
  obtain ⟨-, a2, a3, -⟩ := nums R.h ht
  exact out_reg (x := Xc N A b s w n c m S) rfl R.h.inv.fits hst ht (by rw [a2]; exact hj) (by rw [a3]; exact hj') hi

/-- The code's ways to a block's places. -/
theorem alV {env : Env} (hQ : Qb A w n t τ q env.vars) (h9 : env.base 13 = env.vars 56) (h10 : env.base 14 = env.vars 57) :
    ∀ q ∈ blockA, q.1.eval env = env.base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  obtain ⟨⟨⟨-, -, h53⟩, -⟩, -, -, h55, h67, h56, h57⟩ := hQ
  intro q hq
  simp only [blockA, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · show BinOp.apply .add .W64 (env.vars 67) (env.vars 55) = env.base 13 + BitVec.ofNat 64 160
    rw [h9, h55, h56, h67, add64, BitVec.add_assoc, BitVec.add_assoc, nadd, nadd]
    congr 2; omega
  · show BinOp.apply .add .W64 (env.vars 53) (env.vars 55) = env.base 14 + BitVec.ofNat 64 0
    rw [h10, h53, h55, h57, add64, ent, ent, BitVec.add_assoc, BitVec.add_assoc, nadd, nadd]
    congr 2; omega

/-- The regions of block `q`. -/
theorem regV (R : Rn tr k N A b s w n c m S) (hst : c.start ≤ t) (ht : t < c.stop) (hQ : Qb A w n t τ q g) :
    (∀ p ∈ [(56, 192)], RdReg (Xc N A b s w n c m S) (g p.1) p.2) ∧ ∀ p ∈ some (57, 192), WrReg (Xc N A b s w n c m S) (g p.1) p.2 := by
  obtain ⟨-, hb, -, -, -, h56, h57⟩ := hQ
  obtain ⟨-, -, -, a4, -⟩ := nums R.h ht
  refine ⟨fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · rw [List.mem_singleton] at hp; subst hp
    simp only [h56]
    exact in_reg R τ (i := 8) (by omega) (by decide)
  · cases hp
    simp only [h57]
    exact to_reg R hst ht (i := 8) (by omega) (by omega) (by decide)

/-! ## The values -/

/-- The scalar's limbs are ghosts of every cut. -/
theorem s_limbs (hA : At k N A b s w n c m S B dT a e Q g st) (τ : Fin 2) : ∀ l < 3, (sS τ l).eval (B.envAt k g st.data) = limb (s τ) l := fun l hl ↦ by
  show g (36 + 3 * τ.val + l) = _
  rw [hA.p.con _ (by omega) (show 36 + 3 * τ.val + l < 44 by omega)]
  rcases (by omega : τ.val = 0 ∨ τ.val = 1) with h | h
  · obtain rfl : τ = 0 := Fin.ext h
    rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2) with rfl | rfl | rfl <;> rfl
  · obtain rfl : τ = 1 := Fin.ext h
    rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2) with rfl | rfl | rfl <;> rfl

/-- **The products of a walk's entries.** -/
theorem prods_of (R : Rn tr k N A b s w n c m S) (hA : At k N A b s w n c m S B dT a e Q g st) {σ : List (Nat × Sym)} {j K : Nat}
    (h9 : (B.envAt k g st.data).base 13 = A.bp τ + BitVec.ofNat 64 (24 * j)) (hj : j + K ≤ n)
    (s2 : ∀ e < K, ∀ l < 3, acEq 3 (unjD (sv σ (150 + 6 * e + 2 * l))) (net l cl (sS τ) (dS e)) = true ∧
      acEq 3 (unjD (sv σ (150 + 6 * e + 2 * l + 1))) (net l ch (sS τ) (dS e)) = true) : Prods b s τ j K (gOf σ (B.envAt k g st.data)) := by
  intro e he l hl
  have hn := (weight R.h τ).2.1
  show red ((sv σ _).eval (B.envAt k g st.data)) ((sv σ _).eval (B.envAt k g st.data)) = _
  rw [← unjD_eval (sv σ (150 + 6 * e + 2 * l)), ← unjD_eval (sv σ (150 + 6 * e + 2 * l + 1)), acEq_eval _ _ _ (s2 e he l hl).1, acEq_eval _ _ _ (s2 e he l hl).2]
  exact net_red (r := sS τ) (d := dS e) (s_limbs hA τ) (fun l hl ↦ load_limb (hA.p.inv.src.2.2.2.2.2.2.2.2.1 τ).2.2.1 h9 (by omega) hl) hl

/-- **The entries that the pass has not reached** are as before it. -/
theorem old_eq (R : Rn tr k N A b s w n c m S) (hA : At k N A b s w n c m S B dT a e Q g st) {j : Nat} (hj : e ≤ j) (hn : j < n) :
    eAt st.data.dmem (ent A j) = eAt dT (ent A j) := by
  have hf : A.base.toNat + 24 * n < 2 ^ 64 := R.h.inv.fits
  refine eAt_congr fun i hi ↦ ?_
  have ho : (A.base + BitVec.ofNat 64 (24 * j + i) - A.base).toNat = 24 * j + i := toNat_add_ofNat_sub _ (by omega)
  rw [ent, add_ofNat_add]
  refine hA.p.grown.same _ (fun hs ↦ R.h.off _ (LibcWitness.scratch_scratchRet hs) (.inr ?_)) fun h ↦ ?_
  · show InRange A.base (24 * n) _
    rw [InRange, ho]; omega
  · have h2 : (A.base + BitVec.ofNat 64 (24 * j + i) - A.base).toNat < 24 * e := h.2
    omega

/-- The loads of the entries at region `r`. -/
theorem old_load (R : Rn tr k N A b s w n c m S) (hA : At k N A b s w n c m S B dT a e Q g st) {j K r : Nat} (h9 : (B.envAt k g st.data).base r = ent A j)
    (hj : e ≤ j) (hn : j + K ≤ n) : ∀ e < K, ∀ l < 3, (B.envAt k g st.data).load r (24 * e + 8 * l) 8 = limb (eAt dT (ent A (j + e))) l := fun e he l hl ↦ by
  rw [← old_eq R hA (by omega) (by omega), eAt_limb _ _ hl]
  refine LibcWitness.load_of_wordAt ?_
  have ha : ent A (j + e) + BitVec.ofNat 64 (8 * l) = A.base + BitVec.ofNat 64 (24 * (j + e) + 8 * l) := by rw [ent, add_ofNat_add]
  rw [h9, show ent A j + BitVec.ofNat 64 (24 * e + 8 * l) = ent A (j + e) + BitVec.ofNat 64 (8 * l) by
    rw [ha, ent, add_ofNat_add]; congr 2; omega]
  refine ⟨fun i hi ↦ ?_, rfl⟩
  rw [ha, add_ofNat_add]
  exact hA.p.inv.mapped _ (show _ < 24 * n by omega)

/-! ## The steps -/

/-- **A block's products.** -/
theorem v_p (R : Rn tr k N A b s w n c m S) (hst : c.start ≤ t) (ht : t < c.stop)
    (hA : At k N A b s w n c m S (cV τ) dT a (w * t + 8 * q) (Qb A w n t τ q) g st) :
    Eventually tr (fun st' ↦ ∃ g', At k N A b s w n c m S (cP τ) dT a (w * t + 8 * q) (Qp A b s w n t τ dT q) g' st') st := by
  have hQ := hA.p.q
  obtain ⟨-, hb, -, -, -, h56, h57⟩ := hA.p.q
  obtain ⟨-, -, -, a4, -⟩ := nums R.h ht
  obtain ⟨rx, rw⟩ := regV R hst ht hQ
  have kp : ∀ j < 100, gOf (σV τ) ((cV τ).envAt k g st.data) j = g j := fun j hj ↦ by
    show (sv (σV τ) j).eval _ = _
    rw [keepV τ τ.isLt j hj]; rfl
  have hQ' : Qb A w n t τ q (gOf (σV τ) ((cV τ).envAt k g st.data)) := by
    simp only [Qb, Qa, Qk, Qt, Qj, kp 50 (by decide), kp 51 (by decide), kp 52 (by decide), kp 53 (by decide), kp 54 (by decide), kp 55 (by decide),
      kp 56 (by decide), kp 57 (by decide), kp 59 (by decide), kp 62 (by decide), kp 63 (by decide), kp 64 (by decide), kp 65 (by decide), kp 66 (by decide),
      kp 67 (by decide)]
    exact hQ
  obtain ⟨-, rw'⟩ := regV R hst ht hQ'
  have al := alV (env := (cV τ).envAt k (gOf (σV τ) ((cV τ).envAt k g st.data)) st.data) hQ' rfl rfl
  refine walk R.hl R.hp R.h (con_ok R.h) (Lay.cut_shape ..) hA rx rw (runV τ.isLt) ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  refine .done _ ⟨_, step R.h (con_ok R.h) hA (Lay.cut_shape ..) (Lay.cut_shape ..) hm hpc (eV τ τ.isLt) (by simp) rw' (fun q hq ↦ ?_)
    (bdsN R hA (edgeB_all (eV τ τ.isLt)) rfl rfl rfl) ⟨hQ', fun e he l hl ↦ ?_, prods_of R hA (K := 8) h56 (by omega) (netV τ τ.isLt)⟩⟩
  · obtain rfl : q = (add (.var 53) (.var 55), 13, 0) := List.mem_singleton.mp hq
    exact al _ (.tail _ (.head _))
  · show (sv (σV τ) _).eval _ = _
    rw [← unjD_eval, oldV τ τ.isLt e he l hl]
    exact old_load R hA (r := 14) (K := 8) h57 (Nat.le_refl _) (by omega) e he l hl

/-- **A block's sums.** -/
theorem p_o (R : Rn tr k N A b s w n c m S) (hst : c.start ≤ t) (ht : t < c.stop)
    (hA : At k N A b s w n c m S (cP τ) dT a e (Qp A b s w n t τ dT q) g st) :
    Eventually tr (fun st' ↦ ∃ g', At k N A b s w n c m S (cO τ) dT a e (Qo A b s w n t τ dT q) g' st') st := by
  obtain ⟨hQ, hx, hp⟩ := hA.p.q
  obtain ⟨-, rw⟩ := regV R hst ht hQ
  have kp : ∀ j < 200, gOf (σP τ) ((cP τ).envAt k g st.data) j = g j := fun j hj ↦ by
    show (sv (σP τ) j).eval _ = _
    rw [keepP τ τ.isLt j hj]; rfl
  have hQ' : Qb A w n t τ q (gOf (σP τ) ((cP τ).envAt k g st.data)) := by
    simp only [Qb, Qa, Qk, Qt, Qj, kp 50 (by decide), kp 51 (by decide), kp 52 (by decide), kp 53 (by decide), kp 54 (by decide), kp 55 (by decide),
      kp 56 (by decide), kp 57 (by decide), kp 59 (by decide), kp 62 (by decide), kp 63 (by decide), kp 64 (by decide), kp 65 (by decide), kp 66 (by decide),
      kp 67 (by decide)]
    exact hQ
  obtain ⟨-, rw'⟩ := regV R hst ht hQ'
  have al := alV (env := (cV τ).envAt k (gOf (σP τ) ((cP τ).envAt k g st.data)) st.data) hQ' rfl rfl
  refine walk R.hl R.hp R.h (con_ok R.h) (Lay.cut_shape ..) hA (by simp) rw (runP τ.isLt) ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  refine .done _ ⟨_, step R.h (con_ok R.h) hA (Lay.cut_shape ..) (Lay.cut_shape ..) hm hpc (eP τ τ.isLt) (by simp) rw' (fun q hq ↦ ?_)
    (bdsN R hA (edgeB_all (eP τ τ.isLt)) rfl rfl rfl) ⟨hQ', fun e he l hl ↦ ?_⟩⟩
  · obtain rfl : q = (add (.var 53) (.var 55), 13, 0) := List.mem_singleton.mp hq
    exact al _ (.tail _ (.head _))
  · show (sv (σP τ) _).eval _ = _
    rw [acEq_eval _ _ _ (outP τ τ.isLt e he l hl), outV_eval]
    · show g (100 + 3 * e + l) ^^^ red (g (150 + 6 * e + 2 * l + 0)) (g (150 + 6 * e + 2 * l + 1)) = _
      rw [hx e he l hl, Nat.add_zero, hp e he l hl, outE, limb_add]
    · rw [sh4_eval (Nat.mod_lt _ (by decide))]
      congr 2
      have h4 := Nat.div_add_mod e 4
      rcases (by omega : e % 4 = 0 ∨ e % 4 = 1 ∨ e % 4 = 2 ∨ e % 4 = 3) with h | h | h | h <;> rw [h] at h4 ⊢ <;>
        simp only [List.getD_cons_zero, List.getD_cons_succ] <;> congr 1 <;> simp only [pS, Nat.add_zero] at h4 ⊢ <;> rw [h4]

/-- **A block's store**: the next block, or the chunk's last entries. -/
theorem o_next (R : Rn tr k (newP A b s τ) A b s w n c m S) (hst : c.start ≤ t) (ht : t < c.stop)
    (hA : At k (newP A b s τ) A b s w n c m S (cO τ) dT a (w * t + 8 * q) (Qo A b s w n t τ dT q) g st) :
    Eventually tr (fun st' ↦ ∃ g', (q + 1 < cnt w n t / 8 ∧
        At k (newP A b s τ) A b s w n c m S (cV τ) dT a (w * t + 8 * (q + 1)) (Qb A w n t τ (q + 1)) g' st') ∨
      (q + 1 = cnt w n t / 8 ∧ At k (newP A b s τ) A b s w n c m S (cT τ) dT a (w * t + 8 * (q + 1)) (Qa A w n t) g' st')) st := by
  obtain ⟨hQ, ho⟩ := hA.p.q
  obtain ⟨-, rw⟩ := regV R hst ht hQ
  obtain ⟨hk, hb, h54, h55, h67, h56, h57⟩ := hQ
  obtain ⟨-, -, -, a4, -, a6⟩ := nums R.h ht
  have h54' : BinOp.apply .sub .W64 (g 54) (BitVec.ofNat 64 1) = BitVec.ofNat 64 (cnt w n t / 8 - (q + 1)) := by
    rw [sub64, h54, nsub (by omega)]; rfl
  have hz : lastB.eval ((cO τ).envAt k g st.data) = decide (q + 1 = cnt w n t / 8) := by
    rw [lastB, ev_eq]
    show decide (BinOp.apply .sub .W64 (g 54) (BitVec.ofNat 64 1) = BitVec.ofNat 64 0) = _
    rw [h54']
    refine decide_eq_decide.mpr ⟨fun h ↦ ?_, fun h ↦ by rw [h, Nat.sub_self]⟩
    have := ofNat_inj (by omega) (by decide) h
    omega
  have hnew : ∀ {st' : MachineState}, Match ((cO τ).envAt k g st.data) (sO τ) st'.data → ∀ i < 192, st'.data.dmem.get? (g 57 + BitVec.ofNat 64 i) =
      some (newP A b s τ st.data.dmem (w * t + 8 * q + i / 24) (i % 24)) := fun hm i hi ↦
    elem_bytes (k := 8) (v := fun j ↦ g (200 + 3 * (j / 3) + j % 3)) (y := fun e ↦ outE A b s τ st.data.dmem (w * t + 8 * q + e))
      (fun i hi ↦ stored_get hm (storeO τ τ.isLt) (N := 192) rfl (Nat.le_refl _) hi) (fun e he l hl ↦ by
        show g (200 + 3 * ((3 * e + l) / 3) + (3 * e + l) % 3) = _
        rw [show (3 * e + l) / 3 = e by omega, show (3 * e + l) % 3 = l by omega, ho e he l hl, outE, outE, old_eq R hA (by omega) (by omega)]) hi
  refine walk R.hl R.hp R.h (con_ok R.h) (Lay.cut_shape ..) hA (by simp) rw (runO τ.isLt) ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hcd, hpc⟩ ↦ ?_, fun st' ⟨hm, hcd, hpc⟩ ↦ ?_, trivial⟩
  · have h1 : ¬ q + 1 = cnt w n t / 8 := by
      have h0 : (!SBool.eval ((cO τ).envAt k g st.data) lastB) = true := hcd.1
      rw [hz] at h0
      simpa using h0
    have hQ' : Qb A w n t τ (q + 1) (gOf σO ((cO τ).envAt k g st.data)) := by
      refine ⟨hk, by omega, h54', ?_, h67, ?_, ?_⟩
      · show BinOp.apply .add .W64 (BitVec.ofNat 64 192) (g 55) = _
        rw [add64, h55, nadd]; congr 1; omega
      · show BinOp.apply .add .W64 (g 56) (BitVec.ofNat 64 192) = _
        rw [add64, h56, BitVec.add_assoc, nadd]; congr 2
      · show BinOp.apply .add .W64 (g 57) (BitVec.ofNat 64 192) = _
        rw [add64, h57, ent, BitVec.add_assoc, nadd]; rfl
    obtain ⟨rx', rw'⟩ := regV R hst ht hQ'
    exact .done _ ⟨_, .inl ⟨by omega, stepW R.h (con_ok R.h) hA (Lay.cut_shape ..) rfl (Lay.cut_shape ..) hm hpc (eOV τ τ.isLt) (by omega)
      (show w * t + 8 * (q + 1) ≤ n by omega) h57 (by show 192 = 24 * _; omega) (rw _ rfl).2.2 (hnew hm) rx' rw'
      (alV hQ' rfl rfl) (bdsN R hA (edgeW_all (eOV τ τ.isLt)) rfl rfl rfl) hQ'⟩⟩
  · have h1 : q + 1 = cnt w n t / 8 := by
      have h0 : (!SBool.eval ((cO τ).envAt k g st.data) lastB) = false := hcd.1
      rw [hz] at h0
      simpa using h0
    exact .done _ ⟨_, .inr ⟨h1, stepW R.h (con_ok R.h) hA (Lay.cut_shape ..) rfl (Lay.cut_shape ..) hm hpc (eOT τ τ.isLt) (by omega)
      (show w * t + 8 * (q + 1) ≤ n by omega) h57 (by show 192 = 24 * _; omega) (rw _ rfl).2.2 (hnew hm) (by simp) (by simp)
      (fun _ hq ↦ by cases hq) (bdsN R hA (edgeW_all (eOT τ τ.isLt)) rfl rfl rfl) hk⟩⟩

/-- **The loop over the blocks.** -/
theorem blocks (R : Rn tr k (newP A b s τ) A b s w n c m S) (hst : c.start ≤ t) (ht : t < c.stop) : ∀ (f q : Nat) (g : Nat → BitVec 64) (st : MachineState),
    q + f = cnt w n t / 8 → At k (newP A b s τ) A b s w n c m S (cV τ) dT a (w * t + 8 * q) (Qb A w n t τ q) g st →
    Eventually tr (fun st' ↦ ∃ g', At k (newP A b s τ) A b s w n c m S (cT τ) dT a (tl w n t) (Qa A w n t) g' st') st
  | 0, q, g, st, hf, hA => by have := hA.p.q.2.1; omega
  | f + 1, q, g, st, hf, hA =>
    (v_p R hst ht hA).bindR fun _ ⟨_, h1⟩ ↦ (p_o R hst ht h1).bindR fun _ ⟨_, h2⟩ ↦ (o_next R hst ht h2).bindR fun _ ⟨_, h3⟩ ↦ by
      rcases h3 with ⟨-, h3⟩ | ⟨h1, h3⟩
      · exact blocks R hst ht f (q + 1) _ _ (by omega) h3
      · rw [h1] at h3; exact .done _ ⟨_, h3⟩

/-! ## The last entries -/

/-- The code's ways to an entry's places. -/
theorem alS {env : Env} (hQ : Qs A w n t τ i env.vars) (h9 : env.base 13 = env.vars 56) (h10 : env.base 14 = env.vars 57) : ∀ q ∈ (cS τ).aliases,
    q.1.eval env = env.base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  obtain ⟨⟨-, -, -, h63, -⟩, -, ⟨h56, h57⟩, h58, h68⟩ := hQ
  intro q hq
  have hq : q ∈ [(add (.var 68) (.var 58), 13, 16), ((add (.var 63) (.var 58), 14, 16) : Sym × Nat × Int)] := hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · show BinOp.apply .add .W64 (env.vars 68) (env.vars 58) = env.base 13 + BitVec.ofNat 64 16
    rw [h9, h56, h58, h68, add64, BitVec.add_assoc, BitVec.add_assoc, nadd, nadd]
    congr 2; omega
  · show BinOp.apply .add .W64 (env.vars 63) (env.vars 58) = env.base 14 + BitVec.ofNat 64 16
    rw [h10, h57, h58, h63, add64, ent, BitVec.add_assoc, BitVec.add_assoc, nadd, nadd]
    congr 2; omega

omit [Host] in
theorem tl_add (w n t : Nat) : tl w n t + cnt w n t % 8 = w * t + cnt w n t ∧ w * t ≤ tl w n t := by unfold tl; omega

/-- The regions of last entry `i`. -/
theorem regS (R : Rn tr k N A b s w n c m S) (hst : c.start ≤ t) (ht : t < c.stop) (hQ : Qs A w n t τ i g) :
    (∀ p ∈ [(56, 24)], RdReg (Xc N A b s w n c m S) (g p.1) p.2) ∧ ∀ p ∈ some (57, 24), WrReg (Xc N A b s w n c m S) (g p.1) p.2 := by
  obtain ⟨-, hi, ⟨h56, h57⟩, -⟩ := hQ
  obtain ⟨-, -, -, a4, -⟩ := nums R.h ht
  obtain ⟨e1, e2⟩ := tl_add w n t
  refine ⟨fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · rw [List.mem_singleton] at hp; subst hp
    simp only [h56]
    exact in_reg R τ (i := 1) (by omega) (by decide)
  · cases hp
    simp only [h57]
    exact to_reg R hst ht (i := 1) (by omega) (by omega) (by decide)

/-- **After the blocks**: the pass is done, or the first of the chunk's last entries. -/
theorem t_next (R : Rn tr k N A b s w n c m S) (hst : c.start ≤ t) (ht : t < c.stop)
    (hA : At k N A b s w n c m S (cT τ) dT a (tl w n t) (Qa A w n t) g st) :
    Eventually tr (fun st' ↦ ∃ g', (cnt w n t % 8 = 0 ∧ At k N A b s w n c m S (cZ τ) dT a (tl w n t) (Qa A w n t) g' st') ∨
      At k N A b s w n c m S (cS τ) dT a (tl w n t + 0) (Qs A w n t τ 0) g' st') st := by
  have hq := hA.p.q
  obtain ⟨-, h59, h62, h63, h64, h65, h66⟩ := hA.p.q
  have hz : noRest.eval ((cT τ).envAt k g st.data) = decide (cnt w n t % 8 = 0) := by
    rw [noRest, ev_eq]
    show decide (BinOp.apply .and .W64 (g 62) (g 62) = BitVec.ofNat 64 0) = _
    rw [and64, BitVec.and_self, h62]
    exact decide_eq_decide.mpr ⟨fun h ↦ ofNat_inj (by omega) (by decide) h, fun h ↦ congrArg _ h⟩
  refine walk R.hl R.hp R.h (con_ok R.h) (Lay.cut_shape ..) hA (by simp) (by simp) (runT τ.isLt) ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hcd, hpc⟩ ↦ ?_, fun st' ⟨hm, hcd, hpc⟩ ↦ ?_, trivial⟩
  · exact .done _ ⟨_, .inl ⟨of_decide_eq_true (hz.symm.trans hcd.1), step R.h (con_ok R.h) hA (Lay.cut_shape ..) (Lay.cut_shape ..) hm hpc (eTZ τ τ.isLt)
      (by simp) (by simp) (fun _ hq ↦ by cases hq) (bdsN R hA (edgeB_all (eTZ τ τ.isLt)) rfl rfl rfl) hq⟩⟩
  · have h0 := of_decide_eq_false (hz.symm.trans hcd.1)
    have hbp : g (32 + τ.val) = A.bp τ := by
      rw [hA.p.con _ (by omega) (show 32 + τ.val < 44 by omega)]
      rcases (by omega : τ.val = 0 ∨ τ.val = 1) with h | h
      · obtain rfl : τ = 0 := Fin.ext h
        rfl
      · obtain rfl : τ = 1 := Fin.ext h
        rfl
    have hB : (tailB τ).eval ((cT τ).envAt k g st.data) = A.bp τ + BitVec.ofNat 64 (24 * tl w n t + 16) := by
      show BinOp.apply .add .W64 (BitVec.ofNat 64 16) (BinOp.apply .add .W64 (g 65) (g (32 + τ.val))) = _
      rw [hbp, h65, add64, add64, BitVec.add_comm, BitVec.add_comm (BitVec.ofNat 64 _), BitVec.add_assoc, nadd]
    have back : ∀ (a : BitVec 64) (u v : Nat), a + BitVec.ofNat 64 (u + v) - BitVec.ofNat 64 v = a + BitVec.ofNat 64 u := fun a u v ↦ by
      rw [← nadd, ← BitVec.add_assoc, BitVec.add_sub_cancel]
    have hQ' : Qs A w n t τ 0 (gOf (σT τ) ((cT τ).envAt k g st.data)) := by
      refine ⟨hq, by omega, ⟨?_, ?_⟩, rfl, hB⟩
      · show BinOp.apply .sub .W64 ((tailB τ).eval ((cT τ).envAt k g st.data)) (BitVec.ofNat 64 16) = _
        rw [hB, sub64, back]; rfl
      · show BinOp.apply .sub .W64 (g 63) (BitVec.ofNat 64 16) = _
        rw [h63, sub64, back]; rfl
    obtain ⟨rx', rw'⟩ := regS R hst ht hQ'
    exact .done _ ⟨_, .inr (step R.h (con_ok R.h) hA (Lay.cut_shape ..) (Lay.cut_shape ..) hm hpc (eTS τ τ.isLt) rx' rw' (alS hQ' rfl rfl)
      (bdsN R hA (edgeB_all (eTS τ τ.isLt)) rfl rfl rfl) hQ')⟩

/-- **An entry's product.** -/
theorem s_m (R : Rn tr k N A b s w n c m S) (hst : c.start ≤ t) (ht : t < c.stop)
    (hA : At k N A b s w n c m S (cS τ) dT a e (Qs A w n t τ i) g st) :
    Eventually tr (fun st' ↦ ∃ g', At k N A b s w n c m S (cM τ) dT a e (Qm A b s w n t τ i) g' st') st := by
  have hQ := hA.p.q
  obtain ⟨-, hi, ⟨h56, -⟩, -⟩ := hA.p.q
  obtain ⟨-, -, -, a4, -⟩ := nums R.h ht
  obtain ⟨e1, -⟩ := tl_add w n t
  obtain ⟨rx, rw⟩ := regS R hst ht hQ
  have kp : ∀ j < 150, gOf (σS τ) ((cS τ).envAt k g st.data) j = g j := fun j hj ↦ by
    show (sv (σS τ) j).eval _ = _
    rw [keepS τ τ.isLt j hj]; rfl
  have hQ' : Qs A w n t τ i (gOf (σS τ) ((cS τ).envAt k g st.data)) := by
    simp only [Qs, Qa, Qk, Qt, Qj, kp 50 (by decide), kp 51 (by decide), kp 52 (by decide), kp 53 (by decide), kp 56 (by decide), kp 57 (by decide),
      kp 58 (by decide), kp 59 (by decide), kp 62 (by decide), kp 63 (by decide), kp 64 (by decide), kp 65 (by decide), kp 66 (by decide), kp 68 (by decide)]
    exact hQ
  obtain ⟨-, rw'⟩ := regS R hst ht hQ'
  have al := alS (env := (cS τ).envAt k (gOf (σS τ) ((cS τ).envAt k g st.data)) st.data) hQ' rfl rfl
  refine walk R.hl R.hp R.h (con_ok R.h) (Lay.cut_shape ..) hA rx rw (runS τ.isLt) ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  refine .done _ ⟨_, step R.h (con_ok R.h) hA (Lay.cut_shape ..) (Lay.cut_shape ..) hm hpc (eS τ τ.isLt) (by simp) rw' (fun q hq ↦ ?_)
    (bdsN R hA (edgeB_all (eS τ τ.isLt)) rfl rfl rfl) ⟨hQ', prods_of R hA (K := 1) h56 (by omega) (netS τ τ.isLt)⟩⟩
  obtain rfl : q = (add (.var 63) (.var 58), 13, 16) := List.mem_singleton.mp hq
  exact al _ (.tail _ (.head _))

/-- **An entry's sum and its store**: the next entry, or the pass's end. -/
theorem m_next (R : Rn tr k (newP A b s τ) A b s w n c m S) (hst : c.start ≤ t) (ht : t < c.stop)
    (hA : At k (newP A b s τ) A b s w n c m S (cM τ) dT a (tl w n t + i) (Qm A b s w n t τ i) g st) :
    Eventually tr (fun st' ↦ ∃ g', (i + 1 < cnt w n t % 8 ∧
        At k (newP A b s τ) A b s w n c m S (cS τ) dT a (tl w n t + (i + 1)) (Qs A w n t τ (i + 1)) g' st') ∨
      (i + 1 = cnt w n t % 8 ∧ At k (newP A b s τ) A b s w n c m S (cZ τ) dT a (tl w n t + (i + 1)) (Qa A w n t) g' st')) st := by
  obtain ⟨hQ, hp⟩ := hA.p.q
  obtain ⟨-, rw⟩ := regS R hst ht hQ
  obtain ⟨hq, hi, ⟨h56, h57⟩, h58, h68⟩ := hQ
  have h59 := hq.2.1
  obtain ⟨-, -, -, a4, -, a6⟩ := nums R.h ht
  obtain ⟨e1, e2⟩ := tl_add w n t
  have h58' : BinOp.apply .add .W64 (BitVec.ofNat 64 24) (g 58) = BitVec.ofNat 64 (24 * (i + 1)) := by
    rw [add64, h58, nadd]; congr 1; omega
  have hz : lastE.eval ((cM τ).envAt k g st.data) = decide (i + 1 = cnt w n t % 8) := by
    rw [lastE, ev_eq]
    show decide (g 59 = BinOp.apply .add .W64 (BitVec.ofNat 64 24) (g 58)) = _
    rw [h58', h59]
    refine decide_eq_decide.mpr ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
    have := ofNat_inj (by omega) (by omega) h
    omega
  have hL := old_load R hA (r := 13) (K := 1) h57 (Nat.le_refl _) (by omega) 0 (by decide)
  have hout : ∀ l < 3, (outM l).eval ((cM τ).envAt k g st.data) = limb (outE A b s τ st.data.dmem (tl w n t + i)) l := fun l hl ↦ by
    have v : ((cM τ).envAt k g st.data).load 13 (24 * 0 + 8 * l) 8 ^^^ red (g (150 + 6 * 0 + 2 * l)) (g (150 + 6 * 0 + 2 * l + 1)) =
        limb (outE A b s τ st.data.dmem (tl w n t + i)) l := by
      rw [hL l hl, hp 0 (by decide) l hl, outE, limb_add, old_eq R hA (Nat.le_refl _) (by omega)]; rfl
    rw [← v]
    rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2) with rfl | rfl | rfl
    · exact outV_eval (sh2_eval (by decide))
    · exact outV_eval (sh2_eval (by decide))
    · exact outA_eval (shN_eval _)
  have hnew : ∀ {st' : MachineState}, Match ((cM τ).envAt k g st.data) (sM τ) st'.data → ∀ o < 24, st'.data.dmem.get? (g 57 + BitVec.ofNat 64 o) =
      some (newP A b s τ st.data.dmem (tl w n t + i + o / 24) (o % 24)) := fun {st'} hm o ho ↦
    elem_bytes (k := 1) (v := fun j ↦ (outM j).eval ((cM τ).envAt k g st.data)) (y := fun e ↦ outE A b s τ st.data.dmem (tl w n t + i + e)) (fun o ho ↦ by
      have h := storeM τ τ.isLt o ho
      rw [hm.mem 13 (g 57) 24 rfl o ho]
      unfold memByte
      revert h
      cases findWrite 13 o (sM τ).mem with
      | none => intro h; cases h
      | some p =>
        intro h
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        simp only
        rw [acEq_eval _ _ _ h.1, h.2]) (fun e he l hl ↦ by
      obtain rfl : e = 0 := by omega
      rw [Nat.mul_zero, Nat.zero_add, Nat.add_zero]
      exact hout l hl) ho
  refine walk R.hl R.hp R.h (con_ok R.h) (Lay.cut_shape ..) hA (by simp) rw (runM τ.isLt) ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hcd, hpc⟩ ↦ ?_, fun st' ⟨hm, hcd, hpc⟩ ↦ ?_, trivial⟩
  · have h1 : ¬ i + 1 = cnt w n t % 8 := by
      have h0 : (!SBool.eval ((cM τ).envAt k g st.data) lastE) = true := hcd.1
      rw [hz] at h0
      simpa using h0
    have hQ' : Qs A w n t τ (i + 1) (gOf σM ((cM τ).envAt k g st.data)) := by
      refine ⟨hq, by omega, ⟨?_, ?_⟩, h58', h68⟩
      · show BinOp.apply .add .W64 (g 56) (BitVec.ofNat 64 24) = _
        rw [add64, h56, BitVec.add_assoc, nadd]; rfl
      · show BinOp.apply .add .W64 (g 57) (BitVec.ofNat 64 24) = _
        rw [add64, h57, ent, BitVec.add_assoc, nadd]; rfl
    obtain ⟨rx', rw'⟩ := regS R hst ht hQ'
    exact .done _ ⟨_, .inl ⟨by omega, stepW R.h (con_ok R.h) hA (Lay.cut_shape ..) rfl (Lay.cut_shape ..) hm hpc (eMS τ τ.isLt) (by omega)
      (show tl w n t + (i + 1) ≤ n by omega) h57 (by show 24 = 24 * _; omega) (rw _ rfl).2.2 (hnew hm) rx' rw' (alS hQ' rfl rfl)
      (bdsN R hA (edgeW_all (eMS τ τ.isLt)) rfl rfl rfl) hQ'⟩⟩
  · have h1 : i + 1 = cnt w n t % 8 := by
      have h0 : (!SBool.eval ((cM τ).envAt k g st.data) lastE) = false := hcd.1
      rw [hz] at h0
      simpa using h0
    exact .done _ ⟨_, .inr ⟨h1, stepW R.h (con_ok R.h) hA (Lay.cut_shape ..) rfl (Lay.cut_shape ..) hm hpc (eMZ τ τ.isLt) (by omega)
      (show tl w n t + (i + 1) ≤ n by omega) h57 (by show 24 = 24 * _; omega) (rw _ rfl).2.2 (hnew hm) (by simp) (by simp)
      (fun _ hq ↦ by cases hq) (bdsN R hA (edgeW_all (eMZ τ τ.isLt)) rfl rfl rfl) hq⟩⟩

/-- **The loop over the last entries.** -/
theorem tails (R : Rn tr k (newP A b s τ) A b s w n c m S) (hst : c.start ≤ t) (ht : t < c.stop) : ∀ (f i : Nat) (g : Nat → BitVec 64) (st : MachineState),
    i + f = cnt w n t % 8 → At k (newP A b s τ) A b s w n c m S (cS τ) dT a (tl w n t + i) (Qs A w n t τ i) g st →
    Eventually tr (fun st' ↦ ∃ g', At k (newP A b s τ) A b s w n c m S (cZ τ) dT a (w * t + cnt w n t) (Qa A w n t) g' st') st
  | 0, i, g, st, hf, hA => by have := hA.p.q.2.1; omega
  | f + 1, i, g, st, hf, hA =>
    (s_m R hst ht hA).bindR fun _ ⟨_, h1⟩ ↦ (m_next R hst ht h1).bindR fun _ ⟨_, h3⟩ ↦ by
      rcases h3 with ⟨-, h3⟩ | ⟨h1, h3⟩
      · exact tails R hst ht f (i + 1) _ _ (by omega) h3
      · rw [h1, (tl_add w n t).1] at h3; exact .done _ ⟨_, h3⟩

/-! ## The pass -/

/-- **From a pass's start** to its first block, or to the chunk's last entries when it has no block. -/
theorem a_next (R : Rn tr k N A b s w n c m S) (hst : c.start ≤ t) (ht : t < c.stop) (hA : At k N A b s w n c m S (cA τ) dT a (w * t) (Qa A w n t) g st) :
    Eventually tr (fun st' ↦ ∃ g', (cnt w n t / 8 = 0 ∧ At k N A b s w n c m S (cT τ) dT a (w * t) (Qa A w n t) g' st') ∨
      At k N A b s w n c m S (cV τ) dT a (w * t + 8 * 0) (Qb A w n t τ 0) g' st') st := by
  have hq := hA.p.q
  obtain ⟨⟨-, h52, h53⟩, -, -, -, h64, -, h66⟩ := hA.p.q
  obtain ⟨-, -, -, a4, -, a6⟩ := nums R.h ht
  obtain ⟨-, hn, hlen⟩ := weight R.h τ
  have hw : g (32 + τ.val) = A.bp τ ∧ g (34 + τ.val) = BitVec.ofNat 64 (b τ).length := by
    rw [hA.p.con _ (by omega) (show 32 + τ.val < 44 by omega), hA.p.con _ (by omega) (show 34 + τ.val < 44 by omega)]
    rcases (by omega : τ.val = 0 ∨ τ.val = 1) with h | h
    · obtain rfl : τ = 0 := Fin.ext h
      exact ⟨rfl, rfl⟩
    · obtain rfl : τ = 1 := Fin.ext h
      exact ⟨rfl, rfl⟩
  have c1 : (longS τ).eval ((cA τ).envAt k g st.data) = false := by
    show (!SBool.eval _ _ && !SBool.eval _ _) = false
    rw [ev_ult, ev_eq, show Sym.eval _ (.var 64) = g 64 from rfl, show Sym.eval _ (.var (34 + τ.val)) = g (34 + τ.val) from rfl, h64, hw.2,
      toNat_ofNat_of (by omega), toNat_ofNat_of (by omega)]
    by_cases h : w * t + cnt w n t = (b τ).length
    · simp [h]
    · rw [decide_eq_true (by omega)]; rfl
  have hb : Sym.eval ((cA τ).envAt k g st.data) blocksS = BitVec.ofNat 64 (cnt w n t / 8) := by
    show BinOp.apply .shr .W64 (g 52) (BitVec.ofNat 64 3) = _
    rw [shr64 _ (by decide), h52, nshr 3 (by omega)]; rfl
  have hz : noBlock.eval ((cA τ).envAt k g st.data) = decide (cnt w n t / 8 = 0) := by
    rw [noBlock, ev_eq]
    show decide (BinOp.apply .and .W64 (Sym.eval _ blocksS) (Sym.eval _ blocksS) = BitVec.ofNat 64 0) = _
    rw [and64, BitVec.and_self, hb]
    exact decide_eq_decide.mpr ⟨fun h ↦ ofNat_inj (by omega) (by decide) h, fun h ↦ congrArg _ h⟩
  obtain ⟨S0, hrun⟩ := runA τ.isLt
  refine walk R.hl R.hp R.h (con_ok R.h) (Lay.cut_shape ..) hA (by simp) (by simp) hrun ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hcd, hpc⟩ ↦ ?_, fun st' ⟨hm, hcd, hpc⟩ ↦ ?_, fun st' ⟨hm, hcd, hpc⟩ ↦ ?_, trivial⟩
  · exact absurd (c1.symm.trans hcd.1) Bool.false_ne_true
  · exact .done _ ⟨_, .inl ⟨of_decide_eq_true (hz.symm.trans hcd.1), step R.h (con_ok R.h) hA (Lay.cut_shape ..) (Lay.cut_shape ..) hm hpc (eAT τ τ.isLt)
      (by simp) (by simp) (fun _ hq ↦ by cases hq) (bdsN R hA (edgeB_all (eAT τ τ.isLt)) rfl rfl rfl) hq⟩⟩
  · have h0 := of_decide_eq_false (hz.symm.trans hcd.1)
    have hQ' : Qb A w n t τ 0 (gOf (σA τ) ((cA τ).envAt k g st.data)) := by
      refine ⟨hq, by omega, hb, rfl, ?_, ?_, h53⟩
      · show BinOp.apply .add .W64 (BitVec.ofNat 64 160) (BinOp.apply .add .W64 (g (32 + τ.val)) (g 66)) = _
        rw [add64, add64, hw.1, h66, BitVec.add_comm, BitVec.add_assoc, nadd]
      · show BinOp.apply .add .W64 (g (32 + τ.val)) (g 66) = _
        rw [add64, hw.1, h66]; rfl
    obtain ⟨rx', rw'⟩ := regV R hst ht hQ'
    exact .done _ ⟨_, .inr (step R.h (con_ok R.h) hA (Lay.cut_shape ..) (Lay.cut_shape ..) hm hpc (eAV τ τ.isLt) rx' rw' (alV hQ' rfl rfl)
      (bdsN R hA (edgeB_all (eAV τ τ.isLt)) rfl rfl rfl) hQ')⟩

/-- **Pass `τ` over chunk `t`.** -/
theorem pass (R : Rn tr k (newP A b s τ) A b s w n c m S) (hst : c.start ≤ t) (ht : t < c.stop)
    (hA : At k (newP A b s τ) A b s w n c m S (cA τ) dT (w * t) (w * t) (Qa A w n t) g st) :
    Eventually tr (fun st' ↦ ∃ g', At k (newP A b s τ) A b s w n c m S (cZ τ) dT (w * t) (w * t + cnt w n t) (Qa A w n t) g' st') st := by
  have tail : ∀ {g st}, At k (newP A b s τ) A b s w n c m S (cT τ) dT (w * t) (tl w n t) (Qa A w n t) g st →
      Eventually tr (fun st' ↦ ∃ g', At k (newP A b s τ) A b s w n c m S (cZ τ) dT (w * t) (w * t + cnt w n t) (Qa A w n t) g' st') st := fun hT ↦
    (t_next R hst ht hT).bindR fun _ ⟨_, h⟩ ↦ by
      rcases h with ⟨h0, h⟩ | h
      · rw [show tl w n t = w * t + cnt w n t by have := (tl_add w n t).1; omega] at h; exact .done _ ⟨_, h⟩
      · exact tails R hst ht (cnt w n t % 8) 0 _ _ (by omega) h
  refine (a_next R hst ht hA).bindR fun _ ⟨_, h2⟩ ↦ ?_
  rcases h2 with ⟨h0, h2⟩ | h2
  · exact tail (by rw [tl, h0]; exact h2)
  · exact (blocks R hst ht (cnt w n t / 8) 0 _ _ (by omega) h2).bindR fun _ ⟨_, h3⟩ ↦ tail h3

end

end ProverX64V3Clmul.Whir.Glue
