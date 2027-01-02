module

public import ProverX64V3Clmul.Whir.LiftPatterns.Facts

/-!
# `Terms::lift`'s pattern weights: one pattern of a block

`p_next`: a pattern without claims has the sum `0`. Else its first claim (`b_c`, `c1_m`, `m1_next`), and the loop over the others (`l_c`, `c2_m`, `m2_next`,
`claims_loop`). `pattern`: from a pattern's start to its sum. `w_next`: the sum's store, then the next pattern or the block's end. `block`: all the patterns.
-/

namespace ProverX64V3Clmul.Whir.LiftPatterns

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters ProverAsm.Runtime ProverX64V3Clmul.Whir.Chunks ProverX64V3Clmul.Whir.ChunkWalk
  ProverX64V3Clmul.Whir.Kernels
open ProverAsm.Field.Lanes (red)
open ProverX64V3Clmul.Whir.BasisTermsClosure03

@[expose] public section

/-- **A run of the trampoline's code**: where the code is, the step relation takes the claim's steps, and what the claim found. -/
structure Rn [Host] (tr : MachineState → (MachineState → Prop) → Prop) (k : Nat) (A : LiftPatternsAt) (T : Tms) (a : List E) (c : Claim) (m : MachineData)
    (S : Nat) : Prop where
  hp : Placed code k
  hl : ∀ s' P, step1Acc (Ctx.Rd (Xc A T a c m S)) (Ctx.Wr (Xc A T a c m S)) Host.exe s' P → tr s' P
  h : Ok L.F (Xc A T a c m S)

/-- **At cut `B`**: the elements `i` to `e` are made since memory was `dT`, and the ghosts meet `Q`. -/
abbrev At [Host] (k : Nat) (A : LiftPatternsAt) (T : Tms) (a : List E) (c : Claim) (m : MachineData) (S : Nat) (B : Cut2) (dT : DataMem) (i e : Nat)
    (Q : (Nat → BitVec 64) → Prop) (g : Nat → BitVec 64) (st : MachineState) : Prop :=
  At2 k m L.F ((Xc A T a c m S).Out L.F) noH B (PB (Xc A T a c m S) L.N (G A T a) dT i e Q) g st

end

public section

variable [Host] {tr : MachineState → (MachineState → Prop) → Prop} {k : Nat} {A : LiftPatternsAt} {T : Tms} {a : List E} {c : Claim} {m : MachineData}
  {S t p q i e : Nat} {dT : DataMem} {B : Cut2} {Q : (Nat → BitVec 64) → Prop} {g : Nat → BitVec 64} {st : MachineState}

omit [Host] in
theorem one [Kraken.Labels] {x : Ctx} {j n : Nat} {g : Nat → BitVec 64} {b : BitVec 64} (hg : g j = b) (h : RdReg x b n) : ∀ p ∈ [(j, n)], RdReg x (g p.1) p.2 := fun p hp ↦ by
  obtain rfl : p = (j, n) := List.mem_singleton.mp hp
  simp only [hg]; exact h

/-- The regions of a claim's two entries. -/
theorem entries_reg (R : Rn tr k A T a c m S) (ht : t < c.stop) (hp : p < T.patterns.length) (hq : q < (claims T p).length) (hc : Qc A T t p q g) :
    ∀ p ∈ [(62, 24), (63, 24)], RdReg (Xc A T a c m S) (g p.1) p.2 := by
  obtain ⟨-, ht', -⟩ := nums R.h ht
  obtain ⟨h1, h2⟩ := claim_in R.h.inv hp hq
  rw [Nat.succ_mul] at h2
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · simp only [hc.2.1]; exact a_reg R.h h1
  · simp only [hc.2.2]; exact g_reg R.h (by omega)

/-- The region of the pattern's element. -/
theorem el_reg (R : Rn tr k A T a c m S) (hst : c.start ≤ t) (ht : t < c.stop) (hp : p < T.patterns.length)
    (h57 : g 57 = ent A (T.patterns.length * t + p)) : ∀ p ∈ some (57, 24), WrReg (Xc A T a c m S) (g p.1) p.2 := fun x hx ↦ by
  cases hx
  obtain ⟨-, -, a2, a3, -⟩ := nums R.h ht
  simp only [h57]
  exact out_reg (x := Xc A T a c m S) (k := 1) rfl R.h.inv.fits hst ht (by rw [a2]; omega) (by rw [a3]; omega) (by decide)

/-- The place of the pattern's element, as the code finds it. -/
theorem el_eval {env : Env} {s : Sym} (h53 : env.vars 53 = ent A (T.patterns.length * t)) (hs : s.eval env = BitVec.ofNat 64 p) :
    (elS s).eval env = ent A (T.patterns.length * t + p) := by
  show BinOp.apply .add .W64 (env.vars 53) ((mul (x3 s) 8).eval env) = _
  rw [mul_eval (x3_eval hs), h53, add64, ent, ent, BitVec.add_assoc, nadd]; congr 2; omega

/-- The place of a pattern's words, as the code finds it. -/
theorem pat_eval {env : Env} {s : Sym} (h33 : env.vars 33 = A.pp) (hs : s.eval env = BitVec.ofNat 64 p) :
    (patS s).eval env = A.pp + BitVec.ofNat 64 (120 * p + 32) := by
  show BinOp.apply .add .W64 (BitVec.ofNat 64 32) (BinOp.apply .add .W64 (env.vars 33) (BinOp.apply .mul .W64 (s.eval env) (BitVec.ofNat 64 120))) = _
  rw [hs, h33, mul64, add64, add64, nmul, BitVec.add_comm, BitVec.add_assoc, nadd]; congr 2; omega

/-- The code's way to the pattern's words. -/
theorem al_pat {env : Env} (h33 : env.vars 33 = A.pp) (h54 : env.vars 54 = BitVec.ofNat 64 p) (h55 : env.vars 55 = A.pp + BitVec.ofNat 64 (120 * p + 32))
    (h8 : env.base 8 = env.vars 55) : ∀ q ∈ cP.aliases, q.1.eval env = env.base q.2.1 + BitVec.ofInt 64 q.2.2 := fun q hq ↦ by
  obtain rfl : q = (add (.var 33) (.bin .mul .W64 (.var 54) (.lit 120)), 8, -32) := List.mem_singleton.mp hq
  show BinOp.apply .add .W64 (env.vars 33) (BinOp.apply .mul .W64 (env.vars 54) (BitVec.ofNat 64 120)) = env.base 8 + BitVec.ofInt 64 (-32)
  rw [h8, h55, h33, h54, mul64, add64, nmul, ← nadd, ← BitVec.add_assoc, Nat.mul_comm p]
  bv_omega

/-- The code's way to the pattern's element. -/
theorem al_el {env : Env} (h53 : env.vars 53 = ent A (T.patterns.length * t)) (h54 : env.vars 54 = BitVec.ofNat 64 p)
    (h57 : env.vars 57 = ent A (T.patterns.length * t + p)) (h8 : env.base 8 = env.vars 57) :
    ∀ q ∈ cW.aliases, q.1.eval env = env.base q.2.1 + BitVec.ofInt 64 q.2.2 := fun q hq ↦ by
  obtain rfl : q = (elS (.var 54), 8, 0) := List.mem_singleton.mp hq
  rw [el_eval (env := env) (s := .var 54) h53 h54, h8, h57]; exact (BitVec.add_zero _).symm

/-- The code's ways to a claim's entries: of `a`, and of `gamma` from a sum `b` of numbers or from the block's place. -/
theorem a_eval {env : Env} {s : Sym} {cc : Nat} (h35 : env.vars 35 = A.ap) (hs : s.eval env = BitVec.ofNat 64 cc) :
    (aS s).eval env = A.ap + BitVec.ofNat 64 (24 * cc) := by
  show BinOp.apply .add .W64 (env.vars 35) ((mul (x3 s) 8).eval env) = _
  rw [mul_eval (x3_eval hs), h35, add64]; congr 2; omega

theorem g_eval {env : Env} {s h : Sym} {u v : Nat} (h31 : env.vars 31 = A.gp) (hs : s.eval env = BitVec.ofNat 64 u) (hh : h.eval env = BitVec.ofNat 64 v) :
    (add (add (.var 31) (mul (x3 s) 8)) (mul (x3 h) 8)).eval env = A.gp + BitVec.ofNat 64 (24 * (u + v)) := by
  show BinOp.apply .add .W64 (BinOp.apply .add .W64 (env.vars 31) ((mul (x3 s) 8).eval env)) ((mul (x3 h) 8).eval env) = _
  rw [mul_eval (x3_eval hs), mul_eval (x3_eval hh), h31, add64, add64, BitVec.add_assoc, nadd]; congr 2; omega

theorem h_eval {env : Env} {s : Sym} {u v : Nat} (h67 : env.vars 67 = A.gp + BitVec.ofNat 64 (24 * v)) (hs : s.eval env = BitVec.ofNat 64 u) :
    (add (.var 67) (mul (x3 s) 8)).eval env = A.gp + BitVec.ofNat 64 (24 * (u + v)) := by
  show BinOp.apply .add .W64 (env.vars 67) ((mul (x3 s) 8).eval env) = _
  rw [mul_eval (x3_eval hs), h67, add64, BitVec.add_assoc, nadd]; congr 2; omega

/-- The shift at every cut. -/
theorem shift (R : Rn tr k A T a c m S) (hA : At k A T a c m S B dT i e Q g st) :
    kS.eval (B.envAt k g st.data) = BitVec.ofNat 64 (T.laneVars - T.lowVars) ∧ nS.eval (B.envAt k g st.data) = BitVec.ofNat 64 T.nBlocks ∧
      T.laneVars - T.lowVars < 64 ∧ T.nBlocks = 2 ^ (T.laneVars - T.lowVars) := by
  have hs := shape R.h.inv
  have h1 := kS_eval (env := B.envAt k g st.data) (hA.p.con 37 (by decide) (by decide)) (hA.p.con 38 (by decide) (by decide)) hs.low hs.lane
  have hu : T.laneVars - T.lowVars < 64 := by have := hs.lane; omega
  refine ⟨h1, ?_, hu, rfl⟩
  show BinOp.apply .shl .W64 (BitVec.ofNat 64 1) (kS.eval _) = _
  rw [h1, shl64 _ hu, nshl, Nat.one_mul]; rfl

/-- **The product of a walk's claim.** -/
theorem prod_of (hA : At k A T a c m S B dT i e Q g st) {σ : List (Nat × Sym)} (ht : t < T.nBlocks) (hp : p < T.patterns.length)
    (hq : q < (claims T p).length) (h8 : (B.envAt k g st.data).base 8 = A.ap + BitVec.ofNat 64 (24 * (claims T p).getD q 0))
    (h9 : (B.envAt k g st.data).base 9 = A.gp + BitVec.ofNat 64 (24 * ((claims T p).getD q 0 * T.nBlocks + t)))
    (s2 : ∀ l < 3, acEq 3 (unjD (sv σ (150 + 2 * l))) (net l cl aW gW) = true ∧ acEq 3 (unjD (sv σ (150 + 2 * l + 1))) (net l ch aW gW) = true) :
    Prod T a t ((claims T p).getD q 0) (gOf σ (B.envAt k g st.data)) := by
  intro l hl
  obtain ⟨h1, h2⟩ := claim_in hA.p.inv hp hq
  rw [Nat.succ_mul] at h2
  have hs := hA.p.inv.src.1
  show red ((sv σ _).eval (B.envAt k g st.data)) ((sv σ _).eval (B.envAt k g st.data)) = _
  rw [← unjD_eval (sv σ (150 + 2 * l)), ← unjD_eval (sv σ (150 + 2 * l + 1)), acEq_eval _ _ _ (s2 l hl).1, acEq_eval _ _ _ (s2 l hl).2]
  refine net_red (r := aW) (d := gW) (fun l hl ↦ ?_) (fun l hl ↦ ?_) hl
  · have := load_limb hs.2.2.2.2.2.2.2.2.2.2.2.2.1 h8 (i := 0) h1 hl
    rwa [Nat.mul_zero, Nat.zero_add] at this
  · have := load_limb hs.2.2.2.2.2.2.2.2.2.2.2.1 h9 (i := 0) (by rw [Array.length_toList]; omega) hl
    rwa [Nat.mul_zero, Nat.zero_add] at this

/-- **A reduced product plus a word.** -/
theorem out_eval {env : Env} {l : Nat} (hl : l < 3) (x : Sym) : (outM l x).eval env = x.eval env ^^^ red (env.vars (150 + 2 * l)) (env.vars (150 + 2 * l + 1)) := by
  rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2) with rfl | rfl | rfl
  · exact outV_eval (sh2_eval (by decide))
  · exact outV_eval (sh2_eval (by decide))
  · exact outA_eval (shN_eval _)

/-! ## The steps -/

/-- **From a pattern's start**: to its sum when it has no claim, or to its first claim. -/
theorem p_next (R : Rn tr k A T a c m S) (hst : c.start ≤ t) (ht : t < c.stop) (hA : At k A T a c m S cP dT i e (Qp A T t p) g st) :
    Eventually tr (fun st' ↦ ∃ g', At k A T a c m S cW dT i e (Qw A T a t p) g' st' ∨ At k A T a c m S cB dT i e (Qq A T t p 0) g' st') st := by
  have hQ := hA.p.q
  obtain ⟨-, hp, h53, h54, h55, h56⟩ := hA.p.q
  obtain ⟨w1, w2, w3, -⟩ := hA.p.inv.src.2.1 p hp
  have l0 : (cP.envAt k g st.data).load 8 0 8 = A.cps p := by
    have := LibcWitness.load_of_wordAt (env := cP.envAt k g st.data) (r := 8) (off := 0) (show WordAt st.data.dmem (g 55 + BitVec.ofNat 64 0) 8 _ by
      rw [h55, BitVec.add_zero]; exact w1)
    rw [this, ofNat_toNat]
  have l8 : (cP.envAt k g st.data).load 8 8 8 = BitVec.ofNat 64 (claims T p).length :=
    LibcWitness.load_of_wordAt (env := cP.envAt k g st.data) (r := 8) (off := 8) (show WordAt st.data.dmem (g 55 + BitVec.ofNat 64 8) 8 _ by rw [h55]; exact w2)
  have hlt := word_lt w2
  have hz : (SBool.cmp .eq .W64 (.bin .and .W64 (.load 8 8 8) (.load 8 8 8)) (.lit 0)).eval (cP.envAt k g st.data) = decide ((claims T p).length = 0) := by
    rw [ev_eq]
    show decide (BinOp.apply .and .W64 ((cP.envAt k g st.data).load 8 8 8) ((cP.envAt k g st.data).load 8 8 8) = BitVec.ofNat 64 0) = _
    rw [and64, BitVec.and_self, l8]
    exact decide_eq_decide.mpr ⟨fun h ↦ ofNat_inj hlt (by decide) h, fun h ↦ congrArg _ h⟩
  refine walk R.hl R.hp R.h (con_ok R.h) (Lay.cut_shape ..) hA (one h55 (pat_reg R.h hp)) (by simp) wP ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hcd, hpc⟩ ↦ ?_, fun st' ⟨hm, hcd, hpc⟩ ↦ ?_, trivial⟩
  · have h0 := of_decide_eq_true (hz.symm.trans hcd.1)
    have h57 := el_eval (env := cP.envAt k g st.data) (s := .var 54) h53 h54
    have hQ' : Qw A T a t p (gOf σPW (cP.envAt k g st.data)) := ⟨hQ, h57, fun l hl ↦ by
      rw [h0, accE_zero]
      rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2) with rfl | rfl | rfl <;> rfl⟩
    exact .done _ ⟨_, .inl (step R.h (con_ok R.h) hA (Lay.cut_shape ..) (Lay.cut_shape ..) hm hpc ePW (by simp) (el_reg R hst ht hp h57)
      (al_el h53 h54 h57 rfl) (fun _ hq ↦ by cases hq) hQ')⟩
  · have h0 := of_decide_eq_false (hz.symm.trans hcd.1)
    have hQ' : Qq A T t p 0 (gOf σP (cP.envAt k g st.data)) := ⟨hQ, by omega, l8, l0, by
      show (cP.envAt k g st.data).load 8 0 8 = _
      rw [l0]; exact (BitVec.add_zero _).symm⟩
    refine .done _ ⟨_, .inr (step R.h (con_ok R.h) hA (Lay.cut_shape ..) (Lay.cut_shape ..) hm hpc ePB (one hQ'.2.2.2.2 (slot_reg R.h hp (by omega))) (by simp)
      (fun x hx ↦ ?_) (fun _ hq ↦ by cases hq) hQ')⟩
    obtain rfl : x = (.var 59, 8, 0) := List.mem_singleton.mp hx
    exact (BitVec.add_zero _).symm

/-- The word at the place of claim `q`. -/
theorem slot_load (hA : At k A T a c m S B dT i e Q g st) (hp : p < T.patterns.length) (hq : q < (claims T p).length)
    (h8 : (B.envAt k g st.data).base 8 = A.cps p + BitVec.ofNat 64 (8 * q)) :
    (Sym.load 8 0 8).eval (B.envAt k g st.data) = BitVec.ofNat 64 ((claims T p).getD q 0) :=
  LibcWitness.load_of_wordAt (env := B.envAt k g st.data) (r := 8) (off := 0) (show WordAt st.data.dmem ((B.envAt k g st.data).base 8 + BitVec.ofNat 64 0) 8 _ by
    rw [h8, BitVec.add_zero]; exact (hA.p.inv.src.2.1 p hp).2.2.2 q hq)

/-- **The first claim.** -/
theorem b_c (R : Rn tr k A T a c m S) (ht : t < c.stop) (hA : At k A T a c m S cB dT i e (Qq A T t p 0) g st) :
    Eventually tr (fun st' ↦ ∃ g', At k A T a c m S cC1 dT i e (fun g ↦ Qq A T t p 0 g ∧ Qc A T t p 0 g) g' st') st := by
  have hQ := hA.p.q
  obtain ⟨⟨h50, hp, -⟩, hq, -, -, h60⟩ := hA.p.q
  obtain ⟨s1, -, s3, s4⟩ := shift R hA
  have l0 := slot_load hA hp hq (show g 60 = _ from h60)
  have h62 := a_eval (env := cB.envAt k g st.data) (hA.p.con 35 (by decide) (by decide)) l0
  have l1 : (Sym.bin .shl .W64 (.load 8 0 8) kS).eval (cB.envAt k g st.data) = BitVec.ofNat 64 ((claims T p).getD 0 0 * T.nBlocks) := by
    show BinOp.apply .shl .W64 (Sym.eval _ (.load 8 0 8)) (kS.eval _) = _
    rw [s1, l0, shl64 _ s3, nshl, ← s4]
  have h63 := g_eval (env := cB.envAt k g st.data) (h := .var 50) (hA.p.con 31 (by decide) (by decide)) l1 h50
  refine walk R.hl R.hp R.h (con_ok R.h) (Lay.cut_shape ..) hA (one h60 (slot_reg R.h hp hq)) (by simp) wB ⟨trivial, trivial⟩
    ⟨fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  have hQc : Qc A T t p 0 (gOf σB (cB.envAt k g st.data)) := ⟨l0, h62, h63⟩
  refine .done _ ⟨_, step R.h (con_ok R.h) hA (Lay.cut_shape ..) (Lay.cut_shape ..) hm hpc eB (entries_reg R ht hp hq hQc) (by simp) (fun x hx ↦ ?_)
    (fun _ hq ↦ by cases hq) ⟨hQ, hQc⟩⟩
  have s1' := kS_eval (env := cC1.envAt k (gOf σB (cB.envAt k g st.data)) st'.data) (hA.p.con 37 (by decide) (by decide)) (hA.p.con 38 (by decide) (by decide))
    (shape R.h.inv).low (shape R.h.inv).lane
  have hx : x ∈ [aAt, gAt] := hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ((a_eval (env := cC1.envAt k (gOf σB (cB.envAt k g st.data)) st'.data) (s := .var 61) (hA.p.con 35 (by decide) (by decide)) l0).trans h62.symm).trans
      (BitVec.add_zero _).symm
  · have l1' := start_eval (env := cC1.envAt k (gOf σB (cB.envAt k g st.data)) st'.data) (k := kS) l0 s1' s3
    exact ((g_eval (env := cC1.envAt k (gOf σB (cB.envAt k g st.data)) st'.data) (h := .var 50) (hA.p.con 31 (by decide) (by decide)) l1' h50).trans h63.symm).trans
      (BitVec.add_zero _).symm

/-- The numbers of the claim's checks. -/
theorem checks (R : Rn tr k A T a c m S) (hA : At k A T a c m S B dT i e Q g st) (hp : p < T.patterns.length) (hq : q < (claims T p).length)
    (h61 : g 61 = BitVec.ofNat 64 ((claims T p).getD q 0)) {s n : Sym} (hs : s.eval (B.envAt k g st.data) = BitVec.ofNat 64 (T.laneVars - T.lowVars))
    (hn : n.eval (B.envAt k g st.data) = BitVec.ofNat 64 T.nBlocks) :
    bad1.eval (B.envAt k g st.data) = false ∧ (bad2 s).eval (B.envAt k g st.data) = false ∧ (bad3 s n).eval (B.envAt k g st.data) = false := by
  obtain ⟨-, -, s3, s4⟩ := shift R hA
  obtain ⟨h1, h2⟩ := claim_in R.h.inv hp hq
  have hw := R.h.inv.src.1
  exact claim_ok h61 (hA.p.con 36 (by decide) (by decide)) (hA.p.con 32 (by decide) (by decide)) hs (by rw [← s4]; exact hn) s3 h1 (by rw [← s4]; exact h2)
    (word_lt hw.2.2.2.1) (word_lt hw.2.2.2.2.2.1)

/-- **The first claim's product**: no check fails. -/
theorem c1_m (R : Rn tr k A T a c m S) (ht : t < c.stop) (hA : At k A T a c m S cC1 dT i e (fun g ↦ Qq A T t p 0 g ∧ Qc A T t p 0 g) g st) :
    Eventually tr (fun st' ↦ ∃ g', At k A T a c m S cM1 dT i e (fun g ↦ Qq A T t p 0 g ∧ Qr T g ∧ g 73 = BitVec.ofNat 64 (3 * t) ∧
      Prod T a t ((claims T p).getD 0 0) g) g' st') st := by
  obtain ⟨hQ, hQc⟩ := hA.p.q
  obtain ⟨⟨h50, hp, -⟩, hq, -⟩ := hA.p.q.1
  obtain ⟨s1, s2, s3, s4⟩ := shift R hA
  obtain ⟨-, ht', -⟩ := nums R.h ht
  obtain ⟨b1, b2, b3⟩ := checks R hA hp hq hQc.1 s1 s2
  have hnb : T.nBlocks < 2 ^ 64 := by rw [s4]; exact Nat.pow_lt_pow_right (by decide) s3
  have b4 : (SBool.cmp .ult .W64 (.var 50) nS).eval (cC1.envAt k g st.data) = true := by
    rw [ev_ult, s2, show Sym.eval (cC1.envAt k g st.data) (.var 50) = BitVec.ofNat 64 t from h50, toNat_ofNat_of (by omega), toNat_ofNat_of hnb]
    exact decide_eq_true ht'
  refine walk R.hl R.hp R.h (con_ok R.h) (Lay.cut_shape ..) hA (entries_reg R ht hp hq hQc) (by simp) wC1 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hcd, hpc⟩ ↦ ?_, fun st' ⟨hm, hcd, hpc⟩ ↦ ?_, fun st' ⟨hm, hcd, hpc⟩ ↦ ?_, fun st' ⟨hm, hcd, hpc⟩ ↦ ?_, fun st' ⟨hm, hcd, hpc⟩ ↦ ?_, trivial⟩
  · exact absurd (b1.symm.trans hcd.1) Bool.false_ne_true
  · exact absurd (b2.symm.trans hcd.1) Bool.false_ne_true
  · exact absurd (b3.symm.trans hcd.1) Bool.false_ne_true
  · have h0 : (!SBool.eval (cC1.envAt k g st.data) (.cmp .ult .W64 (.var 50) nS)) = true := hcd.1
    rw [b4] at h0; cases h0
  · exact .done _ ⟨_, step R.h (con_ok R.h) hA (Lay.cut_shape ..) (Lay.cut_shape ..) hm hpc eC1 (by simp) (by simp) (fun _ hq ↦ by cases hq)
      (fun _ hq ↦ by cases hq) ⟨hQ, ⟨s1, s2⟩, x3_eval (env := cC1.envAt k g st.data) (s := .var 50) h50, prod_of hA ht' hp hq hQc.2.1 hQc.2.2 netC1⟩⟩

/-- **The sum of one claim**: to the loop over the others, or to the pattern's sum. -/
theorem m1_next (R : Rn tr k A T a c m S) (hst : c.start ≤ t) (ht : t < c.stop)
    (hA : At k A T a c m S cM1 dT i e (fun g ↦ Qq A T t p 0 g ∧ Qr T g ∧ g 73 = BitVec.ofNat 64 (3 * t) ∧ Prod T a t ((claims T p).getD 0 0) g) g st) :
    Eventually tr (fun st' ↦ ∃ g', At k A T a c m S cW dT i e (Qw A T a t p) g' st' ∨ At k A T a c m S cL dT i e (Ql A T a t p 1) g' st') st := by
  obtain ⟨⟨hQ, hq, h58, h59, h60⟩, hr, h73, hP⟩ := hA.p.q
  obtain ⟨-, hp, h53, h54, -⟩ := hQ
  have hQ := hA.p.q.1.1
  have hlt : (claims T p).length < 2 ^ 64 := word_lt (hA.p.inv.src.2.1 p hp).2.1
  have hz : (SBool.cmp .eq .W64 (.var 58) (.lit 1)).eval (cM1.envAt k g st.data) = decide ((claims T p).length = 1) := by
    rw [ev_eq]
    show decide (g 58 = BitVec.ofNat 64 1) = _
    rw [h58]
    exact decide_eq_decide.mpr ⟨fun h ↦ ofNat_inj hlt (by decide) h, fun h ↦ congrArg _ h⟩
  -- the sum after one claim, in either leaf's registers
  have acc : ∀ {v : Nat → Sym}, (∀ l < 3, acEq 4 (xo (.var 99) (v l)) (outM l (.var 99)) = true) → ∀ l < 3,
      (v l).eval (cM1.envAt k g st.data) = limb (accE T a t p 1) l := fun {v} hv l hl ↦ by
    have h1 := acEq_eval (env := cM1.envAt k g st.data) _ _ _ (hv l hl)
    rw [out_eval hl] at h1
    have h1 : g 99 ^^^ (v l).eval (cM1.envAt k g st.data) = g 99 ^^^ red (g (150 + 2 * l)) (g (150 + 2 * l + 1)) := h1
    rw [BitVec.xor_right_inj] at h1
    rw [h1, hP l hl, accE_succ T a t p hq, accE_zero, add_zero]
  refine walk R.hl R.hp R.h (con_ok R.h) (Lay.cut_shape ..) hA (by simp) (by simp) wM1 ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hcd, hpc⟩ ↦ ?_, fun st' ⟨hm, hcd, hpc⟩ ↦ ?_, trivial⟩
  · have h1 : ¬ (claims T p).length = 1 := by
      have h0 : (!SBool.eval (cM1.envAt k g st.data) (.cmp .eq .W64 (.var 58) (.lit 1))) = true := hcd.1
      rw [hz] at h0
      simpa using h0
    have hq1 : 1 < (claims T p).length := by omega
    have e60 : (clS (.lit 1)).eval (cM1.envAt k g st.data) = A.cps p + BitVec.ofNat 64 (8 * 1) := by
      show BinOp.apply .add .W64 (g 59) (BinOp.apply .mul .W64 (BitVec.ofNat 64 1) (BitVec.ofNat 64 8)) = _
      rw [h59, mul64, add64, nmul]
    have hQ' : Ql A T a t p 1 (gOf σM1L (cM1.envAt k g st.data)) := by
      refine ⟨⟨hQ, hq1, h58, h59, e60⟩, hr, ?_, rfl, acc outM1L⟩
      show BinOp.apply .add .W64 (g 31) ((mul (.var 73) 8).eval (cM1.envAt k g st.data)) = _
      rw [mul_eval (env := cM1.envAt k g st.data) (s := .var 73) h73, add64, hA.p.con 31 (by decide) (by decide)]
      show A.gp + _ = _
      congr 2; omega
    refine .done _ ⟨_, .inr (step R.h (con_ok R.h) hA (Lay.cut_shape ..) (Lay.cut_shape ..) hm hpc eM1L (one e60 (slot_reg R.h hp hq1)) (by simp) (fun x hx ↦ ?_)
      (fun _ hq ↦ by cases hq) hQ')⟩
    obtain rfl : x = (add (.var 59) (.bin .mul .W64 (.var 68) (.lit 8)), 8, 0) := List.mem_singleton.mp hx
    exact (BitVec.add_zero _).symm
  · have h1 : (claims T p).length = 1 := by
      have h0 : (!SBool.eval (cM1.envAt k g st.data) (.cmp .eq .W64 (.var 58) (.lit 1))) = false := hcd.1
      rw [hz] at h0
      simpa using h0
    have h57 := el_eval (env := cM1.envAt k g st.data) (s := .var 54) h53 h54
    exact .done _ ⟨_, .inl (step R.h (con_ok R.h) hA (Lay.cut_shape ..) (Lay.cut_shape ..) hm hpc eM1W (by simp) (el_reg R hst ht hp h57)
      (al_el h53 h54 h57 rfl) (fun _ hq ↦ by cases hq) ⟨hQ, h57, by rw [h1]; exact acc outM1W⟩)⟩

omit [Host] in
/-- The loop's facts where an edge keeps its ghosts. -/
theorem Ql.keep (hQ : Ql A T a t p q g) {g' : Nat → BitVec 64} (h : Qq A T t p q g' ∧ Qr T g' ∧ g' 67 = g 67 ∧ g' 68 = g 68 ∧
    g' 70 = g 70 ∧ g' 71 = g 71 ∧ g' 72 = g 72) : Ql A T a t p q g' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨h1, h2, h3.trans hQ.2.2.1, h4.trans hQ.2.2.2.1, fun l hl ↦ ?_⟩
  rw [← hQ.2.2.2.2 l hl]
  rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2) with rfl | rfl | rfl <;> assumption

/-- **A later claim.** -/
theorem l_c (R : Rn tr k A T a c m S) (ht : t < c.stop) (hA : At k A T a c m S cL dT i e (Ql A T a t p q) g st) :
    Eventually tr (fun st' ↦ ∃ g', At k A T a c m S cC2 dT i e (fun g ↦ Ql A T a t p q g ∧ Qc A T t p q g) g' st') st := by
  have hQ := hA.p.q
  obtain ⟨⟨⟨h50, hp, -⟩, hq, -, -, h60⟩, hr, h67, -⟩ := hA.p.q
  obtain ⟨-, -, s3, s4⟩ := shift R hA
  have l0 := slot_load hA hp hq (show g 60 = _ from h60)
  have h62 := a_eval (env := cL.envAt k g st.data) (hA.p.con 35 (by decide) (by decide)) l0
  have l1 : (Sym.bin .shl .W64 (.load 8 0 8) (.var 65)).eval (cL.envAt k g st.data) = BitVec.ofNat 64 ((claims T p).getD q 0 * T.nBlocks) := by
    show BinOp.apply .shl .W64 (Sym.eval _ (.load 8 0 8)) (g 65) = _
    rw [hr.1, l0, shl64 _ s3, nshl, ← s4]
  have h63 := h_eval (env := cL.envAt k g st.data) h67 l1
  refine walk R.hl R.hp R.h (con_ok R.h) (Lay.cut_shape ..) hA (one h60 (slot_reg R.h hp hq)) (by simp) wL ⟨trivial, trivial⟩
    ⟨fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  have hQc : Qc A T t p q (gOf σL (cL.envAt k g st.data)) := ⟨l0, h62, h63⟩
  refine .done _ ⟨_, step R.h (con_ok R.h) hA (Lay.cut_shape ..) (Lay.cut_shape ..) hm hpc eL (entries_reg R ht hp hq hQc) (by simp) (fun x hx ↦ ?_)
    (fun _ hq ↦ by cases hq) ⟨hQ.keep ⟨hQ.1, hr, rfl, rfl, rfl, rfl, rfl⟩, hQc⟩⟩
  have hx : x ∈ [aAt, hAt] := hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ((a_eval (env := cC2.envAt k (gOf σL (cL.envAt k g st.data)) st'.data) (s := .var 61) (hA.p.con 35 (by decide) (by decide)) l0).trans h62.symm).trans
      (BitVec.add_zero _).symm
  · have l1' := start_eval (env := cC2.envAt k (gOf σL (cL.envAt k g st.data)) st'.data) (k := .var 65) l0 hr.1 s3
    exact ((h_eval (env := cC2.envAt k (gOf σL (cL.envAt k g st.data)) st'.data) h67 l1').trans h63.symm).trans (BitVec.add_zero _).symm

/-- **Its product**: no check fails. -/
theorem c2_m (R : Rn tr k A T a c m S) (ht : t < c.stop) (hA : At k A T a c m S cC2 dT i e (fun g ↦ Ql A T a t p q g ∧ Qc A T t p q g) g st) :
    Eventually tr (fun st' ↦ ∃ g', At k A T a c m S cM2 dT i e (fun g ↦ Ql A T a t p q g ∧ Prod T a t ((claims T p).getD q 0) g) g' st') st := by
  obtain ⟨hQ, hQc⟩ := hA.p.q
  obtain ⟨⟨⟨h50, hp, -⟩, hq, -⟩, hr, -⟩ := hA.p.q.1
  obtain ⟨-, ht', -⟩ := nums R.h ht
  obtain ⟨b1, b2, b3⟩ := checks R hA hp hq hQc.1 (s := .var 65) (n := .var 66) hr.1 hr.2
  refine walk R.hl R.hp R.h (con_ok R.h) (Lay.cut_shape ..) hA (entries_reg R ht hp hq hQc) (by simp) wC2 ⟨trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hcd, hpc⟩ ↦ ?_, fun st' ⟨hm, hcd, hpc⟩ ↦ ?_, fun st' ⟨hm, hcd, hpc⟩ ↦ ?_, fun st' ⟨hm, hcd, hpc⟩ ↦ ?_, trivial⟩
  · exact absurd (b1.symm.trans hcd.1) Bool.false_ne_true
  · exact absurd (b2.symm.trans hcd.1) Bool.false_ne_true
  · exact absurd (b3.symm.trans hcd.1) Bool.false_ne_true
  · exact .done _ ⟨_, step R.h (con_ok R.h) hA (Lay.cut_shape ..) (Lay.cut_shape ..) hm hpc eC2 (by simp) (by simp) (fun _ hq ↦ by cases hq)
      (fun _ hq ↦ by cases hq) ⟨hQ.keep ⟨hQ.1, hr, rfl, rfl, rfl, rfl, rfl⟩, prod_of hA ht' hp hq hQc.2.1 hQc.2.2 netC2⟩⟩

/-- **The sum with this claim**: to the next claim, or to the pattern's sum. -/
theorem m2_next (R : Rn tr k A T a c m S) (hst : c.start ≤ t) (ht : t < c.stop)
    (hA : At k A T a c m S cM2 dT i e (fun g ↦ Ql A T a t p q g ∧ Prod T a t ((claims T p).getD q 0) g) g st) :
    Eventually tr (fun st' ↦ ∃ g', At k A T a c m S cW dT i e (Qw A T a t p) g' st' ∨
      (q + 1 < (claims T p).length ∧ At k A T a c m S cL dT i e (Ql A T a t p (q + 1)) g' st')) st := by
  obtain ⟨⟨⟨hQ, hq, h58, h59, h60⟩, hr, h67, h68, hacc⟩, hP⟩ := hA.p.q
  obtain ⟨-, hp, h53, h54, -⟩ := hQ
  have hQ := hA.p.q.1.1.1
  have hlt : (claims T p).length < 2 ^ 64 := word_lt (hA.p.inv.src.2.1 p hp).2.1
  have e68 : BinOp.apply .add .W64 (g 68) (BitVec.ofNat 64 1) = BitVec.ofNat 64 (q + 1) := by rw [h68, add64, nadd]
  have hz : (SBool.cmp .eq .W64 (.var 58) (.bin .add .W64 (.var 68) (.lit 1))).eval (cM2.envAt k g st.data) = decide ((claims T p).length = q + 1) := by
    rw [ev_eq]
    show decide (g 58 = BinOp.apply .add .W64 (g 68) (BitVec.ofNat 64 1)) = _
    rw [h58, e68]
    exact decide_eq_decide.mpr ⟨fun h ↦ ofNat_inj hlt (by omega) h, fun h ↦ congrArg _ h⟩
  have acc : ∀ {v : Nat → Sym}, (∀ l < 3, acEq 4 (v l) (outM l (.var (70 + l))) = true) → ∀ l < 3,
      (v l).eval (cM2.envAt k g st.data) = limb (accE T a t p (q + 1)) l := fun {v} hv l hl ↦ by
    rw [acEq_eval _ _ _ (hv l hl), out_eval hl]
    show g (70 + l) ^^^ red (g (150 + 2 * l)) (g (150 + 2 * l + 1)) = _
    rw [hP l hl, hacc l hl, accE_succ T a t p hq, limb_add, BitVec.xor_comm]
  refine walk R.hl R.hp R.h (con_ok R.h) (Lay.cut_shape ..) hA (by simp) (by simp) wM2 ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hcd, hpc⟩ ↦ ?_, fun st' ⟨hm, hcd, hpc⟩ ↦ ?_, trivial⟩
  · have h1 : ¬ (claims T p).length = q + 1 := by
      have h0 : (!SBool.eval (cM2.envAt k g st.data) (.cmp .eq .W64 (.var 58) (.bin .add .W64 (.var 68) (.lit 1)))) = true := hcd.1
      rw [hz] at h0
      simpa using h0
    have hq1 : q + 1 < (claims T p).length := by omega
    have e60 : (clS (add (.var 68) (.lit 1))).eval (cM2.envAt k g st.data) = A.cps p + BitVec.ofNat 64 (8 * (q + 1)) := by
      show BinOp.apply .add .W64 (g 59) (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (g 68) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 8)) = _
      rw [e68, h59, mul64, add64, nmul, Nat.mul_comm]
    have hQ' : Ql A T a t p (q + 1) (gOf σM2L (cM2.envAt k g st.data)) := ⟨⟨hQ, hq1, h58, h59, e60⟩, hr, h67, e68, acc outM2L⟩
    refine .done _ ⟨_, .inr ⟨hq1, step R.h (con_ok R.h) hA (Lay.cut_shape ..) (Lay.cut_shape ..) hm hpc eM2L (one e60 (slot_reg R.h hp hq1)) (by simp)
      (fun x hx ↦ ?_) (fun _ hq ↦ by cases hq) hQ'⟩⟩
    obtain rfl : x = (add (.var 59) (.bin .mul .W64 (.var 68) (.lit 8)), 8, 0) := List.mem_singleton.mp hx
    exact (BitVec.add_zero _).symm
  · have h1 : (claims T p).length = q + 1 := by
      have h0 : (!SBool.eval (cM2.envAt k g st.data) (.cmp .eq .W64 (.var 58) (.bin .add .W64 (.var 68) (.lit 1)))) = false := hcd.1
      rw [hz] at h0
      simpa using h0
    have h57 := el_eval (env := cM2.envAt k g st.data) (s := .var 54) h53 h54
    exact .done _ ⟨_, .inl (step R.h (con_ok R.h) hA (Lay.cut_shape ..) (Lay.cut_shape ..) hm hpc eM2W (by simp) (el_reg R hst ht hp h57)
      (al_el h53 h54 h57 rfl) (fun _ hq ↦ by cases hq) ⟨hQ, h57, by rw [h1]; exact acc outM2W⟩)⟩

/-- **The loop over the later claims.** -/
theorem claims_loop (R : Rn tr k A T a c m S) (hst : c.start ≤ t) (ht : t < c.stop) : ∀ (f q : Nat) (g : Nat → BitVec 64) (st : MachineState),
    q + f = (claims T p).length → At k A T a c m S cL dT i e (Ql A T a t p q) g st →
    Eventually tr (fun st' ↦ ∃ g', At k A T a c m S cW dT i e (Qw A T a t p) g' st') st
  | 0, q, g, st, hf, hA => by have := hA.p.q.1.2.1; omega
  | f + 1, q, g, st, hf, hA =>
    (l_c R ht hA).bindR fun _ ⟨_, h1⟩ ↦ (c2_m R ht h1).bindR fun _ ⟨_, h2⟩ ↦ (m2_next R hst ht h2).bindR fun _ ⟨_, h3⟩ ↦ by
      rcases h3 with h3 | ⟨-, h3⟩
      · exact .done _ ⟨_, h3⟩
      · exact claims_loop R hst ht f (q + 1) _ _ (by omega) h3

/-- **A pattern's sum.** -/
theorem pattern (R : Rn tr k A T a c m S) (hst : c.start ≤ t) (ht : t < c.stop) (hA : At k A T a c m S cP dT i e (Qp A T t p) g st) :
    Eventually tr (fun st' ↦ ∃ g', At k A T a c m S cW dT i e (Qw A T a t p) g' st') st :=
  (p_next R hst ht hA).bindR fun _ ⟨_, h⟩ ↦ by
    rcases h with h | h
    · exact .done _ ⟨_, h⟩
    · refine (b_c R ht h).bindR fun _ ⟨_, h1⟩ ↦ (c1_m R ht h1).bindR fun _ ⟨_, h2⟩ ↦ (m1_next R hst ht h2).bindR fun _ ⟨_, h3⟩ ↦ ?_
      rcases h3 with h3 | h3
      · exact .done _ ⟨_, h3⟩
      · exact claims_loop R hst ht ((claims T p).length - 1) 1 _ _ (by have := h3.p.q.1.2.1; omega) h3

/-- **The sum's store**: the next pattern, or the block's end. -/
theorem w_next (R : Rn tr k A T a c m S) (hst : c.start ≤ t) (ht : t < c.stop)
    (hA : At k A T a c m S cW dT i (T.patterns.length * t + p) (Qw A T a t p) g st) :
    Eventually tr (fun st' ↦ ∃ g', (p + 1 < T.patterns.length ∧ At k A T a c m S cP dT i (T.patterns.length * t + (p + 1)) (Qp A T t (p + 1)) g' st') ∨
      (p + 1 = T.patterns.length ∧ At k A T a c m S cN dT i (T.patterns.length * t + (p + 1)) (Qt t) g' st')) st := by
  obtain ⟨⟨h50, hp, h53, h54, h55, h56⟩, h57, hacc⟩ := hA.p.q
  obtain ⟨-, ht', -, -, a4, a5⟩ := nums R.h ht
  have rw := el_reg R hst ht hp h57
  have hnew : ∀ {st' : MachineState}, Match (cW.envAt k g st.data) wW.S0 st'.data → ∀ o < 24, st'.data.dmem.get? (g 57 + BitVec.ofNat 64 o) =
      some ((liftPatternsJob A T a).new st.data.dmem (T.patterns.length * t + p + o / 24) (o % 24)) := fun hm o ho ↦ by
    have := elem_bytes (k := 1) (v := fun j ↦ g (70 + j)) (y := fun _ ↦ accE T a t p (claims T p).length)
      (fun i hi ↦ stored_get hm storeW (N := 24) rfl (Nat.le_refl _) hi) (fun e he l hl ↦ by
        obtain rfl : e = 0 := by omega
        rw [Nat.mul_zero, Nat.zero_add]; exact hacc l hl) ho
    rw [this, ← patternWeights_sum T a ht' hp, show T.patterns.length * t + p + o / 24 = T.patterns.length * t + p by omega]; rfl
  have e54 : BinOp.apply .add .W64 (g 54) (BitVec.ofNat 64 1) = BitVec.ofNat 64 (p + 1) := by rw [h54, add64, nadd]
  have hlt : T.patterns.length < 2 ^ 64 := word_lt R.h.inv.src.1.2.2.2.2.2.2.2.1
  have hz : (SBool.cmp .eq .W64 (.bin .add .W64 (.var 54) (.lit 1)) (.var 56)).eval (cW.envAt k g st.data) = decide (p + 1 = T.patterns.length) := by
    rw [ev_eq]
    show decide (BinOp.apply .add .W64 (g 54) (BitVec.ofNat 64 1) = g 56) = _
    rw [e54, h56]
    exact decide_eq_decide.mpr ⟨fun h ↦ ofNat_inj (by omega) hlt h, fun h ↦ congrArg _ h⟩
  refine walk R.hl R.hp R.h (con_ok R.h) (Lay.cut_shape ..) hA (by simp) rw wW ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hcd, hpc⟩ ↦ ?_, fun st' ⟨hm, hcd, hpc⟩ ↦ ?_, trivial⟩
  · exact .done _ ⟨_, .inr ⟨of_decide_eq_true (hz.symm.trans hcd.1), stepW R.h (con_ok R.h) hA (Lay.cut_shape ..) rfl (Lay.cut_shape ..) hm hpc eWN (by omega)
      (show T.patterns.length * t + (p + 1) ≤ T.nBlocks * T.patterns.length by omega) h57 (by show 24 = 24 * _; omega) (rw _ rfl).2.2 (hnew hm) (by simp) (by simp)
      (fun _ hq ↦ by cases hq) (fun _ hq ↦ by cases hq) h50⟩⟩
  · have h0 := of_decide_eq_false (hz.symm.trans hcd.1)
    have h55' := pat_eval (env := cW.envAt k g st.data) (s := nextP) (hA.p.con 33 (by decide) (by decide)) e54
    have hQ' : Qp A T t (p + 1) (gOf σW (cW.envAt k g st.data)) := ⟨h50, by omega, h53, e54, h55', h56⟩
    exact .done _ ⟨_, .inl ⟨by omega, stepW R.h (con_ok R.h) hA (Lay.cut_shape ..) rfl (Lay.cut_shape ..) hm hpc eWP (by omega)
      (show T.patterns.length * t + (p + 1) ≤ T.nBlocks * T.patterns.length by omega) h57 (by show 24 = 24 * _; omega) (rw _ rfl).2.2 (hnew hm)
      (one h55' (pat_reg R.h (by omega))) (by simp) (al_pat (hA.p.con 33 (by decide) (by decide)) e54 h55' rfl) (fun _ hq ↦ by cases hq) hQ'⟩⟩

/-- **All the patterns of a block.** -/
theorem block (R : Rn tr k A T a c m S) (hst : c.start ≤ t) (ht : t < c.stop) : ∀ (f p : Nat) (g : Nat → BitVec 64) (st : MachineState),
    p + f = T.patterns.length → At k A T a c m S cP dT i (T.patterns.length * t + p) (Qp A T t p) g st →
    Eventually tr (fun st' ↦ ∃ g', At k A T a c m S cN dT i (T.patterns.length * t + T.patterns.length) (Qt t) g' st') st
  | 0, p, g, st, hf, hA => by have := hA.p.q.2.1; omega
  | f + 1, p, g, st, hf, hA =>
    (pattern R hst ht hA).bindR fun _ ⟨_, h1⟩ ↦ (w_next R hst ht h1).bindR fun _ ⟨_, h3⟩ ↦ by
      rcases h3 with ⟨-, h3⟩ | ⟨h1, h3⟩
      · exact block R hst ht f (p + 1) _ _ (by omega) h3
      · rw [h1] at h3; exact .done _ ⟨_, h3⟩

end

end ProverX64V3Clmul.Whir.LiftPatterns
