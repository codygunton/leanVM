module

public import ProverX64V3Clmul.Whir.LiftPatterns.Contract
public import ProverX64V3Clmul.Whir.LiftPatterns.Checks
public import ProverX64V3Clmul.Whir.Kernels.Place

/-!
# `Terms::lift`'s pattern weights: what each cut knows

- `Xc`: a claim of the job, `G`: the job's words, which every cut has. `con_ok`, `words_at`: memory holds them at the trampoline's entry.
- `nums`: the numbers of a chunk of the claim: one chunk is one block `t`, its elements are the patterns.
- `Qt`, `Qk`, `Qp`, `Qq`, `Qc`, `Qr`, `Ql`, `Qw`: the ghosts of a block, of its bounds, of a pattern, of one of its claims by its place, of the claim, of the number of
  blocks, of the loop over the claims, and of the pattern's sum.
- `kS_eval`, `claim_ok`: the code's shift, and that no check on a claim fails.
-/

namespace ProverX64V3Clmul.Whir.LiftPatterns

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters ProverAsm.Runtime ProverX64V3Clmul.Whir.Chunks ProverX64V3Clmul.Whir.ChunkWalk
  ProverX64V3Clmul.Whir.Kernels
open ProverAsm.Statement.Whir (EsAt)
open ProverAsm.Field.Lanes (tab0 tab1 red)

@[expose] public section

/-- A claim of the job. -/
abbrev Xc [Kraken.Labels] (A : LiftPatternsAt) (T : Tms) (a : List E) (c : Claim) (m : MachineData) (S : Nat) : Ctx := ⟨liftPatternsJob A T a, c, m, S⟩

/-- **The job's words.** -/
def G [Kraken.Labels] (A : LiftPatternsAt) (T : Tms) (a : List E) : Nat → BitVec 64
  | 18 => addrOf ".LCPI667_0"
  | 20 => A.data
  | 21 => A.e
  | 22 => A.v
  | 23 => A.base
  | 24 => BitVec.ofNat 64 (max T.patterns.length 1)
  | 25 => BitVec.ofNat 64 (T.nBlocks * T.patterns.length)
  | 26 => A.cl
  | 27 => A.u
  | 28 => A.tp
  | 31 => A.gp
  | 32 => BitVec.ofNat 64 T.gamma.size
  | 33 => A.pp
  | 34 => BitVec.ofNat 64 T.patterns.length
  | 35 => A.ap
  | 36 => BitVec.ofNat 64 a.length
  | 37 => BitVec.ofNat 64 T.laneVars
  | 38 => BitVec.ofNat 64 T.lowVars
  | _ => 0

/-- The place of element `j`. -/
def ent (A : LiftPatternsAt) (j : Nat) : BitVec 64 := A.base + BitVec.ofNat 64 (24 * j)

/-- The block. -/
def Qt (t : Nat) (g : Nat → BitVec 64) : Prop := g 50 = BitVec.ofNat 64 t

/-- Its bounds. -/
def Qk (A : LiftPatternsAt) (T : Tms) (t : Nat) (g : Nat → BitVec 64) : Prop :=
  Qt t g ∧ g 52 = BitVec.ofNat 64 T.patterns.length ∧ g 53 = ent A (T.patterns.length * t)

/-- **Pattern `p`.** -/
def Qp (A : LiftPatternsAt) (T : Tms) (t p : Nat) (g : Nat → BitVec 64) : Prop :=
  Qt t g ∧ p < T.patterns.length ∧ g 53 = ent A (T.patterns.length * t) ∧ g 54 = BitVec.ofNat 64 p ∧
    g 55 = A.pp + BitVec.ofNat 64 (120 * p + 32) ∧ g 56 = BitVec.ofNat 64 T.patterns.length

/-- **Claim `q` of the pattern**, by its place. -/
def Qq (A : LiftPatternsAt) (T : Tms) (t p q : Nat) (g : Nat → BitVec 64) : Prop :=
  Qp A T t p g ∧ q < (claims T p).length ∧ g 58 = BitVec.ofNat 64 (claims T p).length ∧ g 59 = A.cps p ∧ g 60 = A.cps p + BitVec.ofNat 64 (8 * q)

/-- The claim, and the places of its entries. -/
def Qc (A : LiftPatternsAt) (T : Tms) (t p q : Nat) (g : Nat → BitVec 64) : Prop :=
  g 61 = BitVec.ofNat 64 ((claims T p).getD q 0) ∧ g 62 = A.ap + BitVec.ofNat 64 (24 * (claims T p).getD q 0) ∧
    g 63 = A.gp + BitVec.ofNat 64 (24 * ((claims T p).getD q 0 * T.nBlocks + t))

/-- The number of blocks and its logarithm. -/
def Qr (T : Tms) (g : Nat → BitVec 64) : Prop := g 65 = BitVec.ofNat 64 (T.laneVars - T.lowVars) ∧ g 66 = BitVec.ofNat 64 T.nBlocks

/-- The claim's product. -/
def Prod (T : Tms) (a : List E) (t c : Nat) (g : Nat → BitVec 64) : Prop :=
  ∀ l < 3, red (g (150 + 2 * l)) (g (150 + 2 * l + 1)) = limb (a.getD c 0 * T.gamma.toList.getD (c * T.nBlocks + t) 0) l

/-- The sum over the first `q` claims. -/
def Acc (T : Tms) (a : List E) (t p q : Nat) (g : Nat → BitVec 64) : Prop := ∀ l < 3, g (70 + l) = limb (accE T a t p q) l

/-- **The loop over the claims.** -/
def Ql (A : LiftPatternsAt) (T : Tms) (a : List E) (t p q : Nat) (g : Nat → BitVec 64) : Prop :=
  Qq A T t p q g ∧ Qr T g ∧ g 67 = A.gp + BitVec.ofNat 64 (24 * t) ∧ g 68 = BitVec.ofNat 64 q ∧ Acc T a t p q g

/-- **The pattern's sum.** -/
def Qw (A : LiftPatternsAt) (T : Tms) (a : List E) (t p : Nat) (g : Nat → BitVec 64) : Prop :=
  Qp A T t p g ∧ g 57 = ent A (T.patterns.length * t + p) ∧ Acc T a t p (claims T p).length g

end

public section

variable [Kraken.Labels] {A : LiftPatternsAt} {T : Tms} {a : List E} {c : Claim} {m : MachineData} {S : Nat}

/-- **The numbers of block `t` of the claim.** -/
theorem nums (h : Ok L.F (Xc A T a c m S)) {t : Nat} (ht : t < c.stop) :
    0 < T.patterns.length ∧ t < T.nBlocks ∧ (liftPatternsJob A T a).lo t = T.patterns.length * t ∧
      (liftPatternsJob A T a).lo (t + 1) = T.patterns.length * t + T.patterns.length ∧
      T.patterns.length * t + T.patterns.length ≤ T.nBlocks * T.patterns.length ∧ A.base.toNat + 24 * (T.nBlocks * T.patterns.length) < 2 ^ 64 := by
  have hle := h.le
  have hw : 0 < max T.patterns.length 1 := h.inv.width
  obtain ⟨a1, a2, a3, a4⟩ := lo_facts (J := liftPatternsJob A T a) (t := t) hw (Nat.lt_of_lt_of_le ht hle)
  have a1 : max T.patterns.length 1 * t < T.nBlocks * T.patterns.length := a1
  have hP : 0 < T.patterns.length := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0] at a1; omega
  have hm : max T.patterns.length 1 = T.patterns.length := by omega
  have a2 : (liftPatternsJob A T a).lo t = max T.patterns.length 1 * t := a2
  rw [hm] at a1 a2
  have ht' : t < T.nBlocks := Nat.lt_of_mul_lt_mul_left (a := T.patterns.length) (by rw [Nat.mul_comm _ T.nBlocks]; exact a1)
  have h1 := Nat.mul_le_mul_left T.patterns.length ht'
  rw [Nat.mul_succ, Nat.mul_comm _ T.nBlocks] at h1
  refine ⟨hP, ht', a2, ?_, h1, h.inv.fits⟩
  show min (T.nBlocks * T.patterns.length) (max T.patterns.length 1 * (t + 1)) = _
  rw [hm, Nat.mul_succ]; omega

/-- The shape of the terms. -/
theorem shape {d : DataMem} (h : (liftPatternsJob A T a).ChunkInv d) : LiftShape T a.length := h.src.2.2.2

/-- **The regions of every cut are bytes that the claim reads.** -/
theorem con_ok (h : Ok L.F (Xc A T a c m S)) : ConOk (Xc A T a c m S) L (G A T a) := by
  obtain ⟨⟨-, -, -, -, -, -, -, -, -, -, -, -, -, t1⟩, -, ⟨n1, n2, n3, -⟩, -⟩ := h.inv.src
  obtain ⟨w1, w2, w3⟩ := h.inv.noWrap
  intro p hp
  simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨by decide, by decide, ?_⟩
  · exact whole w1 (by decide) fun _ hp ↦ .inl (.inl hp)
  · exact whole w2 (by decide) fun _ hp ↦ .inl (.inr (.inl hp))
  · exact whole w3 (by decide) fun _ hp ↦ .inl (.inr (.inr hp))
  · exact whole n1 (by decide) fun _ hp ↦ .inr (.inl hp)
  · exact whole n2 (by decide) fun _ hp ↦ .inr (.inr (.inl hp))
  · exact whole n3 (by decide) fun _ hp ↦ .inr (.inr (.inr (.inl hp)))
  · exact whole (tab_noWrap t1.2 (.inr rfl)) (by decide) fun _ hp ↦ .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr hp)))))))

/-- **Memory holds the job's words at the entry.** -/
theorem words_at (h : Ok L.F (Xc A T a c m S)) {env : Env} (hb : ∀ j < 8, env.base j = ([g0 (Xc A T a c m S) L.F (G A T a) 17, A.data, A.e, A.v,
      A.cl, A.u, A.tp, addrOf ".LCPI667_0"] : List (BitVec 64)).getD j 0) (hv : ∀ j, 18 ≤ j → j < 39 → env.vars j = G A T a j) :
    ∀ w ∈ L.words, ∀ i < w.n, m.dmem.get? (env.base w.r + BitVec.ofNat 64 (w.off + i)) = some (byteOf (w.v.eval env) i) := by
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, -, -, -, t1⟩, -⟩ := h.inv.src
  have i1 := h.inv.data
  have i2 := h.inv.cl
  have i3 := h.inv.view
  have i4 := h.inv.base
  have i5 := h.inv.widthAt
  have i6 := h.inv.len
  have W : ∀ {j off v : Nat} {a : BitVec 64} {s : Sym}, env.base j = a → WordAt m.dmem (a + BitVec.ofNat 64 off) 8 v → (s.eval env).toNat = v → ∀ i < 8,
      m.dmem.get? (env.base j + BitVec.ofNat 64 (off + i)) = some (byteOf (s.eval env) i) := fun {j off v a s} ha hw hs i hi ↦ by
    rw [ha, ← add_ofNat_add]; exact byte_of_word hw hs hi
  have z : ∀ a : BitVec 64, a + BitVec.ofNat 64 0 = a := fun a ↦ BitVec.add_zero a
  have P : ∀ j : Nat, (Sym.eval env (.ptr j 0)) = env.base j := fun j ↦ BitVec.add_zero _
  have V : ∀ j, 18 ≤ j → j < 39 → Sym.eval env (.var j) = G A T a j := hv
  have lt : ∀ {a : BitVec 64} {v : Nat}, WordAt m.dmem a 8 v → (BitVec.ofNat 64 v).toNat = v := fun {a v} hv ↦ toNat_ofNat_of (LibcWitness.WordAt.lt64 hv)
  intro w' hw
  simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact W (hb 1 (by decide)) (by rw [z]; exact i1) (by rw [P, hb 2 (by decide)]; rfl)
  · exact W (hb 2 (by decide)) (by rw [z]; exact i2) (by rw [P, hb 4 (by decide)]; rfl)
  · exact W (hb 2 (by decide)) i3 (by rw [P, hb 3 (by decide)]; rfl)
  · exact W (hb 3 (by decide)) (by rw [z]; exact i4) (by rw [V 23 (by decide) (by decide)]; rfl)
  · exact W (hb 3 (by decide)) i5 (by rw [V 24 (by decide) (by decide)]; exact lt i5)
  · exact W (hb 3 (by decide)) i6 (by rw [V 25 (by decide) (by decide)]; exact lt i6)
  · exact W (hb 4 (by decide)) (by rw [z]; exact h1) (by rw [P, hb 5 (by decide)]; rfl)
  · exact W (hb 5 (by decide)) (by rw [z]; exact h2) (by rw [P, hb 6 (by decide)]; rfl)
  · exact W (hb 5 (by decide)) h3 (by rw [V 35 (by decide) (by decide)]; rfl)
  · exact W (hb 5 (by decide)) h4 (by rw [V 36 (by decide) (by decide)]; exact lt h4)
  · exact W (hb 6 (by decide)) h5 (by rw [V 31 (by decide) (by decide)]; rfl)
  · exact W (hb 6 (by decide)) h6 (by rw [V 32 (by decide) (by decide)]; exact lt h6)
  · exact W (hb 6 (by decide)) h7 (by rw [V 33 (by decide) (by decide)]; rfl)
  · exact W (hb 6 (by decide)) h8 (by rw [V 34 (by decide) (by decide)]; exact lt h8)
  · exact W (hb 6 (by decide)) h9 (by rw [V 37 (by decide) (by decide)]; exact lt h9)
  · exact W (hb 6 (by decide)) h10 (by rw [V 38 (by decide) (by decide)]; exact lt h10)
  · intro i hi; rw [hb 7 (by decide)]; exact tab_word (o := 0) t1.1 (by decide) hi
  · intro i hi; rw [hb 7 (by decide)]; exact tab_word (o := 8) t1.1 (by decide) hi

/-! ## The regions of a pattern -/

theorem pat_reg (h : Ok L.F (Xc A T a c m S)) {p : Nat} (hp : p < T.patterns.length) : RdReg (Xc A T a c m S) (A.pp + BitVec.ofNat 64 (120 * p + 32)) 16 :=
  rdReg_of (noWrap_sub h.inv.src.2.2.1.2.2.2 (by omega)) (by decide) fun _ hq ↦ .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨p, hp, hq⟩))))))

theorem slot_reg (h : Ok L.F (Xc A T a c m S)) {p q : Nat} (hp : p < T.patterns.length) (hq : q < (claims T p).length) :
    RdReg (Xc A T a c m S) (A.cps p + BitVec.ofNat 64 (8 * q)) 8 :=
  rdReg_sub (h.inv.src.2.1 p hp).2.2.1 (by omega) (by decide) fun _ hq ↦ .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨p, hp, hq⟩)))))))

theorem a_reg (h : Ok L.F (Xc A T a c m S)) {j : Nat} (hj : j < a.length) : RdReg (Xc A T a c m S) (A.ap + BitVec.ofNat 64 (24 * j)) 24 :=
  es_reg (x := Xc A T a c m S) (k := 1) h.inv.src.1.2.2.2.2.2.2.2.2.2.2.2.2.1 (fun _ hq ↦ .inr (.inr (.inr (.inr (.inr (.inl hq)))))) hj (by decide)

theorem g_reg (h : Ok L.F (Xc A T a c m S)) {j : Nat} (hj : j < T.gamma.size) : RdReg (Xc A T a c m S) (A.gp + BitVec.ofNat 64 (24 * j)) 24 :=
  es_reg (x := Xc A T a c m S) (k := 1) h.inv.src.1.2.2.2.2.2.2.2.2.2.2.2.1 (fun _ hq ↦ .inr (.inr (.inr (.inr (.inl hq))))) (by simpa using hj) (by decide)

/-- Claim `q` of pattern `p`: its entries exist. -/
theorem claim_in {d : DataMem} (h : (liftPatternsJob A T a).ChunkInv d) {p q : Nat} (hp : p < T.patterns.length) (hq : q < (claims T p).length) :
    (claims T p).getD q 0 < a.length ∧ ((claims T p).getD q 0 + 1) * T.nBlocks ≤ T.gamma.size :=
  (shape h).claim p hp _ (by rw [List.getD_eq_getElem _ _ hq]; exact List.getElem_mem hq)

/-! ## The code's shift and its checks -/

/-- **The shift** is the logarithm of the number of blocks. -/
theorem kS_eval {env : Env} {u v : Nat} (h1 : env.vars 37 = BitVec.ofNat 64 u) (h2 : env.vars 38 = BitVec.ofNat 64 v) (hv : v ≤ u) (hu : u < 64) :
    kS.eval env = BitVec.ofNat 64 (u - v) := by
  show BinOp.apply .and .W32 (BinOp.apply .sub .W32 (UnOp.apply (.bytes 0 4) .W64 (env.vars 37)) (UnOp.apply (.bytes 0 4) .W64 (env.vars 38))) (BitVec.ofNat 64 63) = _
  rw [h1, h2]
  exact (by decide +kernel : ∀ u < 64, ∀ v < 64, v ≤ u → BinOp.apply .and .W32 (BinOp.apply .sub .W32 (UnOp.apply (.bytes 0 4) .W64 (BitVec.ofNat 64 u))
    (UnOp.apply (.bytes 0 4) .W64 (BitVec.ofNat 64 v))) (BitVec.ofNat 64 63) = BitVec.ofNat 64 (u - v)) u hu v (by omega) hv

/-- The code's checks on a claim, `k` the shift and `n` the number of blocks. -/
@[expose] def bad1 : SBool := .not (.cmp .ult .W64 (.var 61) (.var 36))
@[expose] def bad2 (k : Sym) : SBool := .cmp .ult .W64 (.var 32) (.bin .shl .W64 (.var 61) k)
@[expose] def bad3 (k n : Sym) : SBool :=
  .and (.not (.cmp .ult .W64 n (.bin .sub .W64 (.var 32) (.bin .shl .W64 (.var 61) k)))) (.not (.cmp .eq .W64 n (.bin .sub .W64 (.var 32) (.bin .shl .W64 (.var 61) k))))

/-- A claim's first entry of `gamma`. -/
theorem start_eval {env : Env} {k : Sym} {cc u : Nat} (h61 : env.vars 61 = BitVec.ofNat 64 cc) (hk : k.eval env = BitVec.ofNat 64 u) (hu : u < 64) :
    (Sym.bin .shl .W64 (.var 61) k).eval env = BitVec.ofNat 64 (cc * 2 ^ u) := by
  show BinOp.apply .shl .W64 (env.vars 61) (k.eval env) = _
  rw [hk, h61, shl64 _ hu, nshl]

/-- **No check on a claim fails.** -/
theorem claim_ok {env : Env} {k n : Sym} {cc u na ng : Nat} (h61 : env.vars 61 = BitVec.ofNat 64 cc) (h36 : env.vars 36 = BitVec.ofNat 64 na)
    (h32 : env.vars 32 = BitVec.ofNat 64 ng) (hk : k.eval env = BitVec.ofNat 64 u) (hn : n.eval env = BitVec.ofNat 64 (2 ^ u)) (hu : u < 64)
    (hc : cc < na) (hg : (cc + 1) * 2 ^ u ≤ ng) (hna : na < 2 ^ 64) (hng : ng < 2 ^ 64) :
    bad1.eval env = false ∧ (bad2 k).eval env = false ∧ (bad3 k n).eval env = false := by
  have hs := start_eval h61 hk hu
  have hp : 0 < 2 ^ u := Nat.two_pow_pos u
  rw [Nat.succ_mul] at hg
  have hsub : (Sym.bin .sub .W64 (.var 32) (.bin .shl .W64 (.var 61) k)).eval env = BitVec.ofNat 64 (ng - cc * 2 ^ u) := by
    show BinOp.apply .sub .W64 (env.vars 32) ((Sym.bin .shl .W64 (.var 61) k).eval env) = _
    rw [hs, h32, sub64, nsub (by omega)]
  refine ⟨?_, ?_, ?_⟩
  · show (!SBool.eval env (.cmp .ult .W64 (.var 61) (.var 36))) = false
    rw [ev_ult, show Sym.eval env (.var 61) = _ from h61, show Sym.eval env (.var 36) = _ from h36, toNat_ofNat_of (by omega), toNat_ofNat_of hna,
      decide_eq_true hc]; rfl
  · show SBool.eval env (.cmp .ult .W64 (.var 32) _) = false
    rw [ev_ult, hs, show Sym.eval env (.var 32) = _ from h32, toNat_ofNat_of hng, toNat_ofNat_of (by omega)]
    exact decide_eq_false (by omega)
  · show (!SBool.eval env (.cmp .ult .W64 n _) && !SBool.eval env (.cmp .eq .W64 n _)) = false
    rw [ev_ult, ev_eq, hsub, hn, toNat_ofNat_of (by omega), toNat_ofNat_of (by omega)]
    by_cases h : 2 ^ u = ng - cc * 2 ^ u
    · rw [decide_eq_true (congrArg (BitVec.ofNat 64) h)]; exact Bool.and_false _
    · rw [decide_eq_true (by omega)]; rfl

end

end ProverX64V3Clmul.Whir.LiftPatterns
