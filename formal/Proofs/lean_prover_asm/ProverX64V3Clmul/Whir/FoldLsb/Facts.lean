module

public import ProverX64V3Clmul.Whir.FoldLsb.Checks
public import ProverX64V3Clmul.Whir.Kernels.Place

/-!
# `fold_lsb`'s job: what each cut knows

- `Xc`: a claim of the job, `G`: the job's words, which every cut has. `con_ok`, `start`: memory holds them at the trampoline's entry.
- `nums`: the numbers of a chunk of the claim. `cnt`: its length.
- `Qt`, `Qk`, `Qv`, `Qp`, `Qo`, `Qs`, `Qm`: the ghosts of a chunk, of its bounds, of a block, of the block's products and outputs, of a last pair and of its product.
- `bds`: the alignments.
-/

namespace ProverX64V3Clmul.Whir.FoldLsb

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters ProverAsm.Runtime ProverX64V3Clmul.Whir.Chunks ProverX64V3Clmul.Whir.ChunkWalk
  ProverX64V3Clmul.Whir.Kernels
open ProverAsm.Statement.Whir (EsAt)
open ProverAsm.Field.Lanes (tab0 tab1 red)
open ProverAsm.Model.Whir.Recursive (interp)

@[expose] public section

/-- A claim of the job. -/
abbrev Xc [Kraken.Labels] (A : FoldLsbAt) (xs : List E) (r : E) (n : Nat) (c : Claim) (m : MachineData) (S : Nat) : Ctx := ⟨foldLsbJob A xs r n, c, m, S⟩

/-- **The job's words.** -/
def G [Kraken.Labels] (A : FoldLsbAt) (xs : List E) (r : E) (n : Nat) : Nat → BitVec 64
  | 18 => addrOf ".LCPI723_0"
  | 19 => addrOf ".LCPI723_1"
  | 20 => A.data
  | 21 => A.e
  | 22 => A.v
  | 23 => A.base
  | 24 => BitVec.ofNat 64 2048
  | 25 => BitVec.ofNat 64 n
  | 26 => A.cl
  | 27 => A.u
  | 28 => A.xp
  | 29 => BitVec.ofNat 64 xs.length
  | 30 => A.rp
  | 31 => limb r 0
  | 32 => limb r 1
  | 33 => limb r 2
  | _ => 0

/-- The length of chunk `t`. -/
def cnt (n t : Nat) : Nat := min (n - 2048 * t) 2048

/-- Output `j`. -/
def out (xs : List E) (r : E) (j : Nat) : E := interp (xs.getD (2 * j) 0) (xs.getD (2 * j + 1) 0) r

/-- The chunk. -/
def Qt (t : Nat) (g : Nat → BitVec 64) : Prop := g 50 = BitVec.ofNat 64 t ∧ g 51 = BitVec.ofNat 64 (98304 * t)

/-- Its bounds. -/
def Qk (A : FoldLsbAt) (n t : Nat) (g : Nat → BitVec 64) : Prop :=
  Qt t g ∧ g 52 = BitVec.ofNat 64 (cnt n t) ∧ g 53 = A.base + BitVec.ofNat 64 (24 * (2048 * t))

/-- The places of the inputs and the outputs from output `j` on. -/
def Qj (A : FoldLsbAt) (j : Nat) (g : Nat → BitVec 64) : Prop :=
  g 56 = A.xp + BitVec.ofNat 64 (24 * (2 * j)) ∧ g 57 = A.base + BitVec.ofNat 64 (24 * j)

/-- **Block `b`.** -/
def Qv (A : FoldLsbAt) (n t b : Nat) (g : Nat → BitVec 64) : Prop :=
  Qk A n t g ∧ b < cnt n t / 8 ∧ g 54 = BitVec.ofNat 64 (cnt n t / 8 - b) ∧ g 55 = BitVec.ofNat 64 (184 + 192 * b) ∧ Qj A (2048 * t + 8 * b) g

/-- The inputs' limbs of `k` pairs from `j`, and the coefficients of their products. -/
def Prods (xs : List E) (r : E) (j k : Nat) (g : Nat → BitVec 64) : Prop :=
  (∀ i < 2 * k, ∀ l < 3, g (100 + 3 * i + l) = limb (xs.getD (2 * j + i) 0) l) ∧
    ∀ e < k, ∀ l < 3, red (g (150 + 6 * e + 2 * l)) (g (150 + 6 * e + 2 * l + 1)) =
      limb (r * (xs.getD (2 * (j + e)) 0 + xs.getD (2 * (j + e) + 1) 0)) l

def Qp (A : FoldLsbAt) (xs : List E) (r : E) (n t b : Nat) (g : Nat → BitVec 64) : Prop := Qv A n t b g ∧ Prods xs r (2048 * t + 8 * b) 8 g

def Qo (A : FoldLsbAt) (xs : List E) (r : E) (n t b : Nat) (g : Nat → BitVec 64) : Prop :=
  Qv A n t b g ∧ ∀ e < 8, ∀ l < 3, g (200 + 3 * e + l) = limb (out xs r (2048 * t + 8 * b + e)) l

/-- The first of the last pairs. -/
def tl (n t : Nat) : Nat := 2048 * t + 8 * (cnt n t / 8)

/-- **Last pair `i`.** -/
def Qs (A : FoldLsbAt) (n t i : Nat) (g : Nat → BitVec 64) : Prop :=
  Qt t g ∧ i < cnt n t % 8 ∧ Qj A (tl n t + i) g ∧ g 58 = BitVec.ofNat 64 (24 * i) ∧ g 62 = A.xp + BitVec.ofNat 64 (48 * tl n t + 40) ∧
    g 63 = A.xp + BitVec.ofNat 64 (48 * tl n t + 24) ∧ g 64 = A.base + BitVec.ofNat 64 (24 * tl n t + 16) ∧ g 65 = BitVec.ofNat 64 (24 * (cnt n t % 8))

def Qm (A : FoldLsbAt) (xs : List E) (r : E) (n t i : Nat) (g : Nat → BitVec 64) : Prop := Qs A n t i g ∧ Prods xs r (tl n t + i) 1 g

end

public section

variable [Kraken.Labels] {A : FoldLsbAt} {xs : List E} {r : E} {n : Nat} {c : Claim} {m : MachineData} {S : Nat}

/-- **The numbers of chunk `t` of the claim.** -/
theorem nums (h : Ok L.F (Xc A xs r n c m S)) {t : Nat} (ht : t < c.stop) :
    2048 * t < n ∧ (foldLsbJob A xs r n).lo t = 2048 * t ∧ (foldLsbJob A xs r n).lo (t + 1) = 2048 * t + cnt n t ∧ 2048 * t + cnt n t ≤ n ∧ 0 < cnt n t ∧
      A.base.toNat + 24 * n < 2 ^ 64 ∧ A.xp.toNat + 24 * xs.length ≤ 2 ^ 64 ∧ 2 * n ≤ xs.length := by
  have hle := h.le
  have h1 := lo_facts (J := foldLsbJob A xs r n) (t := t) (show 0 < 2048 by decide) (Nat.lt_of_lt_of_le ht hle)
  obtain ⟨a1, a2, a3, a4⟩ := h1
  have a1 : 2048 * t < n := a1
  have a3 : (foldLsbJob A xs r n).lo (t + 1) = 2048 * t + cnt n t := a3
  rw [a3] at a4
  refine ⟨a1, a2, a3, a4, by unfold cnt; omega, h.inv.fits, ?_, ?_⟩
  · exact es_noWrap h.inv.src.2.2.2.2.2.1
  · exact h.inv.src.2.2.2.2.2.2.1

/-- What a claim reads is mapped. -/
theorem mapped (d : DataMem) (h : (foldLsbJob A xs r n).ChunkInv d) (q : BitVec 64) (hq : (foldLsbJob A xs r n).Reads q) : (d.get? q).isSome := by
  obtain ⟨h1, h2, h3, h4, h5, h6, -, -, -, -, t1, t2⟩ := h.src
  rcases hq with hq | hq | hq | hq | hq | hq | hq
  · exact chain_mapped h hq
  · exact mapped_word h1 hq
  · exact mapped_words (n := 2) h2 ⟨⟨_, h3⟩, ⟨_, h4⟩, trivial⟩ hq
  · exact mapped_bytes h5 (by rw [length_eBytes]; exact hq)
  · exact mapped_bytes h6.2 (by rw [es_length]; exact hq)
  · exact mapped_bytes t1.1 hq
  · exact mapped_bytes t2.1 hq

omit [Kraken.Labels] in
/-- A region read whole. -/
theorem whole {x : Ctx} {a : BitVec 64} {k : Nat} (hw : NoWrap a k) (hk : 0 < k) (hR : ∀ p, InRange a k p → x.J.Reads p) : RdReg x a k :=
  ⟨hw, hk, fun i hi ↦ hR _ (by unfold NoWrap at hw; rw [InRange, toNat_add_ofNat_sub a (by omega)]; exact hi)⟩

omit [Kraken.Labels] in
/-- An aligned table does not wrap around. -/
theorem tab_noWrap {a : BitVec 64} {k : Nat} (h : a.toNat % k = 0) (hk : k = 32 ∨ k = 16) : NoWrap a k := by
  have := a.isLt
  unfold NoWrap
  rcases hk with rfl | rfl <;> omega

/-- **The regions of every cut are bytes that the claim reads.** -/
theorem con_ok (h : Ok L.F (Xc A xs r n c m S)) : ConOk (Xc A xs r n c m S) L (G A xs r n) := by
  obtain ⟨-, -, -, -, -, -, -, n1, n2, n3, t1, t2⟩ := h.inv.src
  obtain ⟨w1, w2, w3⟩ := h.inv.noWrap
  intro p hp
  simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨by decide, by decide, ?_⟩
  · exact whole w1 (by decide) fun _ hp ↦ .inl (.inl hp)
  · exact whole w2 (by decide) fun _ hp ↦ .inl (.inr (.inl hp))
  · exact whole w3 (by decide) fun _ hp ↦ .inl (.inr (.inr hp))
  · exact whole n1 (by decide) fun _ hp ↦ .inr (.inl hp)
  · exact whole n2 (by decide) fun _ hp ↦ .inr (.inr (.inl hp))
  · exact whole n3 (by decide) fun _ hp ↦ .inr (.inr (.inr (.inl hp)))
  · exact whole (tab_noWrap t1.2 (.inl rfl)) (by decide) fun _ hp ↦ .inr (.inr (.inr (.inr (.inr (.inl hp)))))
  · exact whole (tab_noWrap t2.2 (.inr rfl)) (by decide) fun _ hp ↦ .inr (.inr (.inr (.inr (.inr (.inr hp)))))

/-- **The alignments at a cut.** -/
theorem bds (h : Ok L.F (Xc A xs r n c m S)) {env : Env} {g : Nat → BitVec 64} (hf : Fixed m L.F g)
    (hc : ∀ j, 18 ≤ j → j < L.N → g j = G A xs r n j) (e0 : env.base 0 = g 17) (e7 : env.base 7 = g 18) (e8 : env.base 8 = g 19) :
    ∀ q ∈ tabB, (q.1.eval env).toNat < q.2 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, t1, t2⟩ := h.inv.src
  intro q hq
  simp only [tabB, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact align_ok (k := 4) (by decide) (by rw [e0]; exact frame_align h hf (by decide))
  · exact align_ok (k := 5) (by decide) (by rw [e7, hc 18 (by decide) (by decide)]; exact t1.2)
  · exact align_ok (k := 4) (by decide) (by rw [e8, hc 19 (by decide) (by decide)]; exact t2.2)

/-- **Memory holds the job's words at the entry.** -/
theorem words_at (h : Ok L.F (Xc A xs r n c m S)) {env : Env} (hb : ∀ j < 9, env.base j = ([g0 (Xc A xs r n c m S) L.F (G A xs r n) 17, A.data, A.e, A.v, A.cl, A.u, A.rp,
      addrOf ".LCPI723_0", addrOf ".LCPI723_1"] : List (BitVec 64)).getD j 0) (hv : ∀ j, 18 ≤ j → j < 40 → env.vars j = G A xs r n j) :
    ∀ w ∈ L.words, ∀ i < w.n, m.dmem.get? (env.base w.r + BitVec.ofNat 64 (w.off + i)) = some (byteOf (w.v.eval env) i) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, -, -, -, -, t1, t2⟩ := h.inv.src
  have i1 := h.inv.data
  have i2 := h.inv.cl
  have i3 := h.inv.view
  have i4 := h.inv.base
  have i5 := h.inv.widthAt
  have i6 := h.inv.len
  have hn : n < 2 ^ 64 := by have := h.inv.fits; have : A.base.toNat + 24 * n < 2 ^ 64 := this; omega
  have hx := es_noWrap h6
  have W : ∀ {j off v : Nat} {a : BitVec 64} {s : Sym}, env.base j = a → WordAt m.dmem (a + BitVec.ofNat 64 off) 8 v → (s.eval env).toNat = v → ∀ i < 8,
      m.dmem.get? (env.base j + BitVec.ofNat 64 (off + i)) = some (byteOf (s.eval env) i) := fun {j off v a s} ha hw hs i hi ↦ by
    rw [ha, ← add_ofNat_add]; exact byte_of_word hw hs hi
  have z : ∀ a : BitVec 64, a + BitVec.ofNat 64 0 = a := fun a ↦ BitVec.add_zero a
  have P : ∀ j : Nat, (Sym.eval env (.ptr j 0)) = env.base j := fun j ↦ BitVec.add_zero _
  have R : ∀ l < 3, ∀ i < 8, m.dmem.get? (A.rp + BitVec.ofNat 64 (8 * l + i)) = some (byteOf (limb r l) i) := fun l hl i hi ↦ by
    have hlt : 8 * l + i < r.toBytes.length := by rw [length_eBytes]; omega
    rw [h5 _ hlt, ← List.getD_eq_getElem (d := 0), byte_toBytes _ (by omega), show (8 * l + i) / 8 = l by omega, show (8 * l + i) % 8 = i by omega]
  have V : ∀ j, 18 ≤ j → j < 40 → Sym.eval env (.var j) = G A xs r n j := hv
  have N : ∀ v < 2 ^ 64, (BitVec.ofNat 64 v).toNat = v := fun v hv ↦ toNat_ofNat_of hv
  intro w hw
  simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact W (hb 1 (by decide)) (by rw [z]; exact i1) (by rw [P, hb 2 (by decide)]; rfl)
  · exact W (hb 2 (by decide)) (by rw [z]; exact i2) (by rw [P, hb 4 (by decide)]; rfl)
  · exact W (hb 2 (by decide)) i3 (by rw [P, hb 3 (by decide)]; rfl)
  · exact W (hb 3 (by decide)) (by rw [z]; exact i4) (by rw [V 23 (by decide) (by decide)]; rfl)
  · exact W (hb 3 (by decide)) i5 (by rw [V 24 (by decide) (by decide)]; rfl)
  · exact W (hb 3 (by decide)) i6 (by rw [V 25 (by decide) (by decide)]; exact N _ hn)
  · exact W (hb 4 (by decide)) (by rw [z]; exact h1) (by rw [P, hb 5 (by decide)]; rfl)
  · exact W (hb 5 (by decide)) (by rw [z]; exact h2) (by rw [V 28 (by decide) (by decide)]; rfl)
  · exact W (hb 5 (by decide)) h3 (by rw [V 29 (by decide) (by decide)]; exact N _ (by omega))
  · exact W (hb 5 (by decide)) h4 (by rw [P, hb 6 (by decide)]; rfl)
  · intro i hi; rw [hb 6 (by decide), V 31 (by decide) (by decide)]; exact R 0 (by decide) i hi
  · intro i hi; rw [hb 6 (by decide), V 32 (by decide) (by decide)]; exact R 1 (by decide) i hi
  · intro i hi; rw [hb 6 (by decide), V 33 (by decide) (by decide)]; exact R 2 (by decide) i hi
  · intro i hi; rw [hb 7 (by decide)]; exact tab_word (o := 0) t1.1 (by decide) hi
  · intro i hi; rw [hb 7 (by decide)]; exact tab_word (o := 8) t1.1 (by decide) hi
  · intro i hi; rw [hb 7 (by decide)]; exact tab_word (o := 16) t1.1 (by decide) hi
  · intro i hi; rw [hb 7 (by decide)]; exact tab_word (o := 24) t1.1 (by decide) hi
  · intro i hi; rw [hb 8 (by decide)]; exact tab_word (o := 0) t2.1 (by decide) hi
  · intro i hi; rw [hb 8 (by decide)]; exact tab_word (o := 8) t2.1 (by decide) hi

end

end ProverX64V3Clmul.Whir.FoldLsb
