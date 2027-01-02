module

public import ProverX64V3Clmul.Whir.Glue.Checks
public import ProverX64V3Clmul.Whir.Kernels.Place

/-!
# `glue`'s job: what each cut knows

A pass of a chunk is a job of the same family, whose new entry is the old one plus one scaled weight. So the walks are about `Jn N`, `glue`'s job with the new
entries `N`: `newP τ` in pass `τ`, `newG` for the whole.

- `Xc`: a claim of `Jn N`, `G`: the job's words, which every cut has. `con_ok`, `words_at`: memory holds them at the trampoline's entry.
- `nums`: the numbers of a chunk of the claim. `cnt`: its length. `n_small`: the buffer and a weight lie side by side, so they are not too long for the code's `bzhi`.
- `Qt`, `Qk`, `Qa`, `Qb`, `Qp`, `Qo`, `Qs`, `Qm`: the ghosts of a chunk, of its bounds, of a pass, of a block, of its products and sums, of a last entry and of its
  product.
- `eAt_limb`, `eAt_bytes`, `old_eq`: the entries in memory; those that the pass has not reached are as before it.
-/

namespace ProverX64V3Clmul.Whir.Glue

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters ProverAsm.Runtime ProverX64V3Clmul.Whir.Chunks ProverX64V3Clmul.Whir.ChunkWalk
  ProverX64V3Clmul.Whir.Kernels
open ProverAsm.Statement.Whir (EsAt)
open ProverAsm.Field.Lanes (tab0 tab1 red)

@[expose] public section

/-- What the code reads: of a pending claim, the two words that it uses. -/
def Rdn [Kraken.Labels] (A : GlueAt) (b : Fin 2 → List E) (p : BitVec 64) : Prop :=
  InRange A.cl 8 p ∨ InRange A.u 24 p ∨ InRange A.cp 8 p ∨ InRange (A.pend + BitVec.ofNat 64 8) 16 p ∨ InRange (A.pend + BitVec.ofNat 64 56) 16 p ∨
    InRange A.sl 16 p ∨ InRange A.sp 48 p ∨ (∃ i, InRange (A.bp i) (24 * (b i).length) p) ∨ InRange (addrOf ".LCPI690_0") 32 p ∨
    InRange (addrOf ".LCPI690_1") 16 p

/-- `glue`'s job with the new entries `N` and the reads `Rdn`. -/
abbrev Jn [Kraken.Labels] (N : DataMem → Nat → Nat → UInt8) (A : GlueAt) (b : Fin 2 → List E) (s : Fin 2 → E) (w n : Nat) : ChunkJob :=
  { glueJob A b s w n with new := N, Rd := Rdn A b }

/-- The place of entry `j`. -/
def ent (A : GlueAt) (j : Nat) : BitVec 64 := A.base + BitVec.ofNat 64 (24 * j)

/-- **Entry `j` after pass `τ`**, and after both. -/
def outE (A : GlueAt) (b : Fin 2 → List E) (s : Fin 2 → E) (τ : Fin 2) (d : DataMem) (j : Nat) : E := eAt d (ent A j) + s τ * (b τ).getD j 0
def newP (A : GlueAt) (b : Fin 2 → List E) (s : Fin 2 → E) (τ : Fin 2) (d : DataMem) (j i : Nat) : UInt8 := (outE A b s τ d j).toBytes.getD i 0
def newG (A : GlueAt) (b : Fin 2 → List E) (s : Fin 2 → E) (d : DataMem) (j i : Nat) : UInt8 :=
  (eAt d (ent A j) + s 0 * (b 0).getD j 0 + s 1 * (b 1).getD j 0).toBytes.getD i 0

/-- A claim of the job. -/
abbrev Xc [Kraken.Labels] (N : DataMem → Nat → Nat → UInt8) (A : GlueAt) (b : Fin 2 → List E) (s : Fin 2 → E) (w n : Nat) (c : Claim) (m : MachineData)
    (S : Nat) : Ctx := ⟨Jn N A b s w n, c, m, S⟩

/-- **The job's words.** -/
def G [Kraken.Labels] (A : GlueAt) (b : Fin 2 → List E) (s : Fin 2 → E) (w n : Nat) : Nat → BitVec 64
  | 18 => addrOf ".LCPI690_0"
  | 19 => addrOf ".LCPI690_1"
  | 20 => A.data
  | 21 => A.e
  | 22 => A.v
  | 23 => A.base
  | 24 => BitVec.ofNat 64 w
  | 25 => BitVec.ofNat 64 n
  | 26 => A.cl
  | 27 => A.u
  | 28 => A.cp
  | 29 => A.pend + BitVec.ofNat 64 8
  | 30 => A.sl
  | 31 => A.sp
  | 32 => A.bp 0
  | 33 => A.bp 1
  | 34 => BitVec.ofNat 64 (b 0).length
  | 35 => BitVec.ofNat 64 (b 1).length
  | 36 => limb (s 0) 0
  | 37 => limb (s 0) 1
  | 38 => limb (s 0) 2
  | 39 => limb (s 1) 0
  | 40 => limb (s 1) 1
  | 41 => limb (s 1) 2
  | 42 => A.pend + BitVec.ofNat 64 56
  | 43 => A.pend
  | _ => 0

/-- The length of chunk `t`, and the first of its last entries. -/
def cnt (w n t : Nat) : Nat := min (n - w * t) w
def tl (w n t : Nat) : Nat := w * t + 8 * (cnt w n t / 8)

/-- The chunk. -/
def Qt (t : Nat) (g : Nat → BitVec 64) : Prop := g 50 = BitVec.ofNat 64 t ∧ g 51 = BitVec.ofNat 64 (24 * t)

/-- Its bounds. -/
def Qk (A : GlueAt) (w n t : Nat) (g : Nat → BitVec 64) : Prop := Qt t g ∧ g 52 = BitVec.ofNat 64 (cnt w n t) ∧ g 53 = ent A (w * t)

/-- **A pass.** -/
def Qa (A : GlueAt) (w n t : Nat) (g : Nat → BitVec 64) : Prop :=
  Qk A w n t g ∧ g 59 = BitVec.ofNat 64 (24 * (cnt w n t % 8)) ∧ g 62 = BitVec.ofNat 64 (cnt w n t % 8) ∧
    g 63 = A.base + BitVec.ofNat 64 (24 * tl w n t + 16) ∧ g 64 = BitVec.ofNat 64 (w * t + cnt w n t) ∧ g 65 = BitVec.ofNat 64 (24 * tl w n t) ∧
    g 66 = BitVec.ofNat 64 (24 * (w * t))

/-- The places of the weight's entry and of the entry from `j` on. -/
def Qj (A : GlueAt) (τ : Fin 2) (j : Nat) (g : Nat → BitVec 64) : Prop := g 56 = A.bp τ + BitVec.ofNat 64 (24 * j) ∧ g 57 = ent A j

/-- **Block `k`.** -/
def Qb (A : GlueAt) (w n t : Nat) (τ : Fin 2) (k : Nat) (g : Nat → BitVec 64) : Prop :=
  Qa A w n t g ∧ k < cnt w n t / 8 ∧ g 54 = BitVec.ofNat 64 (cnt w n t / 8 - k) ∧ g 55 = BitVec.ofNat 64 (192 * k) ∧
    g 67 = A.bp τ + BitVec.ofNat 64 (24 * (w * t) + 160) ∧ Qj A τ (w * t + 8 * k) g

/-- The coefficients of `K` products from entry `j`. -/
def Prods (b : Fin 2 → List E) (s : Fin 2 → E) (τ : Fin 2) (j K : Nat) (g : Nat → BitVec 64) : Prop :=
  ∀ e < K, ∀ l < 3, red (g (150 + 6 * e + 2 * l)) (g (150 + 6 * e + 2 * l + 1)) = limb (s τ * (b τ).getD (j + e) 0) l

def Qp (A : GlueAt) (b : Fin 2 → List E) (s : Fin 2 → E) (w n t : Nat) (τ : Fin 2) (d : DataMem) (k : Nat) (g : Nat → BitVec 64) : Prop :=
  Qb A w n t τ k g ∧ (∀ e < 8, ∀ l < 3, g (100 + 3 * e + l) = limb (eAt d (ent A (w * t + 8 * k + e))) l) ∧ Prods b s τ (w * t + 8 * k) 8 g

def Qo (A : GlueAt) (b : Fin 2 → List E) (s : Fin 2 → E) (w n t : Nat) (τ : Fin 2) (d : DataMem) (k : Nat) (g : Nat → BitVec 64) : Prop :=
  Qb A w n t τ k g ∧ ∀ e < 8, ∀ l < 3, g (200 + 3 * e + l) = limb (outE A b s τ d (w * t + 8 * k + e)) l

/-- **Last entry `i`.** -/
def Qs (A : GlueAt) (w n t : Nat) (τ : Fin 2) (i : Nat) (g : Nat → BitVec 64) : Prop :=
  Qa A w n t g ∧ i < cnt w n t % 8 ∧ Qj A τ (tl w n t + i) g ∧ g 58 = BitVec.ofNat 64 (24 * i) ∧ g 68 = A.bp τ + BitVec.ofNat 64 (24 * tl w n t + 16)

def Qm (A : GlueAt) (b : Fin 2 → List E) (s : Fin 2 → E) (w n t : Nat) (τ : Fin 2) (i : Nat) (g : Nat → BitVec 64) : Prop :=
  Qs A w n t τ i g ∧ Prods b s τ (tl w n t + i) 1 g

end

public section

/-! ## Entries in memory -/

section
variable {d d' : DataMem} {a : BitVec 64}

/-- Limb `l` of the entry at `a` is the word there. -/
theorem eAt_limb (d : DataMem) (a : BitVec 64) {l : Nat} (hl : l < 3) : limb (eAt d a) l = BitVec.ofNat 64 (wordOf d (a + BitVec.ofNat 64 (8 * l)) 8) := by
  rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2) with rfl | rfl | rfl
  · rw [show a + BitVec.ofNat 64 (8 * 0) = a from BitVec.add_zero a]; rfl
  · rfl
  · rfl

theorem limb_ext {x y : E} (h : ∀ l < 3, limb x l = limb y l) : x = y := by
  have h0 := h 0 (by decide)
  have h1 := h 1 (by decide)
  have h2 := h 2 (by decide)
  obtain ⟨⟨a0⟩, ⟨a1⟩, ⟨a2⟩⟩ := x
  obtain ⟨⟨b0⟩, ⟨b1⟩, ⟨b2⟩⟩ := y
  have h0 : a0.toBitVec = b0.toBitVec := h0
  have h1 : a1.toBitVec = b1.toBitVec := h1
  have h2 : a2.toBitVec = b2.toBitVec := h2
  rw [UInt64.eq_of_toBitVec_eq h0, UInt64.eq_of_toBitVec_eq h1, UInt64.eq_of_toBitVec_eq h2]

/-- **The entry whose bytes are `x`'s.** -/
theorem eAt_bytes {x : E} (h : ∀ i < 24, d.get? (a + BitVec.ofNat 64 i) = some (x.toBytes.getD i 0)) : eAt d a = x := by
  refine limb_ext fun l hl ↦ ?_
  have hw : WordAt d (a + BitVec.ofNat 64 (8 * l)) 8 (limb x l).toNat := wordAt_of_bytes fun i hi ↦ by
    rw [add_ofNat_add, h _ (by omega), byte_toBytes _ (by omega), show (8 * l + i) / 8 = l by omega, show (8 * l + i) % 8 = i by omega]
  rw [eAt_limb d a hl, hw.2, ofNat_toNat]

theorem eAt_congr (h : ∀ i < 24, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) : eAt d' a = eAt d a := by
  refine limb_ext fun l hl ↦ ?_
  rw [eAt_limb d' a hl, eAt_limb d a hl, wordOf_congr fun i hi ↦ ?_]
  rw [add_ofNat_add]; exact h _ (by omega)

end

variable [Kraken.Labels] {N N' : DataMem → Nat → Nat → UInt8} {A : GlueAt} {b : Fin 2 → List E} {s : Fin 2 → E} {w n : Nat} {c : Claim} {m : MachineData}
  {S : Nat}

/-- The invariant does not speak of the new entries. -/
theorem inv_jn {d : DataMem} (h : (Jn N A b s w n).ChunkInv d) : (Jn N' A b s w n).ChunkInv d :=
  ⟨h.data, h.cl, h.view, h.base, h.widthAt, h.len, h.width, h.noWrap, h.mapped, h.fits, h.apart, h.src⟩

/-- The data stays while the bytes that the code reads do. -/
theorem src_jn {d d' : DataMem} (h : (Jn N A b s w n).Src d) (hr : ∀ p, Rdn A b p → d'.get? p = d.get? p) : (Jn N A b s w n).Src d' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, n1, n2, n3, n4, n5, t1, t2⟩ := h
  have R1 := fun p (hp : InRange A.cl 8 p) ↦ hr p (.inl hp)
  have R2 := fun p (hp : InRange A.u 24 p) ↦ hr p (.inr (.inl hp))
  have R3 := fun p (hp : InRange A.cp 8 p) ↦ hr p (.inr (.inr (.inl hp)))
  have R4 := fun p (hp : InRange (A.pend + BitVec.ofNat 64 8) 16 p) ↦ hr p (.inr (.inr (.inr (.inl hp))))
  have R4' := fun p (hp : InRange (A.pend + BitVec.ofNat 64 56) 16 p) ↦ hr p (.inr (.inr (.inr (.inr (.inl hp)))))
  have R5 := fun p (hp : InRange A.sl 16 p) ↦ hr p (.inr (.inr (.inr (.inr (.inr (.inl hp))))))
  have hp : ∀ i : Fin 2, ∀ o < 16, d'.get? (A.pend + BitVec.ofNat 64 (48 * i.val + 8 + o)) = d.get? (A.pend + BitVec.ofNat 64 (48 * i.val + 8 + o)) := fun i o ho ↦ by
    rcases (by omega : i.val = 0 ∨ i.val = 1) with h | h
    · rw [h, ← add_ofNat_add]; exact R4 _ (by rw [InRange, toNat_add_ofNat_sub _ (by omega)]; exact ho)
    · rw [h, ← add_ofNat_add]; exact R4' _ (by rw [InRange, toNat_add_ofNat_sub _ (by omega)]; exact ho)
  exact ⟨word_agree0 R1 n1 (by decide) h1, word_agree0 R2 n2 (by decide) h2, word_agree R2 n2 8 (by decide) h3, word_agree R2 n2 16 (by decide) h4,
    word_agree0 R3 n3 (by decide) h5, word_agree0 R5 n5 (by decide) h6, word_agree R5 n5 8 (by decide) h7,
    es_agree (fun p hp ↦ hr p (.inr (.inr (.inr (.inr (.inr (.inr (.inl hp)))))))) h8,
    fun i ↦ ⟨(h9 i).1.of_agree fun o ho ↦ by rw [add_ofNat_add]; exact hp i o (by omega),
      (h9 i).2.1.of_agree fun o ho ↦ by rw [add_ofNat_add, Nat.add_assoc, show 16 + o = 8 + (8 + o) by omega, ← Nat.add_assoc]; exact hp i (8 + o) (by omega),
      es_agree (fun p hp ↦ hr p (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨i, hp⟩))))))))) (h9 i).2.2.1, (h9 i).2.2.2⟩,
    n1, n2, n3, n4, n5, ⟨bytes_agree (N := 32) rfl (fun p hp ↦ hr p (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl hp)))))))))) (by decide) t1.1, t1.2⟩,
    ⟨bytes_agree (N := 16) rfl (fun p hp ↦ hr p (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr hp)))))))))) (by decide) t2.1, t2.2⟩⟩

/-- The whole job is one of the family. -/
theorem glue_ok' : (Jn (newG A b s) A b s w n).Ok where
  size := show 0 < 24 by decide
  new d d' j _ _ ho i _ := by
    show (eAt d _ + _ + _).toBytes.getD i 0 = (eAt d' _ + _ + _).toBytes.getD i 0
    have e : eAt d (ent A j) = eAt d' (ent A j) := eAt_congr fun o hoo ↦ by rw [ent, add_ofNat_add]; exact ho o hoo
    rw [e]
  src _ _ h hr := src_jn h hr

/-- A pass's job is one of the family. -/
theorem pass_ok (τ : Fin 2) : (Jn (newP A b s τ) A b s w n).Ok where
  size := show 0 < 24 by decide
  new d d' j _ _ ho i _ := by
    show (eAt d _ + _).toBytes.getD i 0 = (eAt d' _ + _).toBytes.getD i 0
    have e : eAt d (ent A j) = eAt d' (ent A j) := eAt_congr fun o hoo ↦ by rw [ent, add_ofNat_add]; exact ho o hoo
    rw [e]
  src _ _ h hr := src_jn h hr

/-- What a claim finds, for one job or the other. -/
theorem ok_jn (h : Ok L.F (Xc N A b s w n c m S)) (ok : (Jn N' A b s w n).Ok) : Ok L.F (Xc N' A b s w n c m S) :=
  ⟨h.st, h.le, h.rdi, h.rsi, h.rdx, h.stk, h.room, h.rule, h.off, inv_jn h.inv, ok, fun d hd ↦ h.mapped d (inv_jn hd)⟩

/-- **The numbers of chunk `t` of the claim.** -/
theorem nums (h : Ok L.F (Xc N A b s w n c m S)) {t : Nat} (ht : t < c.stop) :
    w * t < n ∧ (Jn N A b s w n).lo t = w * t ∧ (Jn N A b s w n).lo (t + 1) = w * t + cnt w n t ∧ w * t + cnt w n t ≤ n ∧ 0 < cnt w n t ∧
      A.base.toNat + 24 * n < 2 ^ 64 := by
  have hle := h.le
  have hw : 0 < w := h.inv.width
  obtain ⟨a1, a2, a3, a4⟩ := lo_facts (J := Jn N A b s w n) (t := t) hw (Nat.lt_of_lt_of_le ht hle)
  have a1 : w * t < n := a1
  have a3 : (Jn N A b s w n).lo (t + 1) = w * t + cnt w n t := a3
  rw [a3] at a4
  exact ⟨a1, a2, a3, a4, by unfold cnt; omega, h.inv.fits⟩

/-- A pending weight: its entries, its length. -/
theorem weight (h : Ok L.F (Xc N A b s w n c m S)) (τ : Fin 2) :
    EsAt m.dmem (A.bp τ) (b τ) ∧ n ≤ (b τ).length ∧ (A.bp τ).toNat + 24 * (b τ).length ≤ 2 ^ 64 := by
  obtain ⟨-, -, h1, h2⟩ := h.inv.src.2.2.2.2.2.2.2.2.1 τ
  exact ⟨h1, h2, es_noWrap h1⟩

/-- **The buffer has less than `2^63` bytes**: a weight as long lies beside it. -/
theorem n_small (h : Ok L.F (Xc N A b s w n c m S)) : 48 * n ≤ 2 ^ 64 := by
  obtain ⟨-, h1, h2⟩ := weight h 0
  have hf : A.base.toNat + 24 * n < 2 ^ 64 := h.inv.fits
  by_cases h0 : n = 0
  · omega
  have hap : Apart A.base (24 * n) (A.bp 0) (24 * n) := apart_of (by omega) (by omega) fun i hi j hj e ↦ by
    have ho : InRange A.base (24 * n) (A.base + BitVec.ofNat 64 i) := by rw [InRange, toNat_add_ofNat_sub _ (by omega)]; exact hi
    have hr : InRange (A.bp 0) (24 * (b 0).length) (A.base + BitVec.ofNat 64 i) := by rw [e, InRange, toNat_add_ofNat_sub _ (by omega)]; omega
    exact h.inv.apart _ ho (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨0, hr⟩)))))))))
  unfold Apart at hap
  omega

/-- What a claim reads is mapped. -/
theorem mapped (d : DataMem) (h : (Jn N A b s w n).ChunkInv d) (q : BitVec 64) (hq : (Jn N A b s w n).Reads q) : (d.get? q).isSome := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, -, -, -, -, -, t1, t2⟩ := h.src
  have z : ∀ i : Fin 2, WordAt d (A.pend + BitVec.ofNat 64 (48 * i.val + 8) + BitVec.ofNat 64 8) 8 (b i).length := fun i ↦ by
    rw [add_ofNat_add]; exact (h9 i).2.1
  rcases hq with hq | hq | hq | hq | hq | hq | hq | hq | ⟨i, hq⟩ | hq | hq
  · exact chain_mapped h hq
  · exact mapped_word h1 hq
  · exact mapped_words (n := 2) h2 ⟨⟨_, h3⟩, ⟨_, h4⟩, trivial⟩ hq
  · exact mapped_word h5 hq
  · exact mapped_words (n := 1) (h9 0).1 ⟨⟨_, z 0⟩, trivial⟩ hq
  · exact mapped_words (n := 1) (h9 1).1 ⟨⟨_, z 1⟩, trivial⟩ hq
  · exact mapped_words (n := 1) h6 ⟨⟨_, h7⟩, trivial⟩ hq
  · exact mapped_bytes h8.2 (by rw [es_length]; exact hq)
  · exact mapped_bytes (h9 i).2.2.1.2 (by rw [es_length]; exact hq)
  · exact mapped_bytes t1.1 hq
  · exact mapped_bytes t2.1 hq

/-- **The regions of every cut are bytes that the claim reads.** -/
theorem con_ok (h : Ok L.F (Xc N A b s w n c m S)) : ConOk (Xc N A b s w n c m S) L (G A b s w n) := by
  obtain ⟨-, -, -, -, -, -, -, h8, -, n1, n2, n3, n4, n5, t1, t2⟩ := h.inv.src
  obtain ⟨w1, w2, w3⟩ := h.inv.noWrap
  have pend : ∀ o, o + 16 ≤ 96 → NoWrap (A.pend + BitVec.ofNat 64 o) 16 := fun o ho ↦ by
    unfold NoWrap at n4 ⊢
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  intro p hp
  simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨by decide, by decide, ?_⟩
  · exact whole w1 (by decide) fun _ hp ↦ .inl (.inl hp)
  · exact whole w2 (by decide) fun _ hp ↦ .inl (.inr (.inl hp))
  · exact whole w3 (by decide) fun _ hp ↦ .inl (.inr (.inr hp))
  · exact whole n1 (by decide) fun _ hp ↦ .inr (.inl hp)
  · exact whole n2 (by decide) fun _ hp ↦ .inr (.inr (.inl hp))
  · exact whole n3 (by decide) fun _ hp ↦ .inr (.inr (.inr (.inl hp)))
  · exact whole (pend 8 (by decide)) (by decide) fun _ hp ↦ .inr (.inr (.inr (.inr (.inl hp))))
  · exact whole n5 (by decide) fun _ hp ↦ .inr (.inr (.inr (.inr (.inr (.inr (.inl hp))))))
  · exact whole (k := 48) h8.1 (by decide) fun _ hp ↦ .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl hp)))))))
  · exact whole (tab_noWrap t1.2 (.inl rfl)) (by decide) fun _ hp ↦ .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl hp)))))))))
  · exact whole (tab_noWrap t2.2 (.inr rfl)) (by decide) fun _ hp ↦ .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr hp)))))))))
  · exact whole (pend 56 (by decide)) (by decide) fun _ hp ↦ .inr (.inr (.inr (.inr (.inr (.inl hp)))))

/-- **The alignments at a cut.** -/
theorem bds (h : Ok L.F (Xc N A b s w n c m S)) {env : Env} {g : Nat → BitVec 64} (hf : Fixed m L.F g)
    (hc : ∀ j, 18 ≤ j → j < L.N → g j = G A b s w n j) (e0 : env.base 0 = g 17) (e7 : env.base 10 = g 18) (e8 : env.base 11 = g 19) :
    ∀ q ∈ tabB, (q.1.eval env).toNat < q.2 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, t1, t2⟩ := h.inv.src
  intro q hq
  simp only [tabB, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact align_ok (k := 4) (by decide) (by rw [e0]; exact frame_align h hf (by decide))
  · exact align_ok (k := 5) (by decide) (by rw [e7, hc 18 (by decide) (by decide)]; exact t1.2)
  · exact align_ok (k := 4) (by decide) (by rw [e8, hc 19 (by decide) (by decide)]; exact t2.2)

/-- **Memory holds the job's words at the entry.** -/
theorem words_at (h : Ok L.F (Xc N A b s w n c m S)) {env : Env} (hb : ∀ j < 13, env.base j = ([g0 (Xc N A b s w n c m S) L.F (G A b s w n) 17, A.data, A.e, A.v,
      A.cl, A.u, A.cp, A.pend + BitVec.ofNat 64 8, A.sl, A.sp, addrOf ".LCPI690_0", addrOf ".LCPI690_1", A.pend + BitVec.ofNat 64 56] : List (BitVec 64)).getD j 0)
    (hv : ∀ j, 18 ≤ j → j < 44 → env.vars j = G A b s w n j) :
    ∀ w ∈ L.words, ∀ i < w.n, m.dmem.get? (env.base w.r + BitVec.ofNat 64 (w.off + i)) = some (byteOf (w.v.eval env) i) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, -, -, -, -, -, t1, t2⟩ := h.inv.src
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
  have R : ∀ (τ : Fin 2), ∀ l < 3, ∀ i < 8, m.dmem.get? (A.sp + BitVec.ofNat 64 (24 * τ.val + 8 * l + i)) = some (byteOf (limb (s τ) l) i) := fun τ l hl i hi ↦ by
    have := es_byte h8 (i := τ.val) (o := 8 * l + i) (by show τ.val < 2; omega) (by omega)
    rw [← Nat.add_assoc] at this
    rw [this, show (8 * l + i) / 8 = l by omega, show (8 * l + i) % 8 = i by omega]
    rcases (by omega : τ.val = 0 ∨ τ.val = 1) with h | h
    · rw [h, show τ = 0 from Fin.ext h]; rfl
    · rw [h, show τ = 1 from Fin.ext h]; rfl
  have V : ∀ j, 18 ≤ j → j < 44 → Sym.eval env (.var j) = G A b s w n j := hv
  have lt : ∀ {a : BitVec 64} {v : Nat}, WordAt m.dmem a 8 v → (BitVec.ofNat 64 v).toNat = v := fun {a v} hv ↦ toNat_ofNat_of (LibcWitness.WordAt.lt64 hv)
  have pz : ∀ i : Fin 2, WordAt m.dmem (A.pend + BitVec.ofNat 64 (48 * i.val + 8) + BitVec.ofNat 64 8) 8 (b i).length := fun i ↦ by
    rw [add_ofNat_add]; exact (h9 i).2.1
  intro w' hw
  simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl
  · exact W (hb 1 (by decide)) (by rw [z]; exact i1) (by rw [P, hb 2 (by decide)]; rfl)
  · exact W (hb 2 (by decide)) (by rw [z]; exact i2) (by rw [P, hb 4 (by decide)]; rfl)
  · exact W (hb 2 (by decide)) i3 (by rw [P, hb 3 (by decide)]; rfl)
  · exact W (hb 3 (by decide)) (by rw [z]; exact i4) (by rw [V 23 (by decide) (by decide)]; rfl)
  · exact W (hb 3 (by decide)) i5 (by rw [V 24 (by decide) (by decide)]; exact lt i5)
  · exact W (hb 3 (by decide)) i6 (by rw [V 25 (by decide) (by decide)]; exact lt i6)
  · exact W (hb 4 (by decide)) (by rw [z]; exact h1) (by rw [P, hb 5 (by decide)]; rfl)
  · exact W (hb 5 (by decide)) (by rw [z]; exact h2) (by rw [P, hb 6 (by decide)]; rfl)
  · exact W (hb 5 (by decide)) h3 (by rw [V 43 (by decide) (by decide)]; rfl)
  · exact W (hb 5 (by decide)) h4 (by rw [P, hb 8 (by decide)]; rfl)
  · exact W (hb 6 (by decide)) (by rw [z]; exact h5) (by rw [V 24 (by decide) (by decide)]; exact lt h5)
  · exact W (hb 7 (by decide)) (by rw [z]; exact (h9 0).1) (by rw [V 32 (by decide) (by decide)]; rfl)
  · exact W (hb 7 (by decide)) (pz 0) (by rw [V 34 (by decide) (by decide)]; exact lt (h9 0).2.1)
  · exact W (hb 12 (by decide)) (by rw [z]; exact (h9 1).1) (by rw [V 33 (by decide) (by decide)]; rfl)
  · exact W (hb 12 (by decide)) (pz 1) (by rw [V 35 (by decide) (by decide)]; exact lt (h9 1).2.1)
  · exact W (hb 8 (by decide)) (by rw [z]; exact h6) (by rw [P, hb 9 (by decide)]; rfl)
  · exact W (hb 8 (by decide)) h7 rfl
  · intro i hi; rw [hb 9 (by decide), V 36 (by decide) (by decide)]; exact R 0 0 (by decide) i hi
  · intro i hi; rw [hb 9 (by decide), V 37 (by decide) (by decide)]; exact R 0 1 (by decide) i hi
  · intro i hi; rw [hb 9 (by decide), V 38 (by decide) (by decide)]; exact R 0 2 (by decide) i hi
  · intro i hi; rw [hb 9 (by decide), V 39 (by decide) (by decide)]; exact R 1 0 (by decide) i hi
  · intro i hi; rw [hb 9 (by decide), V 40 (by decide) (by decide)]; exact R 1 1 (by decide) i hi
  · intro i hi; rw [hb 9 (by decide), V 41 (by decide) (by decide)]; exact R 1 2 (by decide) i hi
  · intro i hi; rw [hb 10 (by decide)]; exact tab_word (o := 0) t1.1 (by decide) hi
  · intro i hi; rw [hb 10 (by decide)]; exact tab_word (o := 8) t1.1 (by decide) hi
  · intro i hi; rw [hb 10 (by decide)]; exact tab_word (o := 16) t1.1 (by decide) hi
  · intro i hi; rw [hb 10 (by decide)]; exact tab_word (o := 24) t1.1 (by decide) hi
  · intro i hi; rw [hb 11 (by decide)]; exact tab_word (o := 0) t2.1 (by decide) hi
  · intro i hi; rw [hb 11 (by decide)]; exact tab_word (o := 8) t2.1 (by decide) hi

end

end ProverX64V3Clmul.Whir.Glue
