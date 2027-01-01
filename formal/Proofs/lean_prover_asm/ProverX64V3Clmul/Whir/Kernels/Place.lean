module

public import ProverX64V3Clmul.Whir.ChunkWalk.Bounds
public import ProverX64V3Clmul.Whir.ChunkWalk.Words

/-!
# Elements and tables at their places

What a cut of a fold's code asks of the places that it names: an aligned region (`align_ok`), the words of the product's table (`tab_word`), a range of elements that
a claim reads (`es_reg`) or writes (`out_reg`), and the bytes of new elements from their limbs (`elem_bytes`).
-/

namespace ProverX64V3Clmul.Whir.Kernels

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters ProverAsm.Runtime ProverX64V3Clmul.Whir.Chunks ProverX64V3Clmul.Whir.ChunkWalk
open ProverAsm.Statement.Whir (EsAt)
open ProverAsm.Field.Lanes (tab0 tab1)

public section

/-- **An aligned region meets its bound.** -/
theorem align_ok [Kraken.Labels] {env : Env} {r k : Nat} (hk : k < 64) (h : (env.base r).toNat % 2 ^ k = 0) :
    ((alignFact r (2 ^ k)).1.eval env).toNat < (alignFact r (2 ^ k)).2 := by
  have h2 : 2 ^ k < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hk
  show (BinOp.apply .and .W64 (env.base r + BitVec.ofInt 64 0) (BitVec.ofNat 64 (2 ^ k - 1))).toNat < 1
  rw [and64, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.and_two_pow_sub_one_eq_mod, h]
  decide

/-- The frame's base is a multiple of 16. -/
theorem frame_align {F : Nat} {x : Ctx} (h : Ok F x) {g : Nat → BitVec 64} (hf : Fixed x.m0 F g) (hF : F % 16 = 8) : (g 17).toNat % 2 ^ 4 = 0 := by
  have h1 := h.fb hf
  have h2 := h.rule.align
  omega

/-- **The words of the product's table**, of `16` bytes or twice that. -/
theorem tab_word {d : DataMem} {a : BitVec 64} {bs : List UInt8} (h : BytesAt d a bs) {o v : Nat}
    (hv : ∀ i < 8, bs[o + i]? = some (byteOf (BitVec.ofNat 64 v) i)) {i : Nat} (hi : i < 8) :
    d.get? (a + BitVec.ofNat 64 (o + i)) = some (byteOf (BitVec.ofNat 64 v) i) := by
  obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.mp (hv i hi)
  rw [h _ h1, h2]

/-! ## Elements -/

section
variable {x : Ctx}

/-- `k` elements from element `i` on. -/
theorem off_range {a : BitVec 64} {N i k o : Nat} (hN : a.toNat + 24 * N ≤ 2 ^ 64) (h : i + k ≤ N) (ho : o < 24 * k) :
    (a + BitVec.ofNat 64 (24 * i) + BitVec.ofNat 64 o).toNat = a.toNat + 24 * i + o := by
  rw [add_ofNat_add, BitVec.toNat_add, BitVec.toNat_ofNat]; omega

theorem off_noWrap {a : BitVec 64} {N i k : Nat} (hN : a.toNat + 24 * N ≤ 2 ^ 64) (h : i + k ≤ N) (hk : 0 < k) :
    NoWrap (a + BitVec.ofNat 64 (24 * i)) (24 * k) := by
  have := off_range (o := 0) hN h (by omega)
  rw [BitVec.add_zero] at this
  unfold NoWrap; omega

theorem es_noWrap {d : DataMem} {a : BitVec 64} {xs : List E} (h : EsAt d a xs) : a.toNat + 24 * xs.length ≤ 2 ^ 64 := h.1

/-- **A range of elements that the claim reads.** -/
theorem es_reg {d : DataMem} {a : BitVec 64} {xs : List E} (h : EsAt d a xs) (hR : ∀ p, InRange a (24 * xs.length) p → x.J.Reads p) {i k : Nat}
    (hi : i + k ≤ xs.length) (hk : 0 < k) : RdReg x (a + BitVec.ofNat 64 (24 * i)) (24 * k) := by
  have hN := es_noWrap h
  refine ⟨off_noWrap hN hi hk, by omega, fun o ho ↦ hR _ ?_⟩
  have := a.isLt
  rw [add_ofNat_add, InRange, toNat_add_ofNat_sub a (by omega)]; omega

/-- **A range of elements of a chunk of the claim.** -/
theorem out_reg (hs : x.J.sz = 24) (hf : x.J.base.toNat + x.J.sz * x.J.n < 2 ^ 64) {t j k : Nat} (h1 : x.c.start ≤ t) (h2 : t < x.c.stop) (hj : x.J.lo t ≤ j)
    (hj' : j + k ≤ x.J.lo (t + 1)) (hk : 0 < k) : WrReg x (x.J.base + BitVec.ofNat 64 (24 * j)) (24 * k) := by
  have a1 := ChunkJob.lo_mono (J := x.J) h1
  have a2 := ChunkJob.lo_mono (J := x.J) (show t + 1 ≤ x.c.stop from h2)
  have a3 := ChunkJob.lo_le (J := x.J) x.c.stop
  rw [hs] at hf
  refine ⟨off_noWrap (N := x.J.n) (by omega) (by omega) hk, by omega, fun o ho ↦ ?_⟩
  have := x.J.base.isLt
  simp only [ChunkJob.W, hs]
  rw [add_ofNat_add, toNat_add_ofNat_sub x.J.base (by omega)]
  omega

/-- **The bytes of `k` elements from their limbs.** -/
theorem elem_bytes {d : DataMem} {p : BitVec 64} {k : Nat} {v : Nat → BitVec 64} {y : Nat → E}
    (h : ∀ i < 24 * k, d.get? (p + BitVec.ofNat 64 i) = some (byteOf (v (i / 8)) (i % 8))) (hv : ∀ e < k, ∀ l < 3, v (3 * e + l) = limb (y e) l) {i : Nat}
    (hi : i < 24 * k) : d.get? (p + BitVec.ofNat 64 i) = some ((y (i / 24)).toBytes.getD (i % 24) 0) := by
  rw [h i hi, byte_toBytes _ (Nat.mod_lt _ (by decide)), ← hv _ (by omega) _ (by omega), show 3 * (i / 24) + i % 24 / 8 = i / 8 by omega,
    show i % 24 % 8 = i % 8 by omega]

/-- **A walk's load of a limb**, the region's base element `j`. -/
theorem load_limb [Kraken.Labels] {env : Env} {a : BitVec 64} {xs : List E} (h : EsAt env.mem0 a xs) {r j i l : Nat}
    (hb : env.base r = a + BitVec.ofNat 64 (24 * j)) (hi : j + i < xs.length) (hl : l < 3) : env.load r (24 * i + 8 * l) 8 = limb (xs.getD (j + i) 0) l :=
  load_word (by rw [hb, add_ofNat_add, show 24 * j + (24 * i + 8 * l) = 24 * (j + i) + 8 * l by omega]) (es_word h hi hl)

end

end

end ProverX64V3Clmul.Whir.Kernels
