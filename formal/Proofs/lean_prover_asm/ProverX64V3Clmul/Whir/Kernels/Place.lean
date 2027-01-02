module

public import ProverX64V3Clmul.Whir.ChunkWalk.Bounds
public import ProverX64V3Clmul.Whir.ChunkWalk.Words

/-!
# Elements and tables at their places

A contract with fewer reads gives the one with more (`narrow`). And what a cut of a fold's code asks of the places that it names: an aligned region
(`align_ok`), the words of the product's table (`tab_word`), a range of elements that
a claim reads (`es_reg`) or writes (`out_reg`), and the bytes of new elements from their limbs (`elem_bytes`).
-/

namespace ProverX64V3Clmul.Whir.Kernels

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters ProverAsm.Runtime ProverX64V3Clmul.Whir.Chunks ProverX64V3Clmul.Whir.ChunkWalk
open ProverAsm.Statement.Whir (EsAt)
open ProverAsm.Field.Lanes (tab0 tab1)

public section

/-- **A job that reads less**: the contract for the reads `Rd'` gives that for more reads. -/
theorem narrow [Host] {J : ChunkJob} {Rd' : BitVec 64 → Prop} (hR : ∀ q, Rd' q → J.Rd q) {rt : Runtime} {S T : Nat} {vt cell : BitVec 64} {entry : Int64}
    {Stp : MachineState → Prop} (h : ({ J with Rd := Rd' } : ChunkJob).ChunksRun rt S T vt cell entry Stp) : J.ChunksRun rt S T vt cell entry Stp := by
  intro c hc m ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ hg
  have hr : ∀ q, ({ J with Rd := Rd' } : ChunkJob).Reads q → J.Reads q := fun q hq ↦ hq.imp id (hR q)
  exact Eventually.thenR (fun s P hs ↦ .single (runStepIn_mono (fun q hq ↦ hq.imp (hr q) id) (fun _ hq ↦ hq) hs))
    (h c hc m ⟨h1, h2, h3, h4, h5, fun p hp hj ↦ h6 p hp (hj.imp (hr p) id), h7,
      ⟨h8.data, h8.cl, h8.view, h8.base, h8.widthAt, h8.len, h8.width, h8.noWrap, h8.mapped, h8.fits, fun p hp hq ↦ h8.apart p hp (hr p hq), h8.src⟩, h9, h10⟩ hg)
    fun _ hst ↦ .done _ hst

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

/-- A region read whole. -/
theorem whole {x : Ctx} {a : BitVec 64} {k : Nat} (hw : NoWrap a k) (hk : 0 < k) (hR : ∀ p, InRange a k p → x.J.Reads p) : RdReg x a k :=
  ⟨hw, hk, fun i hi ↦ hR _ (by unfold NoWrap at hw; rw [InRange, toNat_add_ofNat_sub a (by omega)]; exact hi)⟩

/-- An aligned table does not wrap around. -/
theorem tab_noWrap {a : BitVec 64} {k : Nat} (h : a.toNat % k = 0) (hk : k = 32 ∨ k = 16) : NoWrap a k := by
  have := a.isLt
  unfold NoWrap
  rcases hk with rfl | rfl <;> omega

/-- The ghosts that an edge sets are none of the job's words. -/
theorem edgeB_all {L : Lay} {σ : List (Nat × Sym)} {A B : Cut2} {S : SState} (h : edgeB L σ A B S = true) : σ.all (fun q ↦ Nat.ble L.N q.1) = true := by
  simp only [edgeB, Bool.and_eq_true] at h
  exact h.1.2

theorem edgeW_all {L : Lay} {σ : List (Nat × Sym)} {A B : Cut2} {S : SState} {r n : Nat} (h : edgeW L σ A B S r n = true) :
    σ.all (fun q ↦ Nat.ble L.N q.1) = true := by
  simp only [edgeW, Bool.and_eq_true] at h
  exact h.1.2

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
theorem load_limb [Host] {env : Env} {a : BitVec 64} {xs : List E} (h : EsAt env.mem0 a xs) {r j i l : Nat}
    (hb : env.base r = a + BitVec.ofNat 64 (24 * j)) (hi : j + i < xs.length) (hl : l < 3) : env.load r (24 * i + 8 * l) 8 = limb (xs.getD (j + i) 0) l :=
  load_word (by rw [hb, add_ofNat_add, show 24 * j + (24 * i + 8 * l) = 24 * (j + i) + 8 * l by omega]) (es_word h hi hl)

end

end

end ProverX64V3Clmul.Whir.Kernels
