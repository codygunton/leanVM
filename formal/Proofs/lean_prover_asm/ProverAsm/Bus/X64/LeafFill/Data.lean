module

public import ProverAsm.Bus.X64.LeafFill.Edges
public import ProverAsm.Model.Bus.Leaves.Fill

/-!
# `LeafBlock::fill`: scalars and slots in memory

- `lm v c`: limb `c` of `v` as a word; sums and products by a word of `K` limb by limb.
- `slots_set`: the output after a step that writes one slot; `slot_leaf`: the slot's bytes from the leaf's three words.
- `load_bytes`: a cut's load of a word that memory holds.
-/

namespace ProverAsm.Bus.X64.LeafFill

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters ProverAsm.Field.Lanes
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Callees
open ProverAsm.Bus.X64.LayoutTables (usizeAt_of_bytes bytes_of_usizeAt bytes_at esAt_of_limbs esAt_limb flatMap_one E_toBytes_length)

set_option Elab.async false

@[expose] public section

/-- Limb `c` of a scalar, a word. -/
def lm (v : E) (c : Nat) : BitVec 64 := match c with
  | 0 => lw0 v | 1 => lw1 v | _ => lw2 v

end

public section

/-! ## Limbs -/

theorem lm_limb (v : E) (c : Fin 3) : lm v c.val = (v.limb c).lane.toBitVec := by
  match c with
  | 0 => rfl | 1 => rfl | 2 => rfl

theorem lm_add (a b : E) (c : Nat) : lm (a + b) c = lm a c ^^^ lm b c := by
  match c with
  | 0 => exact k_add _ _ | 1 => exact k_add _ _ | _ + 2 => exact k_add _ _

theorem lm_zero (c : Nat) : lm 0 c = 0#64 := by
  match c with
  | 0 => rfl | 1 => rfl | _ + 2 => rfl

theorem lm_one (c : Nat) : lm 1 c = if c = 0 then 1#64 else 0#64 := by
  match c with
  | 0 => rfl | 1 => rfl | _ + 2 => rfl

theorem rp_zero (a : BitVec 64) : rp a 0#64 = 0#64 := by
  have := k_mul (K.ofLane (UInt64.ofBitVec a)) 0
  rw [mul_zero] at this
  exact this.symm

/-- **The product by a word of `K`** is limb by limb. -/
theorem lm_mulK (a : E) (k : K) (c : Nat) : lm (a * ofK k) c = rp (lm a c) k.lane.toBitVec := by
  have h0 : lw0 (ofK k) = k.lane.toBitVec := rfl
  have h1 : lw1 (ofK k) = 0#64 := rfl
  have h2 : lw2 (ofK k) = 0#64 := rfl
  have e : ∀ (x y u v : K), (x * y + (u * 0 + v * 0)).lane.toBitVec = rp x.lane.toBitVec y.lane.toBitVec := fun x y u v ↦ by
    rw [mul_zero, mul_zero, add_zero, add_zero, k_mul]
  match c with
  | 0 => exact e a.c0 k a.c1 a.c2
  | 1 =>
    show (a.c0 * 0 + a.c1 * k + (a.c1 * 0 + a.c2 * 0) + a.c2 * 0).lane.toBitVec = _
    rw [mul_zero, mul_zero, mul_zero, add_zero, add_zero, zero_add, add_zero, k_mul]
    rfl
  | _ + 2 =>
    show (a.c0 * 0 + a.c1 * 0 + a.c2 * k + a.c2 * 0).lane.toBitVec = _
    rw [mul_zero, mul_zero, mul_zero, add_zero, add_zero, zero_add, k_mul]
    rfl

/-! ## Bytes -/

/-- **A scalar's bytes from its limbs' words.** -/
theorem bytes_of_lm {d : DataMem} {a : BitVec 64} {v : E} (hnw : NoWrap a 24)
    (h : ∀ c < 3, ∀ t < 8, d.get? (a + BitVec.ofNat 64 (8 * c) + BitVec.ofNat 64 t) = some (byteOf (lm v c) t)) :
    BytesAt d a v.toBytes := by
  have := (esAt_of_limbs (x := v) hnw fun j ↦ by
    have := usizeAt_of_bytes (h j.val j.isLt)
    rw [lm_limb] at this
    exact this).2
  rwa [flatMap_one] at this

/-- **A limb's word from a scalar's bytes.** -/
theorem lm_of_bytes {d : DataMem} {a : BitVec 64} {v : E} (hnw : NoWrap a 24) (h : BytesAt d a v.toBytes) {c : Nat} (hc : c < 3)
    {t : Nat} (ht : t < 8) : d.get? (a + BitVec.ofNat 64 (8 * c) + BitVec.ofNat 64 t) = some (byteOf (lm v c) t) := by
  have := bytes_of_usizeAt (esAt_limb (x := v) ⟨by simpa using hnw, by rwa [flatMap_one]⟩ ⟨c, hc⟩) t ht
  rw [this]
  congr 2
  rw [show lm v c = _ from lm_limb v ⟨c, hc⟩]
  exact BitVec.eq_of_toNat_eq (by simp)

section
variable [Kraken.Labels] {env : Env}

/-- **A load** of a word that memory holds. -/
theorem load_bytes {r o : Nat} {b x : BitVec 64} {n : Nat} (hb : env.regions[r]? = some (b, n))
    (h : ∀ t < 8, env.mem0.get? (b + BitVec.ofNat 64 (o + t)) = some (byteOf x t)) : (Sym.load r o 8).eval env = x := by
  refine ProverAsm.Bus.X64.LayoutTables.load_of_bytes (env := env) fun i hi ↦ ?_
  rw [Env.base_eq hb, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact h i hi

theorem load_nat {r o : Nat} {b : BitVec 64} {n v : Nat} (hb : env.regions[r]? = some (b, n))
    (h : UsizeAt env.mem0 (b + BitVec.ofNat 64 o) v) : (Sym.load r o 8).eval env = BitVec.ofNat 64 v :=
  load_bytes hb fun t ht ↦ by rw [BitVec.ofNat_add, ← BitVec.add_assoc]; exact bytes_of_usizeAt h t ht

theorem load_lm {r o : Nat} {b : BitVec 64} {n : Nat} {v : E} (hb : env.regions[r]? = some (b, n)) {o' c : Nat} (ho : o = o' + 8 * c)
    (hc : c < 3) (hnw : NoWrap (b + BitVec.ofNat 64 o') 24) (h : BytesAt env.mem0 (b + BitVec.ofNat 64 o') v.toBytes) :
    (Sym.load r o 8).eval env = lm v c :=
  load_bytes hb fun t ht ↦ by
    subst ho
    have := lm_of_bytes hnw h hc ht
    rwa [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add, ← Nat.add_assoc] at this

omit [Kraken.Labels] in
/-- A word that a leaf wrote whole. -/
theorem wordIn_find {S : SState} {r o : Nat} {w : Sym} (h : wordIn S r o = some w) :
    ∀ t < 8, findWrite r (o + t) S.mem = some (w, t) := by
  unfold wordIn at h
  split at h
  · split at h
    · rename_i hall
      cases h
      intro t ht
      exact beq_iff_eq.mp (List.all_eq_true.mp hall t (List.mem_range.mpr ht))
    · cases h
  · cases h

/-- **A slot's bytes** from the three words that the leaf wrote there. -/
theorem slot_leaf {S : SState} {d : MachineData} (hm : Match env S d) {r : Nat} {b : BitVec 64} {n o : Nat}
    (hb : env.regions[r]? = some (b, n)) (ho : o + 24 ≤ n) (hnw : NoWrap b n) {v : E}
    (hw : ∀ c < 3, ∃ w, wordIn S r (o + 8 * c) = some w ∧ w.eval env = lm v c) :
    BytesAt d.dmem (b + BitVec.ofNat 64 o) v.toBytes := by
  unfold NoWrap at hnw
  refine bytes_of_lm (by unfold NoWrap; rw [toNat_add_ofNat _ _ (by omega)]; omega) fun c hc t ht ↦ ?_
  obtain ⟨w, h1, h2⟩ := hw c hc
  have := bytes_at (w := 8) hm hb (off := o + 8 * c) (by omega) (wordIn_find h1) t ht
  rw [h2, BitVec.ofNat_add, ← BitVec.add_assoc] at this
  exact this

end

/-! ## Operations on words -/

section
theorem add64 (a b : BitVec 64) : BinOp.apply .add .W64 a b = a + b := by simp [BinOp.apply, low]
theorem sub64 (a b : BitVec 64) : BinOp.apply .sub .W64 a b = a - b := by simp [BinOp.apply, low]
theorem mul64' (a b : BitVec 64) : BinOp.apply .mul .W64 a b = a * b := by simp [BinOp.apply, low]
theorem and64 (a : BitVec 64) : BinOp.apply .and .W64 a a = a := by simp [BinOp.apply, low]
theorem eq64 (a b : BitVec 64) : CmpOp.apply .eq .W64 a b = decide (a.toNat = b.toNat) := by
  simp only [CmpOp.apply, low_W64]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, BitVec.toNat_inj]
theorem ult64 (a b : BitVec 64) : CmpOp.apply .ult .W64 a b = decide (a.toNat < b.toNat) := by
  simp [CmpOp.apply, low, BitVec.ult]

theorem nat64 {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem x24_eval [Kraken.Labels] {env : Env} {v : Sym} {n : Nat} (h : v.eval env = BitVec.ofNat 64 n) :
    (x24 v).eval env = BitVec.ofNat 64 (24 * n) := by
  show BinOp.apply .add .W64 (BinOp.apply .mul .W64 (v.eval env) (BitVec.ofNat 64 8))
    (BinOp.apply .mul .W64 (BinOp.apply .mul .W64 (v.eval env) (BitVec.ofNat 64 8)) (BitVec.ofNat 64 2)) = _
  rw [h]
  simp only [add64, mul64']
  rw [← BitVec.ofNat_mul, ← BitVec.ofNat_mul, ← BitVec.ofNat_add]
  congr 1
  omega
end

/-! ## Regions -/

section
variable [Kraken.Labels] {env : Env}

omit [Kraken.Labels] in
/-- A cut's regions after the common ones. -/
theorem reg_ge {B : Cut2} {g : Nat → BitVec 64} {r : Nat} (hr : 8 ≤ r) {b : BitVec 64} {n : Nat}
    (h : (B.regions g)[r]? = some (b, n)) : ∃ q, (B.rs.drop 8)[r - 8]? = some q ∧ b = g q.1 ∧ n = q.2 := by
  rw [Cut.regions_get] at h
  obtain ⟨q, hq, e⟩ := Option.map_eq_some_iff.mp h
  cases e
  exact ⟨q, by rw [List.getElem?_drop, show 8 + (r - 8) = r by omega]; exact hq, rfl, rfl⟩

omit [Kraken.Labels] in
theorem lim_in {r : Nat} {b : BitVec 64} {n : Nat} (hb : env.regions[r]? = some (b, n)) (hnw : NoWrap b n) {a : BitVec 64}
    (h : InLim env [(r, 0, n)] a) : InRange b n a := by
  obtain ⟨q, hq, b', n', hr, h1, h2⟩ := h
  rw [List.mem_singleton] at hq
  subst hq
  rw [hb] at hr
  cases hr
  exact (Sym.inRange_iff hnw).mpr (by simp only at h1 h2; omega)

/-- **`len` bytes of the output** from byte `o`. -/
theorem inK_out {x : Ctx} (hx : Ok x) {o len : Nat} (h : o + len ≤ 24 * x.N) (hl : 0 < len) : InK x .out (x.op + BitVec.ofNat 64 o) len := by
  have hnw : NoWrap x.op (24 * x.N) := hx.slots.1
  have h1 := hnw
  unfold NoWrap at h1
  have e : (x.op + BitVec.ofNat 64 o).toNat = x.op.toNat + o := toNat_add_ofNat _ _ (by omega)
  refine ⟨by unfold NoWrap; omega, fun i hi ↦ (Sym.inRange_iff hnw).mpr ?_⟩
  rw [toNat_add_ofNat _ _ (by omega)]
  omega

theorem out_of_range {x : Ctx} {b : BitVec 64} {len : Nat} (h : InK x .out b len) {a : BitVec 64} (ha : InRange b len a) :
    x.OutB a := by
  have h1 := (Sym.inRange_iff h.1).mp ha
  obtain ⟨i, hi, rfl⟩ := addr_of_range (b := b) (a := a) (n := len) (by omega) (by omega)
  exact h.2 i hi

end

/-! ## The slots -/

/-- **The output after a step that writes slot `j`.** -/
theorem slots_set {d d' : DataMem} {a : BitVec 64} {X : Array (Option E)} {j : Nat} {v : E} {W : BitVec 64 → Prop}
    (h : SlotsAt d a X) (hk : Kept d d') (hj : j < X.size) (hs : SameOutside d d' W)
    (hW : ∀ q, W q → InRange a (24 * X.size) q → InRange (off a (24 * j)) 24 q) (hv : BytesAt d' (off a (24 * j)) v.toBytes) :
    SlotsAt d' a (X.set! j (some v)) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hsz : (X.set! j (some v)).size = X.size := Array.size_setIfInBounds
  refine ⟨by rw [hsz]; exact h1, by rw [hsz]; exact fun i hi ↦ hk _ (h2 i hi), fun i hi u hu t ht ↦ ?_⟩
  rw [hsz] at hi
  have hl : u.toBytes.length = 24 := E_toBytes_length u
  simp only [Array.set!_eq_setIfInBounds, Array.getElem_setIfInBounds hi] at hu
  by_cases hij : j = i
  · subst hij
    rw [ite_eq_left rfl, Option.some.injEq] at hu
    subst hu
    exact hv t ht
  · rw [ite_eq_right hij] at hu
    have hnw := h1
    unfold NoWrap at hnw
    have ea : (off a (24 * i) + BitVec.ofNat 64 t).toNat = a.toNat + 24 * i + t := by
      unfold off
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega)]
      omega
    have eb : (off a (24 * j)).toNat = a.toNat + 24 * j := toNat_add_ofNat _ _ (by omega)
    rw [hs _ fun hw ↦ ?_]
    · exact h3 i hi u hu t ht
    · have := hW _ hw ((Sym.inRange_iff h1).mpr (by rw [ea]; omega))
      rw [Sym.inRange_iff (by rw [eb]; omega), ea, eb] at this
      omega

end

end ProverAsm.Bus.X64.LeafFill
