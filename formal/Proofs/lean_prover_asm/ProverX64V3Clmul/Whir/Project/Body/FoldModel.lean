module

public import ProverX64V3Clmul.Whir.Project.Body.FoldBits
public import ProverX64V3Clmul.Whir.Project.Body.PatAt
public import ProverAsm.Model.Whir.StackOpen.Bits

/-!
# The closure of `Terms::project`: what a block's fold computes

- `fS`: row `r` of a block's fold over its first `8 J` columns; `fS_last`: the model's `rowFold`.
- `byte_bit`: a bit of a word's byte. `shuf_bit`: a bit of a byte shuffle. `tt_bit`: a bit of the transpose. `ent_bit`: a bit of an entry of the nibble tables.
- `fS_step`: eight more columns, by their two nibbles.
-/

namespace ProverX64V3Clmul.Whir.Project.Body

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters LeanVM.Prover ProverAsm.Runtime ProverX64V3Clmul.Whir.Project.Walk ProverX64V3Clmul.Whir.Kernels
open ProverX64V3Clmul.Whir.ChunkWalk
open ProverAsm.Witness.X64 (bitsOf mk mk_at)
open ProverAsm.Contract.Whir (nibbleTables)
open ProverAsm.Model.Whir.StackOpen (rowFold)
open ProverAsm.Field.Lanes (lane8_bit)

@[expose] public section

/-- **Row `r` of a fold** over the first `8 J` columns. -/
def fS (eL : Array E) (B : Array K) (J r : Nat) : E := ∑ x ∈ Finset.range (8 * J), if (B.getD x 0).lane.toNat.testBit r then eL.getD x 0 else 0

/-- The nibble `hf` of column `j`'s byte of row `r`, as a number: the bits of four words. -/
structure Nib (B : Array K) (j hf r n : Nat) : Prop where
  lt : n < 16
  bit : ∀ t < 4, n.testBit t = (B.getD (8 * j + 4 * hf + t) 0).lane.toNat.testBit r

/-- Byte `u` holds column `j` of row `r`. -/
def ColB (B : Array K) (j r : Nat) (u : UInt8) : Prop := ∀ q < 8, u.toNat.testBit q = (B.getD (8 * j + q) 0).lane.toNat.testBit r

end

public section

theorem fS_last (eL : Array E) {B : Array K} (hB : B.size = 1024) {r : Nat} (hr : r < 64) : (rowFold eL B).getD r 0 = fS eL B 128 r := by
  unfold rowFold fS
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
  simp only [ProverAsm.Model.Whir.StackOpen.rows, hr, dite_true, Option.getD_some, hB]
  exact ProverAsm.Model.Whir.StackOpen.sumRange_eq_sum _ _

theorem fS_zero (eL : Array E) (B : Array K) (r : Nat) : fS eL B 0 r = 0 := by simp [fS]

/-- Eight more columns. -/
theorem fS_step (eL : Array E) (B : Array K) (J r : Nat) {n0 n1 : Nat} (h0 : Nib B J 0 r n0) (h1 : Nib B J 1 r n1) :
    fS eL B (J + 1) r = fS eL B J r + (∑ t ∈ Finset.range 4, if n0.testBit t then eL.getD (8 * J + 4 * 0 + t) 0 else 0) + ∑ t ∈ Finset.range 4, if n1.testBit t then eL.getD (8 * J + 4 * 1 + t) 0 else 0 := by
  unfold fS
  rw [show 8 * (J + 1) = 8 * J + 4 + 4 by omega, Finset.sum_range_add, Finset.sum_range_add]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [h0.bit t (Finset.mem_range.mp ht)]; simp only [Nat.mul_zero, Nat.add_zero]
  · refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [h1.bit t (Finset.mem_range.mp ht)]

/-! ## Bits -/

theorem byte_bit (v : BitVec 64) {i e : Nat} (he : e < 8) : (NativeRustcX64.Sym.byteOf v i).toNat.testBit e = v.getLsbD (8 * i + e) := by
  rw [NativeRustcX64.Sym.byteOf, UInt8.toNat_ofNat', Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, decide_eq_true he, Bool.true_and, BitVec.testBit_toNat, Nat.add_comm]

/-- A word by the bits of its bytes. -/
theorem word_of_bits {v w : BitVec 64} (h : ∀ i < 8, ∀ e < 8, v.getLsbD (8 * i + e) = w.getLsbD (8 * i + e)) : v = w :=
  BitVec.eq_of_getLsbD_eq fun i hi ↦ by
    have := h (i / 8) (by omega) (i % 8) (by omega)
    rwa [Nat.div_add_mod] at this

section
variable [Kraken.Labels] {env : Env}

/-- **A bit of a byte shuffle** of 256 bits, its index below `16`. -/
theorem shuf_bit {tl lm : List Sym} {w c e n : Nat} (hw : w < 4) (hc : c < 8) (he : e < 8) (hn : n < 16)
    (hm : ∀ i < 8, ((vlaneAt lm w).eval env).getLsbD (8 * c + i) = n.testBit i) :
    ((shufLaneSym tl lm w).eval env).getLsbD (8 * c + e) = ((vlaneAt tl (2 * (w / 2) + n / 8)).eval env).getLsbD (8 * (n % 8) + e) := by
  let T : BitVec 256 := BitVec.ofLanes .W256 .W64 (fun i ↦ (vlaneAt tl i.val).eval env) (by decide)
  let M : BitVec 256 := BitVec.ofLanes .W256 .W64 (fun i ↦ (vlaneAt lm i.val).eval env) (by decide)
  have hT : ∀ j < 4, lane64 T j = (vlaneAt tl j).eval env := fun j hj ↦ lane64_ofLanes .W256 _ (by decide) (j := j) (by simp only [AvxWidth.bits]; omega)
  have hM : ∀ j < 4, lane64 M j = (vlaneAt lm j).eval env := fun j hj ↦ lane64_ofLanes .W256 _ (by decide) (j := j) (by simp only [AvxWidth.bits]; omega)
  have h := vecOk_shuffleBytesSym (w := .W256) (env := env) (la := tl) (lm := lm) (x := T) (m := M) (fun j hj ↦ hT j (by simp only [AvxWidth.bits] at hj; omega))
    (fun j hj ↦ hM j (by simp only [AvxWidth.bits] at hj; omega)) w (by simp only [AvxWidth.bits]; omega)
  have hlj : vlaneAt (mkLanes (vlanes .W256) (shufLaneSym tl lm)) w = shufLaneSym tl lm w := by simp [vlaneAt, mkLanes, vlanes, hw]
  rw [hlj] at h
  rw [← h, getLsbD_lane64, decide_eq_true (by omega : 8 * c + e < 64), Bool.true_and, ← lane8_bit he]
  have hl : (T.shuffleBytes M).lane 8 (8 * w + c) = if (M.lane 8 (8 * w + c)).msb then 0#8 else T.lane 8 (16 * ((8 * w + c) / 16) + (M.lane 8 (8 * w + c)).toNat % 16) := by
    rw [BitVec.shuffleBytes, lane_ofLanes .W256 .W8 _ _ _ (by simp only [LaneWidth.bits, AvxWidth.bits]; omega)]
  have hmb : M.lane 8 (8 * w + c) = BitVec.ofNat 8 n := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have h1 := hm i hi
    rw [← hM w hw, getLsbD_lane64, decide_eq_true (by omega : 8 * c + i < 64), Bool.true_and] at h1
    rw [lane8_bit hi, h1, BitVec.getLsbD_ofNat, decide_eq_true hi, Bool.true_and]
  have hnn : (BitVec.ofNat 8 n).toNat = n := by rw [BitVec.toNat_ofNat]; omega
  have hms : (BitVec.ofNat 8 n).msb = false := by rw [BitVec.msb_eq_decide, hnn]; exact decide_eq_false (by omega)
  rw [hl, hmb, hms, ite_eq_right (by simp), hnn, Nat.mod_eq_of_lt hn, show 16 * ((8 * w + c) / 16) + n = 8 * (2 * (w / 2) + n / 8) + n % 8 by omega, lane8_bit he,
    ← hT _ (by omega), getLsbD_lane64, decide_eq_true (by omega : 8 * (n % 8) + e < 64), Bool.true_and]

theorem bits_get {s : Sym} {f : Nat → Sym × Nat} (h : (bitsOf s == mk fun p ↦ [f p]) = true) {p : Nat} (hp : p < 64) : (s.eval env).getLsbD p = ((f p).1.eval env).getLsbD (f p).2 :=
  ProverAsm.Witness.X64.getLsbD_of_bitIs env hp (by rw [ProverAsm.Witness.X64.bitIs, eq_of_beq h, mk_at _ hp]; exact beq_self_eq_true _)

theorem dsw_eval (n m : Nat) {a a' : Sym} {env' : Env} (h : a.eval env = a'.eval env') : (dsw n m a).eval env = (dsw n m a').eval env' := by
  simp only [dsw, dsw.dm, xo, Sym.eval, h]

/-- **A bit of the transpose** of `8` by `8` bits. -/
theorem tt_bit (a : Sym) {p : Nat} (hp : p < 64) : ((tt a).eval env).getLsbD p = (a.eval env).getLsbD (8 * (p % 8) + p / 8) := by
  let env' : Env := { env with vars := fun _ ↦ a.eval env }
  have e : (tt a).eval env = (tt (.var 0)).eval env' := by
    unfold tt; exact dsw_eval _ _ (dsw_eval _ _ (dsw_eval _ _ rfl))
  rw [e, bits_get tt_bits hp]; rfl

theorem pk_bit (f : Nat → Sym) {r : Nat} (hr : r < 8) (b : Bool) {p : Nat} (hp : p < 64) : ((pk f r b).eval env).getLsbD p = ((f (p / 8)).eval env).getLsbD (8 * r + p % 8) := by
  let env' : Env := { env with vars := fun q ↦ (f q).eval env }
  have e : (pk f r b).eval env = (pk .var r b).eval env' := by cases b <;> rfl
  rw [e, bits_get (pk_bits r hr b) hp]; rfl

end

/-! ## The nibble tables -/

theorem foldl_byte (c : Nat → Bool) (f : Nat → E) (o : Nat) (ho : o < 24) : ∀ k, (List.range k).foldl (fun acc t ↦ if c t then acc ^^^ ProverAsm.Contract.Whir.byteOf (f t) o else acc) 0 =
    ProverAsm.Contract.Whir.byteOf (∑ t ∈ Finset.range k, if c t then f t else 0) o
  | 0 => by
    rw [Finset.sum_range_zero, ProverAsm.Contract.Whir.byteOf, byte_toBytes _ ho, limb_zero]
    simp [NativeRustcX64.Sym.byteOf]
  | k + 1 => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, foldl_byte c f o ho k, Finset.sum_range_succ]
    by_cases h : c k
    · rw [ite_eq_left h, ite_eq_left h]
      simp only [ProverAsm.Contract.Whir.byteOf, byte_toBytes _ ho, limb_add]
      apply UInt8.toNat_inj.mp
      apply Nat.eq_of_testBit_eq
      intro i
      rw [UInt8.toNat_xor, Nat.testBit_xor]
      by_cases hi : i < 8
      · rw [byte_bit _ hi, byte_bit _ hi, byte_bit _ hi, BitVec.getLsbD_xor]
      · have hz : ∀ u : UInt8, u.toNat.testBit i = false := fun u ↦ Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le u.toNat_lt (Nat.pow_le_pow_right (by decide) (by omega : 8 ≤ i)))
        simp [hz]
    · rw [ite_eq_right h, ite_eq_right h, add_zero]

theorem tab_length (w : Array E) : (nibbleTables w).length = 1536 * (w.size / 8) := by simp [nibbleTables, List.length_flatMap, Nat.mul_comm]

/-- **An entry of the nibble tables.** -/
theorem tab_get (w : Array E) {j o hf n : Nat} (hj : j < w.size / 8) (ho : o < 24) (hh : hf < 2) (hn : n < 32) : (nibbleTables w).getD (1536 * j + (64 * o + (32 * hf + n))) 0 =
    ProverAsm.Contract.Whir.byteOf (∑ t ∈ Finset.range 4, if (n % 16).testBit t then w.getD (8 * j + 4 * hf + t) 0 else 0) o := by
  unfold nibbleTables
  rw [flat_get _ 1536 (fun _ ↦ by simp [List.length_flatMap]) _ j hj _ (by omega), flat_get _ 64 (fun _ ↦ by simp [List.length_flatMap]) _ o ho _ (by omega),
    flat_get _ 32 (fun _ ↦ by simp) _ hf hh _ hn, List.getD_eq_getElem _ _ (by simpa using hn), List.getElem_map, List.getElem_range]
  exact foldl_byte (fun t ↦ (n % 16).testBit t) (fun t ↦ w.getD (8 * j + 4 * hf + t) 0) o ho 4

end

end ProverX64V3Clmul.Whir.Project.Body
