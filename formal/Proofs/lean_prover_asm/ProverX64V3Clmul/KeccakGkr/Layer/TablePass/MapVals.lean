module

public import ProverX64V3Clmul.KeccakGkr.Layer.TablePass.MapWalks
import ProverAsm.Heavy

/-!
# The byte maps' lookups, as numbers (x86-64)

`eb env ls n` is byte `n` of the lanes `ls`. `eb_xor`, `eb_shuf`: a byte of a sum and of a lookup by any mask. **`acc_byte`**: after an input byte, byte `n` of sum `r` has the
product `nibbleProduct` of its tables by the input byte `n` added.
-/

namespace ProverX64V3Clmul.KeccakGkr.Layer.TablePass

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Model.KeccakGkr.Power (nibbleProduct)
open ProverX64V3Clmul.KeccakGkr.SlotSlices (bnf bnf_sound xval bitVal)

@[expose] public section

/-- Byte `n` of a lane. -/
def lb (x : BitVec 64) (n : Nat) : Nat := x.toNat / 2 ^ (8 * n) % 256

/-- Byte `n` of the lanes `ls`. -/
def eb [Kraken.Labels] (env : Env) (ls : List Sym) (n : Nat) : Nat := lb ((vlaneAt ls (n / 8)).eval env) (n % 8)

/-- Byte `n` of a vector register. -/
def vb (m : MachineData) (r : RegMm) (n : Nat) : Nat := lb (lane64 (m.zmms.get512 r) (n / 8)) (n % 8)

end

public section

theorem lb_lt (x : BitVec 64) (n : Nat) : lb x n < 256 := Nat.mod_lt _ (Nat.succ_pos _)

theorem lb_bit (x : BitVec 64) (n : Nat) {b : Nat} (hb : b < 8) : (lb x n).testBit b = x.getLsbD (8 * n + b) := by
  unfold lb
  rw [show (256 : Nat) = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, BitVec.testBit_toNat]
  simp [hb, Nat.add_comm]

theorem lb_xor (x y : BitVec 64) (n : Nat) : lb (x ^^^ y) n = lb x n ^^^ lb y n := by
  refine Nat.eq_of_testBit_eq fun b ↦ ?_
  rw [Nat.testBit_xor]
  by_cases hb : b < 8
  · rw [lb_bit _ _ hb, lb_bit _ _ hb, lb_bit _ _ hb, BitVec.getLsbD_xor]
  · have h : ∀ z : BitVec 64, (lb z n).testBit b = false := fun z ↦
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (lb_lt z n) (Nat.pow_le_pow_right (Nat.succ_pos 1) (by omega : 8 ≤ b)))
    rw [h, h, h]; rfl

theorem lb_eq_lane (x : BitVec 64) (n : Nat) : lb x n = (x.lane 8 n).toNat := by
  simp [lb, BitVec.lane, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]

section
variable [Kraken.Labels] {env : Env}

/-- A list of lanes is the lanes of a vector. -/
theorem vec_of (ls : List Sym) : ∃ x : BitVec AvxWidth.W256.bits, VecOk env ls x :=
  ⟨BitVec.ofLanes .W256 .W64 (fun i ↦ (vlaneAt ls i.val).eval env) (by decide), fun j hj ↦ by
    have hj : 64 * j < 256 := hj
    exact lane64_ofLanes .W256 _ (by decide) (show j < 256 / 64 by omega)⟩

/-- A byte of the lanes is the vector's. -/
theorem eb_lane {ls : List Sym} {x : BitVec AvxWidth.W256.bits} (h : VecOk env ls x) {n : Nat} (hn : n < 32) : eb env ls n = (x.lane 8 n).toNat := by
  have e : (vlaneAt ls (n / 8)).eval env = lane64 x (n / 8) := (h (n / 8) (by show 64 * (n / 8) < 256; omega)).symm
  unfold eb
  rw [e, lb_eq_lane, lane64_eq_lane, show x.lane 64 (n / 8) = x.lane (8 * 8) (n / 8) from rfl]
  rw [lane_lane x 8 8 (n / 8) (n % 8) (Nat.mod_lt _ (by decide)), show 8 * (n / 8) + n % 8 = n by omega]

theorem eb_xor (a b : List Sym) {n : Nat} (hn : n < 32) : eb env (zipL 4 (mkBin .xor .W64) a b) n = eb env a n ^^^ eb env b n := by
  unfold eb zipL
  rw [vlaneAt_mkLanes, ite_eq_left (by omega), eval_mkBin, ← lb_xor]
  simp only [BinOp.apply, low_W64, ext_W64]

/-- **A lookup by any mask**: byte `n` is the table's byte that the mask's byte `n`, below 128, picks in the half. -/
theorem eb_shuf (a s : List Sym) {n : Nat} (hn : n < 32) (hs : eb env s n < 128) :
    eb env (mkLanes 4 (shufLaneSym a s)) n = eb env a (16 * (n / 16) + eb env s n % 16) := by
  obtain ⟨x, hx⟩ := vec_of (env := env) a
  obtain ⟨y, hy⟩ := vec_of (env := env) s
  have hxy : VecOk env (mkLanes 4 (shufLaneSym a s)) (x.shuffleBytes y) := vecOk_shuffleBytesSym hx hy
  rw [eb_lane hxy hn, eb_lane hx (by omega)]
  rw [eb_lane hy hn] at hs ⊢
  have hl : (x.shuffleBytes y).lane 8 n = if (y.lane 8 n).msb then 0#8 else x.lane 8 (16 * (n / 16) + (y.lane 8 n).toNat % 16) := by
    rw [BitVec.shuffleBytes, lane_ofLanes .W256 .W8 _ _ n (by simp only [LaneWidth.bits, AvxWidth.bits]; omega)]
  rw [hl, BitVec.msb_eq_decide, ite_eq_right (by simp; omega)]

/-- The nibbles of an input byte. -/
theorem eb_nib {n : Nat} (hn : n < 32) : eb env loL n = lb (env.load 1 (8 * (n / 8)) 8) (n % 8) % 16 ∧ eb env hiL n = lb (env.load 1 (8 * (n / 8)) 8) (n % 8) / 16 := by
  have key : ∀ b < 8, (eb env loL n).testBit b = (if b < 4 then (env.load 1 (8 * (n / 8)) 8).getLsbD (8 * (n % 8) + b) else false) ∧
      (eb env hiL n).testBit b = (if b < 4 then (env.load 1 (8 * (n / 8)) 8).getLsbD (8 * (n % 8) + b + 4) else false) := fun b hb ↦ by
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 (List.all_eq_true.1 (List.all_eq_true.1 nib_bits (n / 8) (List.mem_range.2 (by omega))) (8 * (n % 8) + b)
      (List.mem_range.2 (by omega)))
    have h1 := beq_iff_eq.1 h1
    have h2 := beq_iff_eq.1 h2
    have hm : (8 * (n % 8) + b) % 8 = b := by omega
    rw [hm] at h1 h2
    unfold eb
    rw [lb_bit _ _ hb, lb_bit _ _ hb, bnf_sound _ _ _ (by omega) h1, bnf_sound _ _ _ (by omega) h2]
    constructor <;> split <;> simp [xval, bitVal, Sym.eval]
  have hi : ∀ z b, z < 256 → ¬ b < 8 → z.testBit b = false := fun z b hz hb ↦
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hz (Nat.pow_le_pow_right (Nat.succ_pos 1) (by omega : 8 ≤ b)))
  have l1 := lb_lt (env.load 1 (8 * (n / 8)) 8) (n % 8)
  constructor <;> refine Nat.eq_of_testBit_eq fun b ↦ ?_
  · rw [show (16 : Nat) = 2 ^ 4 from rfl, Nat.testBit_mod_two_pow]
    by_cases hb : b < 8
    · rw [(key b hb).1, lb_bit _ _ hb]; split <;> simp [*]
    · rw [hi _ _ l1 hb, Bool.and_false]; exact hi _ _ (lb_lt _ _) hb
  · rw [show (16 : Nat) = 2 ^ 4 from rfl, Nat.testBit_div_two_pow]
    by_cases hb : b < 8
    · rw [(key b hb).2]
      split
      · rw [lb_bit _ _ (by omega)]; congr 1
      · exact (hi _ _ l1 (by omega)).symm
    · rw [hi _ (b + 4) l1 (by omega)]; exact hi _ _ (lb_lt _ _) hb

omit [Kraken.Labels] in
/-- A byte of a load is memory's. -/
theorem lb_load {r o k : Nat} (hk : k < 8) {a : BitVec 64} (ha : env.base r = a) {v : Nat} (hv : v < 256)
    (h : env.mem0.get? (a + BitVec.ofNat 64 (o + k)) = some (UInt8.ofNat v)) : lb (env.load r o 8) k = v := by
  have e := congrArg UInt8.toNat (byteOf_load (env := env) (r := r) (off := o) (n := 8) (t := k) hk (by decide))
  rw [ha, h, Option.getD_some, Sym.byteOf, UInt8.toNat_ofNat', UInt8.toNat_ofNat'] at e
  rw [show (2 : Nat) ^ 8 = 256 from rfl, Nat.mod_eq_of_lt hv] at e
  exact e

/-- **Sum `r` after an input byte**, whose byte `n` is `y`, with the tables `T` of output byte `r`. -/
theorem acc_byte {r n y : Nat} (hn : n < 32) {a1 a2 : BitVec 64} (h1 : env.base 1 = a1) (h2 : env.base 2 = a2) {T : ℕ → ℕ} (hT : ∀ i < 32, T i < 256)
    (hy : y < 256) (hY : env.mem0.get? (a1 + BitVec.ofNat 64 n) = some (UInt8.ofNat y))
    (hM : ∀ i < 32, env.mem0.get? (a2 + BitVec.ofNat 64 (32 * r + i)) = some (UInt8.ofNat (T i))) :
    eb env (accL r) n = lb (lane64 (env.zmms (accReg r)) (n / 8)) (n % 8) ^^^ nibbleProduct T y := by
  have hy' : lb (env.load 1 (8 * (n / 8)) 8) (n % 8) = y := lb_load (by omega) h1 hy (by rwa [show 8 * (n / 8) + n % 8 = n by omega])
  obtain ⟨e1, e2⟩ := eb_nib (env := env) hn
  rw [hy'] at e1 e2
  have tab : ∀ o i, i < 16 → (o = 32 * r ∨ o = 32 * r + 16) → eb env (tabL o) (16 * (n / 16) + i) = T (o - 32 * r + i) := fun o i hi ho ↦ by
    unfold eb tabL
    rw [vlaneAt_mkLanes, ite_eq_left (by omega)]
    refine lb_load (by omega) h2 (hT _ (by omega)) ?_
    rw [show o + 8 * ((16 * (n / 16) + i) / 8 % 2) + (16 * (n / 16) + i) % 8 = 32 * r + (o - 32 * r + i) by omega]
    exact hM _ (by omega)
  unfold accL
  rw [eb_xor _ _ hn, eb_xor _ _ hn, eb_shuf _ _ hn (by rw [e2]; omega), eb_shuf _ _ hn (by rw [e1]; omega), e1, e2, tab _ _ (Nat.mod_lt _ (by decide)) (.inr rfl),
    tab _ _ (Nat.mod_lt _ (by decide)) (.inl rfl)]
  have e3 : eb env (mkLanes 4 (.vreg (accReg r))) n = lb (lane64 (env.zmms (accReg r)) (n / 8)) (n % 8) := by
    unfold eb
    rw [vlaneAt_mkLanes, ite_eq_left (by omega)]; rfl
  rw [e3, nibbleProduct, show 32 * r + 16 - 32 * r + y / 16 % 16 = 16 + y / 16 % 16 by omega, show 32 * r - 32 * r + y % 16 % 16 = y % 16 by omega]
  rw [Nat.xor_comm (T (16 + y / 16 % 16)), Nat.xor_assoc, Nat.xor_comm _ (T (16 + y / 16 % 16)), ← Nat.xor_assoc, Nat.xor_comm]

end

end

end ProverX64V3Clmul.KeccakGkr.Layer.TablePass
