module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound.Net

/-!
# The bits of the nibbles' net (x86-64)

`netOk l x`: the bytes of `x` are the entries `8 l` to `8 l + 7` of `nibbleTable` for the matrix in RSI; `netOk_val`.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Model.KeccakGkr.Power
open ProverX64V3Clmul.KeccakGkr.SlotSlices (Bit bitVal xval addBits xval_addBits lit_bit)

@[expose] public section

/-- Bit `k` of entry `i` of the matrix's table. -/
def nibBit (i k : Nat) : List Bit := ((List.range 8).filter fun c ↦ ((i % 16) <<< (4 * (i / 16))).testBit c).map fun c ↦ (.reg .rsi, 8 * (7 - k) + c)

/-- **Lane `l` of the tables' entries.** -/
def netOk (l : Nat) (x : Sym) : Bool := (List.range 64).all fun i ↦ match bnx 64 x i with
  | some b => addBits b (nibBit (8 * l + i / 8) (i % 8)) == []
  | none => false

end

public section

section
variable [Kraken.Labels] {env : Env}

/-! ## The table's entries -/

theorem xor_filter (p q : Nat → Bool) (g : Nat → Bit) (hg : ∀ c, bitVal env (g c) = p c) : ∀ (l : List Nat) (a : Bool), l.foldl (fun acc c ↦ acc ^^ (p c && q c)) a = (a ^^ xval env ((l.filter q).map g))
  | [], a => by simp [xval]
  | c :: l, a => by
    rw [List.foldl_cons, xor_filter p q g hg l]
    cases h : q c
    · rw [List.filter_cons_of_neg (by simp [h])]; simp
    · rw [List.filter_cons_of_pos h, List.map_cons, xval, hg]; simp

theorem nibbleTable_bit {i k : Nat} (hk : k < 8) : (nibbleTable (env.regs .rsi).toNat i).testBit k = xval env (nibBit i k) := by
  unfold nibbleTable byteImage
  rw [tb_or, Nat.zero_testBit, Bool.false_or]
  have e : ((List.range 8).any fun k' ↦ ((if parity8 (((env.regs .rsi).toNat >>> (8 * (7 - k'))) % 256 &&& (i % 16) <<< (4 * (i / 16))) then 1 else 0) <<< k').testBit k) =
      parity8 (((env.regs .rsi).toNat >>> (8 * (7 - k))) % 256 &&& (i % 16) <<< (4 * (i / 16))) := by
    rw [Bool.eq_iff_iff, List.any_eq_true]
    constructor
    · rintro ⟨k', -, h⟩
      rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨h1, h2⟩ := h
      split at h2
      · rename_i h3
        obtain rfl : k = k' := by
          by_cases h : k - k' = 0
          · omega
          · rw [Nat.testBit_lt_two_pow (Nat.one_lt_two_pow h)] at h2; cases h2
        exact h3
      · rw [Nat.zero_testBit] at h2; cases h2
    · intro h
      exact ⟨k, List.mem_range.2 hk, by rw [ite_eq_left h]; simp⟩
  rw [e, parity8, nibBit]
  rw [← Bool.false_xor (xval env _), ← xor_filter (fun c ↦ (env.regs .rsi).toNat.testBit (8 * (7 - k) + c)) _ _ (fun c ↦ by simp [bitVal, Sym.eval, BitVec.testBit_toNat])]
  have key : ∀ (l : List Nat) (a : Bool), (∀ c ∈ l, c < 8) → l.foldl (fun acc c ↦ acc ^^ (((env.regs .rsi).toNat >>> (8 * (7 - k))) % 256 &&& (i % 16) <<< (4 * (i / 16))).testBit c) a =
      l.foldl (fun acc c ↦ acc ^^ ((env.regs .rsi).toNat.testBit (8 * (7 - k) + c) && ((i % 16) <<< (4 * (i / 16))).testBit c)) a := fun l ↦ by
    induction l with
    | nil => exact fun _ _ ↦ rfl
    | cons c l ih =>
      intro a hl
      rw [List.foldl_cons, List.foldl_cons, ih _ fun c h ↦ hl c (List.mem_cons_of_mem _ h), Nat.testBit_and, show 256 = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, decide_eq_true (hl c List.mem_cons_self), Bool.true_and]
  exact key _ _ fun c h ↦ List.mem_range.1 h

/-- **A lane of the net is eight entries of the table.** -/
theorem netOk_val {l : Nat} (_ : l < 4) {x : Sym} (h : netOk l x = true) {i : Nat} (hi : i < 64) : (x.eval env).getLsbD i = (nibbleTable (env.regs .rsi).toNat (8 * l + i / 8)).testBit (i % 8) := by
  have := List.all_eq_true.1 h i (List.mem_range.2 hi)
  split at this
  · rename_i b hb
    have e := xval_addBits (env := env) b (nibBit (8 * l + i / 8) (i % 8))
    rw [beq_iff_eq.1 this] at e
    rw [bnx_sound 64 x i b hi hb, nibbleTable_bit (Nat.mod_lt _ (by decide))]
    revert e
    simp only [xval]
    cases xval env b <;> cases xval env (nibBit (8 * l + i / 8) (i % 8)) <;> simp
  · cases this

end

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer.ToRound
