module

public import ProverX64V3Clmul.Shim.ProgramNew.Valid.Cuts

/-!
# `Program::new`'s check against `programNewE`

With every instruction encoded (`PValid0`), `programNewE prog` is the stacked bytecode exactly when
`bytecodeValid` accepts it (`programNewE_eq`); on the stacked bytecode `16 n` words long,
`bytecodeValid` is `n` a power of two at most `2^30` and each instruction valid as the machine
code checks it (`asmValid`, `bytecodeValid_eq`). Hence the check's outcomes: `programNewE_ok`,
`programNewE_err_n` (`n`'s test fails), `programNewE_err_pc` (an instruction fails).
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Valid

open ProverX64V3Clmul.Shim.ProgramNew
open ProverAsm.Model.Shim (encode encodeAll programNew stackBytecode bytecodeValid busBits badProgram
  instructionValid)
open ProverAsm.Model.Execute (Op)

@[expose] public section

theorem encodeAll_eq {prog : List Op} (h : ∀ op ∈ prog, (encode op).isSome) :
    encodeAll prog = pure (tuplesOf prog) := by
  induction prog with
  | nil => rfl
  | cons op ops ih =>
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp (h op List.mem_cons_self)
    have ih' := ih fun op' h' => h op' (List.mem_cons_of_mem _ h')
    unfold encodeAll at ih' ⊢
    rw [List.mapM_cons, ih']
    simp [ht, tuplesOf]

theorem programNewE_eq {prog : List Op} (h : ∀ op ∈ prog, (encode op).isSome) :
    programNewE prog =
      if bytecodeValid (stackedOf prog) then .ok (stackedOf prog) else .error badProgram := by
  unfold programNewE programNew
  rw [encodeAll_eq h]
  simp only [stackedOf, pure_bind]
  by_cases hv : bytecodeValid (stackBytecode (tuplesOf prog)) = true
  · simp only [hv, ↓reduceIte]; rfl
  · simp only [hv, ↓reduceIte, Bool.false_eq_true]; rfl

theorem foldl_set_size (ws : List (Nat × Nat)) (a : Array Nat) :
    (ws.foldl (fun a w ↦ a.setIfInBounds w.1 w.2) a).size = a.size := by
  induction ws generalizing a with
  | nil => rfl
  | cons w ws ih => rw [List.foldl_cons, ih, Array.size_setIfInBounds]

theorem stackedOf_size (prog : List Op) : (stackedOf prog).size = prog.length <<< busBits := by
  rw [stackedOf, stackBytecode, foldl_set_size, Array.size_replicate, tuplesOf, List.length_map]

theorem bytecodeValid_eq (prog : List Op) :
    bytecodeValid (stackedOf prog) = (decide prog.length.isPowerOfTwo &&
      decide (prog.length ≤ 2 ^ 30) &&
      (List.range prog.length).all fun pc ↦ asmValid (word prog · pc)) := by
  have hn : prog.length <<< busBits >>> busBits = prog.length := by
    rw [busBits, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.mul_div_cancel _ (by decide)]
  unfold bytecodeValid
  simp only [stackedOf_size, hn, beq_self_eq_true, Bool.and_true]
  congr 1
  exact List.all_congr rfl fun pc => by rw [instructionValid_eq]; rfl

variable {prog : List Op} (h : ∀ op ∈ prog, (encode op).isSome)
include h

theorem programNewE_ok (hp : prog.length.isPowerOfTwo) (h30 : prog.length ≤ 2 ^ 30)
    (hall : ∀ pc < prog.length, asmValid (word prog · pc)) :
    programNewE prog = .ok (stackedOf prog) := by
  have hv : bytecodeValid (stackedOf prog) = true := by
    rw [bytecodeValid_eq]
    simp only [hp, h30, decide_true, Bool.true_and, List.all_eq_true, List.mem_range]
    exact hall
  rw [programNewE_eq h, hv]
  rfl

theorem programNewE_err_n (hbad : ¬(prog.length.isPowerOfTwo ∧ prog.length ≤ 2 ^ 30)) :
    ∃ e, programNewE prog = .error e := by
  have hv : bytecodeValid (stackedOf prog) = false := by
    rw [bytecodeValid_eq]
    have : (decide prog.length.isPowerOfTwo && decide (prog.length ≤ 2 ^ 30)) = false := by
      rw [← Bool.decide_and]
      exact decide_eq_false hbad
    rw [this, Bool.false_and]
  exact ⟨_, by rw [programNewE_eq h, hv]; rfl⟩

theorem programNewE_err_pc {pc : Nat} (hpc : pc < prog.length)
    (hbad : asmValid (word prog · pc) = false) : ∃ e, programNewE prog = .error e := by
  have hv : bytecodeValid (stackedOf prog) = false := by
    rw [bytecodeValid_eq]
    have : ((List.range prog.length).all fun pc ↦ asmValid (word prog · pc)) = false := by
      rw [List.all_eq_false]
      exact ⟨pc, List.mem_range.mpr hpc, by rw [hbad]; decide⟩
    rw [this, Bool.and_false]
  exact ⟨_, by rw [programNewE_eq h, hv]; rfl⟩

omit h in
/-- Slots `k` to `15` zero: slot `k` zero and slots `k + 1` to `15`. -/
theorem zeroFrom_succ (v : Nat → Nat) {k : Nat} (hk : k < 16) :
    zeroFrom v k = (v k == 0 && zeroFrom v (k + 1)) := by
  unfold zeroFrom
  rw [Bool.eq_iff_iff]
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq,
    Bool.and_eq_true]
  constructor
  · intro hz
    refine ⟨(hz k hk).resolve_left (by omega), fun s hs => ?_⟩
    rcases hz s hs with h | h
    · by_cases hsk : s = k
      · subst hsk; exact .inr ((hz s hs).resolve_left (by omega))
      · exact .inl (by omega)
    · exact .inr h
  · rintro ⟨h0, hz⟩ s hs
    by_cases hsk : s = k
    · subst hsk; exact .inr h0
    · rcases hz s hs with h | h
      · exact .inl (by omega)
      · exact .inr h

omit h in
/-- Slots `16` on: none. -/
theorem zeroFrom_16 (v : Nat → Nat) : zeroFrom v 16 = true := by
  unfold zeroFrom
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq]
  exact fun s hs => .inl hs

/-- The check left after the jump through `.LJTI188_1` on the opcode's index `t`. -/
def restT : Nat → (Nat → Nat) → Bool
  | 0 => rest102
  | 1 => rest102
  | 2 => rest104
  | 3 => rest126
  | 4 => rest102
  | 5 => rest121
  | _ => fun _ ↦ false

omit h in
/-- **The check of an instruction, its first slots zero and its opcode word `2^t`**: the check
left at the arm of `.LJTI188_1`'s entry `t`. -/
theorem asmValid_pow {v : Nat → Nat} (h0 : v 0 = 0) (h1 : v 1 = 0) (h2 : v 2 = 0) {t : Nat}
    (h3 : v 3 = 2 ^ t) : asmValid v = restT t v := by
  have hz15 : zeroFrom v 15 = (v 15 == 0) := by
    rw [zeroFrom_succ v (by decide), zeroFrom_16, Bool.and_true]
  unfold asmValid
  rw [h0, h1, h2, h3]
  simp only [beq_self_eq_true, Bool.true_and]
  match t with
  | 0 => simp [restT, rest102]
  | 1 => simp [restT, rest102]
  | 2 => simp [restT, rest104]
  | 3 => simp [restT, rest126, derefOk]
  | 4 => simp [restT, rest102]
  | 5 => simp [restT, rest121, hz15]
  | t + 6 =>
    have : 64 ≤ 2 ^ (t + 6) := by
      rw [Nat.pow_add]
      exact Nat.le_mul_of_pos_left _ (Nat.two_pow_pos t)
    simp only [restT]
    split <;> (try split) <;> (try split) <;> (try split) <;> first | rfl | omega

omit h in
/-- An opcode word not a power of two: the check fails. -/
theorem asmValid_notPow {v : Nat → Nat} (h : ¬(v 3).isPowerOfTwo) : asmValid v = false := by
  have hn : ∀ k, v 3 ≠ 2 ^ k := fun k he => h (he ▸ isPowerOfTwo_two_pow k)
  have := hn 0; have := hn 1; have := hn 2; have := hn 3; have := hn 4; have := hn 5
  unfold asmValid
  simp_all

omit h in
/-- A first slot nonzero: the check fails. -/
theorem asmValid_slot {v : Nat → Nat} {s : Nat} (hs : s < 3) (h : v s ≠ 0) : asmValid v = false := by
  unfold asmValid
  interval_cases s <;> simp [h]

end

end ProverX64V3Clmul.Shim.ProgramNew.Valid
