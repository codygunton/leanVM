module

public import ProverX64V3Clmul.Whir.Project.Mem
public import ProverX64V3Clmul.Whir.Kernels.Num

/-!
# A walk's words as numbers

`nv E s` is the natural number that the word `s` stands for, its operations without wrap: a constant of `2^63` or more that is added or subtracted counts as negative. `ok E s` says what this needs
(no wrap in a difference, numbers below `2^64` where they are compared or shifted right). `nv_eval`, `nb_eval`: then the word is that number, and a condition is the one on the numbers.
-/

namespace ProverX64V3Clmul.Whir.Project.Walk

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Whir.ChunkWalk (add64 sub64 mul64 or64 shl64 shr64 ev_eq ev_ult toNat_ofNat_of)
open ProverX64V3Clmul.Whir.Kernels (nsub nshr nshl)

public section

/-- The ghosts of a cut's environment. -/
theorem env_vars [Host] {A : Cut2} {k : Nat} {g : Nat → BitVec 64} {d : MachineData} : (A.envAt k g d).vars = g := rfl

end

section
variable [Kraken.Labels]

@[expose] public section

mutual
/-- **The number of a word.** -/
def nv (E : Env) : Sym → Nat
  | .var i => (E.vars i).toNat
  | .lit c => c
  | .bin .add .W64 (.lit c) b => if 2 ^ 63 ≤ c then nv E b - (2 ^ 64 - c) else c + nv E b
  | .bin .add .W64 a (.lit c) => if 2 ^ 63 ≤ c then nv E a - (2 ^ 64 - c) else nv E a + c
  | .bin .add .W64 a b => nv E a + nv E b
  | .bin .sub .W64 a (.lit c) => if 2 ^ 63 ≤ c then nv E a + (2 ^ 64 - c) else nv E a - c
  | .bin .sub .W64 a b => nv E a - nv E b
  | .bin .mul .W64 a b => nv E a * nv E b
  | .bin .shl .W64 a (.lit n) => nv E a * 2 ^ n
  | .bin .shr .W64 a (.lit n) => nv E a / 2 ^ n
  | .bin .and .W64 a b => nv E a &&& nv E b
  | .bin .or .W64 a b => nv E a ||| nv E b
  | .bin .and .W32 a (.lit m) => nv E a &&& m
  | .bin .and .W8 a (.lit m) => nv E a &&& m
  | .un .trunc .W32 a => nv E a % 2 ^ 32
  | .ite c a b => if nb E c then nv E a else nv E b
  | s => (s.eval E).toNat

/-- **A condition on the numbers.** -/
def nb (E : Env) : SBool → Bool
  | .not b => !nb E b
  | .and a b => nb E a && nb E b
  | .or a b => nb E a || nb E b
  | .cmp .ult .W64 a b => decide (nv E a < nv E b)
  | .cmp .eq .W64 a b => decide (nv E a = nv E b)
  | .cmp .eq .W8 a b => decide (nv E a = nv E b)
  | b => b.eval E
end

mutual
/-- What the number needs. -/
def ok (E : Env) : Sym → Prop
  | .bin .add .W64 (.lit c) b => ok E b ∧ (2 ^ 63 ≤ c → 2 ^ 64 - c ≤ nv E b ∧ c ≤ 2 ^ 64)
  | .bin .add .W64 a (.lit c) => ok E a ∧ (2 ^ 63 ≤ c → 2 ^ 64 - c ≤ nv E a ∧ c ≤ 2 ^ 64)
  | .bin .add .W64 a b => ok E a ∧ ok E b
  | .bin .sub .W64 a (.lit c) => ok E a ∧ (2 ^ 63 ≤ c → c ≤ 2 ^ 64) ∧ (c < 2 ^ 63 → c ≤ nv E a)
  | .bin .sub .W64 a b => ok E a ∧ ok E b ∧ nv E b ≤ nv E a
  | .bin .mul .W64 a b => ok E a ∧ ok E b
  | .bin .shl .W64 a (.lit n) => ok E a ∧ n < 64
  | .bin .shr .W64 a (.lit n) => ok E a ∧ n < 64 ∧ nv E a < 2 ^ 64
  | .bin .and .W64 a b => ok E a ∧ ok E b
  | .bin .or .W64 a b => ok E a ∧ ok E b
  | .bin .and .W32 a (.lit m) => ok E a ∧ m < 2 ^ 32
  | .bin .and .W8 a (.lit m) => ok E a ∧ m < 2 ^ 8
  | .un .trunc .W32 a => ok E a
  | .ite c a b => okB E c ∧ ok E a ∧ ok E b
  | .var _ | .lit _ => True
  | s => nv E s = (s.eval E).toNat

def okB (E : Env) : SBool → Prop
  | .not b => okB E b
  | .and a b => okB E a ∧ okB E b
  | .or a b => okB E a ∧ okB E b
  | .cmp .ult .W64 a b => ok E a ∧ ok E b ∧ nv E a < 2 ^ 64 ∧ nv E b < 2 ^ 64
  | .cmp .eq .W64 a b => ok E a ∧ ok E b ∧ nv E a < 2 ^ 64 ∧ nv E b < 2 ^ 64
  | .cmp .eq .W8 a b => ok E a ∧ ok E b ∧ nv E a < 2 ^ 8 ∧ nv E b < 2 ^ 8
  | b => b.eval E = nb E b
end

end

public section

omit [Kraken.Labels] in
theorem back (x : BitVec 64) : x = BitVec.ofNat 64 x.toNat := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

omit [Kraken.Labels] in
theorem addNeg {c n : Nat} (h : 2 ^ 64 - c ≤ n) (hc : c ≤ 2 ^ 64) : BitVec.ofNat 64 n + BitVec.ofNat 64 c = BitVec.ofNat 64 (n - (2 ^ 64 - c)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

omit [Kraken.Labels] in
theorem subNeg {c n : Nat} (hc : c ≤ 2 ^ 64) : BitVec.ofNat 64 n - BitVec.ofNat 64 c = BitVec.ofNat 64 (n + (2 ^ 64 - c)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

variable {E : Env}

mutual
/-- **A word is its number.** -/
theorem nv_eval : ∀ s : Sym, ok E s → s.eval E = BitVec.ofNat 64 (nv E s) := fun s h ↦ by
  unfold ok at h
  split at h
  · unfold nv
    rename_i c b
    simp only [Sym.eval, add64]
    rw [nv_eval b h.1, BitVec.add_comm]
    split
    · rename_i hc; exact addNeg (h.2 hc).1 (h.2 hc).2
    · rw [Kernels.nadd, Nat.add_comm]
  · unfold nv
    rename_i a c _
    simp only [Sym.eval, add64]
    rw [nv_eval a h.1]
    split
    · rename_i hc; exact addNeg (h.2 hc).1 (h.2 hc).2
    · rw [Kernels.nadd]
  · unfold nv
    rename_i a b _ _
    simp only [Sym.eval, add64]
    rw [nv_eval a h.1, nv_eval b h.2, Kernels.nadd]
  · unfold nv
    rename_i a c
    simp only [Sym.eval, sub64]
    rw [nv_eval a h.1]
    split
    · rename_i hc; exact subNeg (h.2.1 hc)
    · rename_i hc; exact nsub (h.2.2 (by omega))
  · unfold nv
    rename_i a b _
    simp only [Sym.eval, sub64]
    rw [nv_eval a h.1, nv_eval b h.2.1, nsub h.2.2]
  · unfold nv
    rename_i a b
    simp only [Sym.eval, mul64]
    rw [nv_eval a h.1, nv_eval b h.2, Kernels.nmul]
  · unfold nv
    rename_i a n
    simp only [Sym.eval]
    rw [shl64 _ h.2, nv_eval a h.1, nshl]
  · unfold nv
    rename_i a n
    simp only [Sym.eval]
    rw [shr64 _ h.2.1, nv_eval a h.1, nshr _ h.2.2]
  · unfold nv
    rename_i a b
    simp only [Sym.eval, ChunkWalk.and64]
    rw [nv_eval a h.1, nv_eval b h.2, BitVec.ofNat_and]
  · unfold nv
    rename_i a b
    simp only [Sym.eval, or64]
    rw [nv_eval a h.1, nv_eval b h.2, BitVec.ofNat_or]
  · unfold nv
    rename_i a m
    exact KeccakGkr.RowsSums.nv_and (nv_eval a h.1) (by decide) h.2
  · unfold nv
    rename_i a m
    exact KeccakGkr.RowsSums.nv_and (nv_eval a h.1) (by decide) h.2
  · unfold nv
    rename_i a
    exact KeccakGkr.RowsSums.nv_trunc (nv_eval a h)
  · unfold nv
    rename_i c a b
    simp only [Sym.eval]
    rw [nb_eval c h.1, nv_eval a h.2.1, nv_eval b h.2.2]
    split <;> rfl
  · exact back _
  · rfl
  · rw [h]; exact back _
termination_by s => sizeOf s

/-- **A condition is the one on the numbers.** -/
theorem nb_eval : ∀ b : SBool, okB E b → b.eval E = nb E b := fun b h ↦ by
  unfold okB at h
  split at h
  · unfold nb
    rename_i b; simp only [SBool.eval]; rw [nb_eval b h]
  · unfold nb
    rename_i a b; simp only [SBool.eval]; rw [nb_eval a h.1, nb_eval b h.2]
  · unfold nb
    rename_i a b; simp only [SBool.eval]; rw [nb_eval a h.1, nb_eval b h.2]
  · unfold nb
    rename_i a b; rw [ev_ult, nv_eval a h.1, nv_eval b h.2.1, toNat_ofNat_of h.2.2.1, toNat_ofNat_of h.2.2.2]
  · unfold nb
    rename_i a b; exact KeccakGkr.RowsSums.nv_eq (nv_eval a h.1) (nv_eval b h.2.1) h.2.2.1 h.2.2.2
  · unfold nb
    rename_i a b; exact KeccakGkr.RowsSums.nv_eq8 (nv_eval a h.1) (nv_eval b h.2.1) h.2.2.1 h.2.2.2
  · exact h
termination_by b => sizeOf b
end

end

end

end ProverX64V3Clmul.Whir.Project.Walk
