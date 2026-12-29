module

public import ProverX64V3Clmul.Hints.Words
public import ProverX64V3Clmul.Execute.SegRun.Repr
public import Elf.X64.Sym.ReplaceLow
public import ProverX64V3Clmul.Pool.Basic

/-!
# Part of `LoopEnv` (x86-64)

Declarations of `ProverX64V3Clmul.Execute.LoopEnv`:
`regionsOk_snd`, `lt_of_wordAt`.
-/

namespace ProverX64V3Clmul.Execute.LoopEnv

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier

@[expose] public section

theorem regionsOk_snd : ∀ l : List (BitVec 64 × Nat), RegionsOk (l.map (·.2)) l
  | [] => trivial
  | _ :: l => ⟨rfl, regionsOk_snd l⟩

section
variable [Kraken.Labels] {m : MachineData} {fixed ex : List Region} {ro : List Nat}
  {ret : BitVec 64}

omit [Kraken.Labels] in
/-- A word of `n` bytes is below `256 ^ n`. -/
theorem lt_of_wordAt {d : DataMem} {a : BitVec 64} {n v : Nat} (h : WordAt d a n v) :
    v < 256 ^ n := by
  rw [← h.2]
  unfold wordOf
  clear h
  induction n with
  | zero => simp only [List.range_zero, List.map_nil, List.sum_nil, Nat.pow_zero, Nat.lt_one_iff]
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      Nat.pow_succ]
    have := ((d.get? (a + BitVec.ofNat 64 n)).getD 0).toNat_lt
    have h := Nat.mul_le_mul_right (256 ^ n) (Nat.le_of_lt_succ this)
    omega

end

end

end ProverX64V3Clmul.Execute.LoopEnv
