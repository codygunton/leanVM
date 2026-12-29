module

public import ProverAsm.Layout.TableFill.Job
public import ProverAsm.Layout.FillJob.Keccak.Job
public import ProverAsm.Layout.FillJob.Keccak.BlockIn
public import ProverAsm.Heavy

/-!
# `KECCAK`'s fill's claims, for the placed code

`keccak_claim`: `FillClaimS rt Sd .keccak`, from the placed code of the job's trampoline, of `clmul` and of the scalar
`keccak_f`: below the trampoline's `51600` bytes there is room for a C call, for `clmul` and for `keccak_f`.
-/

namespace ProverAsm.Layout.TableFill

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Layout.FillJob.Keccak ProverAsm.Contract.Layout.FillJobKeccak

public section

/-- What is left of a claim's stack below `n` bytes. -/
theorem room {a b s n : Nat} (h : a + n ≤ s) (e : s = b + n) : a ≤ b := by omega

/-- **`KECCAK`'s fill's claims run confined.** -/
theorem keccak_claim [Host] {kt kc kf : Nat} (ht : Placed ProverX64V3Clmul.Witness.Closure0Closure2.code kt)
    (hc : Placed ProverX64V3Clmul.Verifier.FieldClmul.code kc)
    (hf : Placed ProverX64V3Clmul.Keccak.Keccak256KeccakF.code kf) {rt : Runtime} {Sd : Nat}
    (hm : rt.budget + 8 + 51600 ≤ Sd) (hk : ProverAsm.Statement.Keccak.keccakFStack + 8 + 51600 ≤ Sd)
    (h56 : 56 + 51600 ≤ Sd) : FillClaimS rt Sd .keccak := by
  obtain ⟨Sb, hSb⟩ := Nat.exists_eq_add_of_le' (Nat.le_trans (Nat.le_add_left 51600 56) h56)
  have h1 := room hm hSb
  exact fun T y vt a tb cell Stp hst => keccak_run ht (keccakBlockIn hc hf h1 (room h56 hSb) (room hk hSb))
    (Nat.le_trans (Nat.le_add_right _ 8) h1) (Nat.le_of_eq hSb.symm) T y vt a tb cell hst

#guard_axioms keccak_claim

end

end ProverAsm.Layout.TableFill
