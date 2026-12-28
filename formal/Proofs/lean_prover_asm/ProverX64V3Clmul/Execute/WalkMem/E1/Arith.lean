module

public import ProverX64V3Clmul.Execute.WalkMem.Bridge

/-!
# Group B-E1's handlers: the cell check's arithmetic

Every hint of group B-E1 starts with `at(fp, x)?` (`cell_at`): the code adds `fp`, zero-extended at
`48(%rsp)` (byte `56` of the handler's region `0`, `Ctx.env`), and the hint's `u32` field at `o`
(region `5`, the hint), and compares the sum with `MAX_CELLS = 2^28` (`cellSum`, `cellLt_eval`).
Past the check the code uses the cell's low 32 bits (`cellTrunc_eval`) and its stride `k / 64`
(`cellHi_eval`).
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E1

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier

open ProverAsm.Model.Execute (maxCells)

public section

theorem wordOf_lt (d : DataMem) (a : BitVec 64) (n : Nat) : wordOf d a n < 256 ^ n := by
  induction n with
  | zero => simp [wordOf]
  | succ n ih =>
    have e : wordOf d a (n + 1) = wordOf d a n + 256 ^ n *
        ((d.get? (a + BitVec.ofNat 64 n)).getD 0).toNat := by
      simp only [wordOf, List.range_succ, List.map_append, List.map_singleton, List.sum_append,
        List.sum_singleton]
      ring
    rw [e, pow_succ]
    have hb := UInt8.toNat_lt ((d.get? (a + BitVec.ofNat 64 n)).getD 0)
    have : 256 ^ n * ((d.get? (a + BitVec.ofNat 64 n)).getD 0).toNat ≤ 256 ^ n * 255 :=
      Nat.mul_le_mul_left _ (by omega)
    omega

variable [Kraken.Labels] {env : Env} {fp v o : Nat}

end

/-! ## The handlers' environment -/

public section

variable [Host] {c : Ctx} {m : MachineData} {ex : List Region} {ro : List Nat} {ret : BitVec 64}

end

end ProverX64V3Clmul.Execute.WalkMem.E1
