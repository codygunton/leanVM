module

public import ProverX64V3Clmul.Execute.WalkMem.E5.Pre.Model

/-!
# The model's `KECCAK` step, after the permutation

`runOp`'s `Op::Keccak` past the reads and `keccak_input` (`ProverAsm.Model.Execute.Model`): the
output's base `cell_at(fp, out)?` (`runOp_keccak_base_error` past `MAX_CELLS`), then the writes
(`keccakWrite`).
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E5

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover
open ProverAsm.Model.Execute
open ProverX64V3Clmul.Execute.WalkMem.E3.Set (cellAt_of_ge)

@[expose] public section

variable {T : Type}

/-- **The output's base past `MAX_CELLS`**: every cell in range, the reads passing, their limbs the
lanes, `fp + out` at or past `MAX_CELLS`: `OutOfMemory`. -/
theorem runOp_keccak_base_error [GPowTable T] (plan : Plan) (ks : Array KeccakState) (x : Mem T)
    (r : Run) (mo : Vector Nat 4) (tail b8 cap out : Nat) (xs : Vector Nat 2) (flags : KeccakFlags)
    (g : Nat → Nat)
    (hok : ∀ c < 17, keccakCellAt (keccakOffsets mo tail b8 cap out xs) r.fp c = .ok (g c))
    {reads : List (K × K)} {m1 : Mem T} (hr : keccakReads x ((List.range 17).map g) = .ok (reads, m1))
    {lanes : KeccakState} (hl : keccakInputOf flags reads = some lanes) (he : maxCells ≤ r.fp + out) :
    runOp plan ks x r (.keccak mo tail b8 cap out xs flags) = .error .outOfMemory := by
  have h := mapM_range_ok (fun c ↦ keccakCellAt (keccakOffsets mo tail b8 cap out xs) r.fp c) g
    17 hok
  simp only [keccakCellAt, bind, Except.bind] at h
  simp only [runOp, bind, Except.bind, h, hr, hl, cellAt_of_ge he]

end

end ProverX64V3Clmul.Execute.WalkMem.E5
