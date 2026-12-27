module

public import ProverX64V3Clmul.KeccakGkr.RowsSums.Contract
public import ProverAsm.FieldE.Equiv
public import ProverAsm.Model.KeccakGkr.Open.Sumcheck

/-!
# `rows_and_sums`' claims against the model

The claims' effect (`rsEff`) is stated on the machine's values: `F192`s and the unreduced
`F192Unreduced` sums. Read as elements of `E` (`F192.toE`, and `reduce` then `toE` for the sums,
`uE`), they are the model's `rowsAndSums` (`Open/Model.lean`), chunk by chunk:

- `chunkStep_uE`: a chunk folded into a slot's sums is `rowsChunk`, the model's fold over that
  chunk's pairs, on the rows read as `E` (`rowE`);
- `rowsAndSums_sums`: the model's sums are `rowsChunk` over every chunk from zero;
- `rowsAndSums_rows`: the model's rows are `rowE`'s;
- `pairsSrc_rowE`, `openSrc_rowE`: the two row closures' rows are `step_sumcheck`'s
  (`interp` of the previous round's rows) and `open`'s.

So the dispatch's site combines the slots (by `F192Unreduced.xor`, whose reduction is the sum,
`toE_reduce_xor`) and reads the rows, with no machine code.
-/

namespace ProverX64V3Clmul.KeccakGkr.RowsSums

open ProverAsm.FieldE LeanVM.Parameters

@[expose] public section

/-- An unreduced sum as an element: reduced, then read. -/
def uE (u : F192Unreduced) : E := u.reduce.toE

/-- The sums as elements. -/
def sumsE (s : Sums) : E × E := (uE s.1, uE s.2)

/-- A row as the model's. -/
def rowE (row : ℕ → Row) (t : ℕ) : Vector E 4 := Vector.ofFn fun k ↦ (row t k).toE

/-- **The model's fold over chunk `t`'s pairs** (`rowsAndSums`' inner fold, chunk `c = t`). -/
def rowsChunk (row : ℕ → Vector E 4) (n : ℕ) (acc : E × E) (t : ℕ) : E × E :=
  let first := t * 1024
  (List.range (min 1024 (n - first) / 2)).foldl (fun (acc : E × E) p ↦
    let a := row (first + 2 * p)
    let b := row (first + 2 * p + 1)
    (acc.1 + (a[0] * a[2] + a[1] * a[3]),
      acc.2 + ((a[0] + b[0]) * (a[2] + b[2]) + (a[1] + b[1]) * (a[3] + b[3])))) acc

end

public section

theorem uE_xor (u v : F192Unreduced) : uE (u.xor v) = uE u + uE v := toE_reduce_xor u v

theorem uE_mulUnreduced (a b : F192) : uE (mulUnreduced a b) = a.toE * b.toE := toE_mul a b

theorem uE_zero : uE unredZero = 0 := by
  have h := uE_xor unredZero unredZero
  have hz : unredZero.xor unredZero = unredZero := by
    simp only [unredZero, F192Unreduced.xor, BitVec.xor_self]
  rw [hz] at h
  have := congrArg (· - uE unredZero) h
  exact (by simpa using this : (0 : E) = uE unredZero).symm

/-- One pair, read as elements, is the model's step. -/
theorem pairStep_sumsE (acc : Sums) (a b : Row) :
    sumsE (pairStep acc a b) =
      ((sumsE acc).1 + ((a 0).toE * (a 2).toE + (a 1).toE * (a 3).toE),
        (sumsE acc).2 + (((a 0).toE + (b 0).toE) * ((a 2).toE + (b 2).toE) +
          ((a 1).toE + (b 1).toE) * ((a 3).toE + (b 3).toE))) := by
  simp only [sumsE, pairStep, uE_xor, uE_mulUnreduced, toE_add]

/-- **A chunk folded into the sums is the model's fold over the chunk.** -/
theorem chunkStep_sumsE (row : ℕ → Row) (n : ℕ) (acc : Sums) (t : ℕ) :
    sumsE (chunkStep row n acc t) = rowsChunk (rowE row) n (sumsE acc) t := by
  unfold chunkStep rowsChunk
  dsimp only
  rw [show t * 1024 = rowChunk * t by rw [Nat.mul_comm], show min 1024 (n - rowChunk * t) = chunkLen n t
    from rfl]
  generalize (List.range (chunkLen n t / 2)) = l
  induction l generalizing acc with
  | nil => rfl
  | cons p l ih =>
    rw [List.foldl_cons, List.foldl_cons, ih, pairStep_sumsE]
    simp [rowE]

/-- Chunks folded in, as the model's folds. -/
theorem foldl_chunkStep_sumsE (row : ℕ → Row) (n : ℕ) (l : List ℕ) (acc : Sums) :
    sumsE (l.foldl (chunkStep row n) acc) = l.foldl (rowsChunk (rowE row) n) (sumsE acc) := by
  induction l generalizing acc with
  | nil => rfl
  | cons t l ih => rw [List.foldl_cons, List.foldl_cons, ih, chunkStep_sumsE]

theorem sumsE_zero : sumsE (unredZero, unredZero) = (0, 0) := by simp only [sumsE, uE_zero]

/-- **The model's sums are its chunks' folds** from zero, over `⌈n / 1024⌉` chunks. -/
theorem rowsAndSums_sums (n : ℕ) (row : ℕ → Vector E 4) :
    (ProverAsm.Model.KeccakGkr.rowsAndSums n row).2 =
      (List.range (tasks n)).foldl (rowsChunk row n) (0, 0) := by
  rw [tasks, show n + rowChunk - 1 = n + 1023 by unfold rowChunk; omega]
  rfl

/-- **The claims' chunks, read as elements, give the model's sums**: every chunk folded into zero
sums, in chunk order. -/
theorem chunks_sums (n : ℕ) (row : ℕ → Row) :
    sumsE ((List.range (tasks n)).foldl (chunkStep row n) (unredZero, unredZero)) =
      (ProverAsm.Model.KeccakGkr.rowsAndSums n (rowE row)).2 := by
  rw [foldl_chunkStep_sumsE, sumsE_zero, rowsAndSums_sums]

/-- **The model's rows are the rows read as elements.** -/
theorem rowsAndSums_rows (n : ℕ) (row : ℕ → Row) {t : ℕ} (k : Fin 4) (ht : t < n) :
    (ProverAsm.Model.KeccakGkr.rowsAndSums n (rowE row)).1.getD (4 * t + k) 0 = (row t k).toE := by
  rw [ProverAsm.Model.KeccakGkr.rowsAndSums_rows_getD _ _ ht k.isLt]
  simp [rowE]

/-! ## The two row closures -/

theorem interp_toE (lo hi t : F192) :
    (interp lo hi t).toE = ProverAsm.Model.KeccakGkr.interp lo.toE hi.toE t.toE := by
  simp only [interp, ProverAsm.Model.KeccakGkr.interp, toE_add, toE_mul]

/-- **`step_sumcheck`'s rows** (B-M1): row `j` is `interp` of the previous round's rows `2j`,
`2j + 1` at `c`. -/
theorem pairsSrc_rowE (cl pv pp cp : BitVec 64) (P n : ℕ) (pairs : ℕ → Row) (c : F192) (j : ℕ) :
    rowE (pairsSrc cl pv pp cp P n pairs c).row j = Vector.ofFn fun k ↦
      ProverAsm.Model.KeccakGkr.interp (pairs (2 * j) k).toE (pairs (2 * j + 1) k).toE c.toE := by
  simp only [rowE, pairsSrc, interp_toE]

/-- **`open`'s rows** (B-M2): `[mu[t % 16]·pack[t / 16], eq[t], input_sums[t][0],
gamma·(sums[t][0] + gamma·sums[t][1])]`. -/
theorem openSrc_rowE (A : OpenAddrs) (n : ℕ) (I : OpenIn) (t : ℕ) :
    rowE (openSrc A n I).row t =
      #v[(I.mu (t % 16)).toE * (I.pack (t / 16)).toE, (I.eq t).toE, (I.inputSums t).toE,
        I.gamma.toE * ((I.sums t 0).toE + I.gamma.toE * (I.sums t 1).toE)] := by
  ext k hk
  simp only [rowE, openSrc, Vector.getElem_ofFn]
  interval_cases k <;> simp [toE_mul, toE_add]

end

end ProverX64V3Clmul.KeccakGkr.RowsSums
