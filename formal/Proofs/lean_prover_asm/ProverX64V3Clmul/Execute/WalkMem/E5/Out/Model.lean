module

public import ProverX64V3Clmul.Execute.WalkMem.E5.Pre.Model

/-!
# The model's `KECCAK` step, after the permutation

`runOp`'s `Op::Keccak` past the reads and `keccak_input` (`ProverAsm.Model.Execute.Model`): the
output's base `cell_at(fp, out)?` (`runOp_keccak_base_error` past `MAX_CELLS`), then the writes
(`keccakWrite`, `runOp_keccak_write`).

The unplaced write (`flags.place = none`) is `unplacedWrite`: the output's cells `j < written`
put in turn (`unplacedStep`: `cell_at(base, j)?`, `put_counted` of `cellsOfState`'s cell `j % 13`),
one more at a time (`unplacedWrite_succ`).
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E5

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover
open ProverAsm.Model.Execute
open ProverX64V3Clmul.Execute.WalkMem.E3.Set (cellAt_of_ge cellAt_of_lt)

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

/-- **The op past its base**: every cell in range, the reads passing, their limbs the lanes, the
base `fp + out` in range: `runOp` is the writes (`keccakWrite`) of the permuted lanes, the pc one
more, the lanes pushed. -/
theorem runOp_keccak_write [GPowTable T] (plan : Plan) (ks : Array KeccakState) (x : Mem T)
    (r : Run) (mo : Vector Nat 4) (tail b8 cap out : Nat) (xs : Vector Nat 2) (flags : KeccakFlags)
    (g : Nat → Nat)
    (hok : ∀ c < 17, keccakCellAt (keccakOffsets mo tail b8 cap out xs) r.fp c = .ok (g c))
    {reads : List (K × K)} {m1 : Mem T} (hr : keccakReads x ((List.range 17).map g) = .ok (reads, m1))
    {lanes : KeccakState} (hl : keccakInputOf flags reads = some lanes) (hb : r.fp + out < maxCells) :
    runOp plan ks x r (.keccak mo tail b8 cap out xs flags) =
      (keccakWrite m1 (r.fp + out) flags (keccakF1600 lanes)).map
        fun m ↦ (m, { r with pc := r.pc + 1 }, ks.push lanes) := by
  have h := mapM_range_ok (fun c ↦ keccakCellAt (keccakOffsets mo tail b8 cap out xs) r.fp c) g
    17 hok
  simp only [keccakCellAt, bind, Except.bind] at h
  simp only [runOp, bind, Except.bind, h, hr, hl, cellAt_of_lt hb]
  cases keccakWrite m1 (r.fp + out) flags (keccakF1600 lanes) <;> rfl

/-! ## The unplaced write -/

/-- **The unplaced write's `j`th cell**: `cell_at(base, j)?`, then `put_counted` of the output's
cell `j % 13` (`cellsOfState` in the layout `odd`). -/
def unplacedStep (base : Nat) (out : KeccakState) (odd : Bool) (m : Mem T) (j : Nat) :
    Except Fault (Mem T) := do
  let (_, m) ← m.putCounted (← cellAt base j) (cellsOfState out odd ⟨j % 13, Nat.mod_lt _ (by decide)⟩)
  pure m

/-- **The unplaced write's first `n` cells**, from `m`. -/
def unplacedWrite (base : Nat) (out : KeccakState) (odd : Bool) (m : Mem T) (n : Nat) :
    Except Fault (Mem T) :=
  (List.range n).foldlM (unplacedStep base out odd) m

/-- `keccakWrite` without a placed write is `unplacedWrite` of the `written` cells. -/
theorem keccakWrite_none {m : Mem T} {base : Nat} {flags : KeccakFlags} {out : KeccakState}
    (h : flags.place = none) :
    keccakWrite m base flags out = unplacedWrite base out flags.outOdd m flags.written := by
  unfold keccakWrite unplacedWrite unplacedStep
  rw [h]

/-- **One more cell**: the first `n + 1` cells are the first `n`, then cell `n`. -/
theorem unplacedWrite_succ (base : Nat) (out : KeccakState) (odd : Bool) (m : Mem T) (n : Nat) :
    unplacedWrite base out odd m (n + 1) =
      (unplacedWrite base out odd m n).bind (unplacedStep base out odd · n) := by
  unfold unplacedWrite
  rw [List.range_succ, List.foldlM_append]
  simp only [List.foldlM_cons, List.foldlM_nil, bind_pure]
  rfl

/-- **Cell `j` in range**: `put_counted` of its value at `base + j`. -/
theorem unplacedStep_lt {base : Nat} {out : KeccakState} {odd : Bool} {m : Mem T} {j : Nat}
    (h : base + j < maxCells) :
    unplacedStep base out odd m j =
      (m.putCounted (base + j) (cellsOfState out odd ⟨j % 13, Nat.mod_lt _ (by decide)⟩)).map
        (·.2) := by
  unfold unplacedStep
  rw [cellAt_of_lt h]
  rcases hp : m.putCounted (base + j) (cellsOfState out odd ⟨j % 13, Nat.mod_lt _ (by decide)⟩)
    with e | ⟨n, m'⟩ <;> simp [hp, bind, Except.bind, Except.map, pure, Except.pure]

/-- **Cell `j` past `MAX_CELLS`**: `OutOfMemory`. -/
theorem unplacedStep_ge {base : Nat} {out : KeccakState} {odd : Bool} {m : Mem T} {j : Nat}
    (h : maxCells ≤ base + j) : unplacedStep base out odd m j = .error .outOfMemory := by
  unfold unplacedStep
  rw [cellAt_of_ge h]
  rfl

/-- **A write that failed fails longer.** -/
theorem unplacedWrite_error_le {base : Nat} {out : KeccakState} {odd : Bool} {m : Mem T}
    {n n' : Nat} {e : Fault} (h : unplacedWrite base out odd m n = .error e) (hle : n ≤ n') :
    unplacedWrite base out odd m n' = .error e := by
  induction hle with
  | refl => exact h
  | step _ ih => rw [unplacedWrite_succ, ih]; rfl

end

end ProverX64V3Clmul.Execute.WalkMem.E5
