module

public import ProverAsm.Model.Execute.EmitCount
public import Mathlib.Data.List.Nodup
public import Mathlib.Data.List.Perm.Subperm
public import ProverAsm.Heavy

/-!
# How often one step bumps a cell

The code keeps each cell's access count in a `u32`. One step bumps a cell at most `cellBumps`
times, the largest of the ops' per-cell bounds (`opCellBumps`): `XOR`, `MUL`, `DEREF` and `JUMP`
name three cells, `SET` one, and `KECCAK` reads each cell at most once per operand run
(`keccakCells`: its steps distinct within a run, `keccakReadRuns` the nine runs) and writes it at
most once (its written cells distinct), so ten. The thirty accesses of a `KECCAK` fall on at least
three cells.

- `emitOf_count_le`: the cells an instruction hands the trace, which its counts rise by
  (`runOp_cnt`), hold each cell at most `cellBumps` times;
- `walk_cnt_le`: `walk` raises each count by at most `cellBumps` per step;
- `cellBumps_room`: twice the step limit of steps leaves the counts below `2^32`.
-/

namespace ProverAsm.Model.Execute

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover

@[expose] public section

/-! ## The bound, from the ops' tables -/

/-- The operands whose runs `KECCAK` reads, among its ten offsets (`keccakCells`' operands): the
nine but `out`, whose run it writes. -/
def keccakReadRuns : List Nat := (List.range 10).filter fun o ↦ keccakCells.any (·.1 == o)

/-- **How often one step bumps a cell at most**, per op in `Op`'s order: `XOR`, `MUL` three
cells, `SET` one, `DEREF`, `JUMP` three, `KECCAK` once per run it reads and once written. -/
def opCellBumps : List Nat := [3, 3, 1, 3, 3, keccakReadRuns.length + 1]

/-- **The most one step bumps a cell**, the largest of `opCellBumps`. -/
def cellBumps : Nat := opCellBumps.foldr max 0

/-- The bound is `10`: an op table that raises it fails here. -/
theorem cellBumps_eq : cellBumps = 10 := by decide +kernel

/-- **Room for the counts of twice the step limit of steps** (a serial prefix and a segment's
own walk, each under the limit): `2 · 10 · 2^27 < 2^32`. -/
theorem cellBumps_room : 2 * (cellBumps * maxSteps) < 2 ^ 32 := by
  rw [cellBumps_eq, show maxSteps = 134217728 by decide]
  decide

theorem three_le_cellBumps : 3 ≤ cellBumps := by decide +kernel

theorem keccak_le_cellBumps : keccakReadRuns.length + 1 ≤ cellBumps := by decide +kernel

/-- Each (operand, step) pair of `KECCAK`'s reads once. -/
theorem keccakCells_nodup : keccakCells.Nodup := by decide +kernel

theorem keccakCells_runs : ∀ p ∈ keccakCells, p.1 ∈ keccakReadRuns := by decide +kernel

/-! ## A cell's multiplicity -/

/-- **Cells of distinct (run, step) pairs** `off o + s`: each at most once per run, so at most as
often as there are runs. -/
theorem count_map_runs_le {L : List (Nat × Nat)} (hL : L.Nodup) {R : List Nat}
    (hsub : ∀ p ∈ L, p.1 ∈ R) (off : Nat → Nat) (k : Nat) :
    (L.map fun p ↦ off p.1 + p.2).count k ≤ R.length := by
  rw [List.count_eq_length_filter, List.filter_map, List.length_map]
  set F := L.filter ((· == k) ∘ fun p : Nat × Nat ↦ off p.1 + p.2) with hF
  have hFL : ∀ p ∈ F, off p.1 + p.2 = k ∧ p ∈ L := fun p hp ↦ by
    rw [hF, List.mem_filter] at hp
    exact ⟨by simpa using hp.2, hp.1⟩
  have hnd : (F.map Prod.fst).Nodup := (hL.filter _).map_on fun x hx y hy hxy ↦ by
    have hx1 := (hFL x hx).1
    have hy1 := (hFL y hy).1
    rw [hxy] at hx1
    exact Prod.ext hxy (by omega)
  have hsubF : F.map Prod.fst ⊆ R := fun o ho ↦ by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ho
    exact hsub p (hFL p hp).2
  simpa using (hnd.subperm hsubF).length_le

/-- **`KECCAK`'s read cells** (`cellParts`) hold a cell at most once per run it reads. -/
theorem keccakReads_count_le (fp : Nat) (offsets : List Nat) (k : Nat) :
    ((List.range 17).map fun c ↦ let (o, s) := cellParts offsets c; fp + o + s).count k ≤
      keccakReadRuns.length := by
  have hcells : (List.range 17).map (fun c ↦ keccakCells.getD c (0, 0)) = keccakCells := by
    decide +kernel
  have hfun : (fun c ↦ let (o, s) := cellParts offsets c; fp + o + s) =
      (fun p : Nat × Nat ↦ (fp + offsets.getD p.1 0) + p.2) ∘
        fun c ↦ keccakCells.getD c (0, 0) := by
    funext c
    show (let (o, s) := cellParts offsets c; fp + o + s) =
      fp + offsets.getD (keccakCells.getD c (0, 0)).1 0 + (keccakCells.getD c (0, 0)).2
    unfold cellParts
    generalize keccakCells.getD c (0, 0) = p
    obtain ⟨o, s⟩ := p
    rfl
  rw [hfun, ← List.map_map, hcells]
  exact count_map_runs_le keccakCells_nodup keccakCells_runs (fun o ↦ fp + offsets.getD o 0) k

/-- **`KECCAK`'s read cells as the op computes them** (`runOp`'s and `runOpS`' `mapM`): the cells
of `cellParts` from `fp`. -/
theorem keccakCellsOf_ok {fp : Nat} {offsets cells : List Nat}
    (h : ((List.range 17).mapM fun c ↦ do
      let (o, s) := cellParts offsets c
      cellAt (← cellAt fp o) s : Except Fault (List Nat)) = .ok cells) :
    cells = (List.range 17).map fun c ↦ let (o, s) := cellParts offsets c; fp + o + s := by
  refine except_mapM_map (fun c b hb ↦ ?_) h
  have e := cellAt_cellAt fp (cellParts offsets c).1 (cellParts offsets c).2
  change (cellAt fp (cellParts offsets c).1 >>= fun a ↦ cellAt a (cellParts offsets c).2) = _ at hb
  rw [e] at hb
  rw [cellAt_ok' hb]
  exact (Nat.add_assoc _ _ _).symm

/-- **A run of consecutive cells** holds each once at most. -/
theorem range_shift_count_le (b n k : Nat) : ((List.range n).map fun j ↦ b + j).count k ≤ 1 :=
  List.nodup_iff_count_le_one.mp
    (List.Nodup.map (fun _ _ h ↦ Nat.add_left_cancel h) List.nodup_range) k

/-! ## A step's cells -/

section Ops

variable {T : Type} [GPowTable T]

/-- **An instruction hands the trace each cell at most `cellBumps` times.** -/
theorem emitOf_count_le (prog : LeanIsaProgram) (m : Mem T) (r : Run) (op : Op) (k : Nat) :
    (emitOf prog m r op).cells.count k ≤ cellBumps := by
  have h3 := three_le_cellBumps
  cases op with
  | keccak mo tail b8 cap out x flags =>
    change List.count k
        (((List.range 17).map fun c ↦
            let (o, s) := cellParts (keccakOffsets mo tail b8 cap out x) c; r.fp + o + s) ++
          (List.range flags.written).map fun j ↦ r.fp + out + j) ≤ cellBumps
    rw [List.count_append]
    have := keccakReads_count_le r.fp (keccakOffsets mo tail b8 cap out x) k
    have := range_shift_count_le (r.fp + out) flags.written k
    have := keccak_le_cellBumps
    omega
  | xor => exact List.count_le_length.trans (by simp [emitOf]; omega)
  | mul => exact List.count_le_length.trans (by simp [emitOf]; omega)
  | set => exact List.count_le_length.trans (by simp [emitOf]; omega)
  | deref => exact List.count_le_length.trans (by simp [emitOf]; omega)
  | jump => exact List.count_le_length.trans (by simp [emitOf]; omega)

theorem stepEmit_count_le (plan : Plan) (prog : LeanIsaProgram) (m : Mem T) (r : Run) (k : Nat) :
    (stepEmit plan prog m r).cells.count k ≤ cellBumps := by
  unfold stepEmit
  split
  · exact emitOf_count_le prog _ _ _ k
  · simp

/-- A program for the cells' bookkeeping, which does not read it. -/
private def noProg : LeanIsaProgram := ⟨0, Nat.zero_le _, fun _ ↦ .setConstant 0 0⟩

/-- **A pass of `walk` raises each count by at most `cellBumps`.** -/
theorem walkStep_cnt_le {plan : Plan} {ks : Array KeccakState} {m : Mem T} {r : Run} {m' : Mem T}
    {r' : Run} {ks' : Array KeccakState} (h : walkStep plan ks m r = .ok (m', r', ks')) (k : Nat) :
    m'.cnt k ≤ m.cnt k + cellBumps := by
  have h1 := walkStep_cnt plan noProg h k
  have h2 := stepEmit_count_le plan noProg m r k
  omega

/-- **`walk` raises each count by at most `cellBumps` per step it takes.** -/
theorem walk_cnt_le (plan : Plan) (stop : Stop) (ks : Array KeccakState) (m : Mem T) (r : Run) :
    ∀ {b : Bool} {m' : Mem T} {r' : Run} {ks' : Array KeccakState},
      walk plan stop ks m r = .ok (b, m', r', ks') →
      r.steps ≤ r'.steps ∧ ∀ k, m'.cnt k ≤ m.cnt k + cellBumps * (r'.steps - r.steps) := by
  intro b m' r' ks' h
  rcases hh : walkHead plan r with e | hd
  · rw [walk, hh] at h; cases h
  cases hd
  · cases hs : plan.reached stop r
    · rcases hw : walkStep plan ks m r with e | ⟨m1, r1, ks1⟩
      · rw [walk] at h
        simp only [hh, hs, Bool.false_eq_true, ↓reduceIte] at h
        split at h
        · cases h
        · rename_i x hx; rw [hw] at hx; cases hx
      · have h1 := walkStep_steps hw
        rw [walk_eq_step hh hs, hw] at h
        obtain ⟨hle, ih⟩ := walk_cnt_le plan stop _ _ _ (by simpa [Except.bind] using h)
        refine ⟨by omega, fun k ↦ ?_⟩
        have hk1 := walkStep_cnt_le hw k
        have hk2 := ih k
        have hmul : cellBumps * (r'.steps - r1.steps) + cellBumps =
            cellBumps * (r'.steps - r.steps) := by
          rw [show r'.steps - r.steps = (r'.steps - r1.steps) + 1 by omega, Nat.mul_succ]
        omega
    · rw [walk] at h
      simp only [hh, hs, ↓reduceIte] at h
      cases h
      exact ⟨le_rfl, fun k ↦ by simp⟩
  · rw [walk] at h
    simp only [hh] at h
    cases h
    exact ⟨le_rfl, fun k ↦ by simp⟩
termination_by maxSteps - r.steps
decreasing_by have := walkStep_steps hw; omega

end Ops

end

#guard_axioms ProverAsm.Model.Execute.cellBumps_eq
#guard_axioms ProverAsm.Model.Execute.emitOf_count_le
#guard_axioms ProverAsm.Model.Execute.walk_cnt_le

end ProverAsm.Model.Execute
