module

public import ProverX64V3Clmul.Execute.WalkMem.Rows
public import ProverAsm.Model.Execute.EmitCount
public import ProverAsm.Model.Execute.Ops

/-!
# `walk::<Mem>`'s rows' counts against the model's `Mem` (x86-64)

The model's reads and bumps against `cntBump`, the counts a row's reads take (`Rows.lean`'s
`rowCounts`):

- `read_count_cnt`, `bump_count`: a read or a bump returns its cell's count before it;
- `read_cnt`, `bump_cnt`: the counts after it are `cntBump`'s;
- `runOp_bc`: an instruction keeps the bytecode counts (the pass advances its pc's before the
  instruction, `opFrom`).
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open ProverAsm.Model.Trace (esCnt esBc cntBump readCountsN rowCounts countsOf rowCounts_one
  rowCounts_three esCnt_append esBc_append)

open ProverAsm.Model.Execute (Mem Run Plan Op runOp OkP okP_bind okP_any okP_pure okP_throw
  GPowTable)
open LeanVM.Semantics (KeccakState)

@[expose] public section

variable {T : Type}

/-- A read returns its cell's count before it. -/
theorem read_count_cnt (m : Mem T) (c : Nat) : (m.read c).2.1 = m.cnt c :=
  congrFun (ProverAsm.Model.Execute.Mem.cnt_ensure (m := m) c) c

/-- A read advances its cell's count. -/
theorem read_cnt (m : Mem T) (c : Nat) : (m.read c).2.2.cnt = cntBump m.cnt c := by
  rw [ProverAsm.Model.Execute.Mem.cnt_read]
  funext i
  unfold cntBump
  split_ifs with h
  · subst h; rfl
  · simp

/-- A bump returns its cell's count before it. -/
theorem bump_count (m : Mem T) (c : Nat) : (m.bump c).1 = m.cnt c :=
  congrFun (ProverAsm.Model.Execute.Mem.cnt_ensure (m := m) c) c

/-- A bump advances its cell's count. -/
theorem bump_cnt (m : Mem T) (c : Nat) : (m.bump c).2.cnt = cntBump m.cnt c := by
  rw [ProverAsm.Model.Execute.Mem.cnt_bump]
  funext i
  unfold cntBump
  split_ifs with h
  · subst h; rfl
  · simp

/-- Step through an instruction's binds to its result. -/
local macro "bc_auto" : tactic => `(tactic| repeat' (first
  | with_reducible exact okP_throw _
  | with_reducible refine okP_bind (okP_any _) fun _ _ ↦ ?_
  | ((with_reducible refine okP_pure ?_); rfl)
  | split))

/-- **An instruction keeps the bytecode counts.** -/
theorem runOp_bc [GPowTable T] {plan : Plan} {ks : Array KeccakState} {m : Mem T} {r : Run}
    {op : Op} {m' : Mem T} {r' : Run} {ks' : Array KeccakState}
    (h : runOp plan ks m r op = .ok (m', r', ks')) : r'.bytecodeCount = r.bytecodeCount := by
  revert h
  suffices OkP (fun y : Mem T × Run × Array KeccakState ↦ y.2.1.bytecodeCount = r.bytecodeCount)
      (runOp plan ks m r op) from this (m', r', ks')
  cases op with
  | xor a b c =>
    rw [ProverAsm.Model.Execute.runOp_xor, ProverAsm.Model.Execute.runArith_eq]
    simp only [ProverAsm.Model.Execute.arithTail, ↓reduceIte, pure_bind, bind_assoc]
    bc_auto
  | mul a b c =>
    rw [ProverAsm.Model.Execute.runOp_mul, ProverAsm.Model.Execute.runArith_eq]
    simp only [ProverAsm.Model.Execute.arithTail, Bool.false_eq_true, ↓reduceIte, bind_assoc,
      pure_bind]
    bc_auto
  | set o k =>
    simp only [runOp]
    bc_auto
  | deref o1 o2 o3 mode =>
    rw [ProverAsm.Model.Execute.runOp_deref]
    simp only
    bc_auto
  | jump c d f =>
    simp only [runOp]
    bc_auto
  | keccak mo tail b8 cap out x flags =>
    simp only [runOp]
    bc_auto

end

end ProverX64V3Clmul.Execute.WalkMem
