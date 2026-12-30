module

public import ProverX64V3Clmul.Execute.SegWalk.Jump.Mid
public import ProverX64V3Clmul.Execute.SegWalk.Jump.Cells.Contract
public import ProverX64V3Clmul.Execute.SegWalk.OnStep
public import ProverX64V3Clmul.Execute.SegWalk.RunStep

/-!
# `walk::<Segment>`'s `Jump` handler (x86-64): the pieces' contracts

After `cells` (`CellsSpec`, `Cells/Contract.lean`), each piece runs from its entry cut under its
precondition to the next piece's entry under the next precondition (`Mid.lean`'s table), along
the model's `jumpRun` (`jumpRun_reads`):

- `reads` (`ReadsSpec`, 4830 to 4868): `{closure#17}` ×3 (`read` then `inK`), `readsE`; a fault
  through `ExecError::new` to the exit 10053;
- `row` (`RowSpec`, 4868 to 5153): `Machine::row(4)` inlined, the pending counts drained into the
  fixups, the row pushed to table `4`;
- `tail` (`TailSpec`, 5153 to the back edge 9534): `c = 0`, the pc advanced; else (`TakenSpec`,
  from 5155) the two logarithms inlined (`GLog.jumpD`, `GLog.jumpF`: the shared index's probe, the
  cache's, `GPow::find` and the cache's insert), `branchE`; a miss through `ExecError::new` to the
  exit 9580 (`.LBB520_1586`).

The machine `s` between two pieces has the segment's own ranges (`SameRanges`) and a sound cache (`CacheSound`).
Each may also end at a stop entry. Composed, they give the handler's `Spec` (`Assemble.lean`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Jump

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open LeanVM LeanVM.Parameters LeanVM.Semantics
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Execute (maxCells Fault Plan Run)

@[expose] public section

/-- Where the program's length lies: the program's `16`. -/
def lenAddr (c : OpCtx) : BitVec 64 := BitVec.ofNat 64 c.prog + 16#64

/-- **The program's length**, the word at the program's `16` (`ops.len()`), which `jumpD`'s
bound reads: at most `MAX_INDEX` (`GPow::find`'s bound), not wrapping, apart from the frame, the
segment and the `GPow`; none of its bytes the runtime's, the callees' stack, the machine's, `TABLE`'s
or the rows', so that the handler's step keeps it. -/
structure PlanLen [Kraken.Labels] (c : OpCtx) (plan : Plan) : Prop where
  word : WordAt c.m0.dmem (lenAddr c) 8 plan.prog.size
  le : plan.prog.size ≤ ProverAsm.Model.Hints.maxIndex
  noWrap : NoWrap (lenAddr c) 8
  apart : Apart (lenAddr c) 8 (c.R - 8#64) frameRegBytes ∧ Apart (lenAddr c) 8 c.sa segBytes ∧
    Apart (lenAddr c) 8 c.ga gpowBytes
  off : ∀ i < 8, ¬ c.σ.own (lenAddr c + BitVec.ofNat 64 i) ∧
    ¬ scratchRet c.m0 (c.S + 8) (lenAddr c + BitVec.ofNat 64 i) ∧
    ¬ SegW c.sa c.h c.s.seg c.pg c.n (lenAddr c + BitVec.ofNat 64 i) ∧
    ¬ TableMem c.tb (lenAddr c + BitVec.ofNat 64 i) ∧
    ¬ InRegions (rowBlocks c.rs) (lenAddr c + BitVec.ofNat 64 i)

/-- **`reads`' contract**, the code placed at `k`: from the reads' entry (4830) under `CellsDone`,
the handler's entry under `OpPre` and `JumpFrame`, the cells below `MAX_CELLS`, the machine's
counts `3` below `2^32`: the row's entry (4868) with the three words in `K` and the machine after
(`readsE`), the error exit (10053) with a read's fault, or a stop entry. -/
def ReadsSpec [Host] (E : RunCfg) (k : Nat) (c : OpCtx) : Prop :=
  ∀ ac ad af m, OpPre c → JumpFrame c → ac < maxCells → ad < maxCells → af < maxCells →
    Room E c.s 1 4 → CountsFit 3 c.s → [ac, ad, af] = cellsOf c → CellsDone c ac ad af m →
    Eventually E.tr
      (fun st ↦
        (st.pc = Host.addrOf (k + 4868) ∧ ∃ cv d f s3, readsE c.s ac ad af = .ok ((cv, d, f), s3) ∧
          RowPre c cv d f s3 st.data) ∨
        (st.pc = Host.addrOf (k + 10053) ∧ ∃ e, readsE c.s ac ad af = .error e ∧
          OpErrOut c (fw c) (faultTag e) 10053 st.data) ∨ E.Stp st)
      ⟨m, Host.addrOf (k + 4830)⟩

/-- **`row`'s contract**: from 4868 under `RowPre`, the read-only data outside the rows' blocks
(the push writes table `4`'s blocks; `SegOn` after it), the table's rows below `2^32` (the code
stores a fixup's row as a `u32`), as its bytecode count: 5153 with `row(4)` done and the row pushed (`Tail`), or a stop
entry. -/
def RowSpec [Host] (E : RunCfg) (k : Nat) (c : OpCtx) : Prop :=
  ∀ cv d f s m, OpPre c → SegMem.SameRanges c.s s → Room E s 1 1 → (∀ p, RoByte p → ¬ InRegions (rowBlocks c.rs) p) →
    s.seg.rows 4 < 2 ^ 32 → c.cnt < 2 ^ 32 → RowPre c cv d f s m →
    Eventually E.tr
      (fun st ↦ (st.pc = Host.addrOf (k + 5153) ∧ Tail c cv d f (s.row 4) st.data) ∨ E.Stp st)
      ⟨m, Host.addrOf (k + 4868)⟩

/-- **The taken branch's contract** (`c ≠ 0`): from 5155 under `Tail`, the program's length at
the entry: the back edge (9534) with `takenE`'s machine and run (`jumpD`'s
logarithm the pc in EBP, `jumpF`'s the `fp` at `124(%rsp)`), the error exit (9580) with
`NotAGPower`, or a stop entry. -/
def TakenSpec [Host] (E : RunCfg) (k : Nat) (c : OpCtx) (plan : Plan) (ks : Array KeccakState) (r : Run) :
    Prop :=
  ∀ cv d f s m, OpPre c → SegMem.SameRanges c.s s → Room E s 1 1 → CacheSound s → PlanLen c plan → cv ≠ 0 → Tail c cv d f s m →
    Eventually E.tr
      (fun st ↦
        (st.pc = Host.addrOf (k + 9534) ∧ ∃ r' s', takenE plan ks r d f s = .ok ((r', ks), s') ∧
          OpNext c (fw c) s' r'.pc r'.fp 4 (rowFs c) st.data) ∨
        (st.pc = Host.addrOf (k + 9580) ∧ ∃ e, takenE plan ks r d f s = .error e ∧
          OpErrOut c (fw c) (faultTag e) 9580 st.data) ∨ E.Stp st)
      ⟨m, Host.addrOf (k + 5155)⟩

/-- **`tail`'s contract**: from 5153 under `Tail`, the program's length at the entry, the pc's
successor below `2^32`, the run `r` the walk's (its pc and `fp` the frame's): the
back edge (9534) with `branchE`'s machine and run, the error exit (9580) with `NotAGPower`, or a
stop entry. -/
def TailSpec [Host] (E : RunCfg) (k : Nat) (c : OpCtx) (plan : Plan) (ks : Array KeccakState) (r : Run) :
    Prop :=
  ∀ cv d f s m, OpPre c → SegMem.SameRanges c.s s → Room E s 1 1 → CacheSound s → PlanLen c plan → c.pc + 1 < 2 ^ 32 → r.pc = c.pc → r.fp = c.fp →
    Tail c cv d f s m →
    Eventually E.tr
      (fun st ↦
        (st.pc = Host.addrOf (k + 9534) ∧ ∃ r' s', branchE plan ks r cv d f s = .ok ((r', ks), s') ∧
          OpNext c (fw c) s' r'.pc r'.fp 4 (rowFs c) st.data) ∨
        (st.pc = Host.addrOf (k + 9580) ∧ ∃ e, branchE plan ks r cv d f s = .error e ∧
          OpErrOut c (fw c) (faultTag e) 9580 st.data) ∨ E.Stp st)
      ⟨m, Host.addrOf (k + 5153)⟩

end

end ProverX64V3Clmul.Execute.SegWalk.Jump
