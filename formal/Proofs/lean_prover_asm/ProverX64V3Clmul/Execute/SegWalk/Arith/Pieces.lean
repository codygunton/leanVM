module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Mid
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Cells.Contract
public import ProverX64V3Clmul.Execute.SegWalk.Ranges

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64): the pieces' contracts

Each piece of `pieceAt` (`Arith/Contract.lean`) runs from its entry cut under its precondition to
the next piece's entry under the next precondition, along the model's `arithRun`
(`arithRun_eq`): `cells` (`CellsSpec`, `Cells/Contract.lean`), then

| piece | entry | precondition | to | postcondition |
|---|---|---|---|---|
| `back` (`BackSpec`) | 4567 | `BackPre` | 8895 / 9807 | `ReadsPre` at `backRun`'s machine / its fault |
| `reads` (`ReadsSpec`) | 8895 | `ReadsPre` | 9167 | `PutPre` at `readsOut`, the value `arithVal` |
| `put` (`PutSpec`) | 9167 | `PutPre` | 9257 | `RowPre` at `put` |
| `row` (`RowSpec`) | 9257 | `RowPre` | 9534 | `OpNext` at `rowOut`, the pc advanced |

Each may also end at a stop entry. Composed, they give the handler's `Spec` (`Assemble.lean`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open LeanVM LeanVM.Parameters LeanVM.Semantics
open ProverAsm.Model.Execute (Machine Run)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Execute (maxCells)

@[expose] public section

/-- **`back`'s contract**, the code placed at `k`: from `back`'s entry (directive 4567) under
`BackPre`, the handler's entry under `OpPre` and `ArithFrame`, the cells below `MAX_CELLS`, the machine's counts `3` below `2^32`: `reads`'
entry (8895) at the machine `backRun` leaves, the back-solve's error exit (`.LBB520_1575`, 9807)
with its fault, or a stop entry. -/
def BackSpec [Host] (ρ : RunCfg) (k : Nat) (c : OpCtx) (isXor : Bool) : Prop :=
  ∀ aa ab ac m, OpPre c → ArithFrame c → aa < maxCells → ab < maxCells → ac < maxCells →
    BackPre c isXor aa ab ac m → CountsFit 3 c.s → Room ρ c.s 6 4 →
    Eventually ρ.tr
      (fun st ↦
        (st.pc = Host.addrOf (k + 8895) ∧ ∃ s1, backRun isXor aa ab ac c.s = .ok ((), s1) ∧
          ReadsPre c isXor aa ab ac s1 st.data) ∨
        (st.pc = Host.addrOf (k + 9807) ∧ ∃ f, backRun isXor aa ab ac c.s = .error f ∧
          OpErrOut c (fw c) (faultTag f) 9807 st.data) ∨ ρ.Stp st)
      ⟨m, Host.addrOf (k + 4567)⟩

/-- **`reads`' contract**: from 8895 under `ReadsPre`, the machine of the entry's ranges, `put`'s entry (9167) with `read a`,
`read b` done and their sum (`XOR`) or product (`MUL`) to put, or a stop entry. -/
def ReadsSpec [Host] (ρ : RunCfg) (k : Nat) (c : OpCtx) (isXor : Bool) : Prop :=
  ∀ aa ab ac s m, OpPre c → SegMem.SameRanges c.s s → aa < maxCells → Room ρ s 1 2 → ReadsPre c isXor aa ab ac s m →
    Eventually ρ.tr
      (fun st ↦ (st.pc = Host.addrOf (k + 9167) ∧
        PutPre c isXor ac (cnts2 s aa ab) (readsOut s aa ab).2.2
          (arithVal isXor (readsOut s aa ab).1 (readsOut s aa ab).2.1) st.data) ∨ ρ.Stp st)
      ⟨m, Host.addrOf (k + 8895)⟩

/-- **`put`'s contract**: from 9167 under `PutPre`, `row`'s entry (9257) with `put(c, v)` done,
or a stop entry. -/
def PutSpec [Host] (ρ : RunCfg) (k : Nat) (c : OpCtx) (isXor : Bool) : Prop :=
  ∀ ac ks s v m, OpPre c → SegMem.SameRanges c.s s → Room ρ s 1 1 → PutPre c isXor ac ks s v m →
    Eventually ρ.tr
      (fun st ↦ (st.pc = Host.addrOf (k + 9257) ∧ RowPre c isXor ac ks (s.put ac v) st.data) ∨
        ρ.Stp st)
      ⟨m, Host.addrOf (k + 9167)⟩

/-- **`row`'s contract**: from 9257 under `RowPre`, the back edge (9534) with `put_counted`'s
count and the row done (`rowOut`), the pc advanced (below `2^32`, as the code's `u32`), `fp`
kept, or a stop entry. The handler's entry `OpPre` gives the loop's pc and `fp` in the frame,
which the piece reads (`Mid` keeps them); the row's fields are they, the reads' counts `ks`, `ac`'s
count and the bytecode count. The table's rows below `2^32`: the code stores a
fixup's row as a `u32`. -/
def RowSpec [Host] (ρ : RunCfg) (k : Nat) (c : OpCtx) (isXor : Bool) : Prop :=
  OpPre c → c.pc + 1 < 2 ^ 32 → c.s.seg.rows (if isXor then 0 else 1) < 2 ^ 32 →
    c.cnt < 2 ^ 32 → ∀ ac ks s m, SegMem.SameRanges c.s s → Room ρ s 1 2 → RowPre c isXor ac ks s m →
    Eventually ρ.tr
      (fun st ↦ (st.pc = Host.addrOf (k + 9534) ∧
        OpNext c (fw c) (rowOut isXor s ac) (c.pc + 1) c.fp (if isXor then 0 else 1)
          (drowFields c.pc c.fp [ks.1, ks.2, ProverAsm.Model.Segments.segCnt s ac] c.cnt) st.data) ∨ ρ.Stp st)
      ⟨m, Host.addrOf (k + 9257)⟩

end

end ProverX64V3Clmul.Execute.SegWalk.Arith
