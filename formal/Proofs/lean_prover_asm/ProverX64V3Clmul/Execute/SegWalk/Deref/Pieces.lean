module

public import ProverX64V3Clmul.Execute.SegWalk.Deref.Mid
public import ProverX64V3Clmul.Execute.SegWalk.RowKit.Bump.Plan

/-!
# `walk::<Segment>`'s `Deref` handler (x86-64): the pieces' contracts

Each piece runs from its entry cut under its precondition (`Mid.lean`'s table) to the next
piece's entry under the next precondition, along the model's `deref_read`:

- `read` (`ReadSpec`, 4602 to 5456): `a1 = fp + o1` against `MAX_CELLS` (`ExecError::new`, the
  exit 9660), `read(a1)` inlined (`over`, the pending counts' `grow_one`), `p.as_base()`
  (`ExecError::new`, the exit 10190): `readE`;
- `a2` (`A2Spec`, 5456 to 6485): `g_log_below(p, MAX_CELLS)` (`GLog.derefA`), `+ o2` below
  `MAX_CELLS`, else `p · g^o2` (the carry-less square-and-multiply loop, 6312 to 6361) and
  `g_log_below` of it (`GLog.derefB`), a miss through `ExecError::new` to the exit 9580: `a2Res`;
- `a3` (`A3Spec`, 6485 to 6503): `a3 = fp + o3` against `MAX_CELLS` (`ExecError::new`, the exit
  9884): `cellAt`;
- `write` (`WriteSpec`, 6503 to 8317): the mode's write, `writeOf`;
- `bumps` (`BumpsSpec`, 8317 to the back edge 9534): `bump(a2)`, `bump(a3)`, `row(3)` inlined,
  the pc advanced: `bumpsRow`.

Each is under a run `E` and may also end at a stop entry. Composed, they give the handler's `Spec` (`Assemble.lean`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Deref

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open LeanVM LeanVM.Parameters LeanVM.Semantics
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Execute (maxCells Fault cellAt)

@[expose] public section

/-- The read's error exits, after `ExecError::new`: `a1`'s `OutOfMemory`, `p`'s
`WildPointer`. -/
def readErrExits : List Nat := [9660, 10190]

/-- **`read`'s contract**, the code placed at `k`: from the handler's entry (4602) under `OpPre`,
`DerefFrame` and the op `DerefAt`, the machine's counts `3` below `2^32`: `a2`'s entry (5456) with
`readE`'s result, an error exit with its fault, or a stop entry. -/
def ReadSpec [Host] (E : RunCfg) (k : Nat) (c : OpCtx) (o1 o2 o3 : Nat) (mode : DerefMode) : Prop :=
  OpPre c → DerefFrame c → DerefAt c o1 o2 o3 mode → CountsFit 3 c.s →
    Eventually E.tr
      (fun st ↦
        (st.pc = Host.addrOf (k + 5456) ∧ ∃ pAddr p s1, readE c.s c.fp o1 = .ok (pAddr, p, s1) ∧
          A2Pre c o2 o3 mode pAddr p s1 st.data) ∨
        (∃ e ∈ readErrExits, st.pc = Host.addrOf (k + e) ∧ ∃ f, readE c.s c.fp o1 = .error f ∧
          OpErrOut c (fw c) (faultTag f) e st.data) ∨ E.Stp st)
      ⟨c.m0, Host.addrOf (k + 4602)⟩

/-- **`a2`'s contract**: from 5456 under `A2Pre`, `a3`'s entry (6485) with `a2Res`'s cell and
machine, the error exit (9580) with its `WildPointer`, or a stop entry. The segment's lists have room. -/
def A2Spec [Host] (E : RunCfg) (k : Nat) (c : OpCtx) : Prop :=
  ∀ o2 o3 mode pAddr p s m, A2Pre c o2 o3 mode pAddr p s m → Room E s 1 1 →
    Eventually E.tr
      (fun st ↦
        (st.pc = Host.addrOf (k + 6485) ∧ ∃ a2 s2,
          a2Res (s.gLogBelow pAddr maxCells) pAddr o2 p = .ok (a2, s2) ∧
          A3Pre c o3 mode a2 s2 st.data) ∨
        (st.pc = Host.addrOf (k + 9580) ∧ ∃ f,
          a2Res (s.gLogBelow pAddr maxCells) pAddr o2 p = .error f ∧
          OpErrOut c (fw c) (faultTag f) 9580 st.data) ∨ E.Stp st)
      ⟨m, Host.addrOf (k + 5456)⟩

/-- **`a3`'s contract**: from 6485 under `A3Pre`, the write's entry (6503) with `a3 = fp + o3`,
the error exit (9884) with `OutOfMemory`, or a stop entry. -/
def A3Spec [Host] (E : RunCfg) (k : Nat) (c : OpCtx) : Prop :=
  ∀ o3 mode a2 s m, A3Pre c o3 mode a2 s m → Room E s 1 1 →
    Eventually E.tr
      (fun st ↦
        (st.pc = Host.addrOf (k + 6503) ∧ ∃ a3, cellAt c.fp o3 = .ok a3 ∧
          WritePre c mode a2 a3 s st.data) ∨
        (st.pc = Host.addrOf (k + 9884) ∧ cellAt c.fp o3 = .error .outOfMemory ∧
          OpErrOut c (fw c) (faultTag .outOfMemory) 9884 st.data) ∨ E.Stp st)
      ⟨m, Host.addrOf (k + 6485)⟩

/-- **The write's contract**: the pc's `pc + 2` below `2^32` (the code notes `g^(pc + 2)` in the
segment's cache under its `u32`); from 6503 under `WritePre`, the bumps' entry (8317) with the
mode's write done (`writeOf`, at the loop's pc and `fp`), or a stop entry. -/
def WriteSpec [Host] (E : RunCfg) (k : Nat) (c : OpCtx) : Prop :=
  c.pc + 2 < 2 ^ 32 → ∀ mode a2 a3 s m, WritePre c mode a2 a3 s m → Room E s 2 3 →
    Eventually E.tr
      (fun st ↦ (st.pc = Host.addrOf (k + 8317) ∧
        BumpsPre c a2 a3 (writeOf mode c.pc c.fp s a2 a3) st.data) ∨ E.Stp st)
      ⟨m, Host.addrOf (k + 6503)⟩

/-- **The bumps' contract**: from 8317 under `BumpsPre`, the handler's entry under `OpPre`, the pc's
successor, table `3`'s rows (the code stores a fixup's row as a `u32`) and the bytecode count below
`2^32`, the counts with room: the back edge (9534) with the counts and the row done (`bumpsRow`),
its fields the pc, `fp`, the three cells' counts as the bumps found them and the bytecode count, the
pc advanced, `fp` kept, or a stop entry. -/
def BumpsSpec [Host] (E : RunCfg) (k : Nat) (c : OpCtx) : Prop :=
  OpPre c → c.pc + 1 < 2 ^ 32 → c.s.seg.rows 3 < 2 ^ 32 → c.cnt < 2 ^ 32 → CountsFit 3 c.s →
    ∀ a2 a3 s m, BumpsPre c a2 a3 s m → Room E s 1 3 →
    Eventually E.tr
      (fun st ↦ (st.pc = Host.addrOf (k + 9534) ∧
        OpNext c (fw c) (bumpsRow s a2 a3) (c.pc + 1) c.fp 3
          (drowFields c.pc c.fp [ProverAsm.Model.Segments.segCnt c.s (c.fp + opWord c 4 4),
            ProverAsm.Model.Segments.segCnt s a2,
            ProverAsm.Model.Segments.segCnt (RowKit.Bump.sB s a2) a3] c.cnt) st.data) ∨ E.Stp st)
      ⟨m, Host.addrOf (k + 8317)⟩

end

end ProverX64V3Clmul.Execute.SegWalk.Deref
