module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Contract

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `cells`: its contract

The handler's first piece (`pieceAt`), from its entry `.LBB520_809` (directive 4510) under
`OpPre`: the three cells `aa = fp + a`, `ab = fp + b`, `ac = fp + c` of the op (`ArithAt`), each
checked against `MAX_CELLS` (the model's `cell_at`, `arith_step`):

- all three below: at `back`'s entry `.LBB520_821` (directive 4567) in `BackPre`: memory changed
  only in the frame (`48(%rsp)` and the tag at `112`), R12 `aa`, RBP `ab`, `ac` at `48(%rsp)`,
  DIL the tag, R10 the segment;
- one past it: at its error exit (`9660`, `9927`, `9884`, after `ExecError::new`) with the
  `OutOfMemory` error (`OpErrOut`), the model's `.error .outOfMemory`;
- or a stop entry, in `ExecError::new`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverAsm.Model.Execute (maxCells Fault)

@[expose] public section

/-- What `cells` writes on its way to `back`: `ac` at `48(%rsp)`, the tag at `112(%rsp)`. -/
def cellsW (c : OpCtx) (p : BitVec 64) : Prop :=
  InRange (c.R + 48#64) 8 p ∨ InRange (c.R + 112#64) 1 p

/-- **At `back`'s entry** (directive 4567, `.LBB520_821`), the cells computed: the handler's end
so far (`OpEnd`), memory kept and changed only in `cellsW` since the entry, R10 the segment, R12
`aa`, RBP `ab`, `ac` at `48(%rsp)`, the tag at `112(%rsp)` and in DIL. -/
structure BackPre [Kraken.Labels] (c : OpCtx) (isXor : Bool) (aa ab ac : Nat) (m : MachineData) :
    Prop extends OpEnd c (fw c) m where
  kept : Kept c.m0.dmem m.dmem
  same : ∀ p, ¬ cellsW c p → m.dmem.get? p = c.m0.dmem.get? p
  r10 : reg m .r10 = c.sa
  r12 : (reg m .r12).toNat = aa
  rbp : (reg m .rbp).toNat = ab
  acW : WordAt m.dmem (c.R + 48#64) 8 ac
  tag : WordAt m.dmem (c.R + 112#64) 1 (tagOf isXor)
  dil : (reg m .rdi).toNat % 256 = tagOf isXor

/-- The cells' error exits, after `ExecError::new` (`a`, `b`, `c`). -/
def cellsErrExits : List Nat := [9660, 9927, 9884]

/-- The three cells are below `MAX_CELLS`. -/
def CellsOk (fp a b c' : Nat) : Prop := fp + a < maxCells ∧ fp + b < maxCells ∧ fp + c' < maxCells

/-- **`cells`' contract**, the code placed at `k`: from the handler's entry (4510), `back`'s
entry with the cells, an error exit with `OutOfMemory`, or a stop entry. -/
def CellsSpec [Host] (k : Nat) (c : OpCtx) (isXor : Bool) (a b c' : Nat) : Prop :=
  Eventually (step1 Host.exe)
    (fun st ↦
      (st.pc = Host.addrOf (k + 4567) ∧ CellsOk c.fp a b c' ∧
        BackPre c isXor (c.fp + a) (c.fp + b) (c.fp + c') st.data) ∨
      (∃ e ∈ cellsErrExits, st.pc = Host.addrOf (k + e) ∧ ¬ CellsOk c.fp a b c' ∧
        OpErrOut c (fw c) (faultTag .outOfMemory) e st.data) ∨ AtStop st)
    ⟨c.m0, Host.addrOf (k + 4510)⟩

end

end ProverX64V3Clmul.Execute.SegWalk.Arith
