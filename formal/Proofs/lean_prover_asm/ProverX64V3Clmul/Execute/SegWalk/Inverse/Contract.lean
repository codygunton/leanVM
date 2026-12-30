module

public import ProverX64V3Clmul.Execute.SegWalk.CellAddress.Contract
public import ProverX64V3Clmul.Execute.SegWalk.PutEach.Contract
public import ProverX64V3Clmul.Execute.SegWalk.Inverse.Model

/-!
# `walk::<Segment>`'s `Inverse` handler (x86-64): its contract

`RHint::Inverse { value, dst }` at `q` (`HintAt`: `value`'s `u32` at `4`, `dst`'s at `8`), from
the handler's entry `.LBB520_38` (directive 310) under `HandlerPre`, with `a = fp + value`,
`p = fp + dst` (`execute.rs:1241`; `Inverse/Model.lean`):

- `a, p < MAX_CELLS`: at the next hint (directive 250), the machine stepped to
  `put(p, v⁻¹ or 0)` after `observe(a)` (`HandlerNext`), the model's `runHintS`
  (`inverse_step`);
- `a ≥ MAX_CELLS`: at the error exit `.LBB520_1550` (directive 9593), the machine as at the entry;
- `p ≥ MAX_CELLS`: at the same exit, the machine after `observe(a)`;
- or a stop entry, in a callee or at the page table's bounds check.

The error's first 12 bytes are in RAX and EBX at `9593` (`CellAddress.ErrIn`). The handler writes
in its frame (`fw`) a callee's return slot, `32(%rsp)` to `64(%rsp)` (the norm's factor `m`, the
inverse's lanes), the error or the inverse at `192(%rsp)`, the fault's tag at `528(%rsp)`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Inverse

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverAsm.Model.Execute (maxCells)
open FrameAddress (outOfMemoryTag)
open PutEach (frameW)
open CellAddress (ErrIn)

@[expose] public section

/-- **The hint at `q` is `Inverse { value, dst }`**: `value`'s `u32` at `4`, `dst`'s at `8`. -/
def HintAt (d : DataMem) (q : BitVec 64) (value dst : Nat) : Prop :=
  WordAt d (q + 4#64) 4 value ∧ WordAt d (q + 8#64) 4 dst

/-- What the handler writes in its frame, offsets from `R`. -/
def fwRs : List (Nat × Nat) := [(32, 8), (40, 8), (48, 16), (192, errBytes), (528, 4)]

/-- What the handler writes in its frame. -/
def fw (c : HCtx) : BitVec 64 → Prop := frameW c fwRs

/-- The registers `Inverse` keeps: R15. -/
def kept : List Reg64 := [.r15]

/-- **`Inverse`'s contract**, its code placed at `k`. -/
def Spec [Host] (ρ : RunCfg) (k : Nat) (c : HCtx) (value dst : Nat) : Prop :=
  Eventually ρ.tr
    (fun st ↦
      (st.pc = Host.addrOf (k + 250) ∧ c.fp + value < maxCells ∧ c.fp + dst < maxCells ∧
        HandlerNext c (fw c) kept
          ((c.s.observe (c.fp + value)).2.put (c.fp + dst)
            (invOr0 (c.s.observe (c.fp + value)).1.word)) st.data) ∨
      (st.pc = Host.addrOf (k + 9593) ∧ maxCells ≤ c.fp + value ∧
        ErrOut c (fw c) kept c.s (CellAddress.ErrIn c .rax .rbx outOfMemoryTag) st.data) ∨
      (st.pc = Host.addrOf (k + 9593) ∧ c.fp + value < maxCells ∧ maxCells ≤ c.fp + dst ∧
        ErrOut c (fw c) kept (c.s.observe (c.fp + value)).2 (CellAddress.ErrIn c .rax .rbx outOfMemoryTag)
          st.data) ∨
      ρ.Stp st)
    ⟨c.m0, Host.addrOf (k + 310)⟩

end

end ProverX64V3Clmul.Execute.SegWalk.Inverse
