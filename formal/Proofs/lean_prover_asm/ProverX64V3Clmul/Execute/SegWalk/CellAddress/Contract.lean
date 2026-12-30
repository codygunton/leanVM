module

public import ProverX64V3Clmul.Execute.SegWalk.FrameAddress.Contract
public import ProverX64V3Clmul.Execute.SegWalk.CellAddress.Model

/-!
# `walk::<Segment>`'s `CellAddress` handler (x86-64): its contract

`RHint::CellAddress { ptr, cell }` at `q` (`HintAt`: `ptr`'s `u32` at `4`, `cell`'s at `8`), from
the handler's entry `.LBB520_132` (directive 803) under `HandlerPre`, with `c = fp + cell`,
`p = fp + ptr` and `growPow` the model's `g_grow(c)`, `g_pow(c)` (`CellAddress/Model.lean`):

- `c, p < MAX_CELLS`: at the next hint (directive 250), the machine stepped to
  `put(p, g^c)` after `growPow` (`HandlerNext`), which `cellAddress_step` says is the model's
  `runHintS`;
- `c ≥ MAX_CELLS`: at the error exit `.LBB520_1567` (directive 9716), the machine as at the entry,
  the `ExecError` of `OutOfMemory` at `192(%rsp)`, its first 12 bytes also in RCX and EAX;
- `p ≥ MAX_CELLS`: at the error exit `.LBB520_1550` (directive 9593), the machine after `growPow`,
  the error at `192(%rsp)`, its first 12 bytes also in RAX and EBX;
- or a stop entry, in a callee or at the page table's bounds check.

The handler writes in its frame what `FrameAddress` does (`FrameAddress.fw`): a callee's return
slot, `192(%rsp)` (the error, or the word `g^c` `spread` reads), the fault's tag at `528(%rsp)`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.CellAddress

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverAsm.Model.Execute (maxCells)
open FrameAddress (fw outOfMemoryTag)
open LeanVM.Parameters (ofK)

@[expose] public section

/-- **The hint at `q` is `CellAddress { ptr, cell }`**: `ptr`'s `u32` at `4`, `cell`'s at `8`. -/
def HintAt (d : DataMem) (q : BitVec 64) (ptr cell : Nat) : Prop :=
  WordAt d (q + 4#64) 4 ptr ∧ WordAt d (q + 8#64) 4 cell

/-- The registers `CellAddress` keeps: R15 (it writes RBX, RBP, R12, R13, R14). -/
def kept : List Reg64 := [.r15]

/-- **The error at `192(%rsp)`**, its fault's tag `tag`, its first 8 bytes also in `ra` and the
next 4 in `rb`'s low half, as the error exits read them. -/
def ErrIn (c : HCtx) (ra rb : Reg64) (tag : Nat) (eb : List Region) (m : MachineData) : Prop :=
  ErrStored c tag eb m ∧ WordAt m.dmem (c.R + 192#64) 8 (reg m ra).toNat ∧
    WordAt m.dmem (c.R + 200#64) 4 ((reg m rb).setWidth 32).toNat

/-- **`CellAddress`'s contract**, its code placed at `k`: from the entry (directive 803), the
next hint with `put(fp + ptr, g^(fp + cell))` after `growPow`, an error exit with `OutOfMemory`,
or a stop entry. -/
def Spec [Host] (ρ : RunCfg) (k : Nat) (c : HCtx) (ptr cell : Nat) : Prop :=
  Eventually ρ.tr
    (fun st ↦
      (st.pc = Host.addrOf (k + 250) ∧ c.fp + cell < maxCells ∧ c.fp + ptr < maxCells ∧
        HandlerNext c (fw c) kept
          ((growPow c.s (c.fp + cell)).2.put (c.fp + ptr) (ofK (growPow c.s (c.fp + cell)).1))
          st.data) ∨
      (st.pc = Host.addrOf (k + 9716) ∧ maxCells ≤ c.fp + cell ∧
        ErrOut c (fw c) kept c.s (CellAddress.ErrIn c .rcx .rax outOfMemoryTag) st.data) ∨
      (st.pc = Host.addrOf (k + 9593) ∧ c.fp + cell < maxCells ∧ maxCells ≤ c.fp + ptr ∧
        ErrOut c (fw c) kept (growPow c.s (c.fp + cell)).2 (CellAddress.ErrIn c .rax .rbx outOfMemoryTag)
          st.data) ∨
      ρ.Stp st)
    ⟨c.m0, Host.addrOf (k + 803)⟩

end

end ProverX64V3Clmul.Execute.SegWalk.CellAddress
