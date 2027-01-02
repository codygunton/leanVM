module

public import ProverAsm.Bus.X64.Products.Defs
public import ProverAsm.Runtime.X64.WriteConf

/-!
# The pool tasks' contracts under a run that bounds the writes

Each is its sequential contract (`RmsSpec`, ...) with the program's run replaced by `C : WConf`, which may write the task's
stack, its return address and its outputs (`TaskW`). `C := .seq` is the sequential contract; a pool job's claim is another `C`.
-/

namespace ProverAsm.Bus.X64.Products

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime ProverAsm.Runtime.X64 ProverAsm.Statement ProverAsm.Statement.Commit
open ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Model.Gkr ProverAsm.Contract.Bus.Callees

@[expose] public section

variable [Host] (C : WConf)

/-- `FlushSpec` under `C`: the message's sums and totals. -/
def FlushSpecW (S : Nat) : Prop :=
  ∀ eq msg, SpecW C (Kraken.label! flushLabel) (FlushPre S eq msg) (FlushPost S eq msg) fun m ↦ TaskW S [(reg m .rdi, 480)] m

/-- `RmsSpec` under `C`. -/
def RmsSpecW (S : Nat) : Prop :=
  ∀ R fullPairs identity eq values index inputs, SpecW C (Kraken.label! rmsLabel)
    (RmsPre S R fullPairs identity eq values index inputs)
    (fun m m' ↦ TaskPost S [(reg m .rdi, 96)]
      (fun d ↦ MsgAt d (reg m .rdi) (rmsWindow R fullPairs identity eq values index)) m m')
    fun m ↦ TaskW S [(reg m .rdi, 96)] m

/-- `FoldWindowSpec` under `C`. -/
def FoldWindowSpecW (rt : Runtime) (S : Nat) : Prop :=
  ∀ identity values r base n inputs, SpecW C (Kraken.label! foldWindowLabel)
    (FoldWindowPre rt S identity values r base n inputs)
    (fun m m' ↦ TaskPost S [(reg m .rdx, 24 * (4 * n))]
      (fun d ↦ EsAt d (reg m .rdx) (LayerState.foldedRows values r identity base n).toList) m m')
    fun m ↦ TaskW S [(reg m .rdx, 24 * (4 * n))] m

/-- `FamsSpec` under `C`. -/
def FamsSpecW (rt : Runtime) (S : Nat) : Prop :=
  ∀ pairs rows identity values r identityPairs eq dst index inputs, SpecW C (Kraken.label! famsLabel)
    (FamsPre rt S pairs rows identity values r identityPairs eq dst index inputs)
    (fun m m' ↦
      let res := LayerState.foldAndMessageTask r eq values rows pairs identity identityPairs index
      TaskPost S [(reg m .rdi, 96), famsOut dst r eq values rows pairs identity identityPairs index]
        (fun d ↦ MsgAt d (reg m .rdi) res.2 ∧ EsAt d (off dst (3072 * index)) res.1.toList) m m')
    fun m ↦ TaskW S [(reg m .rdi, 96), famsOut dst r eq values rows pairs identity identityPairs index] m

/-- `VMessageSpec` under `C`. -/
def VMessageSpecW (rt : Runtime) (S : Nat) : Prop :=
  ∀ values ones eq task inputs, SpecW C (Kraken.label! vMessageLabel)
    (VMessagePre rt S values ones eq task inputs)
    (fun m m' ↦ TaskPost S [(reg m .rdi, 96)]
      (fun d ↦ MsgAt d (reg m .rdi) (Vertical.messageTask values ones eq task)) m m')
    fun m ↦ TaskW S [(reg m .rdi, 96)] m

/-- `VFoldSpec` under `C`. -/
def VFoldSpecW (enc : GroupEnc) (rt : Runtime) (S : Nat) : Prop :=
  ∀ inputs r eq dst i inp, SpecW C (Kraken.label! vFoldLabel) (VFoldPre rt S inputs r eq dst i inp)
    (fun m m' ↦ TaskPost S ((reg m .rdi, 288) :: (vfoldGroups inputs i).map (vfoldOut dst))
      (fun d ↦ EsAt d (reg m .rdi) ((List.finRange 3).flatMap fun t ↦ List.ofFn (vfoldValue inputs r eq i t)) ∧
        ∀ j ∈ vfoldGroups inputs i,
          BytesAt d (vfoldOut dst j).1 (enc.enc (Vertical.foldGroup inputs (Vertical.splat r) j.1 j.2))) m m')
    fun m ↦ TaskW S ((reg m .rdi, 288) :: (vfoldGroups inputs i).map (vfoldOut dst)) m

end

public section
variable [Host]

theorem _root_.ProverAsm.Contract.Bus.Callees.FlushSpec.toW {S : Nat} (h : FlushSpec S) : FlushSpecW .seq S := fun eq msg => Spec.toW (h eq msg)

omit [Host] in
/-- The bytes `flush` writes, its message at `a`. -/
theorem flushW_sub {m : MachineData} {S : Nat} {a q : BitVec 64} (ha : reg m .rdi = a) (h : TaskW S [(reg m .rdi, 480)] m q) :
    InRange a 480 q ∨ scratchRet m S q := by
  rcases h with h | ⟨r, hr, h⟩
  · exact .inr h
  · rw [List.mem_singleton] at hr
    subst hr
    rw [← ha]
    exact .inl h

omit [Host] in
/-- The bytes `memcpy` and `memset` write. -/
theorem copyW_sub {m : MachineData} {S n : Nat} {a q : BitVec 64} (ha : reg m .rdi = a) (hn : (reg m .rdx).toNat = n) (h : CopyMem S m q) :
    InRange a n q ∨ scratchRet m S q := by
  rw [← ha, ← hn]
  exact h

end

end ProverAsm.Bus.X64.Products
