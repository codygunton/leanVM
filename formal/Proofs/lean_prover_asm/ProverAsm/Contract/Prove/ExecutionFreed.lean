module

public import ProverAsm.Contract.Prove.Execution
public import ProverX64V3Clmul.KeccakGkr.Blocks

/-!
# `prove_execution`'s contract, with the blocks that it frees

`ProveExecutionPostM` (`Contract/Prove/Execution.lean`) does not hold of the code. It says that each byte that the
runtime owns at the end was its own or not data memory at the entry, and the same of the result's blocks. The run's and
the lanes' blocks are live at the entry, so their bytes are neither, and the code frees them. With unconstrained reads,
the result's block is even one of the run's.

`ProveExecutionFreedPost` names the freed blocks `F`, all of them the run's or the lanes':

- the runtime's memory at the end is its own of the entry, memory that was not data memory, or in a block of `F`
  (`Source`), and only the bytes of `F` and the runtime's own may leave data memory;
- a block that was live at the entry and is not in `F` stays live;
- a block of the result is one of the run's or the lanes' that is not freed, or lies in `Source` bytes;
- with unconstrained reads, the freed blocks and the result's are all of the run's and the lanes' blocks: none is lost.

`ProveExecutionFreedPre` adds to `ProveExecutionPre` that the objects are apart (`ObjsApart`): the code frees the run's
blocks while the result, the run and the lanes' `Vec` are in use.
-/

namespace ProverAsm.Contract.Prove

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Model.End ProverAsm.Statement ProverX64V3Clmul.Shim
open ProverX64V3Clmul.KeccakGkr (InBlocks)
open LeanVM LeanVM.Prover ProverAsm.Model.Orch

@[expose] public section

/-- **A byte that the runtime may come to own or hand out in a call** from `m`, the runtime at `σ`: its own, not data
memory, or in a block that the call frees (`Fd`). -/
def Source (σ : RtState) (m : MachineData) (Fd : HeapBlock → Prop) (p : BitVec 64) : Prop :=
  σ.own p ∨ (m.dmem.get? p).isNone ∨ ∃ b, Fd b ∧ InRange b.1 b.2 p

/-- **The three objects of `prove_execution` are apart**: the run (RDX), the lanes' `Vec` (RCX) and the result (RDI),
from each other, from the GOT slots and from the blocks `bs`, each of them listed once. -/
structure ObjsApart [Kraken.Labels] (bs : List HeapBlock) (m : MachineData) : Prop where
  pair : [((reg m .rdx, 296) : HeapBlock), (reg m .rcx, 24), (reg m .rdi, 296)].Pairwise
    fun o o' ↦ Apart o.1 o.2 o'.1 o'.2
  got : ∀ o ∈ [((reg m .rdx, 296) : HeapBlock), (reg m .rcx, 24), (reg m .rdi, 296)], GotApart o.1 o.2
  blocks : ∀ b ∈ bs, ∀ i < b.2, ∀ o ∈ [((reg m .rdx, 296) : HeapBlock), (reg m .rcx, 24), (reg m .rdi, 296)],
    ¬ InRange o.1 o.2 (b.1 + BitVec.ofNat 64 i)
  nodup : bs.Nodup

/-- `prove_execution`'s precondition: `ProveExecutionPre`, the objects apart. -/
def ProveExecutionFreedPre [Kraken.Labels] {Trace Block : Type} (PR : ProgramRepr) (XR : ExecRepr Trace Block)
    (rt : Runtime) (S : Nat) (σ : RtState) (x : Input) (program : ProverAsm.Model.Shim.Program) (bl : List HeapBlock)
    (e : Execution (EntryTypes Trace Block)) (ks : Blocks) (ebl kbl : List HeapBlock) (ρ : Nat) (m : MachineData) :
    Prop :=
  ProveExecutionPre PR XR rt S σ x program bl e ks ebl kbl ρ m ∧ ObjsApart (ebl ++ kbl) m

/-- **`prove_execution`'s postcondition**: the runtime from `σ` to some `σ'`, the blocks `F` of the run's and the
lanes' freed, memory changed in the slot, the moved run and `Vec` and their blocks; every other live block that is not
empty still live; the slot holds `proveExecBytes` (`ResultAt`), each of its blocks `rbl` one that the call was given and
did not free, or new. With unconstrained reads, each block that the call was given is freed or the result's. -/
def ProveExecutionFreedPost [Kraken.Labels] {Trace Block : Type} (C : Callees (EntryTypes Trace Block)) (rt : Runtime)
    (S : Nat) (σ : RtState) (x : Input) (program : ProverAsm.Model.Shim.Program)
    (e : Execution (EntryTypes Trace Block)) (ks : Blocks) (ebl kbl : List HeapBlock) (ρ : Nat) (m m' : MachineData) :
    Prop :=
  let res := reg m .rdi
  ∃ σ' F, RtPostRel rt S σ σ' (fun p ↦ InRange res 296 p ∨ InRange (reg m .rdx) 296 p ∨ InRange (reg m .rcx) 24 p ∨
      ∃ b ∈ ebl ++ kbl, InRange b.1 b.2 p) (InBlocks F) m m' ∧
    (∀ b ∈ F, b ∈ ebl ++ kbl) ∧ (∀ p, σ'.own p → Source σ m (· ∈ F) p) ∧ m'.df = false ∧
    SlotsKept σ' [(res, 296), (reg m .rdx, 296), (reg m .rcx, 24)] ∧
    (∀ b ∈ σ.live, 0 < b.2 → b ∉ F → b ∈ σ'.live) ∧
    ∃ rbl, ResultAt (fun e : (EntryTypes Trace Block).ExecError ↦ e.pc)
        (fun e : (EntryTypes Trace Block).ExecError ↦ e.fault) (fieldOf m'.dmem res) m'.dmem
        (proveExecBytes C x.prog x.input program e ks ρ) rbl ∧ rbl.Nodup ∧
      (∀ b ∈ rbl, 0 < b.2 ∧ b ∈ σ'.live ∧
        (b ∈ ebl ++ kbl ∧ b ∉ F ∨ ∀ i < b.2, Source σ m (· ∈ F) (b.1 + BitVec.ofNat 64 i))) ∧
      (e.unconstrainedReads ≠ [] → ∀ b ∈ ebl ++ kbl, b ∈ F ∨ b ∈ rbl)

/-- **`prove_execution`'s contract** on the input `x`, for the run `e` and the lanes `ks` that `execute_with` returns
on `program`, as in `ProveExecutionSpec`. -/
def ProveExecutionFreedSpec [Host] {Trace Block : Type} (PR : ProgramRepr) (C : Callees (EntryTypes Trace Block))
    (XR : ExecRepr Trace Block) (rt : Runtime) (S : Nat) (x : Input) : Prop :=
  ∀ σ program bl e ks ebl kbl ρ,
    C.executeWith program program.decoded.witness (x.input.word0, x.input.word1) = (.ok e, ks) →
    SpecOrAlloc (Kraken.label! proveExecutionLabel) (ProveExecutionFreedPre PR XR rt S σ x program bl e ks ebl kbl ρ)
      (ProveExecutionFreedPost C rt S σ x program e ks ebl kbl ρ)

end

end ProverAsm.Contract.Prove
