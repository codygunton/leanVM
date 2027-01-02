module

public import ProverX64V3Clmul.Whir.Ends
public import ProverAsm.Model.Whir.Induce.Subspace
public import Bridge.ProverAsm.Statement.Commit.X64
public import Bridge.ProverAsm.Statement.TranscriptTier.Layout
public import Bridge.ProverAsm.Statement.Runtime.Libc
public import Bridge.ProverX64V3Clmul.Code.Whir.WhirInduceEvalSkAtVks

/-!
# `whir_induce::eval_sk_at_vks`: its contract (x86-64)

`eval_sk_at_vks(log_n)` gives the values `s_k(v_k)`, `k ≤ log_n`, of the subspace polynomials at their own basis vectors, in a new `Vec<F64>`
(`ProverAsm.Model.Whir.Induce.evalSkAtVks`). It takes two blocks from `malloc` and gives one back.

- `SkPre`: the entry. `SkPost`: the return.
- `SkSpec`: the contract. The ends besides the return are the two refused `malloc`s (`skStage`).
-/

namespace ProverX64V3Clmul.Whir.EvalSk

open NativeRustcX64 ProverAsm.Runtime LeanVM.Parameters
open ProverAsm.Statement (TablesAt tableRegions)
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.TranscriptTier (LiveSwap)
open LeanVM.Protocol.KeccakHash (wordBytes)

@[expose] public section

/-- The function's constants: the lane indices, the strides, and the table of the product. `.LCPI685_0` and `.LCPI685_8` are loaded aligned. -/
def tables : List (Label × List UInt8) :=
  [(".LCPI685_0", [1, 2, 3, 4].flatMap wordBytes), (".LCPI685_7", [0, 1, 2, 3].flatMap wordBytes), (".LCPI685_1", wordBytes 4), (".LCPI685_2", wordBytes 8),
    (".LCPI685_3", wordBytes 12), (".LCPI685_4", wordBytes 63), (".LCPI685_5", wordBytes 1), (".LCPI685_6", wordBytes 16), (".LCPI685_8", nibbleReduceBytes)]

/-- **The entry of `eval_sk_at_vks`**, with `S` bytes of stack: the calling rule, the runtime at `σ`, the C library's fixed bytes in place (`memset` reads them) and off what the
call may write; the result's 24 bytes at RDI; `log_n` in RSI, at most `62`; the constants; all apart. -/
structure SkPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (logN : Nat) (m : MachineData) : Prop where
  data : rt.DataOk (fun p ↦ scratchRet m S p ∨ σ.own p ∨ (m.dmem.get? p).isNone) m.dmem
  rt : RtPre rt S σ m
  rule : CallRule m
  rsi : reg m .rsi = BitVec.ofNat 64 logN
  small : logN ≤ 62
  result : Mapped m.dmem (reg m .rdi) 24
  tables : TablesAt m S tables
  align : (addrOf ".LCPI685_0").toNat % 32 = 0 ∧ (addrOf ".LCPI685_8").toNat % 16 = 0
  apart : RegionsRo σ m S [(reg m .rdi, 24)] (tableRegions EvalSk.tables)

/-- **The return of `eval_sk_at_vks`**: at RDI the `Vec<F64>` of the values, in a fresh live block of its size. No other block came or went; memory changed in the result and in
what the runtime may change. -/
def SkPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (logN : Nat) (m m' : MachineData) : Prop :=
  ∃ σ' ptr, RtPost rt S σ σ' (InRange (reg m .rdi) 24) m m' ∧ NoGift σ σ' m ∧ LiveSwap σ σ' [] [(ptr, 8 * (logN + 1))] ∧ Fresh S σ σ' m m' ptr (8 * (logN + 1)) ∧
    VecKAt m'.dmem (reg m .rdi) ptr (ProverAsm.Model.Whir.Induce.evalSkAtVks logN).toList ∧ UsizeAt m'.dmem (reg m .rdi) (logN + 1) ∧ m'.df = false

/-- **The function's calls that may be refused**: the values' block and the layer's. -/
def skStage [Host] (k : Nat) : Stage := allocEnds Whir.WhirInduceEvalSkAtVks.code k []

/-- **The contract of `eval_sk_at_vks`**, its code at `k`. -/
def SkSpec [Host] (k : Nat) (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ logN, SpecOrStage (skStage k) (Kraken.label! Whir.WhirInduceEvalSkAtVks.entryLabel) (SkPre rt S σ logN) (SkPost rt S σ logN)

end

end ProverX64V3Clmul.Whir.EvalSk
