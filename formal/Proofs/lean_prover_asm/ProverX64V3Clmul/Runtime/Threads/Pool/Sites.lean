module

public import Bridge.ProverX64V3Clmul.Code.Bus.GkrProveProductsWith
public import Bridge.ProverX64V3Clmul.Code.Bus.LeafProveBalance
public import Bridge.ProverX64V3Clmul.Code.Bus.TableSumcheckProve
public import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteExecuteOnce
public import Bridge.ProverX64V3Clmul.Code.Execute.RowSetAppend
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsRun
public import Bridge.ProverX64V3Clmul.Code.Field.MultilinearFillEqTable
public import Bridge.ProverX64V3Clmul.Code.Field.MultilinearMleEvalPar
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.OpenOpen
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.ProverProveLayer
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.WitnessFromCommitted
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.WitnessProve
public import Bridge.ProverX64V3Clmul.Code.Ntt.AdditiveNttF64Rows
public import Bridge.ProverX64V3Clmul.Code.Ntt.AdditiveNttF64Transform
public import Bridge.ProverX64V3Clmul.Code.Ntt.DeepPassWithMessage
public import Bridge.ProverX64V3Clmul.Code.Ntt.SourceReplicate
public import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution
public import Bridge.ProverX64V3Clmul.Code.Transcript.ProverStateGrind
public import Bridge.ProverX64V3Clmul.Code.Whir.StackOpenOpenBatchMixedWhirStacked
public import Bridge.ProverX64V3Clmul.Code.Whir.WhirFoldAndMsgLsb
public import Bridge.ProverX64V3Clmul.Code.Whir.WhirFoldLsb
public import Bridge.ProverX64V3Clmul.Code.Whir.WhirRecursiveProverWithPreparedBasis
public import Bridge.ProverX64V3Clmul.Code.Whir.WhirRoundMsgLsb
public import Bridge.ProverX64V3Clmul.Code.Witness.TableFill
public import Bridge.ProverX64V3Clmul.Code.Witness.TableFill2
public import Bridge.ProverX64V3Clmul.Code.Witness.TableFill3
public import Bridge.ProverX64V3Clmul.Code.Witness.TableFill4
public import Bridge.ProverX64V3Clmul.Code.Witness.TableFill5
public import Elf.X64.Sym

/-!
# The pool's openings in the prover's code (generated)

Written by `scripts/openings-gen.py` from the assembly: each opening of the pool, `movq $0, 128(%r)`, `movq $0, 384(%r)`,
`movq $0, 256(%r)`, `lock incq (%r)`, as the ingested function that holds it, the directive index of its first store
and its base register. 71 openings in 28 functions. `Pool/Openings.lean` checks each.
-/

namespace ProverAsm.Threads.Pool

open NativeRustcX64 ProverX64V3Clmul

@[expose] public section

/-- **The pool's openings**: the function's code, the index of the opening's first store, its base register. -/
def openings : List (List Directive × Nat × Reg64) := [
  ⟨Transcript.ProverStateGrind.code, 180, .r12⟩,
  ⟨KeccakGkr.WitnessFromCommitted.code, 239, .rbp⟩,
  ⟨KeccakGkr.WitnessProve.code, 788, .r15⟩,
  ⟨KeccakGkr.WitnessProve.code, 1057, .r15⟩,
  ⟨KeccakGkr.WitnessProve.code, 1447, .r15⟩,
  ⟨KeccakGkr.OpenOpen.code, 165, .rbp⟩,
  ⟨KeccakGkr.OpenOpen.code, 599, .r12⟩,
  ⟨KeccakGkr.OpenOpen.code, 1008, .r12⟩,
  ⟨KeccakGkr.OpenOpen.code, 1451, .r12⟩,
  ⟨KeccakGkr.OpenOpen.code, 2142, .r12⟩,
  ⟨KeccakGkr.ProverProveLayer.code, 647, .r12⟩,
  ⟨KeccakGkr.ProverProveLayer.code, 2597, .r13⟩,
  ⟨KeccakGkr.ProverProveLayer.code, 5233, .r15⟩,
  ⟨KeccakGkr.ProverProveLayer.code, 7140, .r15⟩,
  ⟨Prove.CpuProveExecution.code, 257, .r13⟩,
  ⟨Prove.CpuProveExecution.code, 1093, .rbp⟩,
  ⟨Prove.CpuProveExecution.code, 1919, .rbp⟩,
  ⟨Prove.CpuProveExecution.code, 2218, .rbp⟩,
  ⟨Prove.CpuProveExecution.code, 2494, .rbp⟩,
  ⟨Bus.LeafProveBalance.code, 2499, .r15⟩,
  ⟨Bus.TableSumcheckProve.code, 2258, .r15⟩,
  ⟨Bus.TableSumcheckProve.code, 4253, .rcx⟩,
  ⟨Bus.TableSumcheckProve.code, 5176, .r14⟩,
  ⟨Bus.GkrProveProductsWith.code, 771, .rcx⟩,
  ⟨Bus.GkrProveProductsWith.code, 3563, .r15⟩,
  ⟨Bus.GkrProveProductsWith.code, 3879, .r15⟩,
  ⟨Bus.GkrProveProductsWith.code, 5758, .rbx⟩,
  ⟨Bus.GkrProveProductsWith.code, 6815, .r15⟩,
  ⟨Bus.GkrProveProductsWith.code, 8044, .r15⟩,
  ⟨Witness.TableFill4.code, 144, .r14⟩,
  ⟨Witness.TableFill3.code, 395, .r14⟩,
  ⟨Witness.TableFill2.code, 411, .r14⟩,
  ⟨Witness.TableFill.code, 306, .r14⟩,
  ⟨Witness.TableFill5.code, 414, .r14⟩,
  ⟨Execute.ExecuteExecuteOnce.code, 286, .r15⟩,
  ⟨Execute.SegmentsRun.code, 2052, .rbp⟩,
  ⟨Execute.SegmentsRun.code, 3761, .rbp⟩,
  ⟨Execute.SegmentsRun.code, 3992, .rbp⟩,
  ⟨Execute.RowSetAppend.code, 316, .r13⟩,
  ⟨Execute.RowSetAppend.code, 954, .r13⟩,
  ⟨Execute.RowSetAppend.code, 1601, .r13⟩,
  ⟨Execute.RowSetAppend.code, 2245, .r13⟩,
  ⟨Execute.RowSetAppend.code, 2890, .r13⟩,
  ⟨Execute.RowSetAppend.code, 3535, .r12⟩,
  ⟨Ntt.AdditiveNttF64Transform.code, 333, .rbx⟩,
  ⟨Ntt.AdditiveNttF64Transform.code, 646, .r14⟩,
  ⟨Ntt.AdditiveNttF64Transform.code, 1064, .rbx⟩,
  ⟨Ntt.AdditiveNttF64Transform.code, 1273, .rbx⟩,
  ⟨Ntt.SourceReplicate.code, 93, .r14⟩,
  ⟨Ntt.DeepPassWithMessage.code, 98, .r14⟩,
  ⟨Whir.StackOpenOpenBatchMixedWhirStacked.code, 307, .r14⟩,
  ⟨Whir.StackOpenOpenBatchMixedWhirStacked.code, 649, .rbp⟩,
  ⟨Whir.StackOpenOpenBatchMixedWhirStacked.code, 2383, .r14⟩,
  ⟨Whir.WhirRecursiveProverWithPreparedBasis.code, 298, .rbp⟩,
  ⟨Whir.WhirRecursiveProverWithPreparedBasis.code, 1438, .r13⟩,
  ⟨Whir.WhirRecursiveProverWithPreparedBasis.code, 1633, .r15⟩,
  ⟨Whir.WhirRecursiveProverWithPreparedBasis.code, 1974, .r12⟩,
  ⟨Whir.WhirRecursiveProverWithPreparedBasis.code, 2987, .r12⟩,
  ⟨Whir.WhirRecursiveProverWithPreparedBasis.code, 4990, .rbx⟩,
  ⟨Whir.WhirRecursiveProverWithPreparedBasis.code, 5972, .r13⟩,
  ⟨Whir.WhirRecursiveProverWithPreparedBasis.code, 6144, .rbp⟩,
  ⟨Whir.WhirRecursiveProverWithPreparedBasis.code, 6427, .r15⟩,
  ⟨Whir.WhirRecursiveProverWithPreparedBasis.code, 6831, .r13⟩,
  ⟨Whir.WhirRoundMsgLsb.code, 293, .r13⟩,
  ⟨Whir.WhirFoldLsb.code, 85, .r12⟩,
  ⟨Whir.WhirFoldAndMsgLsb.code, 350, .rbp⟩,
  ⟨Ntt.AdditiveNttF64Rows.code, 632, .rbp⟩,
  ⟨Ntt.AdditiveNttF64Rows.code, 1430, .r14⟩,
  ⟨Ntt.AdditiveNttF64Rows.code, 2064, .r14⟩,
  ⟨Field.MultilinearMleEvalPar.code, 248, .r13⟩,
  ⟨Field.MultilinearFillEqTable.code, 187, .r14⟩]

end

end ProverAsm.Threads.Pool
