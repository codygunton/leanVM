module

public import ProverAsm.Commit.X64.Absorb.CodePlaced
public import ProverX64V3Clmul.Ntt.GatheredRun.Closed
public import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution
public import Bridge.ProverX64V3Clmul.Code.Commit.MerkleBuilderNew
public import Bridge.ProverX64V3Clmul.Code.Commit.MerkleBuilderFinish
public import Bridge.ProverX64V3Clmul.Code.Commit.MerkleProgressProgress
public import Bridge.ProverX64V3Clmul.Code.Ntt.AdditiveNttF64Standard
public import Bridge.ProverX64V3Clmul.Code.Field.F64Inv
public import Bridge.ProverX64V3Clmul.Code.Field.Gf264Frobenius
public import Bridge.ProverX64V3Clmul.Code.Ntt.AdditiveNttF64Transform
public import Bridge.ProverX64V3Clmul.Code.Ntt.TransposeLaneMajorClosure0Closure0
public import Bridge.ProverX64V3Clmul.Code.Ntt.RunClosure0
public import Bridge.ProverX64V3Clmul.Code.Ntt.SourceReplicate
public import Bridge.ProverX64V3Clmul.Code.Ntt.ReplicateClosure1Closure0
public import Bridge.ProverX64V3Clmul.Code.Ntt.DeepDeepPassClosure0
public import Bridge.ProverX64V3Clmul.Code.Ntt.TwiddlesAdditiveNttF64Closure0
public import Bridge.ProverX64V3Clmul.Code.Ntt.StageFill
public import Bridge.ProverX64V3Clmul.Code.Ntt.AdditiveNttF64RunLayers
public import Bridge.ProverX64V3Clmul.Code.Ntt.RunLayersClosure2
public import Bridge.ProverX64V3Clmul.Code.Ntt.RunLayersClosure3
public import Bridge.ProverX64V3Clmul.Code.Ntt.RunLayersClosure4
public import Bridge.ProverX64V3Clmul.Code.Ntt.AdditiveNttF64Twiddle
public import Bridge.ProverX64V3Clmul.Code.Runtime.Register
public import Bridge.ProverX64V3Clmul.Code.Std.AllocGlobal2
public import Bridge.ProverX64V3Clmul.Code.Std.RawVecInnerFinishGrow
public import Bridge.ProverX64V3Clmul.Code.Runtime.ReserveFiatShamir
public import Bridge.ProverX64V3Clmul.Code.Runtime.FinishGrowFiatShamir
public import Bridge.ProverX64V3Clmul.Code.Transcript.ProverStateAddRoot
public import Bridge.ProverX64V3Clmul.Code.Transcript.ProverStateSampleVec
public import Bridge.ProverX64V3Clmul.Code.Transcript.FiatShamirStateDuplex
public import Bridge.ProverX64V3Clmul.Code.Field.MultilinearMleEvalPar
public import Bridge.ProverX64V3Clmul.Code.Field.MleEvalParClosure0
public import Bridge.ProverX64V3Clmul.Code.Field.MultilinearMleEval
public import Bridge.ProverX64V3Clmul.Code.Field.MultilinearPackedEq
public import Bridge.ProverX64V3Clmul.Code.Field.MultilinearFoldLadder
public import Bridge.ProverX64V3Clmul.Code.Field.MultilinearFillEqTable
public import Bridge.ProverX64V3Clmul.Code.Field.MultilinearFillEqDoubling
public import Bridge.ProverX64V3Clmul.Code.Pool.Closure0Closure1
public import Bridge.ProverX64V3Clmul.Code.Pool.Closure0Closure02

/-!
# The commitment's functions, placed by the caller's host

One premise, `CodePlaced commitCode`, says that each pinned function that the commitment's proof runs through is in the
host's program: `commit_keeping`'s part of `prove_execution` with its callees, `transform` with its callees and the
pool's job closures, the sink (`absorbCode`), and `ood_sample`'s callees.

- `CommitCode`: the same fact with one name for each function. `sink` has the sink's own (`AbsorbCode`).
- `CommitCode.of_placed`: the host gives it.
- `CommitCode.num`: the numeric code below the gathered pass (`NumPlaced`).

The sink's list has `Once::call`. The list does not have the pool (`drain`, `POOL`'s and `TOPOLOGY`'s initializers), the
C library and the panic entries:
the runtime's contracts and the stops speak of them. It does not have `deep_pass_with_message` and its closure:
`transform` calls them only with the message still apart, and every run to the deep pass has the source's tag `0`
(`Call.s820_1021`, `Call.s820r_1021` in `Ntt/Transform/MdDeep.lean`). A host that has more functions gives the premise
by `CodePlaced.mono`.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64
open ProverAsm.Commit.X64.Absorb (CodePlaced AbsorbCode absorbCode)

@[expose] public section

/-- The pinned codes of the commitment and of `ood_sample`'s callees, without the sink's. -/
def commitOnlyCode : List (List Directive) :=
  [ProverX64V3Clmul.Prove.CpuProveExecution.code,
    ProverX64V3Clmul.Commit.MerkleBuilderNew.code,
    ProverX64V3Clmul.Commit.MerkleBuilderFinish.code,
    ProverX64V3Clmul.Commit.MerkleProgressProgress.code,
    ProverX64V3Clmul.Ntt.AdditiveNttF64Standard.code,
    ProverX64V3Clmul.Field.F64Inv.code,
    ProverX64V3Clmul.Field.Gf264Frobenius.code,
    ProverX64V3Clmul.Ntt.AdditiveNttF64Transform.code,
    ProverX64V3Clmul.Ntt.TransposeLaneMajorClosure0Closure0.code,
    ProverX64V3Clmul.Ntt.RunClosure0.code,
    ProverX64V3Clmul.Ntt.SourceReplicate.code,
    ProverX64V3Clmul.Ntt.ReplicateClosure1Closure0.code,
    ProverX64V3Clmul.Ntt.DeepDeepPassClosure0.code,
    ProverX64V3Clmul.Ntt.TwiddlesAdditiveNttF64Closure0.code,
    ProverX64V3Clmul.Ntt.StageFill.code,
    ProverX64V3Clmul.Ntt.AdditiveNttF64RunLayers.code,
    ProverX64V3Clmul.Ntt.RunLayersClosure2.code,
    ProverX64V3Clmul.Ntt.RunLayersClosure3.code,
    ProverX64V3Clmul.Ntt.RunLayersClosure4.code,
    ProverX64V3Clmul.Ntt.AdditiveNttF64Twiddle.code,
    ProverX64V3Clmul.Runtime.Register.code,
    ProverX64V3Clmul.Std.AllocGlobal2.code,
    ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code,
    ProverX64V3Clmul.Runtime.ReserveFiatShamir.code,
    ProverX64V3Clmul.Runtime.FinishGrowFiatShamir.code,
    ProverX64V3Clmul.Transcript.ProverStateAddRoot.code,
    ProverX64V3Clmul.Transcript.ProverStateSampleVec.code,
    ProverX64V3Clmul.Transcript.FiatShamirStateDuplex.code,
    ProverX64V3Clmul.Field.MultilinearMleEvalPar.code,
    ProverX64V3Clmul.Field.MleEvalParClosure0.code,
    ProverX64V3Clmul.Field.MultilinearMleEval.code,
    ProverX64V3Clmul.Field.MultilinearPackedEq.code,
    ProverX64V3Clmul.Field.MultilinearFoldLadder.code,
    ProverX64V3Clmul.Field.MultilinearFillEqTable.code,
    ProverX64V3Clmul.Field.MultilinearFillEqDoubling.code,
    ProverX64V3Clmul.Pool.Closure0Closure1.code,
    ProverX64V3Clmul.Pool.Closure0Closure02.code]

/-- **The pinned codes of the commitment**: the sink's and the others. -/
def commitCode : List (List Directive) := absorbCode ++ commitOnlyCode

/-- **The functions of `commitCode` are placed**, one field for each. -/
structure CommitCode [Host] : Prop where
  sink : AbsorbCode
  prove : ∃ k, NativeRustcX64.Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k
  builderNew : ∃ k, NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderNew.code k
  builderFinish : ∃ k, NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderFinish.code k
  progressDrop : ∃ k, NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleProgressProgress.code k
  standard : ∃ k, NativeRustcX64.Placed ProverX64V3Clmul.Ntt.AdditiveNttF64Standard.code k
  f64Inv : ∃ k, NativeRustcX64.Placed ProverX64V3Clmul.Field.F64Inv.code k
  frobenius : ∃ k, NativeRustcX64.Placed ProverX64V3Clmul.Field.Gf264Frobenius.code k
  transform : ∃ k, NativeRustcX64.Placed ProverX64V3Clmul.Ntt.AdditiveNttF64Transform.code k
  transpose : ∃ k, NativeRustcX64.Placed ProverX64V3Clmul.Ntt.TransposeLaneMajorClosure0Closure0.code k
  gathered : ∃ k, NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunClosure0.code k
  replicate : ∃ k, NativeRustcX64.Placed ProverX64V3Clmul.Ntt.SourceReplicate.code k
  replicateRow : ∃ k, NativeRustcX64.Placed ProverX64V3Clmul.Ntt.ReplicateClosure1Closure0.code k
  deepRow : ∃ k, NativeRustcX64.Placed ProverX64V3Clmul.Ntt.DeepDeepPassClosure0.code k
  handOver : ∃ k, NativeRustcX64.Placed ProverX64V3Clmul.Ntt.TwiddlesAdditiveNttF64Closure0.code k
  fill : ∃ k, NativeRustcX64.Placed ProverX64V3Clmul.Ntt.StageFill.code k
  runLayers : ∃ k, NativeRustcX64.Placed ProverX64V3Clmul.Ntt.AdditiveNttF64RunLayers.code k
  oct : ∃ k, NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunLayersClosure2.code k
  quad : ∃ k, NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunLayersClosure3.code k
  lone : ∃ k, NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunLayersClosure4.code k
  twiddle : ∃ k, NativeRustcX64.Placed ProverX64V3Clmul.Ntt.AdditiveNttF64Twiddle.code k
  register : ∃ k, NativeRustcX64.Placed ProverX64V3Clmul.Runtime.Register.code k
  allocGlobal : ∃ k, NativeRustcX64.Placed ProverX64V3Clmul.Std.AllocGlobal2.code k
  finishGrow : ∃ k, NativeRustcX64.Placed ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code k
  reserveBytes : ∃ k, NativeRustcX64.Placed ProverX64V3Clmul.Runtime.ReserveFiatShamir.code k
  finishGrowBytes : ∃ k, NativeRustcX64.Placed ProverX64V3Clmul.Runtime.FinishGrowFiatShamir.code k
  addRoot : ∃ k, NativeRustcX64.Placed ProverX64V3Clmul.Transcript.ProverStateAddRoot.code k
  sampleVec : ∃ k, NativeRustcX64.Placed ProverX64V3Clmul.Transcript.ProverStateSampleVec.code k
  duplex : ∃ k, NativeRustcX64.Placed ProverX64V3Clmul.Transcript.FiatShamirStateDuplex.code k
  evalPar : ∃ k, NativeRustcX64.Placed ProverX64V3Clmul.Field.MultilinearMleEvalPar.code k
  evalParRow : ∃ k, NativeRustcX64.Placed ProverX64V3Clmul.Field.MleEvalParClosure0.code k
  eval : ∃ k, NativeRustcX64.Placed ProverX64V3Clmul.Field.MultilinearMleEval.code k
  packedEq : ∃ k, NativeRustcX64.Placed ProverX64V3Clmul.Field.MultilinearPackedEq.code k
  foldLadder : ∃ k, NativeRustcX64.Placed ProverX64V3Clmul.Field.MultilinearFoldLadder.code k
  fillEqTable : ∃ k, NativeRustcX64.Placed ProverX64V3Clmul.Field.MultilinearFillEqTable.code k
  fillEqDoubling : ∃ k, NativeRustcX64.Placed ProverX64V3Clmul.Field.MultilinearFillEqDoubling.code k
  claimShim : ∃ k, NativeRustcX64.Placed ProverX64V3Clmul.Pool.Closure0Closure1.code k
  claimShim2 : ∃ k, NativeRustcX64.Placed ProverX64V3Clmul.Pool.Closure0Closure02.code k

section
variable [Host]

private theorem commit_mem (h : CodePlaced commitCode) {i : Nat} {F : List Directive}
    (e : commitOnlyCode[i]? = some F) : ∃ k, NativeRustcX64.Placed F k :=
  h _ (List.mem_append_right _ (List.mem_of_getElem? e))

/-- **The caller's host gives them.** -/
theorem CommitCode.of_placed (h : CodePlaced commitCode) : CommitCode where
  sink := .of_placed (h.mono (List.subset_append_left _ _))
  prove := commit_mem h (i := 0) rfl
  builderNew := commit_mem h (i := 1) rfl
  builderFinish := commit_mem h (i := 2) rfl
  progressDrop := commit_mem h (i := 3) rfl
  standard := commit_mem h (i := 4) rfl
  f64Inv := commit_mem h (i := 5) rfl
  frobenius := commit_mem h (i := 6) rfl
  transform := commit_mem h (i := 7) rfl
  transpose := commit_mem h (i := 8) rfl
  gathered := commit_mem h (i := 9) rfl
  replicate := commit_mem h (i := 10) rfl
  replicateRow := commit_mem h (i := 11) rfl
  deepRow := commit_mem h (i := 12) rfl
  handOver := commit_mem h (i := 13) rfl
  fill := commit_mem h (i := 14) rfl
  runLayers := commit_mem h (i := 15) rfl
  oct := commit_mem h (i := 16) rfl
  quad := commit_mem h (i := 17) rfl
  lone := commit_mem h (i := 18) rfl
  twiddle := commit_mem h (i := 19) rfl
  register := commit_mem h (i := 20) rfl
  allocGlobal := commit_mem h (i := 21) rfl
  finishGrow := commit_mem h (i := 22) rfl
  reserveBytes := commit_mem h (i := 23) rfl
  finishGrowBytes := commit_mem h (i := 24) rfl
  addRoot := commit_mem h (i := 25) rfl
  sampleVec := commit_mem h (i := 26) rfl
  duplex := commit_mem h (i := 27) rfl
  evalPar := commit_mem h (i := 28) rfl
  evalParRow := commit_mem h (i := 29) rfl
  eval := commit_mem h (i := 30) rfl
  packedEq := commit_mem h (i := 31) rfl
  foldLadder := commit_mem h (i := 32) rfl
  fillEqTable := commit_mem h (i := 33) rfl
  fillEqDoubling := commit_mem h (i := 34) rfl
  claimShim := commit_mem h (i := 35) rfl
  claimShim2 := commit_mem h (i := 36) rfl

/-- The numeric code below the gathered pass. -/
theorem CommitCode.num (h : CommitCode) :
    ∃ kf kl k0 k1 k2 kt, ProverX64V3Clmul.Ntt.GatheredRun.NumPlaced kf kl k0 k1 k2 kt :=
  let ⟨kf, h1⟩ := h.fill
  let ⟨kl, h2⟩ := h.runLayers
  let ⟨k0, h3⟩ := h.oct
  let ⟨k1, h4⟩ := h.quad
  let ⟨k2, h5⟩ := h.lone
  let ⟨kt, h6⟩ := h.twiddle
  ⟨kf, kl, k0, k1, k2, kt, ⟨h1, h2, h3, h4, h5, h6⟩⟩

end

end

#guard_axioms CommitCode.of_placed
#guard_axioms CommitCode.num

end ProverAsm.Commit.X64.Keep
