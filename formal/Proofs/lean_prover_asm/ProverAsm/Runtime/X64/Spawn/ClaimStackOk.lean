module

public import Bridge.ProverX64V3Clmul.Code.Bus.BuildLeavesClosure8Closure0
public import Bridge.ProverX64V3Clmul.Code.Bus.BuildLeavesClosure8Shim
public import Bridge.ProverX64V3Clmul.Code.Bus.GkrProductsInto
public import Bridge.ProverX64V3Clmul.Code.Bus.LeafBlockFill
public import Bridge.ProverX64V3Clmul.Code.Bus.ProductsIntoClosure0
public import Bridge.ProverX64V3Clmul.Code.Field.F64Inv
public import Bridge.ProverX64V3Clmul.Code.Field.Gf264Frobenius
public import Bridge.ProverX64V3Clmul.Code.Field.MleEvalParClosure0
public import Bridge.ProverX64V3Clmul.Code.Isa.FieldKClosure0
public import Bridge.ProverX64V3Clmul.Code.Isa.OnceCall
public import Bridge.ProverX64V3Clmul.Code.Isa.RawVecCapacityOverflow
public import Bridge.ProverX64V3Clmul.Code.Isa.ResultResult
public import Bridge.ProverX64V3Clmul.Code.Keccak.Keccak256KeccakF
public import Bridge.ProverX64V3Clmul.Code.Ntt.AdditiveNttF64RunLayers
public import Bridge.ProverX64V3Clmul.Code.Ntt.AdditiveNttF64Twiddle
public import Bridge.ProverX64V3Clmul.Code.Ntt.CallOnceShim
public import Bridge.ProverX64V3Clmul.Code.Ntt.CallOnceShim2
public import Bridge.ProverX64V3Clmul.Code.Ntt.DeepDeepPassClosure0
public import Bridge.ProverX64V3Clmul.Code.Ntt.DeepDeepPassShim
public import Bridge.ProverX64V3Clmul.Code.Ntt.ReplicateClosure1Shim
public import Bridge.ProverX64V3Clmul.Code.Ntt.RunClosure0
public import Bridge.ProverX64V3Clmul.Code.Ntt.RunLayersClosure2
public import Bridge.ProverX64V3Clmul.Code.Ntt.RunLayersClosure3
public import Bridge.ProverX64V3Clmul.Code.Ntt.RunLayersClosure4
public import Bridge.ProverX64V3Clmul.Code.Ntt.StageFill
public import Bridge.ProverX64V3Clmul.Code.Ntt.TransposeLaneMajorClosure0Closure0
public import Bridge.ProverX64V3Clmul.Code.Ntt.TransposeLaneMajorClosure0Shim
public import Bridge.ProverX64V3Clmul.Code.Ntt.TwiddlesAdditiveNttF64Shim
public import Bridge.ProverX64V3Clmul.Code.Ntt.WithMessageClosure1
public import Bridge.ProverX64V3Clmul.Code.Pool.CallOnceShim
public import Bridge.ProverX64V3Clmul.Code.Pool.CallOnceShim3
public import Bridge.ProverX64V3Clmul.Code.Pool.Closure0Closure02
public import Bridge.ProverX64V3Clmul.Code.Pool.Closure0Closure1
public import Bridge.ProverX64V3Clmul.Code.Std.AllocGlobal2
public import Bridge.ProverX64V3Clmul.Code.Std.RawVecInnerFinishGrow
public import Bridge.ProverX64V3Clmul.Code.Verifier.FieldClmul
public import Bridge.ProverX64V3Clmul.Code.Witness.CallOnceShim
public import Bridge.ProverX64V3Clmul.Code.Witness.CallOnceShim2
public import Bridge.ProverX64V3Clmul.Code.Witness.CallOnceShim3
public import Bridge.ProverX64V3Clmul.Code.Witness.CallOnceShim4
public import Bridge.ProverX64V3Clmul.Code.Witness.CallOnceShim5
public import Bridge.ProverX64V3Clmul.Code.Witness.Closure0Closure2
public import Bridge.ProverX64V3Clmul.Code.Witness.Closure0Closure22
public import Bridge.ProverX64V3Clmul.Code.Witness.Closure0Closure23
public import Bridge.ProverX64V3Clmul.Code.Witness.Closure0Closure24
public import Bridge.ProverX64V3Clmul.Code.Witness.Closure2Closure2
public import ProverAsm.Runtime.X64.Spawn.ClaimStack
import ProverAsm.Heavy

namespace ProverAsm.Runtime.X64.Spawn

@[expose] public section

/-- The code of each function of `claimTable` that the inventory has, by its module. -/
def claimCode : List (String × Program) := [
  (ProverX64V3Clmul.Field.MleEvalParClosure0.entryLabel, ProverX64V3Clmul.Field.MleEvalParClosure0.code),
  (ProverX64V3Clmul.Pool.Closure0Closure1.entryLabel, ProverX64V3Clmul.Pool.Closure0Closure1.code),
  (ProverX64V3Clmul.Pool.CallOnceShim.entryLabel, ProverX64V3Clmul.Pool.CallOnceShim.code),
  (ProverX64V3Clmul.Std.RawVecInnerFinishGrow.entryLabel, ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code),
  (ProverX64V3Clmul.Std.AllocGlobal2.entryLabel, ProverX64V3Clmul.Std.AllocGlobal2.code),
  (ProverX64V3Clmul.Isa.ResultResult.entryLabel, ProverX64V3Clmul.Isa.ResultResult.code),
  (ProverX64V3Clmul.Ntt.TransposeLaneMajorClosure0Closure0.entryLabel, ProverX64V3Clmul.Ntt.TransposeLaneMajorClosure0Closure0.code),
  (ProverX64V3Clmul.Ntt.TransposeLaneMajorClosure0Shim.entryLabel, ProverX64V3Clmul.Ntt.TransposeLaneMajorClosure0Shim.code),
  (ProverX64V3Clmul.Pool.Closure0Closure02.entryLabel, ProverX64V3Clmul.Pool.Closure0Closure02.code),
  (ProverX64V3Clmul.Pool.CallOnceShim3.entryLabel, ProverX64V3Clmul.Pool.CallOnceShim3.code),
  (ProverX64V3Clmul.Ntt.AdditiveNttF64Twiddle.entryLabel, ProverX64V3Clmul.Ntt.AdditiveNttF64Twiddle.code),
  (ProverX64V3Clmul.Ntt.RunLayersClosure2.entryLabel, ProverX64V3Clmul.Ntt.RunLayersClosure2.code),
  (ProverX64V3Clmul.Ntt.RunLayersClosure3.entryLabel, ProverX64V3Clmul.Ntt.RunLayersClosure3.code),
  (ProverX64V3Clmul.Ntt.RunLayersClosure4.entryLabel, ProverX64V3Clmul.Ntt.RunLayersClosure4.code),
  (ProverX64V3Clmul.Ntt.AdditiveNttF64RunLayers.entryLabel, ProverX64V3Clmul.Ntt.AdditiveNttF64RunLayers.code),
  (ProverX64V3Clmul.Ntt.DeepDeepPassClosure0.entryLabel, ProverX64V3Clmul.Ntt.DeepDeepPassClosure0.code),
  (ProverX64V3Clmul.Ntt.DeepDeepPassShim.entryLabel, ProverX64V3Clmul.Ntt.DeepDeepPassShim.code),
  (ProverX64V3Clmul.Ntt.TwiddlesAdditiveNttF64Shim.entryLabel, ProverX64V3Clmul.Ntt.TwiddlesAdditiveNttF64Shim.code),
  (ProverX64V3Clmul.Ntt.ReplicateClosure1Shim.entryLabel, ProverX64V3Clmul.Ntt.ReplicateClosure1Shim.code),
  (ProverX64V3Clmul.Isa.OnceCall.entryLabel, ProverX64V3Clmul.Isa.OnceCall.code),
  (ProverX64V3Clmul.Isa.FieldKClosure0.entryLabel, ProverX64V3Clmul.Isa.FieldKClosure0.code),
  (ProverX64V3Clmul.Keccak.Keccak256KeccakF.entryLabel, ProverX64V3Clmul.Keccak.Keccak256KeccakF.code),
  (ProverX64V3Clmul.Verifier.FieldClmul.entryLabel, ProverX64V3Clmul.Verifier.FieldClmul.code),
  (ProverX64V3Clmul.Witness.Closure0Closure2.entryLabel, ProverX64V3Clmul.Witness.Closure0Closure2.code),
  (ProverX64V3Clmul.Witness.CallOnceShim.entryLabel, ProverX64V3Clmul.Witness.CallOnceShim.code),
  (ProverX64V3Clmul.Witness.Closure0Closure22.entryLabel, ProverX64V3Clmul.Witness.Closure0Closure22.code),
  (ProverX64V3Clmul.Witness.CallOnceShim2.entryLabel, ProverX64V3Clmul.Witness.CallOnceShim2.code),
  (ProverX64V3Clmul.Field.Gf264Frobenius.entryLabel, ProverX64V3Clmul.Field.Gf264Frobenius.code),
  (ProverX64V3Clmul.Field.F64Inv.entryLabel, ProverX64V3Clmul.Field.F64Inv.code),
  (ProverX64V3Clmul.Witness.Closure2Closure2.entryLabel, ProverX64V3Clmul.Witness.Closure2Closure2.code),
  (ProverX64V3Clmul.Witness.CallOnceShim3.entryLabel, ProverX64V3Clmul.Witness.CallOnceShim3.code),
  (ProverX64V3Clmul.Witness.Closure0Closure23.entryLabel, ProverX64V3Clmul.Witness.Closure0Closure23.code),
  (ProverX64V3Clmul.Witness.CallOnceShim4.entryLabel, ProverX64V3Clmul.Witness.CallOnceShim4.code),
  (ProverX64V3Clmul.Witness.Closure0Closure24.entryLabel, ProverX64V3Clmul.Witness.Closure0Closure24.code),
  (ProverX64V3Clmul.Witness.CallOnceShim5.entryLabel, ProverX64V3Clmul.Witness.CallOnceShim5.code),
  (ProverX64V3Clmul.Ntt.WithMessageClosure1.entryLabel, ProverX64V3Clmul.Ntt.WithMessageClosure1.code),
  (ProverX64V3Clmul.Ntt.CallOnceShim.entryLabel, ProverX64V3Clmul.Ntt.CallOnceShim.code),
  (ProverX64V3Clmul.Ntt.StageFill.entryLabel, ProverX64V3Clmul.Ntt.StageFill.code),
  (ProverX64V3Clmul.Ntt.RunClosure0.entryLabel, ProverX64V3Clmul.Ntt.RunClosure0.code),
  (ProverX64V3Clmul.Ntt.CallOnceShim2.entryLabel, ProverX64V3Clmul.Ntt.CallOnceShim2.code),
  (ProverX64V3Clmul.Isa.RawVecCapacityOverflow.entryLabel, ProverX64V3Clmul.Isa.RawVecCapacityOverflow.code),
  (ProverX64V3Clmul.Bus.LeafBlockFill.entryLabel, ProverX64V3Clmul.Bus.LeafBlockFill.code),
  (ProverX64V3Clmul.Bus.ProductsIntoClosure0.entryLabel, ProverX64V3Clmul.Bus.ProductsIntoClosure0.code),
  (ProverX64V3Clmul.Bus.GkrProductsInto.entryLabel, ProverX64V3Clmul.Bus.GkrProductsInto.code),
  (ProverX64V3Clmul.Bus.BuildLeavesClosure8Closure0.entryLabel, ProverX64V3Clmul.Bus.BuildLeavesClosure8Closure0.code),
  (ProverX64V3Clmul.Bus.BuildLeavesClosure8Shim.entryLabel, ProverX64V3Clmul.Bus.BuildLeavesClosure8Shim.code)]

/-- One entry of the table, at its code; a function that the inventory has not is one of `outsideTable`. -/
def entryOkAt (e : String × Nat × Nat × Option Nat) : Bool :=
  match claimCode.lookup e.1 with
  | some c => entryOkC c e
  | none => outsideTable.contains e

/-- The functions of the closure that have an indirect call. -/
def indirectSites : List String :=
  claimTable.filterMap fun e ↦ match claimCode.lookup e.1 with
    | some c => if (callKinds c).any (fun k ↦ match k with | .indirect => true | _ => false) then some e.1 else none
    | none => none

/-- The table is true of the placed code. -/
theorem claimTable_ok : claimTable.all entryOkAt = true := by decide +kernel

end

#guard_axioms claimTable_ok

end ProverAsm.Runtime.X64.Spawn
