module

public import Bridge.Elf.X64.Basic
public import Bridge.ProverX64V3Clmul.Code.Field.Gf264x3F192PushMut
public import Bridge.ProverX64V3Clmul.Code.Field.Gf264x3F192PushMut2
public import Bridge.ProverX64V3Clmul.Code.Field.Gf264x3F192Vec
public import Bridge.ProverX64V3Clmul.Code.Field.Gf264x3F192Vec4
public import Bridge.ProverX64V3Clmul.Code.Isa.ConvertsFromUtf8
public import Bridge.ProverX64V3Clmul.Code.Isa.FieldKClosure0
public import Bridge.ProverX64V3Clmul.Code.Isa.FieldKClosure02
public import Bridge.ProverX64V3Clmul.Code.Isa.FieldKClosure03
public import Bridge.ProverX64V3Clmul.Code.Isa.FieldKClosure04
public import Bridge.ProverX64V3Clmul.Code.Isa.FieldKClosure05
public import Bridge.ProverX64V3Clmul.Code.Isa.FieldKFromIter
public import Bridge.ProverX64V3Clmul.Code.Isa.FieldKVec2
public import Bridge.ProverX64V3Clmul.Code.Isa.HashKeccakHash
public import Bridge.ProverX64V3Clmul.Code.Isa.IsaCompiledProgramCompiledProgram
public import Bridge.ProverX64V3Clmul.Code.Isa.IsaRHintClosure0
public import Bridge.ProverX64V3Clmul.Code.Isa.IsaRHintHashMap
public import Bridge.ProverX64V3Clmul.Code.Isa.IsaRHintInsert
public import Bridge.ProverX64V3Clmul.Code.Isa.IsaRHintOption
public import Bridge.ProverX64V3Clmul.Code.Isa.IsaRHintPushMut
public import Bridge.ProverX64V3Clmul.Code.Isa.IsaRHintRHint
public import Bridge.ProverX64V3Clmul.Code.Isa.IsaRHintVec
public import Bridge.ProverX64V3Clmul.Code.Isa.ProgramGPow
public import Bridge.ProverX64V3Clmul.Code.Isa.ProgramNew
public import Bridge.ProverX64V3Clmul.Code.Isa.RawVecGrowOne2
public import Bridge.ProverX64V3Clmul.Code.Isa.RawVecInnerFinishGrow
public import Bridge.ProverX64V3Clmul.Code.Isa.RawVecInnerFinishGrow2
public import Bridge.ProverX64V3Clmul.Code.Isa.RawVecInnerFinishGrow3
public import Bridge.ProverX64V3Clmul.Code.Isa.RustcRustAlloc
public import Bridge.ProverX64V3Clmul.Code.Prove.DecodeClosure7Map
public import Bridge.ProverX64V3Clmul.Code.Prove.IsaOp
public import Bridge.ProverX64V3Clmul.Code.Prove.IsaRHint
public import Bridge.ProverX64V3Clmul.Code.Prove.LeanvmProverPinDecodeHint
public import Bridge.ProverX64V3Clmul.Code.Prove.LeanvmProverPinDecodeOp
public import Bridge.ProverX64V3Clmul.Code.Prove.LeanvmProverPinStringOf
public import Bridge.ProverX64V3Clmul.Code.Prove.VecVec
public import Bridge.ProverX64V3Clmul.Code.Prove.VecWithU32
public import Bridge.ProverX64V3Clmul.Code.Runtime.FinishGrowIsa
public import Bridge.ProverX64V3Clmul.Code.Runtime.ReserveIsa
public import Bridge.ProverX64V3Clmul.Code.Verifier.FieldClmul
public import Bridge.ProverX64V3Clmul.Code.Verifier.HashKeccakF

/-!
# The code of `start`'s callees

`StartPlaced`: the functions that `start` calls, and those that they call, are in the program. `startPlaced_of_list`
(`Shim/StartK/PlacedOfList.lean`) gives it from the list of the ingested functions.
-/

namespace ProverX64V3Clmul.Shim.StartK

open NativeRustcX64

@[expose] public section

/-- **The code of `start`'s callees**, placed on the host (each is one function of the pinned program). -/
structure StartPlaced [Host] : Prop where
  finishGrow : ∃ k, Placed ProverX64V3Clmul.Isa.RawVecInnerFinishGrow3.code k
  finishGrowB7 : ∃ k, Placed ProverX64V3Clmul.Isa.RawVecInnerFinishGrow.code k
  vecOp : ∃ k, Placed ProverX64V3Clmul.Prove.IsaOp.code k
  vecRHint : ∃ k, Placed ProverX64V3Clmul.Prove.IsaRHint.code k
  vecF192 : ∃ k, Placed ProverX64V3Clmul.Prove.VecVec.code k
  vecU32 : ∃ k, Placed ProverX64V3Clmul.Prove.VecWithU32.code k
  decodeOp : ∃ k, Placed ProverX64V3Clmul.Prove.LeanvmProverPinDecodeOp.code k
  fromUtf8 : ∃ k, Placed ProverX64V3Clmul.Isa.ConvertsFromUtf8.code k
  rehash : ∃ k, Placed ProverX64V3Clmul.Isa.IsaRHintClosure0.code k
  insert : ∃ k, Placed ProverX64V3Clmul.Isa.IsaRHintInsert.code k
  decodeHint : ∃ k, Placed ProverX64V3Clmul.Prove.LeanvmProverPinDecodeHint.code k
  stringOf : ∃ k, Placed ProverX64V3Clmul.Prove.LeanvmProverPinStringOf.code k
  extend : ∃ k, Placed ProverX64V3Clmul.Prove.DecodeClosure7Map.code k
  pushRHint : ∃ k, Placed ProverX64V3Clmul.Isa.IsaRHintPushMut.code k
  pushCol : ∃ k, Placed ProverX64V3Clmul.Field.Gf264x3F192PushMut.code k
  pushElem : ∃ k, Placed ProverX64V3Clmul.Field.Gf264x3F192PushMut2.code k
  rhintDrop : ∃ k, Placed ProverX64V3Clmul.Isa.IsaRHintRHint.code k
  optRHintVecDrop : ∃ k, Placed ProverX64V3Clmul.Isa.IsaRHintOption.code k
  rhintVecDrop : ∃ k, Placed ProverX64V3Clmul.Isa.IsaRHintVec.code k
  f192VecVecDrop : ∃ k, Placed ProverX64V3Clmul.Field.Gf264x3F192Vec.code k
  witnessVecDrop : ∃ k, Placed ProverX64V3Clmul.Field.Gf264x3F192Vec4.code k
  hintsDrop : ∃ k, Placed ProverX64V3Clmul.Isa.IsaRHintHashMap.code k
  programNew : ∃ k, Placed ProverX64V3Clmul.Isa.ProgramNew.code k
  gPow : ∃ k, Placed ProverX64V3Clmul.Isa.ProgramGPow.code k
  clmul : ∃ k, Placed ProverX64V3Clmul.Verifier.FieldClmul.code k
  growOne2 : ∃ k, Placed ProverX64V3Clmul.Isa.RawVecGrowOne2.code k
  finishGrow2 : ∃ k, Placed ProverX64V3Clmul.Isa.RawVecInnerFinishGrow2.code k
  driftsort : ∃ k, Placed ProverX64V3Clmul.Isa.FieldKVec2.code k
  median3 : ∃ k, Placed ProverX64V3Clmul.Isa.FieldKClosure02.code k
  driftSort : ∃ k, Placed ProverX64V3Clmul.Isa.FieldKClosure03.code k
  quicksort : ∃ k, Placed ProverX64V3Clmul.Isa.FieldKClosure04.code k
  rustAlloc : ∃ k, Placed ProverX64V3Clmul.Isa.RustcRustAlloc.code k
  onceShim : ∃ k, Placed ProverX64V3Clmul.Isa.FieldKClosure0.code k
  onceClosure : ∃ k, Placed ProverX64V3Clmul.Isa.FieldKClosure05.code k
  fromIter : ∃ k, Placed ProverX64V3Clmul.Isa.FieldKFromIter.code k
  reserveIsa : ∃ k, Placed ProverX64V3Clmul.Runtime.ReserveIsa.code k
  finishGrowIsa : ∃ k, Placed ProverX64V3Clmul.Runtime.FinishGrowIsa.code k
  compiledDrop : ∃ k, Placed ProverX64V3Clmul.Isa.IsaCompiledProgramCompiledProgram.code k
  keccakHash : ∃ k, Placed ProverX64V3Clmul.Isa.HashKeccakHash.code k
  keccakF : ∃ k, Placed ProverX64V3Clmul.Verifier.HashKeccakF.code k

end

end ProverX64V3Clmul.Shim.StartK
