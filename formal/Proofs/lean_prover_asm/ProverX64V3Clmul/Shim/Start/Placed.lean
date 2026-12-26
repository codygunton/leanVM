module

public import ProverAsm.Placement
public import ProverX64V3Clmul.Shim.Start.OfContracts
import ProverAsm.Heavy

/-!
# The code of `start`'s callees is placed

`startPlaced_of_allPlaced`: `StartPlaced`, which `start`'s proof takes, from the image's placement `AllPlaced`.
-/

namespace ProverX64V3Clmul.Shim.Start

open NativeRustcX64 ProverAsm.Statement.X64

public section

/-- **The functions `start` calls are placed**, from the image's placement. -/
theorem startPlaced_of_allPlaced [Host] (hP : AllPlaced) : StartPlaced where
  finishGrow := ProverAsm.Placement.Isa.placed_of_RawVecInnerFinishGrow3 hP
  finishGrowB7 := ProverAsm.Placement.Isa.placed_of_RawVecInnerFinishGrow hP
  vecOp := ProverAsm.Placement.Prove.placed_of_IsaOp hP
  vecRHint := ProverAsm.Placement.Prove.placed_of_IsaRHint hP
  vecF192 := ProverAsm.Placement.Prove.placed_of_VecVec hP
  vecU32 := ProverAsm.Placement.Prove.placed_of_VecWithU32 hP
  decodeOp := ProverAsm.Placement.Prove.placed_of_LeanvmProverPinDecodeOp hP
  fromUtf8 := ProverAsm.Placement.Isa.placed_of_ConvertsFromUtf8 hP
  rehash := ProverAsm.Placement.Isa.placed_of_IsaRHintClosure0 hP
  insert := ProverAsm.Placement.Isa.placed_of_IsaRHintInsert hP
  decodeHint := ProverAsm.Placement.Prove.placed_of_LeanvmProverPinDecodeHint hP
  stringOf := ProverAsm.Placement.Prove.placed_of_LeanvmProverPinStringOf hP
  extend := ProverAsm.Placement.Prove.placed_of_DecodeClosure7Map hP
  pushRHint := ProverAsm.Placement.Isa.placed_of_IsaRHintPushMut hP
  pushCol := ProverAsm.Placement.Field.placed_of_Gf264x3F192PushMut hP
  pushElem := ProverAsm.Placement.Field.placed_of_Gf264x3F192PushMut2 hP
  rhintDrop := ProverAsm.Placement.Isa.placed_of_IsaRHintRHint hP
  optRHintVecDrop := ProverAsm.Placement.Isa.placed_of_IsaRHintOption hP
  rhintVecDrop := ProverAsm.Placement.Isa.placed_of_IsaRHintVec hP
  f192VecVecDrop := ProverAsm.Placement.Field.placed_of_Gf264x3F192Vec hP
  witnessVecDrop := ProverAsm.Placement.Field.placed_of_Gf264x3F192Vec4 hP
  hintsDrop := ProverAsm.Placement.Isa.placed_of_IsaRHintHashMap hP
  programNew := ProverAsm.Placement.Isa.placed_of_ProgramNew hP
  gPow := ProverAsm.Placement.Isa.placed_of_ProgramGPow hP
  clmul := ProverAsm.Placement.Verifier.placed_of_FieldClmul hP
  growOne2 := ProverAsm.Placement.Isa.placed_of_RawVecGrowOne2 hP
  finishGrow2 := ProverAsm.Placement.Isa.placed_of_RawVecInnerFinishGrow2 hP
  driftsort := ProverAsm.Placement.Isa.placed_of_FieldKVec2 hP
  median3 := ProverAsm.Placement.Isa.placed_of_FieldKClosure02 hP
  driftSort := ProverAsm.Placement.Isa.placed_of_FieldKClosure03 hP
  quicksort := ProverAsm.Placement.Isa.placed_of_FieldKClosure04 hP
  rustAlloc := ProverAsm.Placement.Isa.placed_of_RustcRustAlloc hP
  onceShim := ProverAsm.Placement.Isa.placed_of_FieldKClosure0 hP
  onceClosure := ProverAsm.Placement.Isa.placed_of_FieldKClosure05 hP
  fromIter := ProverAsm.Placement.Isa.placed_of_FieldKFromIter hP
  reserveIsa := ProverAsm.Placement.Runtime.placed_of_ReserveIsa hP
  finishGrowIsa := ProverAsm.Placement.Runtime.placed_of_FinishGrowIsa hP
  compiledDrop := ProverAsm.Placement.Isa.placed_of_IsaCompiledProgramCompiledProgram hP
  keccakHash := ProverAsm.Placement.Isa.placed_of_HashKeccakHash hP
  keccakF := ProverAsm.Placement.Verifier.placed_of_HashKeccakF hP

end

#guard_axioms startPlaced_of_allPlaced

end ProverX64V3Clmul.Shim.Start
