module

public import ProverX64V3Clmul.Shim.StartK.Inv
public import ProverX64V3Clmul.Shim.StartK.RandomStateDef
public import ProverX64V3Clmul.Shim.StartK.DecodeHint
public import ProverX64V3Clmul.Shim.StartK.ExtendLimbs
public import ProverX64V3Clmul.Shim.StartK.FromUtf8
public import ProverX64V3Clmul.Shim.StartK.HintDrop
public import ProverX64V3Clmul.Shim.StartK.HintsRehash
public import ProverX64V3Clmul.Shim.StartK.HoleForms
public import ProverX64V3Clmul.Shim.StartK.Insert
public import ProverX64V3Clmul.Shim.StartK.WitnessDrop
public import ProverX64V3Clmul.Shim.ProgramNew.Stops
public import ProverAsm.Runtime.X64.GrowOneCopies

/-!
# The contracts of `start`'s callees

`StartCallees`: each contract is a field; `StartCalleesCore` has all but the one of `RandomState::new`, which only phase D uses. The failures' walk takes only the ones that it uses.
-/

namespace ProverX64V3Clmul.Shim.StartK

open NativeRustcX64 ProverAsm.Runtime
open ProverX64V3Clmul.Shim.Start

@[expose] public section

/-- **The contracts of `start`'s callees but `RandomState::new`**, with `S` bytes of stack, for the hasher `H`. -/
structure StartCalleesCore [Host] (rt : Runtime) (S : Nat) (H : Hasher) : Prop where
  /-- The pin's `finish_grow`, for the names' `Vec<&str>` (`vec_with` inlined). -/
  finishGrow : ProverAsm.Runtime.X64.FinishGrow.FgSpec ProverAsm.Runtime.X64.GrowOneCopies.pinFgSym rt S 16
  /-- `vec_with::<Op>`, also the witness's (an identical copy). -/
  vecOp : Callees.VecWith.VwSpec Callees.VecWith.opSym 48 rt S
  vecRHint : Callees.VecWith.VwSpec Callees.VecWith.rhintSym 40 rt S
  vecF192 : Callees.VecWith.VwSpec Callees.VecWith.f192VecSym 24 rt S
  /-- `decode_op`'s code placed at its label (its contract is `DecodeOp.decode_op_spec`). -/
  decodeOpAt : ∃ kd, Placed ProverX64V3Clmul.Prove.LeanvmProverPinDecodeOp.code kd ∧
    Kraken.label! "_RNvCs4d0hOShpCcT_17leanvm_prover_pin9decode_op" = Host.addrOf kd
  fromUtf8 : FromUtf8Spec S
  rehash : HintsRehashSpec H rt S
  insert : HintsInsertSpec H rt S
  decodeHint : DecodeHintSpec rt S
  stringOf : StringOfSpec rt S
  extend : ExtendLimbsSpec rt S
  pushRHint : PushMutSpecH ProverX64V3Clmul.Isa.IsaRHintPushMut.entryLabel 40 rt S
  pushCol : PushMutSpecH ProverX64V3Clmul.Field.Gf264x3F192PushMut.entryLabel 24 rt S
  pushElem : PushMutSpecH ProverX64V3Clmul.Field.Gf264x3F192PushMut2.entryLabel 48 rt S
  optRHintVecDrop : OptRHintVecDropSpec rt S
  rhintVecDrop : RHintVecDropSpec rt S
  f192VecVecDrop : F192VecVecDropSpecH rt S
  witnessVecDrop : WitnessVecDropSpecH rt S
  hintsDropFits : Drop.Hints.hF.P + 8 ≤ S
  hintsDrop : Drop.Hints.HintsDropSpec rt (hintsDropS S)
  /-- `Program::new`, with `TABLES`' history at the return. -/
  programNew : ProgramNew.ProgramNewAllocSpec rt S
  free : FreeSpec rt S

/-- **`start`'s callees' contracts**, with `S` bytes of stack, for the hasher `H`, the statics
memory `SM`, the thread's block of thread-local storage `tb`. -/
structure StartCallees [Host] (rt : Runtime) (S : Nat) (H : Hasher) (SM : BitVec 64 → Prop)
    (tb : BitVec 64) : Prop extends StartCalleesCore rt S H where
  randomState : RandomStateSpec rt S SM tb

end

end ProverX64V3Clmul.Shim.StartK
