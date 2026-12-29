module

public import ProverX64V3Clmul.Shim.StartK.HoleForms
public import ProverX64V3Clmul.Shim.Start.Callees.PushMutCopies
public import ProverX64V3Clmul.Shim.Start.Callees.F192VecVecDrop

/-!
# `push_mut`'s three copies and the drop of `Vec<Vec<F192>>` leave the hole alone

`start` calls these; its return says that the hole is left alone.
-/

namespace ProverX64V3Clmul.Shim.Start

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.DropGlue

public section

variable [Host] {k : Nat} {rt : Runtime} {S Sf : Nat}

/-- `rhintPushMut_spec` with the hole left alone. -/
theorem PushMut.rhintPushMut_specH (hp : Placed ProverX64V3Clmul.Isa.IsaRHintPushMut.code k) (hS : 32 ≤ S) :
    StartK.PushMutSpecH ProverX64V3Clmul.Isa.IsaRHintPushMut.entryLabel 40 rt S :=
  StartK.PushMutSpec.hole (fun _ ↦ rhintPushMut_spec hp hS) rt

/-- `f192VecPushMut_spec` with the hole left alone. -/
theorem PushMut.f192VecPushMut_specH (hp : Placed ProverX64V3Clmul.Field.Gf264x3F192PushMut.code k) (hS : 32 ≤ S) :
    StartK.PushMutSpecH ProverX64V3Clmul.Field.Gf264x3F192PushMut.entryLabel 24 rt S :=
  StartK.PushMutSpec.hole (fun _ ↦ f192VecPushMut_spec hp hS) rt

/-- `entryPushMut_spec` with the hole left alone. -/
theorem PushMut.entryPushMut_specH (hp : Placed ProverX64V3Clmul.Field.Gf264x3F192PushMut2.code k) (hS : 32 ≤ S) :
    StartK.PushMutSpecH ProverX64V3Clmul.Field.Gf264x3F192PushMut2.entryLabel 48 rt S :=
  StartK.PushMutSpec.hole (fun _ ↦ entryPushMut_spec hp hS) rt

/-- `f192VecVecDrop_spec` with the hole left alone. -/
theorem F192VecVecDrop.f192VecVecDrop_specH (hp : Placed ProverX64V3Clmul.Field.Gf264x3F192Vec.code k)
    (hdk : DfKept) (hfree : FreeSpec rt Sf) (hS : Sf + 48 ≤ S) : StartK.F192VecVecDropSpecH rt S := by
  have h : GlueSpecH ProverX64V3Clmul.Field.Gf264x3F192Vec.entryLabel 24 (FieldsOk 24 1) (vecVecsFree 1) (vecVecsReads 1) rt S :=
    VecVec.dropH_spec (sh := vvPin) vvPin_ok hp hdk hfree hS
  have hok : FieldsOk 24 1 = VecOk := funext fun d ↦ funext fun a ↦ propext (VecVec.fieldsOk_one d a)
  have hfr : vecVecsFree 1 = vecVecFree := funext fun d ↦ funext fun a ↦ VecVec.vecVecsFree_one d a
  have hrd : vecVecsReads 1 = vecVecReads := funext fun d ↦ funext fun a ↦ VecVec.vecVecsReads_one d a
  rwa [hok, hfr, hrd] at h

end

#guard_axioms PushMut.rhintPushMut_specH
#guard_axioms PushMut.f192VecPushMut_specH
#guard_axioms PushMut.entryPushMut_specH
#guard_axioms F192VecVecDrop.f192VecVecDrop_specH

end ProverX64V3Clmul.Shim.Start
