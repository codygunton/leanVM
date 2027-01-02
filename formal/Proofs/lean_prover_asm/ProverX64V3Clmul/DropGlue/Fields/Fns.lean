module

public import ProverX64V3Clmul.DropGlue.Fields.Spec
public import Bridge.ProverX64V3Clmul.Code.Bus.GkrSplitEqSplitEq
public import Bridge.ProverX64V3Clmul.Code.Bus.LeafBusFormBusForm
public import Bridge.ProverX64V3Clmul.Code.Bus.LeafBusFormVec3
public import Bridge.ProverX64V3Clmul.Code.Bus.TableSumcheckClaimsVec
public import Bridge.ProverX64V3Clmul.Code.Bus.TableSumcheckTableInputVec
public import Bridge.ProverX64V3Clmul.Code.Field.Gf264x3F192Vec2
public import Bridge.ProverX64V3Clmul.Code.Isa.FieldKVec
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.KeccakGkrOutputClaimOutputClaim
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.ProtocolClaimClaim
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.ProverScratchScratch
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.WitnessExtentVec
public import Bridge.ProverX64V3Clmul.Code.Pool.ParallelSlotVec2
public import Bridge.ProverX64V3Clmul.Code.Std.VecVec3
public import Bridge.ProverX64V3Clmul.Code.Std.VecVec4
public import Bridge.ProverX64V3Clmul.Code.Std.VecVec5
public import Bridge.ProverX64V3Clmul.Code.Std.VecVec6
public import Bridge.ProverX64V3Clmul.Code.Transcript.TranscriptProverStateProverState
public import Bridge.ProverX64V3Clmul.Code.Whir.BasisPatternPattern
public import Bridge.ProverX64V3Clmul.Code.Whir.BasisPatternVec
public import Bridge.ProverX64V3Clmul.Code.Whir.BasisProjectionProjection
public import Bridge.ProverX64V3Clmul.Code.Whir.BasisRingRing
public import Bridge.ProverX64V3Clmul.Code.Whir.BasisRingVec
public import Bridge.ProverX64V3Clmul.Code.Whir.PcsCommittedCommitted
public import Bridge.ProverX64V3Clmul.Code.Whir.RingSwitchDeferredRingSwitchOutputVec
public import Bridge.ProverX64V3Clmul.Code.Whir.RingSwitchRingFoldVec
public import Bridge.ProverX64V3Clmul.Code.Whir.RingSwitchRingSwitchProveStateVec
public import Bridge.ProverX64V3Clmul.Code.Whir.StackOpenRingSwitchOpenRingSwitchOpen
public import Bridge.ProverX64V3Clmul.Code.Whir.StackOpenStackClaimVec
public import Bridge.ProverX64V3Clmul.Code.Whir.WhirLigeroWitnessLigeroWitness
public import Bridge.ProverX64V3Clmul.Code.Whir.WhirProverDataProverData

/-!
# The drop glue of the values that own `Vec`s (x86-64)

One line for each function: its frame, the value's bytes that it reads, and its parts in the order in which it frees them (`Fn`). The kernel checks the line against the placed code (`Fn.Ok`), and `Fn.spec` gives the contract:
the drop gives back the listed live blocks and no other, leaves the hole alone, and no run of it stops. The bytes of stack are the drop's frame and `free`'s.
-/

namespace ProverX64V3Clmul.DropGlue.Fields

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Shim.Drop

set_option Elab.async false

@[expose] public section

/-- The frame of a drop without a loop: RBX. -/
abbrev f1 : Fr := ⟨8, 0, [(.rbx, 8)]⟩

/-- The frame of a drop with a loop: RBX, R12 to R15. -/
abbrev f5 : Fr := ⟨40, 0, [(.rbx, 8), (.r12, 16), (.r13, 24), (.r14, 32), (.r15, 40)]⟩

/-- `leaf::BusForm`: its terms, its constants' coefficients. -/
def busForm : Fn := ⟨Bus.LeafBusFormBusForm.code, Bus.LeafBusFormBusForm.entryLabel, f1, 40, .rbx, .r14, [.vec ⟨0, false⟩ 2, .vec ⟨24, false⟩]⟩
/-- `[Vec<F192>; 2]`. -/
def vec2 : Fn := ⟨Field.Gf264x3F192Vec2.code, Field.Gf264x3F192Vec2.entryLabel, f1, 40, .rbx, .r14, [.vec ⟨0, false⟩ 2, .vec ⟨24, false⟩]⟩
/-- `keccak_gkr::protocol::Claim`. -/
def claim : Fn := ⟨KeccakGkr.ProtocolClaimClaim.code, KeccakGkr.ProtocolClaimClaim.entryLabel, f1, 40, .rbx, .r14, [.vec ⟨0, false⟩ 2, .vec ⟨24, false⟩]⟩
/-- `keccak_gkr::prover::Scratch`. -/
def scratch : Fn := ⟨KeccakGkr.ProverScratchScratch.code, KeccakGkr.ProverScratchScratch.entryLabel, f1, 40, .rbx, .r14, [.vec ⟨0, false⟩ 2, .vec ⟨24, false⟩]⟩
/-- `keccak_gkr::OutputClaim`. -/
def outputClaim : Fn := ⟨KeccakGkr.KeccakGkrOutputClaimOutputClaim.code, KeccakGkr.KeccakGkrOutputClaimOutputClaim.entryLabel, f1, 64, .rbx, .r14, [.vec ⟨0, false⟩ 2, .vec ⟨24, false⟩, .vec ⟨48, false⟩]⟩
/-- `gkr::SplitEq`. -/
def splitEq : Fn := ⟨Bus.GkrSplitEqSplitEq.code, Bus.GkrSplitEqSplitEq.entryLabel, f1, 64, .rbx, .r14, [.vec ⟨0, false⟩ 2, .vec ⟨24, false⟩, .vec ⟨48, false⟩]⟩
/-- `[Vec<Option<(usize, usize)>>; 3]`. -/
def vec3 : Fn := ⟨Std.VecVec3.code, Std.VecVec3.entryLabel, f1, 64, .rbx, .r14, [.vec ⟨0, false⟩ 2, .vec ⟨24, false⟩, .vec ⟨48, false⟩]⟩
/-- `whir::ProverData`: the tree, the codeword (a tag and a `Vec`), the message. -/
def proverData : Fn := ⟨Whir.WhirProverDataProverData.code, Whir.WhirProverDataProverData.entryLabel, f1, 136, .rbx, .r14, [.vec ⟨72, false⟩ 2, .vec ⟨96, false⟩, .tag 0 ⟨48, false⟩, .vec ⟨120, false⟩]⟩
/-- `whir::LigeroWitness`, laid out as `ProverData`. -/
def ligeroWitness : Fn := ⟨Whir.WhirLigeroWitnessLigeroWitness.code, Whir.WhirLigeroWitnessLigeroWitness.entryLabel, f1, 136, .rbx, .r14, [.vec ⟨72, false⟩ 2, .vec ⟨96, false⟩, .tag 0 ⟨48, false⟩, .vec ⟨120, false⟩]⟩
/-- `pcs::Committed`: a `ProverData`, and the `Vec` at 168. -/
def committed : Fn := ⟨Whir.PcsCommittedCommitted.code, Whir.PcsCommittedCommitted.entryLabel, f1, 184, .rbx, .r14, [.vec ⟨72, false⟩ 2, .vec ⟨96, false⟩, .tag 0 ⟨48, false⟩, .vec ⟨120, false⟩, .vec ⟨168, false⟩]⟩
/-- `basis::Ring`. -/
def ring : Fn := ⟨Whir.BasisRingRing.code, Whir.BasisRingRing.entryLabel, f1, 96, .rbx, .r14, [.vec ⟨0, false⟩ 2, .vec ⟨24, false⟩, .vec ⟨56, false⟩, .vec ⟨80, false⟩]⟩
/-- `basis::Pattern`. -/
def pattern : Fn := ⟨Whir.BasisPatternPattern.code, Whir.BasisPatternPattern.entryLabel, f1, 112, .rbx, .r14, [.vec ⟨0, false⟩ 2, .vec ⟨24, false⟩, .vec ⟨48, false⟩, .vec ⟨72, false⟩, .vec ⟨96, false⟩]⟩
/-- `basis::Projection`. -/
def projection : Fn := ⟨Whir.BasisProjectionProjection.code, Whir.BasisProjectionProjection.entryLabel, f1, 112, .rbx, .r14, [.vec ⟨0, false⟩ 2, .vec ⟨24, false⟩, .vec ⟨48, false⟩, .vec ⟨72, false⟩, .vec ⟨96, false⟩]⟩
/-- `Vec<basis::Ring>`. -/
def rings : Fn := ⟨Whir.BasisRingVec.code, Whir.BasisRingVec.entryLabel, f5, 24, .r14, .rbx, [.rows ⟨0, 120, [⟨0, false⟩, ⟨24, false⟩, ⟨56, false⟩, ⟨80, false⟩], 88, 4, false, 1⟩, .buf 0]⟩
/-- `Vec<(ring_switch::RingFold, usize, usize)>`. -/
def ringFolds : Fn := ⟨Whir.RingSwitchRingFoldVec.code, Whir.RingSwitchRingFoldVec.entryLabel, f5, 24, .r14, .rbx, [.rows ⟨0, 176, [⟨0, false⟩, ⟨24, false⟩, ⟨48, false⟩, ⟨72, false⟩, ⟨104, false⟩, ⟨128, false⟩], 136, 4, false, 1⟩, .buf 0]⟩
/-- `Vec<basis::Pattern>`. -/
def patterns : Fn := ⟨Whir.BasisPatternVec.code, Whir.BasisPatternVec.entryLabel, f5, 24, .r14, .rbx, [.rows ⟨0, 120, [⟨0, false⟩, ⟨24, false⟩, ⟨48, false⟩, ⟨72, false⟩, ⟨96, false⟩], 104, 4, false, 1⟩, .buf 0]⟩
/-- `Vec<StackClaim>`. -/
def stackClaims : Fn := ⟨Whir.StackOpenStackClaimVec.code, Whir.StackOpenStackClaimVec.entryLabel, f5, 24, .r14, .rbx, [.rows ⟨0, 56, [⟨0, false⟩], 8, 4, false, 1⟩, .buf 0]⟩
/-- `RingSwitchOpen`, its claims each a point and an optional `s_hat_v`. -/
def ringSwitchOpen : Fn := ⟨Whir.StackOpenRingSwitchOpenRingSwitchOpen.code, Whir.StackOpenRingSwitchOpenRingSwitchOpen.entryLabel, f5, 24, .r14, .rbx, [.rows ⟨0, 48, [⟨0, false⟩, ⟨24, true⟩], 32, 4, false, 1⟩, .buf 0]⟩
/-- `Vec<DeferredRingSwitchOutput>`. -/
def switchOutputs : Fn := ⟨Whir.RingSwitchDeferredRingSwitchOutputVec.code, Whir.RingSwitchDeferredRingSwitchOutputVec.entryLabel, f5, 24, .r14, .rbx, [.rows ⟨0, 4656, [⟨0, false⟩], 8, 4, false, 1⟩, .buf 0]⟩
/-- `Vec<RingSwitchProveState>`. -/
def switchStates : Fn := ⟨Whir.RingSwitchRingSwitchProveStateVec.code, Whir.RingSwitchRingSwitchProveStateVec.entryLabel, f5, 24, .r14, .rbx, [.rows ⟨0, 1560, [⟨0, false⟩], 8, 4, false, 1⟩, .buf 0]⟩
/-- `Vec<table_sumcheck::TableInput>`. -/
def tableInputs : Fn := ⟨Bus.TableSumcheckTableInputVec.code, Bus.TableSumcheckTableInputVec.entryLabel, f5, 24, .r14, .rbx, [.rows ⟨0, 96, [⟨0, false⟩, ⟨24, false⟩], 32, 4, false, 1⟩, .buf 0]⟩
/-- `Vec<table_sumcheck::Claims>`. -/
def tableClaims : Fn := ⟨Bus.TableSumcheckClaimsVec.code, Bus.TableSumcheckClaimsVec.entryLabel, f5, 24, .r14, .rbx, [.rows ⟨0, 48, [⟨0, false⟩, ⟨24, false⟩], 32, 4, false, 1⟩, .buf 0]⟩
/-- `[Vec<leaf::BusForm>; 3]`. -/
def busForms3 : Fn := ⟨Bus.LeafBusFormVec3.code, Bus.LeafBusFormVec3.entryLabel, f5, 72, .rbx, .r14, [.rows ⟨0, 72, [⟨0, false⟩, ⟨24, false⟩], 32, 4, false, 1⟩, .buf 0, .rows ⟨24, 72, [⟨0, false⟩, ⟨24, false⟩], 32, 5, false, 1⟩, .buf 24, .rows ⟨48, 72, [⟨0, false⟩, ⟨24, false⟩], 32, 5, false, 1⟩, .buf 48]⟩
/-- `transcript::ProverState`: the bytes of the proof, then its openings. -/
def proverState : Fn := ⟨Transcript.TranscriptProverStateProverState.code, Transcript.TranscriptProverStateProverState.entryLabel, f5, 288, .rbx, .r14, [.vec ⟨240, false⟩ 2, .rows ⟨264, 24, [⟨0, false⟩], 8, 5, false, 1⟩, .buf 264]⟩
/-- `Vec<Slot<((), Option<Vec<[F192Unreduced; 40]>>)>>`. -/
def slots : Fn := ⟨Pool.ParallelSlotVec2.code, Pool.ParallelSlotVec2.entryLabel, f5, 24, .r14, .rbx, [.rows ⟨0, 128, [⟨0, true⟩], 8, 4, true, 1⟩, .buf 0]⟩
/-- `Vec<witness::Extent>`. -/
def extents : Fn := ⟨KeccakGkr.WitnessExtentVec.code, KeccakGkr.WitnessExtentVec.entryLabel, f5, 24, .r14, .rbx, [.rows ⟨0, 40, [⟨0, false⟩], 8, 4, false, 1⟩, .buf 0]⟩
/-- `Vec<(String, u64)>`. -/
def namedTimes : Fn := ⟨Std.VecVec5.code, Std.VecVec5.entryLabel, f5, 24, .r14, .rbx, [.rows ⟨0, 32, [⟨0, false⟩], 8, 4, false, 1⟩, .buf 0]⟩
/-- `Vec` of 56 bytes an element, two `Vec`s in each. -/
def outPairs : Fn := ⟨Std.VecVec4.code, Std.VecVec4.entryLabel, f5, 24, .r14, .rbx, [.rows ⟨0, 56, [⟨0, false⟩, ⟨24, false⟩], 32, 4, false, 1⟩, .buf 0]⟩
/-- `Vec` of 48 bytes an element, a `Vec` at 24. -/
def ranges : Fn := ⟨Std.VecVec6.code, Std.VecVec6.entryLabel, f5, 24, .r14, .rbx, [.rows ⟨0, 48, [⟨24, false⟩], 32, 4, false, 1⟩, .buf 0]⟩
/-- `Vec` of 32 bytes an element, a `Vec` at 8. -/
def constants : Fn := ⟨Isa.FieldKVec.code, Isa.FieldKVec.entryLabel, f5, 24, .r14, .rbx, [.rows ⟨0, 32, [⟨8, false⟩], 16, 4, false, 1⟩, .buf 0]⟩

end

public section

theorem busForm_ok : busForm.Ok := by decide +kernel
theorem vec2_ok : vec2.Ok := by decide +kernel
theorem claim_ok : claim.Ok := by decide +kernel
theorem scratch_ok : scratch.Ok := by decide +kernel
theorem outputClaim_ok : outputClaim.Ok := by decide +kernel
theorem splitEq_ok : splitEq.Ok := by decide +kernel
theorem vec3_ok : vec3.Ok := by decide +kernel
theorem proverData_ok : proverData.Ok := by decide +kernel
theorem ligeroWitness_ok : ligeroWitness.Ok := by decide +kernel
theorem committed_ok : committed.Ok := by decide +kernel
theorem ring_ok : ring.Ok := by decide +kernel
theorem pattern_ok : pattern.Ok := by decide +kernel
theorem projection_ok : projection.Ok := by decide +kernel
theorem rings_ok : rings.Ok := by decide +kernel
theorem ringFolds_ok : ringFolds.Ok := by decide +kernel
theorem patterns_ok : patterns.Ok := by decide +kernel
theorem stackClaims_ok : stackClaims.Ok := by decide +kernel
theorem ringSwitchOpen_ok : ringSwitchOpen.Ok := by decide +kernel
theorem switchOutputs_ok : switchOutputs.Ok := by decide +kernel
theorem switchStates_ok : switchStates.Ok := by decide +kernel
theorem tableInputs_ok : tableInputs.Ok := by decide +kernel
theorem tableClaims_ok : tableClaims.Ok := by decide +kernel
theorem busForms3_ok : busForms3.Ok := by decide +kernel
theorem proverState_ok : proverState.Ok := by decide +kernel
theorem slots_ok : slots.Ok := by decide +kernel
theorem extents_ok : extents.Ok := by decide +kernel
theorem namedTimes_ok : namedTimes.Ok := by decide +kernel
theorem outPairs_ok : outPairs.Ok := by decide +kernel
theorem ranges_ok : ranges.Ok := by decide +kernel
theorem constants_ok : constants.Ok := by decide +kernel

variable [Host] {k : Nat} {rt : Runtime} {S Sf : Nat}

theorem busForm_spec (hp : Placed Bus.LeafBusFormBusForm.code k) (hfree : FreeSpec rt Sf) (hS : Sf + 16 ≤ S) : busForm.Spec rt S := Fn.spec busForm_ok hp hfree hS
theorem vec2_spec (hp : Placed Field.Gf264x3F192Vec2.code k) (hfree : FreeSpec rt Sf) (hS : Sf + 16 ≤ S) : vec2.Spec rt S := Fn.spec vec2_ok hp hfree hS
theorem claim_spec (hp : Placed KeccakGkr.ProtocolClaimClaim.code k) (hfree : FreeSpec rt Sf) (hS : Sf + 16 ≤ S) : claim.Spec rt S := Fn.spec claim_ok hp hfree hS
theorem scratch_spec (hp : Placed KeccakGkr.ProverScratchScratch.code k) (hfree : FreeSpec rt Sf) (hS : Sf + 16 ≤ S) : scratch.Spec rt S := Fn.spec scratch_ok hp hfree hS
theorem outputClaim_spec (hp : Placed KeccakGkr.KeccakGkrOutputClaimOutputClaim.code k) (hfree : FreeSpec rt Sf) (hS : Sf + 16 ≤ S) : outputClaim.Spec rt S := Fn.spec outputClaim_ok hp hfree hS
theorem splitEq_spec (hp : Placed Bus.GkrSplitEqSplitEq.code k) (hfree : FreeSpec rt Sf) (hS : Sf + 16 ≤ S) : splitEq.Spec rt S := Fn.spec splitEq_ok hp hfree hS
theorem vec3_spec (hp : Placed Std.VecVec3.code k) (hfree : FreeSpec rt Sf) (hS : Sf + 16 ≤ S) : vec3.Spec rt S := Fn.spec vec3_ok hp hfree hS
theorem proverData_spec (hp : Placed Whir.WhirProverDataProverData.code k) (hfree : FreeSpec rt Sf) (hS : Sf + 16 ≤ S) : proverData.Spec rt S := Fn.spec proverData_ok hp hfree hS
theorem ligeroWitness_spec (hp : Placed Whir.WhirLigeroWitnessLigeroWitness.code k) (hfree : FreeSpec rt Sf) (hS : Sf + 16 ≤ S) : ligeroWitness.Spec rt S := Fn.spec ligeroWitness_ok hp hfree hS
theorem committed_spec (hp : Placed Whir.PcsCommittedCommitted.code k) (hfree : FreeSpec rt Sf) (hS : Sf + 16 ≤ S) : committed.Spec rt S := Fn.spec committed_ok hp hfree hS
theorem ring_spec (hp : Placed Whir.BasisRingRing.code k) (hfree : FreeSpec rt Sf) (hS : Sf + 16 ≤ S) : ring.Spec rt S := Fn.spec ring_ok hp hfree hS
theorem pattern_spec (hp : Placed Whir.BasisPatternPattern.code k) (hfree : FreeSpec rt Sf) (hS : Sf + 16 ≤ S) : pattern.Spec rt S := Fn.spec pattern_ok hp hfree hS
theorem projection_spec (hp : Placed Whir.BasisProjectionProjection.code k) (hfree : FreeSpec rt Sf) (hS : Sf + 16 ≤ S) : projection.Spec rt S := Fn.spec projection_ok hp hfree hS
theorem rings_spec (hp : Placed Whir.BasisRingVec.code k) (hfree : FreeSpec rt Sf) (hS : Sf + 48 ≤ S) : rings.Spec rt S := Fn.spec rings_ok hp hfree hS
theorem ringFolds_spec (hp : Placed Whir.RingSwitchRingFoldVec.code k) (hfree : FreeSpec rt Sf) (hS : Sf + 48 ≤ S) : ringFolds.Spec rt S := Fn.spec ringFolds_ok hp hfree hS
theorem patterns_spec (hp : Placed Whir.BasisPatternVec.code k) (hfree : FreeSpec rt Sf) (hS : Sf + 48 ≤ S) : patterns.Spec rt S := Fn.spec patterns_ok hp hfree hS
theorem stackClaims_spec (hp : Placed Whir.StackOpenStackClaimVec.code k) (hfree : FreeSpec rt Sf) (hS : Sf + 48 ≤ S) : stackClaims.Spec rt S := Fn.spec stackClaims_ok hp hfree hS
theorem ringSwitchOpen_spec (hp : Placed Whir.StackOpenRingSwitchOpenRingSwitchOpen.code k) (hfree : FreeSpec rt Sf) (hS : Sf + 48 ≤ S) : ringSwitchOpen.Spec rt S := Fn.spec ringSwitchOpen_ok hp hfree hS
theorem switchOutputs_spec (hp : Placed Whir.RingSwitchDeferredRingSwitchOutputVec.code k) (hfree : FreeSpec rt Sf) (hS : Sf + 48 ≤ S) : switchOutputs.Spec rt S := Fn.spec switchOutputs_ok hp hfree hS
theorem switchStates_spec (hp : Placed Whir.RingSwitchRingSwitchProveStateVec.code k) (hfree : FreeSpec rt Sf) (hS : Sf + 48 ≤ S) : switchStates.Spec rt S := Fn.spec switchStates_ok hp hfree hS
theorem tableInputs_spec (hp : Placed Bus.TableSumcheckTableInputVec.code k) (hfree : FreeSpec rt Sf) (hS : Sf + 48 ≤ S) : tableInputs.Spec rt S := Fn.spec tableInputs_ok hp hfree hS
theorem tableClaims_spec (hp : Placed Bus.TableSumcheckClaimsVec.code k) (hfree : FreeSpec rt Sf) (hS : Sf + 48 ≤ S) : tableClaims.Spec rt S := Fn.spec tableClaims_ok hp hfree hS
theorem busForms3_spec (hp : Placed Bus.LeafBusFormVec3.code k) (hfree : FreeSpec rt Sf) (hS : Sf + 48 ≤ S) : busForms3.Spec rt S := Fn.spec busForms3_ok hp hfree hS
theorem proverState_spec (hp : Placed Transcript.TranscriptProverStateProverState.code k) (hfree : FreeSpec rt Sf) (hS : Sf + 48 ≤ S) : proverState.Spec rt S := Fn.spec proverState_ok hp hfree hS
theorem slots_spec (hp : Placed Pool.ParallelSlotVec2.code k) (hfree : FreeSpec rt Sf) (hS : Sf + 48 ≤ S) : slots.Spec rt S := Fn.spec slots_ok hp hfree hS
theorem extents_spec (hp : Placed KeccakGkr.WitnessExtentVec.code k) (hfree : FreeSpec rt Sf) (hS : Sf + 48 ≤ S) : extents.Spec rt S := Fn.spec extents_ok hp hfree hS
theorem namedTimes_spec (hp : Placed Std.VecVec5.code k) (hfree : FreeSpec rt Sf) (hS : Sf + 48 ≤ S) : namedTimes.Spec rt S := Fn.spec namedTimes_ok hp hfree hS
theorem outPairs_spec (hp : Placed Std.VecVec4.code k) (hfree : FreeSpec rt Sf) (hS : Sf + 48 ≤ S) : outPairs.Spec rt S := Fn.spec outPairs_ok hp hfree hS
theorem ranges_spec (hp : Placed Std.VecVec6.code k) (hfree : FreeSpec rt Sf) (hS : Sf + 48 ≤ S) : ranges.Spec rt S := Fn.spec ranges_ok hp hfree hS
theorem constants_spec (hp : Placed Isa.FieldKVec.code k) (hfree : FreeSpec rt Sf) (hS : Sf + 48 ≤ S) : constants.Spec rt S := Fn.spec constants_ok hp hfree hS

end

#guard_axioms busForm_spec
#guard_axioms vec2_spec
#guard_axioms claim_spec
#guard_axioms scratch_spec
#guard_axioms outputClaim_spec
#guard_axioms splitEq_spec
#guard_axioms vec3_spec
#guard_axioms proverData_spec
#guard_axioms ligeroWitness_spec
#guard_axioms committed_spec
#guard_axioms ring_spec
#guard_axioms pattern_spec
#guard_axioms projection_spec
#guard_axioms rings_spec
#guard_axioms ringFolds_spec
#guard_axioms patterns_spec
#guard_axioms stackClaims_spec
#guard_axioms ringSwitchOpen_spec
#guard_axioms switchOutputs_spec
#guard_axioms switchStates_spec
#guard_axioms tableInputs_spec
#guard_axioms tableClaims_spec
#guard_axioms busForms3_spec
#guard_axioms proverState_spec
#guard_axioms slots_spec
#guard_axioms extents_spec
#guard_axioms namedTimes_spec
#guard_axioms outPairs_spec
#guard_axioms ranges_spec
#guard_axioms constants_spec

end ProverX64V3Clmul.DropGlue.Fields
