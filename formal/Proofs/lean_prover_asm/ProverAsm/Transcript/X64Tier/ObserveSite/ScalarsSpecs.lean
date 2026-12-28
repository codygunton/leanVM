module

public import ProverAsm.Transcript.X64Tier.ObserveSite.ScalarsStep
public import Bridge.ProverX64V3Clmul.Code.Bus.LeafProveBalance
public import Bridge.ProverX64V3Clmul.Code.Bus.TableSumcheckProve
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.ProverProveLayer
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.OpenOpen
public import Bridge.ProverX64V3Clmul.Code.Whir.StackOpenOpenBatchMixedWhirStacked
import ProverAsm.Heavy

/-!
# The runs of `add_scalar` calls in the layer prover, the claims' opening, the table sumcheck and the balance

Each theorem is `scalars_spec` at one fragment (`Contract.Prove.ScalarsSite`), its checks evaluated by the kernel:

- `layer_slots_spec`: `prove_layer`'s 47 claims and the challenge after them (1098 to 1252);
- `layer_round_spec`: a round of `prove_layer`'s sumcheck (9030 to 9059);
- `layer_last_spec`: `prove_layer`'s last three claims (9344 to 9382);
- `open_round_spec`, `open_last_spec`: the two messages of `keccak_gkr::open::open` (1231 to 1254, 2968 to 2997);
- `table_round_spec`: a round of `table_sumcheck::prove` (3362 to 3387);
- `balance_shares_spec`: the two scalars of the bytecode's shares in `prove_balance` (5835 to 5856);
- `opening_draw_spec`: the challenge that `open_batch_mixed_whir_stacked` draws with no scalar before it (1631 to 1644).

Their premises besides the callees' contracts: `ScalarsPre` at the first directive, which the body around the fragment
owes.
-/

namespace ProverAsm.Transcript.X64Tier.ObserveSite

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Contract.ScalarsSite
open ProverAsm.Statement.Transcript ProverAsm.Statement.TranscriptTier
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile

public section

section
variable [Host] {k : Nat} {rt : Runtime} {S Sa : Nat} {σ : RtState} {sponge : Sponge} {proof : List UInt8}
  {openings : List (List UInt8)} {h : PsHeap} {xs : List E} {ps : BitVec 64} {m : MachineData}

/-- **The 47 claims of `prove_layer`'s slots**, then the challenge. -/
theorem layer_slots_spec (hp : Placed ProverX64V3Clmul.KeccakGkr.ProverProveLayer.code k)
    (hA : AddScalarSpec rt Sa) (hD : DuplexSpec) (hSa : addScalarStack Sa + 8 ≤ S) (hS : duplexStack + 8 ≤ S)
    (hm0 : ScalarsPre layerSlots rt S σ sponge proof openings h layerSlotsAt xs ps m) :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = Host.addrOf (k + 1252) ∧
      ∃ σ' pv, ScalarsPost layerSlots rt S σ sponge proof openings h xs ps m σ' pv st.data) ∨ AtStop st)
      ⟨m, Host.addrOf (k + 1098)⟩ :=
  scalars_spec (jt := [(1242, 1248)])
    (cs := (List.range 47).map fun j => (3800 + 24 * j, 1101 + 3 * j, layerSlots.start))
    hp hA hD hSa hS ⟨by decide, by decide, by decide, by decide, by decide⟩ (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) hm0

#guard_axioms layer_slots_spec

/-- **A round of `prove_layer`'s sumcheck**: its message, then the challenge. -/
theorem layer_round_spec (hp : Placed ProverX64V3Clmul.KeccakGkr.ProverProveLayer.code k)
    (hA : AddScalarSpec rt Sa) (hD : DuplexSpec) (hSa : addScalarStack Sa + 8 ≤ S) (hS : duplexStack + 8 ≤ S)
    (hm0 : ScalarsPre layerRound rt S σ sponge proof openings h layerRoundAt xs ps m) :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = Host.addrOf (k + 9059) ∧
      ∃ σ' pv, ScalarsPost layerRound rt S σ sponge proof openings h xs ps m σ' pv st.data) ∨ AtStop st)
      ⟨m, Host.addrOf (k + 9030)⟩ :=
  scalars_spec (jt := [(9044, 9055)])
    (cs := [(11456, 9034, layerRound.start), (11504, 9037, layerRound.start), (11528, 9040, layerRound.start)])
    hp hA hD hSa hS ⟨by decide, by decide, by decide, by decide, by decide⟩ (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) hm0

#guard_axioms layer_round_spec

/-- **`prove_layer`'s last three claims**, then the challenge. -/
theorem layer_last_spec (hp : Placed ProverX64V3Clmul.KeccakGkr.ProverProveLayer.code k)
    (hA : AddScalarSpec rt Sa) (hD : DuplexSpec) (hSa : addScalarStack Sa + 8 ≤ S) (hS : duplexStack + 8 ≤ S)
    (hm0 : ScalarsPre layerLast rt S σ sponge proof openings h layerLastAt xs ps m) :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = Host.addrOf (k + 9382) ∧
      ∃ σ' pv, ScalarsPost layerLast rt S σ sponge proof openings h xs ps m σ' pv st.data) ∨ AtStop st)
      ⟨m, Host.addrOf (k + 9344)⟩ :=
  scalars_spec (jt := [(9357, 9378)])
    (cs := [(3008, 9348, layerLast.start), (3032, 9351, layerLast.start), (3056, 9354, layerLast.start)])
    hp hA hD hSa hS ⟨by decide, by decide, by decide, by decide, by decide⟩ (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) hm0

#guard_axioms layer_last_spec

/-- `keccak_gkr::open::open`'s registers after the first scalar of a round: R15 is loaded after it. -/
@[expose] def openRoundMid : List (Reg64 × Val) :=
  [(.rbp, .own .rbp), (.rbx, .ps), (.r12, .slot 16), (.r13, .own .r13), (.r14, .frame 304)]

/-- After the second one. -/
@[expose] def openRoundEnd : List (Reg64 × Val) :=
  [(.rbp, .own .rbp), (.rbx, .ps), (.r12, .slot 16), (.r13, .own .r13), (.r15, .slot 48)]

/-- `keccak_gkr::open::open`'s registers between the scalars of its last message. -/
@[expose] def openLastMid : List (Reg64 × Val) := [(.rbx, .ps), (.r13, .own .r13), (.r14, .own .r14)]

/-- **A round's message of `keccak_gkr::open::open`**, then the challenge. -/
theorem open_round_spec (hp : Placed ProverX64V3Clmul.KeccakGkr.OpenOpen.code k)
    (hA : AddScalarSpec rt Sa) (hD : DuplexSpec) (hSa : addScalarStack Sa + 8 ≤ S) (hS : duplexStack + 8 ≤ S)
    (hm0 : ScalarsPre openRound rt S σ sponge proof openings h openRoundAt xs ps m) :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = Host.addrOf (k + 1254) ∧
      ∃ σ' pv, ScalarsPost openRound rt S σ sponge proof openings h xs ps m σ' pv st.data) ∨ AtStop st)
      ⟨m, Host.addrOf (k + 1231)⟩ :=
  scalars_spec (jt := [(1243, 1250)])
    (cs := [(256, 1236, openRoundMid), (304, 1240, openRoundEnd)])
    hp hA hD hSa hS ⟨by decide, by decide, by decide, by decide, by decide⟩ (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) hm0

#guard_axioms open_round_spec

/-- **The other message of `keccak_gkr::open::open`**, then the challenge. -/
theorem open_last_spec (hp : Placed ProverX64V3Clmul.KeccakGkr.OpenOpen.code k)
    (hA : AddScalarSpec rt Sa) (hD : DuplexSpec) (hSa : addScalarStack Sa + 8 ≤ S) (hS : duplexStack + 8 ≤ S)
    (hm0 : ScalarsPre openLast rt S σ sponge proof openings h openLastAt xs ps m) :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = Host.addrOf (k + 2997) ∧
      ∃ σ' pv, ScalarsPost openLast rt S σ sponge proof openings h xs ps m σ' pv st.data) ∨ AtStop st)
      ⟨m, Host.addrOf (k + 2968)⟩ :=
  scalars_spec (jt := [(2982, 2993)])
    (cs := [(256, 2973, openLastMid), (304, 2976, openLastMid)])
    hp hA hD hSa hS ⟨by decide, by decide, by decide, by decide, by decide⟩ (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) hm0

#guard_axioms open_last_spec

/-- **A round of the table sumcheck**: its message, then the challenge. -/
theorem table_round_spec (hp : Placed ProverX64V3Clmul.Bus.TableSumcheckProve.code k)
    (hA : AddScalarSpec rt Sa) (hD : DuplexSpec) (hSa : addScalarStack Sa + 8 ≤ S) (hS : duplexStack + 8 ≤ S)
    (hm0 : ScalarsPre tableRound rt S σ sponge proof openings h tableRoundAt xs ps m) :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = Host.addrOf (k + 3387) ∧
      ∃ σ' pv, ScalarsPost tableRound rt S σ sponge proof openings h xs ps m σ' pv st.data) ∨ AtStop st)
      ⟨m, Host.addrOf (k + 3362)⟩ :=
  scalars_spec (jt := [(3375, 3383)])
    (cs := [(1536, 3366, tableRound.start), (1584, 3369, tableRound.start), (1608, 3372, tableRound.start)])
    hp hA hD hSa hS ⟨by decide, by decide, by decide, by decide, by decide⟩ (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) hm0

#guard_axioms table_round_spec

/-- **The two scalars of the bytecode's shares in `prove_balance`**, then the challenge. -/
theorem balance_shares_spec (hp : Placed ProverX64V3Clmul.Bus.LeafProveBalance.code k)
    (hA : AddScalarSpec rt Sa) (hD : DuplexSpec) (hSa : addScalarStack Sa + 8 ≤ S) (hS : duplexStack + 8 ≤ S)
    (hm0 : ScalarsPre balanceShares rt S σ sponge proof openings h balanceSharesAt xs ps m) :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = Host.addrOf (k + 5856) ∧
      ∃ σ' pv, ScalarsPost balanceShares rt S σ sponge proof openings h xs ps m σ' pv st.data) ∨ AtStop st)
      ⟨m, Host.addrOf (k + 5835)⟩ :=
  scalars_spec (jt := [(5845, 5852)])
    (cs := [(272, 5838, balanceShares.start), (320, 5841, balanceShares.start)])
    hp hA hD hSa hS ⟨by decide, by decide, by decide, by decide, by decide⟩ (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) hm0

#guard_axioms balance_shares_spec

/-- **The challenge of `open_batch_mixed_whir_stacked`** after the ring switch, with no scalar before it. -/
theorem opening_draw_spec (hp : Placed ProverX64V3Clmul.Whir.StackOpenOpenBatchMixedWhirStacked.code k)
    (hA : AddScalarSpec rt Sa) (hD : DuplexSpec) (hSa : addScalarStack Sa + 8 ≤ S) (hS : duplexStack + 8 ≤ S)
    (hm0 : ScalarsPre openingDraw rt S σ sponge proof openings h [] xs ps m) :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = Host.addrOf (k + 1644) ∧
      ∃ σ' pv, ScalarsPost openingDraw rt S σ sponge proof openings h xs ps m σ' pv st.data) ∨ AtStop st)
      ⟨m, Host.addrOf (k + 1631)⟩ :=
  scalars_spec (jt := [(1635, 1641)])
    (cs := [])
    hp hA hD hSa hS ⟨by decide, by decide, by decide, by decide, by decide⟩ (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) hm0

#guard_axioms opening_draw_spec

end

end

end ProverAsm.Transcript.X64Tier.ObserveSite
