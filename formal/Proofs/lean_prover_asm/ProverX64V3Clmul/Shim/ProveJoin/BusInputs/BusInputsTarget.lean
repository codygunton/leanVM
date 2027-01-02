import ProverX64V3Clmul.Shim.ProveJoin.BusInputs.FromCommitOf
import ProverX64V3Clmul.Shim.ProveJoin.BusInputs.Whole
import ProverX64V3Clmul.Execute.ExecOnce.EntryTrace
import ProverAsm.Heavy

/-!
# C8.01: the inputs of the bus

`BusInputsReached`: from the entry of `prove_execution` to its call of `prove_balance`. Its proof joins the two parts at 3748, where the commitment has returned: `fromCommit` and `commitToBus`.
-/

namespace ProverX64V3Clmul.Shim.ProveJoin.BusInputs

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Prove.Cut

section
variable {F : List Directive} {k lo hi : Nat}

/-- A call in a part of the code is a call in the code. -/
theorem callsIn_all {c : Nat × Option Label} (h : c ∈ callsIn F lo hi) : c ∈ callsIn F 0 F.length := by
  unfold callsIn at h ⊢
  obtain ⟨⟨d, i⟩, h1, h2⟩ := List.mem_filterMap.1 h
  refine List.mem_filterMap.2 ⟨(d, i), ?_, h2⟩
  obtain ⟨l1, l2⟩ := List.mk_mem_zipIdx_iff_le_and_getElem?_sub.1 h1
  rw [List.drop_zero, Nat.sub_zero, List.take_length, List.mk_mem_zipIdx_iff_le_and_getElem?_sub]
  rw [List.getElem?_take] at l2
  split at l2
  · rw [List.getElem?_drop, Nat.add_sub_cancel' l1] at l2
    exact ⟨Nat.zero_le _, l2⟩
  · cases l2

/-- **A refused allocation of a part of the code** is one of the code, seen from an earlier state of the run; the code's stage may have dispatches besides. -/
theorem stageStop_all [Host] {s0 s st : MachineState} {ds : List ClaimSite} (h0 : Reaches s0 s) (h : StageStop (stageOf F k lo hi) s st) : StageStop { stageOf F k 0 F.length with disps := ds } s0 st := by
  cases h with
  | lib mem at_ answered =>
    obtain ⟨c, r, h1, h⟩ := answered
    obtain ⟨⟨i, l⟩, h3, h4⟩ := List.mem_filterMap.1 mem
    obtain ⟨c0, h5, h6⟩ := List.mem_map.1 h3
    exact .lib (List.mem_filterMap.2 ⟨(i, l), List.mem_map.2 ⟨c0, callsIn_all h5, h6⟩, h4⟩) at_ ⟨c, r, ⟨h0.trans h1.1, h1.2⟩, h⟩
  | sub mem call entry ends =>
    obtain ⟨l, h1, rfl⟩ := List.mem_map.1 mem
    obtain ⟨h2, h3⟩ := List.mem_filter.1 (List.mem_dedup.1 h1)
    obtain ⟨c0, h4, h5⟩ := List.mem_filterMap.1 h2
    exact .sub (List.mem_map.2 ⟨l, List.mem_dedup.2 (List.mem_filter.2 ⟨List.mem_filterMap.2 ⟨c0, callsIn_all h4, h5⟩, h3⟩), rfl⟩) (h0.trans call) entry ends
  | claim mem => exact absurd mem List.not_mem_nil
  | record mem call entry run at_ =>
    obtain ⟨h1, h2⟩ := List.mem_filter.1 mem
    obtain ⟨c0, h4, h5⟩ := List.mem_filterMap.1 h1
    exact .record (List.mem_filter.2 ⟨List.mem_filterMap.2 ⟨c0, callsIn_all h4, h5⟩, h2⟩) (h0.trans call) entry run at_

end

end ProverX64V3Clmul.Shim.ProveJoin.BusInputs

namespace Deployment.C8.Target

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Shim.ProveJoin.Rows ProverX64V3Clmul.Shim.ProveJoin.BusInputs

/-- **C8.01, the bus's inputs** (`cpu/mod.rs`): each execution from the entry of `prove_execution` comes to its call of `leaf::prove_balance`, over the witness's build, the stack's commitment and the out-of-domain value. There the machine holds the specification's state where the bus starts,
and the call has the witness's layout and columns (`BusCall`).

Or it ends before: with an error of the input (`FrontErr`), at a refused allocation of a call that the code names, at an end of the pool's setup where the process has no pool yet (`ExecRefused`), or for the count of the threads (`ManyThreads`).
The premises are those of `FromExecution`; `fromExecution_two` has all of them on one state with two threads. It is the row `BusCallInputs`. -/
def BusInputsReached [Host] : Prop :=
  FromExecution execJobAllocs execCode.length fun cd x rt S σ cold T pool wp tb cell off sc ebl kbl mx st ↦
    ∃ W z ps σ' T' pool' wp' sc' own a q stack bufs zb, BusCall cd x rt S σ cold T pool wp tb cell off sc ebl kbl mx W z ps σ' T' pool' wp' sc' own a q stack bufs zb st

theorem BusInputsReached_holds [Host] : BusInputsReached := by
  intro Block C Rel b x tb cell off Hm szs secs sp sq sv Sw So cd K hl hM L E B hw hh X σ0 program bl m σ e ks ebl kbl mx cold T pool wp sc A r i hr hbase hi
  obtain ⟨j, hj, h | h⟩ := fromCommit C Rel b x tb cell off Hm szs secs sp sq sv Sw So cd K hl hM L E B hw hh X σ0 program bl m σ e ks ebl kbl mx cold T pool wp sc A r i hr hbase hi
  swap
  · exact ⟨j, hj, .inr h⟩
  obtain ⟨j', hj', h | h⟩ := commitToBus cd x b.rt (b.S - 1024) σ cold T pool wp tb cell off sc ebl kbl mx r i
    ⟨Block, C, Rel, b, Hm, Sw, So, σ0, program, bl, m, e, ks, ⟨rfl, rfl⟩, K, hl, hM, L, ⟨_, _, _, _, _, E⟩, B, hw, hh, X, A, hr, hbase, hi⟩ j hj h
  · exact ⟨j', hj.trans hj', .inl h⟩
  obtain ⟨_, _, kR, _, _, _, _, _, _, _, _, hcb, -⟩ := K.build
  have hC := ProverAsm.Commit.X64.Keep.CommitCode.of_placed K.commit
  obtain ⟨kc, hkc⟩ := ProverAsm.Commit.X64.Absorb.AbsorbCode.onceClosure (ProverAsm.Commit.X64.Absorb.AbsorbCode.of_placed (ProverAsm.Commit.X64.Absorb.CodePlaced.mono K.commit (List.subset_append_left _ _)))
  obtain ⟨kg, hkg⟩ := hC.finishGrow
  exact ⟨j', hj.trans hj', .inr (.inr (.inl (.inl ⟨_, ⟨kR, kg, kc, hcb.run, hkg, hkc, rfl⟩, .inl (stageStop_all (Runs.reaches (hr.runs hj)) h)⟩)))⟩

/-- The row `BusCallInputs`, as the join of the stages takes it. -/
theorem busCallInputs [Host] : BusCallInputs := BusInputsReached_holds

#guard_axioms BusInputsReached_holds
#guard_axioms busCallInputs

end Deployment.C8.Target
