module

public import Bridge.ProverAsm.Statement.Prove
public import ProverX64V3Clmul.Pool.FinishCall.WitnessTwo.Image
public import ProverX64V3Clmul.Pool.FinishCall.FixSite

/-!
# The witness of `finish`'s two passes: the branch that the pinned code takes

`head_branch`: from `L567` (directive `3625`) with the witness's memory, frame and values, the pinned `segments::run` reaches a stop entry, or the test
of `POOL` at `3735`, on the way to the dispatch, if the fixups are two tasks or more, and the inline path (`3839`) if they are fewer. It comes from the
head's own walk (`Fix.head_spec`) and the walk of the publication's tests (`Fix.pub_head`), whose premises it proves of the witness's memory.
`pooled_branch`: with 65 outputs the code takes the pool's path. `inline_branch`: with two it does not.

The code is placed by hypothesis, for any placement of the labels that has `TOPOLOGY` at the witness's address: the labels of `witLabels` are not a
placement of the code.
-/

namespace ProverX64V3Clmul.Pool.FinishCall.WitnessTwo

open ProverAsm.Statement (AtAllocFailure)
open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegmentsRun (code)
open ProverX64V3Clmul.Trace (apart_of_not_inRange)

public section

/- The labels here are the variable's or the host's. -/
attribute [-instance] ProverAsm.Runtime.Witness.labels

section
variable [Kraken.Labels] {L : Nat}

/-- `TOPOLOGY` holds two threads in the witness's memory. -/
theorem topo_at (ht : addrOf topologyLabel = 0x10600#64) : TopologyAt 2 (mem L 0) := by
  unfold TopologyAt
  rw [ht]
  exact ⟨2, 0, by w_at, by w_at, by w_at, rfl, by decide⟩

omit [Kraken.Labels] in
/-- `run`'s frame. -/
theorem frameFit : FrameFit 568 0x20000#64 := ⟨by decide, by decide⟩

theorem frame_topo (ht : addrOf topologyLabel = 0x10600#64) : Apart (0x20000#64 - 8#64) 2456 (addrOf topologyLabel) topoBytes := by
  rw [ht]; unfold Apart; decide

/-- **The head's precondition holds of the witness**, `IN_TASK` at `0x10348`. -/
theorem headPre (hL : L ≤ 65) (ht : addrOf topologyLabel = 0x10600#64) :
    Fix.HeadPre (F L).R 0x10348#64 (F L).base (F L).L (F L).T (mem L 0) where
  frame i hi := by
    have e : (0x20000#64 - 8#64 + BitVec.ofNat 64 i).toNat = 0x20000 - 8 + i := by bv_omega
    exact mapped (by show _ ≤ (0x20000#64 - 8#64 + BitVec.ofNat 64 i).toNat; omega) (by show (0x20000#64 - 8#64 + BitVec.ofNat 64 i).toNat < _; omega)
  frameNw := frameFit.noWrap
  frameTopo := frame_topo ht
  frameIt := by show Apart (0x20000#64 - 8#64) 2456 0x10348#64 1; unfold Apart; decide
  topo := topo_at ht
  topoNw := by rw [ht]; unfold NoWrap; decide
  T59 := by show 2 < _; decide
  itW := word (by decide) (by rw [show val L 0 ((0x10348#64 : BitVec 64).toNat / 8 * 8) = 0 from rfl, Nat.zero_div, Nat.zero_mod])
  itNw := by unfold NoWrap; decide
  itTopo := by rw [ht]; unfold Apart; decide
  wL := by show WordAt (mem L 0) (0x20000#64 + BitVec.ofNat 64 16) 8 L; exact wordFrame (by decide) rfl (by omega)
  wBase := by show WordAt (mem L 0) (0x20000#64 + BitVec.ofNat 64 24) 8 0x30000; exact wordFrame (by decide) rfl (by decide)
  wIt := by show WordAt (mem L 0) (0x20000#64 + BitVec.ofNat 64 64) 8 0x10348; exact wordFrame (by decide) rfl (by decide)
  L63 := by show L < _; omega

end

variable [Host] {k L : Nat}

/-- **The branch.** RBX holds the task count. -/
theorem head_branch (hL : L ≤ 65) (hp : Placed code k) (ht : addrOf topologyLabel = 0x10600#64) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 3625)) (hrsp : reg st.data .rsp = (F L).R) (hmem : st.data.dmem = (F L).d) :
    Eventually (step1 Host.exe) (fun st' ↦ AtAllocFailure st' ∨ (reg st'.data .rbx = BitVec.ofNat 64 (F L).nT ∧
      ((st'.pc = Host.addrOf (k + 3735) ∧ 2 ≤ (F L).nT) ∨ (st'.pc = Host.addrOf (k + 3839) ∧ (F L).nT < 2)))) st := by
  refine (Fix.head_spec (Stp := AtAllocFailure) hp hpc hrsp (by rw [hmem]; exact headPre hL ht)).bind fun st1 h1 ↦ ?_
  rcases h1 with h1 | ⟨hpc1, H⟩
  · exact .done _ (.inl h1)
  have hn : (F L).nT < 2 ^ 64 := by
    have h1 : (F L).nT ≤ (F L).L := Fixups.nTasks_le ((F L).fixF fun _ ↦ False)
    have h2 : (F L).L = L := rfl
    omega
  have htopo : TopologyAt 2 st1.data.dmem := TopologyAt.of_agree (topo_at (L := L) ht) fun i hi ↦ by
    unfold topoBytes at hi
    have e : (addrOf topologyLabel + BitVec.ofNat 64 i).toNat = 0x10600 + i := by rw [ht]; bv_omega
    refine (H.out _ (fun hin ↦ ?_) fun hin ↦ ?_).trans (by rw [hmem]; rfl)
    · have hin := (ProverX64V3Clmul.Runtime.inRange_iff (a := 0x20000#64 + 448#64) (n := 600) (by decide)).1 hin
      rw [e] at hin
      simp only [show (0x20000#64 + 448#64).toNat = 0x201C0 from rfl] at hin
      omega
    · have hin := (ProverX64V3Clmul.Runtime.inRange_iff (a := 0x10348#64) (n := 1) (by decide)).1 hin
      rw [e] at hin
      simp only [BitVec.toNat_ofNat] at hin
      omega
  refine (Fix.pub_head hp (S := 568) (R := (F L).R) (n := (F L).nT) (T := 2) frameFit hpc1 H.rsp H.rbx hn H.frame htopo (by rw [ht]; unfold NoWrap; decide)
    (frame_topo ht) (by decide)).mono fun st2 h2 ↦ ?_
  obtain ⟨hpc2, -, -, -, hreg⟩ := h2
  refine .inr ⟨(hreg .rbx (by simp [Fix.pubKeep])).trans H.rbx, hpc2.imp (fun h ↦ ⟨h.1, h.2.1⟩) fun h ↦ ⟨h.1, ?_⟩⟩
  exact h.2.resolve_right (by decide)

/-- **With 65 outputs the pinned code takes the pool's path**: a stop entry, or `POOL`'s test with two tasks in RBX, not the inline call. -/
theorem pooled_branch (hp : Placed code k) (ht : addrOf topologyLabel = 0x10600#64) {st : MachineState} (hpc : st.pc = Host.addrOf (k + 3625))
    (hrsp : reg st.data .rsp = (F 65).R) (hmem : st.data.dmem = (F 65).d) :
    Eventually (step1 Host.exe) (fun st' ↦ AtAllocFailure st' ∨ (st'.pc = Host.addrOf (k + 3735) ∧ reg st'.data .rbx = 2#64)) st := by
  have hn : (F 65).nT = 2 := by decide
  refine (head_branch (by decide) hp ht hpc hrsp hmem).mono fun st' h ↦ h.imp_right fun ⟨hb, h⟩ ↦ ?_
  rw [hn] at hb h
  exact ⟨(h.resolve_right fun h ↦ absurd h.2 (by decide)).1, hb⟩

/-- With two outputs it takes the path in place. -/
theorem inline_branch (hp : Placed code k) (ht : addrOf topologyLabel = 0x10600#64) {st : MachineState} (hpc : st.pc = Host.addrOf (k + 3625))
    (hrsp : reg st.data .rsp = (F 2).R) (hmem : st.data.dmem = (F 2).d) :
    Eventually (step1 Host.exe) (fun st' ↦ AtAllocFailure st' ∨ (st'.pc = Host.addrOf (k + 3839) ∧ reg st'.data .rbx = 1#64)) st := by
  have hn : (F 2).nT = 1 := by decide
  refine (head_branch (by decide) hp ht hpc hrsp hmem).mono fun st' h ↦ h.imp_right fun ⟨hb, h⟩ ↦ ?_
  rw [hn] at hb h
  exact ⟨(h.resolve_left fun h ↦ absurd h.2 (by decide)).1, hb⟩

#guard_axioms pooled_branch
#guard_axioms inline_branch

end

end ProverX64V3Clmul.Pool.FinishCall.WitnessTwo
