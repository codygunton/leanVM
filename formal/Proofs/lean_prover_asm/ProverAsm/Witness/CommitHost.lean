module

public import ProverAsm.Witness.CommitTwo
public import ProverAsm.Witness.TransformTwoOnce
public import ProverAsm.Commit.X64.Keep.CommitField
public import ProverAsm.Runtime.LibcWitness.AnyHost
import ProverAsm.Heavy

/-!
# The premises of the commitment on a host of the pinned functions

`CommitTwo.lean` has `CommitPre` in one state, with two threads and a real stack. The placed code asks two clauses
more: `KeepTls` and `ImageSource` (`Commit/X64/Keep/CommitField.lean`). `keep_tls_two` and `image_source_two` prove
them there, and `commit_premises_two` joins the three.

`commit_run_two` applies `commit_field` to that state: on a host with the code and the C library, the run from 3267
goes to 3673 with `CommitPost`, or to a stop. Its open premises are the contracts of three pinned functions: `drain` and
the two initializers. `Once::call`'s comes from its placed code.

`Witness/Place/Entry.lean` has the host.
-/

namespace ProverAsm.Witness.TwoState

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime XmssAsm.Witness
open ProverAsm.Runtime.LibcWitness (wrt rgN rgN' CContracts)
open ProverAsm.Runtime.LibcWitness.Two (End tbE pE wE)
open ProverAsm.Contract.Prove.EntryImage ProverAsm.Witness.ImageWindows ProverAsm.Witness.EntryProve
open ProverAsm.Witness.WarmProve
open ProverAsm.Witness.EntryLoaded (nat_ofNat nat_add)
open ProverAsm.Witness.Commit (zs)
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Commit.X64.Keep
open ProverAsm.Commit.X64.Absorb (CodePlaced)

@[expose] public section

/-- **All that the commitment's code asks of its start `m`**, at the commitment's stack over 64 bytes for the runtime,
with two threads: the trusted precondition and the two clauses that it misses. `C` has the offsets of the
thread-locals. -/
def CommitPremises [Kraken.Labels] [End] (C : Label → Nat) (m : MachineData) : Prop :=
  CommitPre (wrt 64) (commitStack 64) sT 2 pE wE cellW (scW C) proveCommitLoc (zs 128) m ∧
    KeepTls (commitStack 64) sT 2 pE wE cellW (scW C) (zs 128) m ∧
    ImageSource (commitStack 64) sT 2 cellW (scW C) m

end

public section

section
variable [Kraken.Labels] [End] {G C : Label → Nat} {S : Nat}

/-! ## `KeepTls` -/

/-- The stack and the frame are in `Area`. -/
theorem frame_area (hS : S ≤ 65536) {q : BitVec 64}
    (h : ProverAsm.Runtime.scratch (mC G C) S q ∨ Fragment.InFrag (mC G C) 2888 q) : Area q := by
  rcases h with h | h
  · exact (stack_commit (G := G) (C := C) hS).area (Nat.lt_of_lt_of_le h (Nat.le_add_right _ _))
  · have h : InRange (0x20100000#64 - 8#64) 2896 q := h
    rw [show 0x20100000#64 - 8#64 = BitVec.ofNat 64 0x200FFFF8 by decide] at h
    have := rgN h (by decide)
    unfold Area
    omega

/-- A byte outside `Area` that is none of the runtime's and that no thread uses. -/
theorem start_byte (hF : HostFacts G C) (hS : S ≤ 65536) {q : BitVec 64} (h1 : 648 ≤ q.toNat)
    (h2 : q.toNat < 0x40001000) (ha : ¬ Area q) (ho : ¬ sT.own q) (hc : ¬ InRegions ((scW C).regions 2) q)
    (hu : ¬ (DispatchReads pE wE 2 cellW (dT G C esC) q ∨ WorkerMem sT wE 2 tbE (dT G C esC) q))
    (hl : ¬ LateMem sT 2 tbE q) : StartByte S sT 2 pE wE cellW (scW C) (mC G C) q where
  mapped := dT_some data_commit h2
  off := ⟨fun h => ha (frame_area hS (.inl h)), ho, hc, fun h => h.elim (fun h => hu (.inl (.inl h))) fun h => hl h.2,
    fun h => ha (frame_area hS (.inr h))⟩
  got := got_byte hF h1
  used := hu

/-- **`KeepTls`.** -/
theorem keep_tls_two (hF : HostFacts G C) (hT : ThreadFacts C) (hS : S ≤ 65536) :
    KeepTls S sT 2 pE wE cellW (scW C) (zs 128) (mC G C) := by
  have hi : 0x30000000 ≤ ((scW C).tbs 0 + addrOf inTaskDtpoffLabel).toNat ∧
      ((scW C).tbs 0 + addrOf inTaskDtpoffLabel).toNat < 0x30000098 := it_at hT
  refine ⟨?_, it_clear hF hT data_commit, start_byte hF hS (by omega) (by omega) (by unfold Area; omega) (fun ho => ?_)
    (it_scratch hT) (it_used hF hT data_commit) (it_late hF hT data_commit), fun _ h => ?_,
    fun h => ?_, ?_, fun q hq => ?_⟩
  · rw [msg_commit]
    decide
  · have := own_at ho
    omega
  · have := ro_low hF (.inl ⟨Nat.le_refl 2, h⟩)
    omega
  · rw [msg_commit, show (zs 128).length = 128 from List.length_replicate] at h
    have := rgN (A := 0x20003000) (n := 1024) h (by decide)
    omega
  · exact index_at hF data_commit inTask_index
  · have hw := win_of0 hF (tls_label inTask_index) (n := 16) (by decide) hq
    have hl := win_low hF hw
    have hb : ¬ Busy q := busy_win (index_quiet _ List.mem_cons_self) hw hl.2
    refine ⟨start_byte hF hS (by omega) (by omega) (by unfold Area; omega) (fun ho => ?_)
      (fun h => hb (scratch_busy hT h)) (fun h => hb (busy_at hF hT data_commit h))
      fun h => hb (late_busy hF hT h), fun h => ?_⟩
    · have := own_at ho
      omega
    · rw [← h] at hi
      omega

/-! ## `ImageSource` -/

/-- **A region that the image fixes, in the run.** -/
theorem run_off (hF : HostFacts G C) (hT : ThreadFacts C) (hS : S ≤ 65536) {r : BitVec 64 × Nat}
    (hr : r ∈ proveImage.fixed) : RunOff S sT 2 (scW C) (mC G C) r where
  stack q hq := by
    have h1 := (fixed_off hF hr hq).1
    have h2 : ¬ Area q := by unfold Area; omega
    exact ⟨fun h => h2 (frame_area hS (.inl h)), fun h => h2 (frame_area hS (.inr h))⟩
  heap q hq := by
    have h1 := (fixed_off hF hr hq).1
    refine ⟨fun ho => ?_, fun b hb h => ?_⟩
    · have := own_at ho
      omega
    · have := live_at hb h
      omega
  tls q hq i hi h := by
    have h1 := (fixed_off hF hr hq).1
    rcases h with h | h
    · have h : InRange (scratchCell (tbE i) (C scratchDtpoffLabel)) scratchCellBytes q := h
      rw [cell_eq hT i] at h
      have := local_block hT hi scratch_mem h
      omega
    · obtain ⟨l, hl, -, h⟩ := word_local h
      have := local_block hT hi hl h
      omega

/-- **The linked file's part.** -/
theorem image_at_two (hF : HostFacts G C) : ImageAt 2 (mC G C).dmem := by
  have hl := link_ok hF
  have hf := file_at hF (data_commit)
  have ht : ∀ {r : BitVec 64 × Nat}, r ∈ proveImage.fixed → NoWrap r.1 r.2 := fun h =>
    hl.noWrap _ (List.mem_append_left _ h)
  exact {
    tab := fun t h _ => ⟨hf.table t (absorb_mem h), ht (table_fixed (absorb_mem h)),
      hl.linkOff (table_fixed (absorb_mem h))⟩
    slot := hl.linkOff (slot_fixed claim_mem)
    apart := (hl.groups _ sinkGroup_mem).sublist (List.Sublist.append
      ((List.sublist_append_left Contract.Commit.Merkle.absorbTables transformTables).map _)
      (List.Sublist.cons_cons _ (List.nil_sublist _)))
    sinkVt := fun _ hq => hl.sinkVt_off hq
    inputs := fun _ hr _ hq => hl.tables_off hr hq
    errnoWrap := ht (got_fixed errno_mem)
    errnoStatics := fun q hq ⟨s, hs, h⟩ =>
      (hl.linkOff (got_fixed errno_mem)).statics q hq ⟨s, List.mem_append_left _ hs, h⟩
    errnoOne := fun h => absurd h (Nat.lt_irrefl 2)
    index := index_at hF data_commit ProverAsm.Contract.Prove.EntryImage.scratch_mem
    indexOff := hl.linkOff (tls_fixed ProverAsm.Contract.Prove.EntryImage.scratch_mem)
    runJt := pass_table hF data_commit
    runJtOff := hl.linkOff (jump_fixed runClosure_jump)
    cxa := (loader_at (m := mC G C) hF data_commit rfl).cxa }

/-- **`ImageSource`.** -/
theorem image_source_two (hF : HostFacts G C) (hT : ThreadFacts C) (hS : S ≤ 65536) :
    ImageSource S sT 2 cellW (scW C) (mC G C) := by
  have hi := it_at hT
  have off : ∀ {r : BitVec 64 × Nat}, r ∈ proveImage.fixed → ¬ InRange r.1 r.2 itT := fun hr h => by
    have := (fixed_off hF hr h).1
    omega
  refine ⟨image_at_two hF, {
    tab := fun t h _ => run_off hF hT hS (table_fixed (absorb_mem h))
    slot := run_off hF hT hS (slot_fixed claim_mem)
    errnoOne := fun h => absurd h (Nat.lt_irrefl 2)
    errnoCell := fun _ q hq h => ?_
    index := run_off hF hT hS (tls_fixed ProverAsm.Contract.Prove.EntryImage.scratch_mem)
    runJt := run_off hF hT hS (jump_fixed runClosure_jump)
    dtpoff := (loader_at (m := mC G C) hF data_commit rfl).scratch
    inTask := fun n => inTaskImage_of n fun _ _ hr => off hr
    inTaskIndex := off (tls_fixed ProverAsm.Contract.Prove.EntryImage.scratch_mem)
    inTaskRunJt := off (jump_fixed runClosure_jump)
    inTaskRead := fun ⟨r, hr, h⟩ => ?_ }⟩
  · have h1 := (fixed_off hF (got_fixed errno_mem) hq).1
    rw [show cellW = tbE 0 + addrOf workerIdDtpoffLabel from congrArg (· + addrOf workerIdDtpoffLabel) tb_eq] at h
    have := local_block hT (by decide) worker_mem h
    omega
  · rcases List.mem_cons.mp hr with rfl | hr
    · obtain ⟨_, hf⟩ := sinkVt_mem
      exact off (slot_fixed hf) h
    · exact off (sinkRo_fixed hr) h

/-- **All that the commitment's code asks of its start holds in one state.** -/
theorem commit_premises_two (hF : HostFacts G C) (hT : ThreadFacts C) :
    CommitPremises C (mC G C) :=
  ⟨commit_pre_two hF hT stacks_two.2, keep_tls_two hF hT stacks_two.2, image_source_two hF hT stacks_two.2⟩

end

/-! ## On a host -/

-- The labels are the host's, not those of the model states that this file imports.
attribute [local instance high] instLabelsOfHost

section
variable [Host] [End] {G C : Label → Nat}

/-- **The run of the commitment from that state**, on a host with the pinned code and the C library, to the drop of the
trace with `CommitPost`, or to a stop. -/
theorem commit_run_two (hF : HostFacts G C) (hT : ThreadFacts C) (hP : CodePlaced commitCode)
    (hfit : RuntimeFits (wrt 64) 64) (hL : CContracts (wrt 64) 64 tbP) (hbc : BcmpSpecDf 64) {Sw : Nat}
    (hSw : jobStack 64 ≤ Sw) (h1 : TopologyInitSpec (wrt 64) 64 tbP)
    (h2 : PoolInitSpec (wrt 64) 64 tbP (C scratchDtpoffLabel))
    (h3 : ∀ S, 64 ≤ S → S ≤ Sw → DrainSpec (wrt 64) S cellW (C scratchDtpoffLabel)) :
    ∃ k, NativeRustcX64.Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k ∧
      Eventually (step1 Host.exe) (fun st ↦ (st.pc = Host.addrOf (k + 3673) ∧
        CommitPost (wrt 64) (commitStack 64) sT 2 pE wE cellW (scW C) proveCommitLoc (zs 128) (mC G C) st.data) ∨
          AtStop st) ⟨mC G C, Host.addrOf (k + 3267)⟩ := by
  obtain ⟨k, hp⟩ := (CommitCode.of_placed hP).prove
  have h4 : ∀ S, OnceCallSpec (wrt 64) S := fun S => (CommitCode.of_placed hP).sink.onceCall_spec S
  have hj : 64 ≤ Sw := by
    have := stack_eqs 64
    omega
  have hR : RuntimeContracts (wrt 64) 64 Sw tbP cellW (C scratchDtpoffLabel) :=
    ⟨⟨hfit, rfl, hL.memcpy, hL.memmove, hL.memset, hL.bcmp, hL.malloc, hL.calloc, hL.realloc, hL.memalign, hL.free,
      hL.futexWake, hL.tls, hL.plt, hL.log10, hL.cxa, h1, h2, h3 64 (Nat.le_refl _) hj, h4 64⟩, h3, h4⟩
  exact ⟨k, hp, commit_field hP hp hR hbc hSw (Nat.le_refl _) sT 2 pE wE (scW C) (zs 128) tb_eq.symm rfl (mC G C)
    (commit_premises_two hF hT)⟩

end

end

#guard_axioms commit_premises_two
#guard_axioms commit_run_two

end ProverAsm.Witness.TwoState
