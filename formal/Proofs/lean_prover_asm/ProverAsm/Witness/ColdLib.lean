module

public import ProverAsm.Runtime.LibcWitness.Threads.Code
public import ProverAsm.Witness.Place.All
import ProverAsm.Witness.PlaceOwners
import ProverAsm.Heavy

/-!
# The host of all pinned functions, with a library that makes no thread (x86-64)

`host2` is the host of `Witness.Place.All` with another library after the same functions: the seven functions of `Threads/Code.lean` and
the refusing `pthread_create` in place of labels with no code, and a jump to `abort` at three labels of pinned functions that are not in the
package (`standIns`). The functions, the data windows and the owners' check are those of `Place.All`; only what has the new labels
is checked here.

It is a module apart from the contracts: `Place.All` has an instance of `Host`, and the premises are put together in
`Witness.ColdLibHolds`.
-/

namespace ProverAsm.Witness.ColdLib

open NativeRustcX64 NativeRustc.ElfWitness ProverAsm.Runtime ProverAsm.Runtime.LibcWitness ProverAsm.Runtime.LibcWitness.Threads
open ProverAsm.Witness ProverAsm.Witness.Place ProverAsm.Witness.Place.All ProverAsm.Witness.Place.Rests ProverAsm.Witness.PlaceOwners
open ProverAsm.Witness.PlaceHost ProverAsm.Witness.LibHost ProverAsm.Witness.CallLabels ProverAsm.Witness.SeqHost

@[expose] public section

/-- The labels of `Threads/Code.lean` that `Place.All` has with no code. -/
def madeLabels : List Label := ["pthread_attr_init", "pthread_attr_setstacksize", "pthread_attr_destroy", "pthread_detach", "sysconf",
  "dlsym", "pthread_create"]

/-- A worker's start routine. -/
def startL : Label := "_RNvNvMs0_NtNtNtCs8ZKwes1zzDd_3std3sys6thread4unixNtB7_6Thread3new12thread_start"
/-- The report of used up thread ids. -/
def idsL : Label := "_RNvNvMNtNtCs8ZKwes1zzDd_3std6thread2idNtB4_8ThreadId3new9exhausted"
/-- The drop of a start block. -/
def dropL : Label :=
  "_RINvNtCskADBYZwJmSU_4core3ptr9drop_glueINtNtCsgFX3jaOk65H_5alloc5boxed3BoxNtNtNtCs8ZKwes1zzDd_3std6thread9lifecycle10ThreadInitEEB1g_"

def standIns : Program := stopAt startL ++ (stopAt idsL ++ stopAt dropL)

/-- The labels with no code that stay. -/
def stubs2 : Program := (stubLabels.filter fun l ↦ !madeLabels.contains l).flatMap fun l ↦ [.label l, .nops 16]

def lib2 : Program := (libcOf libNames ++ Common.Memcpy.code) ++ (Common.Memset.code ++ (more ++ ((threadsCode ++ standIns) ++ stubs2)))

/-- The rests of the owners that `Place.All`'s library does not have. -/
def newRests : List Nat := ((progLabels lib2).map fun l ↦ Nat.mod (ownOf l) M).filter fun r ↦ !restLib.contains r

end

public section

theorem lib2_size : bytes lib2 ≤ 2 ^ 20 := by decide +kernel

theorem lib2_keys : Bits.scanOwn M [] ((progLabels lib2).map fun l ↦ Nat.mod (labelKey l) M) 0 = true := by
  decide +kernel

theorem lib2_rests : ∀ l ∈ progLabels lib2, Nat.mod (ownOf l) M ∈ restLib ∨ Nat.mod (ownOf l) M ∈ newRests := by
  decide +kernel

theorem new_code : ∀ r ∈ newRests, r ∉ allRests := by decide +kernel

theorem new_data : ∀ r ∈ newRests, r ∉ callLabels.map fun l ↦ Nat.mod (ownOf l) M := by decide +kernel

theorem off_rests (l : Label) (h : Nat.mod (ownOf l) M ∈ restLib) : ownOf l ∉ codes.flatMap (·.own) :=
  (owners_lib (ks := chunk 0) rests_ok (chunks 0 (by decide))).2.2.1 l h

theorem own_rests {o : Nat} (h : o ∈ codes.flatMap (·.own)) : Nat.mod o M ∈ allRests := by
  rw [← rests_ok]
  exact List.mem_map.mpr ⟨_, h, rfl⟩

theorem data2 {l : Label} (hl : l ∈ callLabels) : Nat.mod (ownOf l) M ∉ newRests :=
  fun h ↦ new_data _ h (List.mem_map.mpr ⟨l, hl, rfl⟩)

theorem code2 (l : Label) (hl : l ∈ progLabels lib2) : ownOf l ∉ codes.flatMap (·.own) := by
  rcases lib2_rests l hl with h | h
  · exact off_rests l h
  · exact fun hm ↦ new_code _ h (own_rests hm)

theorem off2 (l : Label) (hl : l ∈ progLabels lib2) : l ∉ callLabels := by
  intro hm
  rcases lib2_rests l hl with h | h
  · exact data_rests l hm h
  · exact data2 hm h

theorem nodup2 : (progLabels lib2).Nodup := labels_nodup lib2_keys

/-- **The labels of the host are different**, and no function has a label of the library. -/
theorem labels2 : LibOk codes callLabels lib2 := ⟨labels_ok.own, labels_ok.data, nodup2, code2, off2⟩

/-- The host. -/
@[expose, instance_reducible]
def host2 : Host := libHost codes callLabels lib2 (Nat.le_trans (joined_bytes codes) size_ok) few_ok lib2_size

/-- **Each pinned function is placed.** -/
theorem placed2 {f : Fn} (hf : f ∈ functions) : ∃ k, @NativeRustcX64.Placed host2 f.code k :=
  lib_fn _ _ _ labels2 (List.mem_append_right _ hf)

theorem lib2_part {F : List Directive} {j : Nat} (hj : F.IsInfixAt lib2 j) : ∃ k, @NativeRustcX64.Placed host2 F k :=
  ⟨_, lib_part _ _ _ labels2 hj⟩

/-- `CURRENT`'s offset is the one of the library's runtime. -/
theorem current2 (B : Nat) : (wrt B).current = @addrOf (@instLabelsOfHost host2) currentDtpoffLabel :=
  .symm (lib_cell (cells := Place.Cells.fns) (rest := functions) _ _ _ labels2 (by decide +kernel)
    (show (currentDtpoffLabel, _) ∈ cellsAt by decide +kernel))

/-! ## The pinned functions of a cold setup -/

theorem in_Pool1 {f : Fn} (h : f ∈ Place.Pool1.fns) : f ∈ functions := by
  unfold functions
  repeat first
    | with_reducible exact List.mem_append_right _ h
    | refine List.mem_append_left _ ?_

theorem in_Isa1 {f : Fn} (h : f ∈ Place.Isa1.fns) : f ∈ functions := by
  unfold functions
  repeat first
    | with_reducible exact List.mem_append_right _ h
    | refine List.mem_append_left _ ?_

theorem in_Runtime1 {f : Fn} (h : f ∈ Place.Runtime1.fns) : f ∈ functions := by
  unfold functions
  repeat first
    | with_reducible exact List.mem_append_right _ h
    | refine List.mem_append_left _ ?_

theorem poolEntry_in : ∃ k, @NativeRustcX64.Placed host2 ProverX64V3Clmul.Pool.ParallelPoolClosure0.code k :=
  placed2 (f := Place.Pool1.fParallelPoolClosure0) (in_Pool1 (by simp [Place.Pool1.fns]))

theorem poolSetup_in : ∃ k, @NativeRustcX64.Placed host2 ProverX64V3Clmul.Pool.ParallelPoolClosure02.code k :=
  placed2 (f := Place.Pool1.fParallelPoolClosure02) (in_Pool1 (by simp [Place.Pool1.fns]))

theorem drain_in : ∃ k, @NativeRustcX64.Placed host2 ProverX64V3Clmul.Pool.ParallelDrain.code k :=
  placed2 (f := Place.Pool1.fParallelDrain) (in_Pool1 (by simp [Place.Pool1.fns]))

theorem topoEntry_in : ∃ k, @NativeRustcX64.Placed host2 ProverX64V3Clmul.Pool.TopologyTopologyClosure0.code k :=
  placed2 (f := Place.Pool1.fTopologyTopologyClosure0) (in_Pool1 (by simp [Place.Pool1.fns]))

theorem topoSetup_in : ∃ k, @NativeRustcX64.Placed host2 ProverX64V3Clmul.Pool.TopologyTopologyClosure02.code k :=
  placed2 (f := Place.Pool1.fTopologyTopologyClosure02) (in_Pool1 (by simp [Place.Pool1.fns]))

theorem perfCores_in : ∃ k, @NativeRustcX64.Placed host2 ProverX64V3Clmul.Pool.TopologyPerfCores.code k :=
  placed2 (f := Place.Pool1.fTopologyPerfCores) (in_Pool1 (by simp [Place.Pool1.fns]))

theorem onceCall_in : ∃ k, @NativeRustcX64.Placed host2 ProverX64V3Clmul.Isa.OnceCall.code k :=
  placed2 (f := Place.Isa1.fOnceCall) (in_Isa1 (by simp [Place.Isa1.fns]))

theorem growVec_in : ∃ k, @NativeRustcX64.Placed host2 ProverX64V3Clmul.Isa.RawVecInnerFinishGrow.code k :=
  placed2 (f := Place.Isa1.fRawVecInnerFinishGrow) (in_Isa1 (by simp [Place.Isa1.fns]))

theorem fileOpenC_in : ∃ k, @NativeRustcX64.Placed host2 ProverX64V3Clmul.Runtime.FileOpenC.code k :=
  placed2 (f := Place.Runtime1.fFileOpenC) (in_Runtime1 (by simp [Place.Runtime1.fns]))

theorem threadNew_in : ∃ k, @NativeRustcX64.Placed host2 ProverX64V3Clmul.Runtime.ThreadNew.code k :=
  placed2 (f := Place.Runtime1.fThreadNew) (in_Runtime1 (by simp [Place.Runtime1.fns]))

theorem cStringFromVec_in : ∃ k, @NativeRustcX64.Placed host2 ProverX64V3Clmul.Runtime.CStringFromVec.code k :=
  placed2 (f := Place.Runtime1.fCStringFromVec) (in_Runtime1 (by simp [Place.Runtime1.fns]))

theorem register_in : ∃ k, @NativeRustcX64.Placed host2 ProverX64V3Clmul.Runtime.Register.code k :=
  placed2 (f := Place.Runtime1.fRegister) (in_Runtime1 (by simp [Place.Runtime1.fns]))

theorem spawnHooksDrop_in : ∃ k, @NativeRustcX64.Placed host2 ProverX64V3Clmul.Runtime.SpawnHooksDrop.code k :=
  placed2 (f := Place.Runtime1.fSpawnHooksDrop) (in_Runtime1 (by simp [Place.Runtime1.fns]))

theorem getenv0_in : ∃ k, @NativeRustcX64.Placed host2 ProverX64V3Clmul.Runtime.Getenv0.code k :=
  placed2 (f := Place.Runtime1.fGetenv0) (in_Runtime1 (by simp [Place.Runtime1.fns]))

theorem formatInner_in : ∃ k, @NativeRustcX64.Placed host2 ProverX64V3Clmul.Runtime.FormatInner.code k :=
  placed2 (f := Place.Runtime1.fFormatInner) (in_Runtime1 (by simp [Place.Runtime1.fns]))

theorem fmtWrite_in : ∃ k, @NativeRustcX64.Placed host2 ProverX64V3Clmul.Runtime.FmtWrite.code k :=
  placed2 (f := Place.Runtime1.fFmtWrite) (in_Runtime1 (by simp [Place.Runtime1.fns]))

theorem stringWriteStr_in : ∃ k, @NativeRustcX64.Placed host2 ProverX64V3Clmul.Runtime.StringWriteStr.code k :=
  placed2 (f := Place.Runtime1.fStringWriteStr) (in_Runtime1 (by simp [Place.Runtime1.fns]))

theorem reserveAlloc_in : ∃ k, @NativeRustcX64.Placed host2 ProverX64V3Clmul.Runtime.ReserveAlloc.code k :=
  placed2 (f := Place.Runtime1.fReserveAlloc) (in_Runtime1 (by simp [Place.Runtime1.fns]))

theorem fmtPad_in : ∃ k, @NativeRustcX64.Placed host2 ProverX64V3Clmul.Runtime.FmtPad.code k :=
  placed2 (f := Place.Runtime1.fFmtPad) (in_Runtime1 (by simp [Place.Runtime1.fns]))

theorem fmtPadIntegral_in : ∃ k, @NativeRustcX64.Placed host2 ProverX64V3Clmul.Runtime.FmtPadIntegral.code k :=
  placed2 (f := Place.Runtime1.fFmtPadIntegral) (in_Runtime1 (by simp [Place.Runtime1.fns]))

theorem fmtWritePrefix_in : ∃ k, @NativeRustcX64.Placed host2 ProverX64V3Clmul.Runtime.FmtWritePrefix.code k :=
  placed2 (f := Place.Runtime1.fFmtWritePrefix) (in_Runtime1 (by simp [Place.Runtime1.fns]))

theorem fmtStrVerifier_in : ∃ k, @NativeRustcX64.Placed host2 ProverX64V3Clmul.Runtime.FmtStrVerifier.code k :=
  placed2 (f := Place.Runtime1.fFmtStrVerifier) (in_Runtime1 (by simp [Place.Runtime1.fns]))

theorem fmtStrCore_in : ∃ k, @NativeRustcX64.Placed host2 ProverX64V3Clmul.Runtime.FmtStrCore.code k :=
  placed2 (f := Place.Runtime1.fFmtStrCore) (in_Runtime1 (by simp [Place.Runtime1.fns]))

theorem fmtString_in : ∃ k, @NativeRustcX64.Placed host2 ProverX64V3Clmul.Runtime.FmtString.code k :=
  placed2 (f := Place.Runtime1.fFmtString) (in_Runtime1 (by simp [Place.Runtime1.fns]))

theorem fmtUsize_in : ∃ k, @NativeRustcX64.Placed host2 ProverX64V3Clmul.Runtime.FmtUsize.code k :=
  placed2 (f := Place.Runtime1.fFmtUsize) (in_Runtime1 (by simp [Place.Runtime1.fns]))

theorem fmtU32_in : ∃ k, @NativeRustcX64.Placed host2 ProverX64V3Clmul.Runtime.FmtU32.code k :=
  placed2 (f := Place.Runtime1.fFmtU32) (in_Runtime1 (by simp [Place.Runtime1.fns]))

/-! ## The library -/

theorem libc_in : ∃ k, @NativeRustcX64.Placed host2 (libcOf libNames) k := lib2_part (infix_left (infix_left (self_infix _)))
theorem memcpy_in : ∃ k, @NativeRustcX64.Placed host2 Common.Memcpy.code k := lib2_part (infix_left (infix_right (self_infix _)))
theorem memset_in : ∃ k, @NativeRustcX64.Placed host2 Common.Memset.code k := lib2_part (infix_right (infix_left (self_infix _)))

theorem more_in {F : List Directive} {j : Nat} (h : F.IsInfixAt more j) : ∃ k, @NativeRustcX64.Placed host2 F k :=
  lib2_part (infix_right (infix_right (infix_left h)))
theorem getenv_in : ∃ k, @NativeRustcX64.Placed host2 getenvCode k := more_in (infix_left (self_infix _))
theorem open_in : ∃ k, @NativeRustcX64.Placed host2 openCode k :=
  more_in (infix_right (infix_left (infix_right (infix_right (infix_right (self_infix _))))))
theorem affinity_in : ∃ k, @NativeRustcX64.Placed host2 (stopAt "sched_getaffinity") k :=
  more_in (infix_right (infix_right (self_infix _)))

theorem threads_in {F : List Directive} {j : Nat} (h : F.IsInfixAt threadsCode j) : ∃ k, @NativeRustcX64.Placed host2 F k :=
  lib2_part (infix_right (infix_right (infix_right (infix_left (infix_left h)))))

/-- **The library's functions about threads are placed.** -/
theorem threads2 : (∃ i, @NativeRustcX64.Placed host2 attrInitCode i) ∧ (∃ i, @NativeRustcX64.Placed host2 attrStackCode i) ∧
    (∃ i, @NativeRustcX64.Placed host2 attrDestroyCode i) ∧ (∃ i, @NativeRustcX64.Placed host2 detachCode i) ∧
    (∃ i, @NativeRustcX64.Placed host2 sysconfCode i) ∧ (∃ i, @NativeRustcX64.Placed host2 dlsymCode i) ∧
    (∃ i, @NativeRustcX64.Placed host2 minStackCode i) ∧ ∃ i, @NativeRustcX64.Placed host2 createCode i :=
  ⟨threads_in (infix_left (infix_left (self_infix _))), threads_in (infix_left (infix_right (self_infix _))),
    threads_in (infix_right (infix_left (infix_left (self_infix _)))), threads_in (infix_right (infix_left (infix_right (self_infix _)))),
    threads_in (infix_right (infix_right (infix_left (infix_left (self_infix _))))),
    threads_in (infix_right (infix_right (infix_left (infix_right (self_infix _))))),
    threads_in (infix_right (infix_right (infix_right (infix_left (self_infix _))))),
    threads_in (infix_right (infix_right (infix_right (infix_right (self_infix _)))))⟩

/-- **Each stand-in is placed.** -/
theorem standIn_in {l : Label} {j : Nat} (h : (stopAt l).IsInfixAt standIns j) : ∃ k, @NativeRustcX64.Placed host2 (stopAt l) k :=
  lib2_part (infix_right (infix_right (infix_right (infix_left (infix_right h)))))

theorem startStop_in : ∃ k, @NativeRustcX64.Placed host2 (stopAt startL) k := standIn_in (infix_left (self_infix _))
theorem idsStop_in : ∃ k, @NativeRustcX64.Placed host2 (stopAt idsL) k := standIn_in (infix_right (infix_left (self_infix _)))
theorem dropStop_in : ∃ k, @NativeRustcX64.Placed host2 (stopAt dropL) k :=
  standIn_in (infix_right (infix_right (self_infix _)))

/-- `TOPOLOGY`'s words do not wrap, and `POOL` is not at `0`. -/
theorem topology_wrap2 : NoWrap (@addrOf (@instLabelsOfHost host2) topologyLabel) topoBytes := by
  rw [show @addrOf (@instLabelsOfHost host2) topologyLabel = _ from lib_data _ _ _ labels2 (by decide +kernel)]
  unfold NoWrap
  decide +kernel

theorem pool_ne2 : @addrOf (@instLabelsOfHost host2) poolLabel ≠ 0 := by
  rw [show @addrOf (@instLabelsOfHost host2) poolLabel = _ from lib_data _ _ _ labels2 (by decide +kernel)]
  decide +kernel

end

#guard_axioms threads2
#guard_axioms dropStop_in
#guard_axioms topology_wrap2
#guard_axioms pool_ne2
#guard_axioms labels2
#guard_axioms placed2
#guard_axioms current2

end ProverAsm.Witness.ColdLib
