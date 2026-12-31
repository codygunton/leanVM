module

public import ProverAsm.Runtime.LibcWitness.Pinned.Kernel
public import ProverAsm.Runtime.LibcWitness.Pinned.Write
public import ProverAsm.Runtime.LibcWitness.Threads.Code
public import ProverAsm.Runtime.X64.PoolInit.External
public import ProverAsm.Witness.ColdLib
public import ProverAsm.Witness.Place.All
import ProverAsm.Witness.PlaceOwners
import ProverAsm.Heavy

/-!
# The host of all pinned functions, with the smallest kernel (x86-64)

`hostS` is `ColdLib.host2` with another library: the kernel's functions of `LibcWitness/Pinned/Kernel.lean` in place of an `open64` and a `sched_getaffinity` that stop, and a loop in place of the pinned `raw_vec::handle_error`. So a run in which an allocation fails goes on there, and changes nothing more.

It also has a `write` that returns `1` and writes nothing, and the label of std's error for a `write` that writes nothing (`ioCode`).

A worker's start routine is a stand-in that goes to std's report of a refused thread key (`startCode`), where `ColdLib` goes to `abort`: here each start is refused. It says nothing of the pinned `thread_start`.
-/

namespace ProverAsm.Witness.StopLib

open NativeRustcX64 NativeRustc.ElfWitness ProverAsm.Runtime ProverAsm.Runtime.LibcWitness ProverAsm.Runtime.LibcWitness.Threads
open ProverAsm.Witness ProverAsm.Witness.Place ProverAsm.Witness.Place.All ProverAsm.Witness.Place.Rests ProverAsm.Witness.PlaceOwners
open ProverAsm.Witness.PlaceHost ProverAsm.Witness.LibHost ProverAsm.Witness.CallLabels ProverAsm.Witness.SeqHost
open ProverAsm.Witness.ColdLib (madeLabels startL idsL dropL)
open ProverAsm.Runtime.Spawn (stderrFmtLabel)
open Kraken.X64.Parser

@[expose] public section

/-- `raw_vec::handle_error`. -/
def handleL : Label := "_RNvNtCsgFX3jaOk65H_5alloc7raw_vec12handle_error"

/-- **The end of a run that has no memory**: `raw_vec::handle_error` loops for ever. -/
def haltCode : List Directive := .label handleL :: ⸨prog|
.Lcw_halt:
  jmp .Lcw_halt ⸩

/-- `core::panicking::panic_fmt`. The pinned code of it is not among the functions here. -/
def panicL : Label := "_RNvNtCskADBYZwJmSU_4core9panicking9panic_fmt"

/-- A label with no code, so that no function here has its address. -/
def panicCode : List Directive := [.label panicL, .nops 16]

/-- The pinned functions but `raw_vec::handle_error`, whose place `haltCode` takes. -/
def kept : List Fn := functions.filter fun f ↦ f.sym != handleL

/-- The functions of the host. -/
def codesS : List Fn := Place.Cells.fns ++ kept

/-- The kernel's functions, and those for the random keys. -/
def kernelCode : Program := (zeroLabels.flatMap zeroCode) ++ (openAnyCode ++ (getrandomCode ++ (errnoCode ++ (haltCode ++ panicCode))))

/-- The labels that `Place.All` has with no code and this library has with one. -/
def madeLabels' : List Label := "write" :: (madeLabels ++ zeroLabels)

/-- The labels with no code that stay. -/
def stubsS : Program := (stubLabels.filter fun l ↦ !madeLabels'.contains l).flatMap fun l ↦ [.label l, .nops 16]

/-- **Each start is refused**: a worker's start routine goes to `<Stderr as Write>::write_fmt`, one of the two ends in `StartRefused`. -/
def startCode : List Directive :=
  [.label startL, .instr (.regular .W64 .W64 (.jmp (.rel (.sub (.label stderrFmtLabel) .after_current_instruction))))]

/-- A label with no code: a run ends there. -/
def reportCode : List Directive := [.label stderrFmtLabel, .nops 16]

/-- The stand-ins: a worker's start routine, the report of used up thread ids, the drop of a start block. -/
def standInsS : Program := startCode ++ (stopAt idsL ++ (stopAt dropL ++ reportCode))

/-- What makes the next label's address a multiple of `4`. -/
def padS : Nat :=
  (4 - bytes ((libcOf libNames ++ Common.Memcpy.code) ++ (Common.Memset.code ++ ((getenvCode ++ kernelCode) ++ ((threadsCode ++ standInsS) ++ (stubsS ++ writeCode))))) % 4) % 4

/-- The place of std's error for a `write` that writes nothing. -/
def zeroErrorCode : List Directive := [.label ProverAsm.Runtime.Eprint.writeZeroLabel, .nops 16]

/-- `write`, and the place of that error. -/
def ioCode : Program := (writeCode ++ [.nops padS]) ++ zeroErrorCode

/-- The library. -/
def libS : Program := (libcOf libNames ++ Common.Memcpy.code) ++ (Common.Memset.code ++ ((getenvCode ++ kernelCode) ++ ((threadsCode ++ standInsS) ++ (stubsS ++ ioCode))))

/-- The rests of the owners that `Place.All`'s library does not have. -/
def newRests : List Nat := (((progLabels libS).filter (· != handleL)).map fun l ↦ Nat.mod (ownOf l) M).filter fun r ↦ !restLib.contains r

end

public section

theorem libS_size : bytes libS ≤ 2 ^ 20 := by decide +kernel

theorem libS_keys : Bits.scanOwn M [] ((progLabels libS).map fun l ↦ Nat.mod (labelKey l) M) 0 = true := by
  decide +kernel

theorem libS_rests : ∀ l ∈ (progLabels libS).filter (· != handleL), Nat.mod (ownOf l) M ∈ restLib ∨ Nat.mod (ownOf l) M ∈ newRests := by
  decide +kernel

theorem new_code : ∀ r ∈ newRests, r ∉ allRests := by decide +kernel

theorem new_data : ∀ r ∈ newRests, r ∉ callLabels.map fun l ↦ Nat.mod (ownOf l) M := by decide +kernel

theorem off_rests (l : Label) (h : Nat.mod (ownOf l) M ∈ restLib) : ownOf l ∉ codes.flatMap (·.own) :=
  (owners_lib (ks := chunk 0) rests_ok (chunks 0 (by decide))).2.2.1 l h

theorem own_rests {o : Nat} (h : o ∈ codes.flatMap (·.own)) : Nat.mod o M ∈ allRests := by
  rw [← rests_ok]
  exact List.mem_map.mpr ⟨_, h, rfl⟩

theorem dataS {l : Label} (hl : l ∈ callLabels) : Nat.mod (ownOf l) M ∉ newRests :=
  fun h ↦ new_data _ h (List.mem_map.mpr ⟨l, hl, rfl⟩)

theorem codesS_sub : codesS.Sublist codes := (List.Sublist.refl _).append List.filter_sublist

theorem codesS_mem {o : Nat} (h : o ∈ codesS.flatMap (·.own)) : o ∈ codes.flatMap (·.own) := let ⟨f, hf, h⟩ := List.mem_flatMap.1 h; List.mem_flatMap.2 ⟨f, codesS_sub.subset hf, h⟩

theorem halt_mem : Isa1.fRawVecHandleError ∈ codes := List.mem_append_right _ (by
  have h : Isa1.fRawVecHandleError ∈ Isa1.fns := by simp [Isa1.fns]
  simp only [functions, List.mem_append]
  tauto)

theorem cells_off : Place.Cells.fns.all (fun f ↦ f.sym != handleL) = true := by decide +kernel

/-- No other pinned function has the label of `raw_vec::handle_error`. -/
theorem handle_off : ownOf handleL ∉ codesS.flatMap (·.own) := by
  intro h
  obtain ⟨f, hf, ho⟩ := List.mem_flatMap.mp h
  have hne : f ≠ Isa1.fRawVecHandleError := by
    rintro rfl
    rcases List.mem_append.1 hf with hf | hf
    · exact absurd (List.all_eq_true.1 cells_off _ hf) (by decide +kernel)
    · exact absurd (List.mem_filter.1 hf).2 (by decide +kernel)
  have hd := (List.nodup_flatMap.1 labels_ok.own).2
  have : Std.Symm (Function.onFun List.Disjoint fun f : Fn ↦ f.own) := ⟨fun _ _ h _ h1 h2 ↦ h h2 h1⟩
  have hs := hd.forall (codesS_sub.subset hf) halt_mem hne
  exact hs ho (by decide +kernel)

theorem codeS (l : Label) (hl : l ∈ progLabels libS) : ownOf l ∉ codesS.flatMap (·.own) := by
  by_cases he : l = handleL
  · exact he ▸ handle_off
  rcases libS_rests l (List.mem_filter.2 ⟨hl, bne_iff_ne.2 he⟩) with h | h
  · exact fun hm ↦ off_rests l h (codesS_mem hm)
  · exact fun hm ↦ new_code _ h (own_rests (codesS_mem hm))

theorem offS (l : Label) (hl : l ∈ progLabels libS) : l ∉ callLabels := by
  intro hm
  by_cases he : l = handleL
  · exact absurd (he ▸ hm) (by decide +kernel)
  rcases libS_rests l (List.mem_filter.2 ⟨hl, bne_iff_ne.2 he⟩) with h | h
  · exact data_rests l hm h
  · exact dataS hm h

theorem nodupS : (progLabels libS).Nodup := labels_nodup libS_keys

/-- **The labels of the host are different**, and no function has a label of the library. -/
theorem labelsS : LibOk codesS callLabels libS := ⟨List.nodup_flatMap.2 ⟨fun f hf ↦ (List.nodup_flatMap.1 labels_ok.own).1 f (codesS_sub.subset hf), (List.nodup_flatMap.1 labels_ok.own).2.sublist codesS_sub⟩, fun l hl hm ↦ labels_ok.data l hl (codesS_mem hm), nodupS, codeS, offS⟩

theorem sizeS : (codesS.map (·.size)).sum ≤ PlaceHost.dataAt := Nat.le_trans ((codesS_sub.map _).sum_le_sum fun _ _ ↦ Nat.zero_le _) size_ok

/-- The host. -/
@[expose, instance_reducible]
def hostS : Host := libHost codesS callLabels libS (Nat.le_trans (joined_bytes codesS) sizeS) few_ok libS_size

/-- **Each pinned function but `raw_vec::handle_error` is placed.** -/
theorem placedS {f : Fn} (hf : f ∈ functions) (hn : f.sym ≠ handleL := by decide) : ∃ k, @NativeRustcX64.Placed hostS f.code k :=
  lib_fn _ _ _ labelsS (List.mem_append_right _ (List.mem_filter.2 ⟨hf, bne_iff_ne.2 hn⟩))

theorem libS_part {F : List Directive} {j : Nat} (hj : F.IsInfixAt libS j) : ∃ k, @NativeRustcX64.Placed hostS F k :=
  ⟨_, lib_part _ _ _ labelsS hj⟩

/-- `CURRENT`'s offset is the one of the library's runtime. -/
theorem currentS (B : Nat) : (wrt B).current = @addrOf (@instLabelsOfHost hostS) currentDtpoffLabel :=
  .symm (lib_cell (cells := Place.Cells.fns) (rest := kept) _ _ _ labelsS (by decide +kernel)
    (show (currentDtpoffLabel, _) ∈ cellsAt by decide +kernel))

/-! ## The library -/

theorem libc_in : ∃ k, @NativeRustcX64.Placed hostS (libcOf libNames) k := libS_part (infix_left (infix_left (self_infix _)))
theorem memcpy_in : ∃ k, @NativeRustcX64.Placed hostS Common.Memcpy.code k := libS_part (infix_left (infix_right (self_infix _)))
theorem memset_in : ∃ k, @NativeRustcX64.Placed hostS Common.Memset.code k := libS_part (infix_right (infix_left (self_infix _)))
theorem start_in : ∃ k, @NativeRustcX64.Placed hostS startCode k := libS_part (infix_right (infix_right (infix_right (infix_left (infix_right (infix_left (self_infix _)))))))
theorem threads_in {F : List Directive} {j : Nat} (h : F.IsInfixAt threadsCode j) : ∃ k, @NativeRustcX64.Placed hostS F k :=
  libS_part (infix_right (infix_right (infix_right (infix_left (infix_left h)))))
theorem getenv_in : ∃ k, @NativeRustcX64.Placed hostS getenvCode k := libS_part (infix_right (infix_right (infix_left (infix_left (self_infix _)))))

theorem io_in {F : List Directive} {j : Nat} (h : F.IsInfixAt ioCode j) : ∃ j, F.IsInfixAt libS j := ⟨_, infix_right (infix_right (infix_right (infix_right (infix_right h))))⟩

theorem write_in : ∃ k, @NativeRustcX64.Placed hostS writeCode k := let ⟨_, h⟩ := io_in (infix_left (infix_left (self_infix _))); libS_part h

/-- The error's place, at a multiple of `4`. -/
theorem zeroError_at : ∃ j, zeroErrorCode.IsInfixAt libS j ∧ bytes (libS.take j) % 4 = 0 :=
  ⟨_, infix_right (infix_right (infix_right (infix_right (infix_right (infix_right (self_infix _)))))), by decide +kernel⟩

/-- **The address of a label of a host's library**, from its place `j`. -/
theorem lib_addr {fs : List Fn} {L : List Label} {lib : Program} (hb : bytes (joined fs) ≤ PlaceHost.dataAt) (hL : L.length ≤ 2 ^ 20) (hl : bytes lib ≤ 2 ^ 20)
    (h : LibOk fs L lib) {F : List Directive} {j : Nat} (hj : F.IsInfixAt lib j) {l : Label} (h0 : F[0]? = some (.label l)) :
    @addrOf (@instLabelsOfHost (libHost fs L lib hb hL hl)) l = BitVec.ofNat 64 (PlaceHost.dataAt + 0x4000 * L.length + bytes (lib.take j)) := by
  have hj1 : lib[j]? = some (.label l) := by
    obtain ⟨t, ht⟩ := hj
    have h1 := congrArg (·[0]?) ht
    simp only [List.getElem?_drop, Nat.add_zero] at h1
    rw [← h1, List.getElem?_append_left (List.getElem?_eq_some_iff.1 h0).1, h0]
  have hj' : (placeProg fs L ++ lib)[(placeProg fs L).length + j]? = some (.label l) := by
    rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left, hj1]
  have ht : (placeProg fs L ++ lib).take ((placeProg fs L).length + j) = placeProg fs L ++ lib.take j := by
    rw [List.take_append, List.take_of_length_le (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  have e : @addrOf (@instLabelsOfHost (libHost fs L lib hb hL hl)) l = BitVec.ofNat 64 (bytes (placeProg fs L ++ lib.take j)) :=
    congrArg (·.toBitVec) ((seq_label (lib_nodup h) hj').trans (congrArg (fun p ↦ Int64.ofNat (bytes p)) ht))
  rw [e, bytes_append, place_bytes hb]

theorem kernel_in {F : List Directive} {j : Nat} (h : F.IsInfixAt kernelCode j) : ∃ k, @NativeRustcX64.Placed hostS F k := libS_part (infix_right (infix_right (infix_left (infix_right h))))

theorem halt_in : ∃ k, @NativeRustcX64.Placed hostS haltCode k := kernel_in (infix_right (infix_right (infix_right (infix_right (infix_left (self_infix _))))))

theorem panic_in : ∃ k, @NativeRustcX64.Placed hostS panicCode k := kernel_in (infix_right (infix_right (infix_right (infix_right (infix_right (self_infix _))))))

private theorem zeros_infix {l : Label} : ∀ {L : List Label}, l ∈ L → ∃ j, (zeroCode l).IsInfixAt (L.flatMap zeroCode) j
  | a :: L, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨_, infix_left (self_infix _)⟩
    · obtain ⟨_, hj⟩ := zeros_infix h
      exact ⟨_, infix_right hj⟩

/-- **The kernel's functions are placed.** -/
theorem kernelS : @KernelPlaced hostS libNames :=
  @KernelPlaced.mk hostS libNames (fun _ hl ↦ let ⟨_, h⟩ := zeros_infix hl; kernel_in (infix_left h)) (kernel_in (infix_right (infix_left (self_infix _)))) (kernel_in (infix_right (infix_right (infix_left (self_infix _)))))
    (kernel_in (infix_right (infix_right (infix_right (infix_left (self_infix _)))))) (libS_part (infix_right (infix_right (infix_right (infix_left (infix_left (infix_right (infix_right (infix_left (infix_left (self_infix _))))))))))) libc_in

end

#guard_axioms labelsS
#guard_axioms placedS
#guard_axioms kernelS

end ProverAsm.Witness.StopLib
