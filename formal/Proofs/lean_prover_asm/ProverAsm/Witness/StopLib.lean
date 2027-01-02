module

public import ProverAsm.Runtime.LibcWitness.Pinned.Kernel
public import ProverAsm.Runtime.LibcWitness.Pinned.Write
public import ProverAsm.Runtime.LibcWitness.Threads.Code
public import ProverAsm.Runtime.X64.PoolInit.External
public import ProverAsm.Witness.AbortChain
public import ProverAsm.Witness.ColdLib
public import ProverAsm.Witness.Place.All
import ProverAsm.Witness.PlaceOwners
import ProverAsm.Heavy
public meta import ProverAsm.Witness.Place.Rests
public meta import ProverAsm.Witness.Place.All
public meta import ProverAsm.Witness.PlaceOwners
public meta import ProverAsm.Witness.ColdLib
public meta import ProverAsm.Runtime.LibcWitness.Pinned.Kernel
public meta import ProverAsm.Runtime.LibcWitness.Pinned.Write
public meta import ProverAsm.Runtime.LibcWitness.Threads.Code
public meta import ProverAsm.Witness.AbortChain

/-!
# The host of all pinned functions, with the smallest kernel (x86-64)

`hostS` is `ColdLib.host2` with another library: the kernel's functions of `LibcWitness/Pinned/Kernel.lean` in place of an `open64` and a `sched_getaffinity` that stop. **Each pinned function that has ingested code is on it** (`placedS`), the four that end a run with no memory too.
What the last of these calls, std's `__rust_end_short_backtrace`, has no ingested code. A loop stands for it (`Abort.backCode`), and a run that has no memory ends there.

It also has a `write` that returns `1` and writes nothing, and the label of std's error for a `write` that writes nothing (`ioCode`).

A worker's start routine is a stand-in that goes to std's report of a refused thread key (`startCode`): each start is refused. It says nothing of the pinned `thread_start`.
-/

namespace ProverAsm.Witness.StopLib

open NativeRustcX64 NativeRustc.ElfWitness ProverAsm.Runtime ProverAsm.Runtime.LibcWitness ProverAsm.Runtime.LibcWitness.Threads
open ProverAsm.Witness ProverAsm.Witness.Place ProverAsm.Witness.Place.All ProverAsm.Witness.Place.Rests ProverAsm.Witness.PlaceOwners
open ProverAsm.Witness.PlaceHost ProverAsm.Witness.LibHost ProverAsm.Witness.CallLabels ProverAsm.Witness.SeqHost
open ProverAsm.Witness.ColdLib (madeLabels startL idsL)
open ProverAsm.Runtime.Spawn (keyFailLabel)
open Kraken.X64.Parser

@[expose] public section

/-- `core::panicking::panic_fmt`. The pinned code of it is not among the functions here. -/
def panicL : Label := "_RNvNtCskADBYZwJmSU_4core9panicking9panic_fmt"

/-- A label with no code, so that no function here has its address. -/
def panicCode : List Directive := [.label panicL, .nops 16]

/-- std's `process::abort`, a label with no code, so that it has an address of its own. -/
def processCode : List Directive := [.label "_RNvNtCs8ZKwes1zzDd_3std7process5abort", .nops 16, .label "_RNvNtNtNtCs8ZKwes1zzDd_3std3sys3pal4unix14abort_internal", .nops 16]

/-- The kernel's functions, and those for the random keys. -/
def kernelCode : Program := (zeroLabels.flatMap zeroCode) ++ (openAnyCode ++ (getrandomCode ++ (errnoCode ++ (Abort.backCode ++ (panicCode ++ processCode)))))

/-- The labels that `Place.All` has with no code and this library has with one. -/
def madeLabels' : List Label := "write" :: Abort.backL :: (madeLabels ++ zeroLabels)

/-- The labels with no code that stay. -/
def stubsS : Program := (stubLabels.filter fun l ↦ !madeLabels'.contains l).flatMap fun l ↦ [.label l, .nops 16]

/-- **Each start is refused**: a worker's start routine goes to std's report of a thread-local key that could not be used, an end in `StartRefused`. -/
def startCode : List Directive := jumpTo startL keyFailLabel

/-- The place of that report, with no code of its own. -/
def reportCode : List Directive := [.label keyFailLabel, .nops 16]

/-- The stand-ins: a worker's start routine, the report of used up thread ids. -/
def standInsS : Program := startCode ++ (stopAt idsL ++ reportCode)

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
def newRests : List Nat := ((progLabels libS).map fun l ↦ Nat.mod (ownOf l) M).filter fun r ↦ !restLib.contains r

end

public section

theorem libS_size : bytes libS ≤ 2 ^ 20 := by decide +kernel

theorem libS_keys : Bits.scanOwn M [] ((progLabels libS).map fun l ↦ Nat.mod (labelKey l) M) 0 = true := by
  decide +kernel

theorem libS_rests : ∀ l ∈ progLabels libS, Nat.mod (ownOf l) M ∈ restLib ∨ Nat.mod (ownOf l) M ∈ newRests := by
  decide +kernel

#eval (newRests.filter (fun r => r ∈ allRests), newRests.length, allRests.length)
#eval ((progLabels libS).filter fun l ↦ (Nat.mod (ownOf l) M ∈ (newRests.filter (fun r => r ∈ allRests))))
theorem new_code : ∀ r ∈ newRests, r ∉ allRests := by decide +kernel

theorem new_data : ∀ r ∈ newRests, r ∉ callLabels.map fun l ↦ Nat.mod (ownOf l) M := by decide +kernel

theorem off_rests (l : Label) (h : Nat.mod (ownOf l) M ∈ restLib) : ownOf l ∉ codes.flatMap (·.own) :=
  (owners_lib (ks := chunk 0) rests_ok (chunks 0 (by decide))).2.2.1 l h

theorem own_rests {o : Nat} (h : o ∈ codes.flatMap (·.own)) : Nat.mod o M ∈ allRests := by
  rw [← rests_ok]
  exact List.mem_map.mpr ⟨_, h, rfl⟩

theorem dataS {l : Label} (hl : l ∈ callLabels) : Nat.mod (ownOf l) M ∉ newRests :=
  fun h ↦ new_data _ h (List.mem_map.mpr ⟨l, hl, rfl⟩)

theorem codeS (l : Label) (hl : l ∈ progLabels libS) : ownOf l ∉ codes.flatMap (·.own) := by
  rcases libS_rests l hl with h | h
  · exact off_rests l h
  · exact fun hm ↦ new_code _ h (own_rests hm)

theorem offS (l : Label) (hl : l ∈ progLabels libS) : l ∉ callLabels := by
  intro hm
  rcases libS_rests l hl with h | h
  · exact data_rests l hm h
  · exact dataS hm h

theorem nodupS : (progLabels libS).Nodup := labels_nodup libS_keys

/-- **The labels of the host are different**, and no function has a label of the library. -/
theorem labelsS : LibOk codes callLabels libS := ⟨labels_ok.own, labels_ok.data, nodupS, codeS, offS⟩

/-- The host. -/
@[expose, instance_reducible]
def hostS : Host := libHost codes callLabels libS (Nat.le_trans (joined_bytes codes) size_ok) few_ok libS_size

/-- **Each pinned function is placed.** -/
theorem placedS {f : Fn} (hf : f ∈ functions) : ∃ k, @NativeRustcX64.Placed hostS f.code k :=
  lib_fn _ _ _ labelsS (List.mem_append_right _ hf)

theorem libS_part {F : List Directive} {j : Nat} (hj : F.IsInfixAt libS j) : ∃ k, @NativeRustcX64.Placed hostS F k :=
  ⟨_, lib_part _ _ _ labelsS hj⟩

/-- `CURRENT`'s offset is the one of the library's runtime. -/
theorem currentS (B : Nat) : (wrt B).current = @addrOf (@instLabelsOfHost hostS) currentDtpoffLabel :=
  .symm (lib_cell (cells := Place.Cells.fns) (rest := functions) _ _ _ labelsS (by decide +kernel)
    (show (currentDtpoffLabel, _) ∈ cellsAt by decide +kernel))

/-! ## The library -/

theorem libc_in : ∃ k, @NativeRustcX64.Placed hostS (libcOf libNames) k := libS_part (infix_left (infix_left (self_infix _)))
theorem memcpy_in : ∃ k, @NativeRustcX64.Placed hostS Common.Memcpy.code k := libS_part (infix_left (infix_right (self_infix _)))
theorem memset_in : ∃ k, @NativeRustcX64.Placed hostS Common.Memset.code k := libS_part (infix_right (infix_left (self_infix _)))
theorem start_in : ∃ k, @NativeRustcX64.Placed hostS startCode k := libS_part (infix_right (infix_right (infix_right (infix_left (infix_right (infix_left (self_infix _)))))))
theorem report_in : ∃ k, @NativeRustcX64.Placed hostS reportCode k := libS_part (infix_right (infix_right (infix_right (infix_left (infix_right (infix_right (infix_right (self_infix _))))))))
theorem ids_in : ∃ k, @NativeRustcX64.Placed hostS (stopAt idsL) k := libS_part (infix_right (infix_right (infix_right (infix_left (infix_right (infix_right (infix_left (self_infix _))))))))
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

theorem back_in : ∃ k, @NativeRustcX64.Placed hostS Abort.backCode k := kernel_in (infix_right (infix_right (infix_right (infix_right (infix_left (self_infix _))))))

theorem panic_in : ∃ k, @NativeRustcX64.Placed hostS panicCode k := kernel_in (infix_right (infix_right (infix_right (infix_right (infix_right (infix_left (self_infix _)))))))

theorem process_in : ∃ k, @NativeRustcX64.Placed hostS processCode k := kernel_in (infix_right (infix_right (infix_right (infix_right (infix_right (infix_right (self_infix _)))))))

/-- The library's `abort`. -/
theorem abort_in : ∃ k, @NativeRustcX64.Placed hostS ab k :=
  let ⟨_, h⟩ := List.mem_iff_getElem?.1 (show ab ∈ blocksOf libNames by simp [blocksOf])
  libS_part (infix_left (infix_left (List.isInfixAt_flatten h)))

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
