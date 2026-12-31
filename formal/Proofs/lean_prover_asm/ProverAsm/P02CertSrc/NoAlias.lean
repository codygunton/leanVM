module

public import ProverAsm.Runtime.X64.FileFast
import ProverAsm.Heavy

/-!
# No writable segment over the bytes of the code or of the tables

`NoFileAlias f`: for each range of the file that a non-writable `PT_LOAD` segment maps (`findLoadSegment`), the file bytes of that range are none of the file bytes of a writable `PT_LOAD` segment.
The checker has `isExecNonWritable` and `isReadOnly` for the segment that holds a range, and `loadSegmentsDisjoint` for the virtual pages; it does not look at the file offsets, so two segments could map the same bytes with different flags.
`noAliasOk ph` is the test on the program headers: each non-writable load segment's file range is off each writable one's.
-/

namespace ProverAsm.P02CertSrc

open NativeRustc.Binary.Elf64 NativeRustcX64 ProverAsm.Runtime.X64

@[expose] public section

/-- **No writable load segment has a file byte that a range in a non-writable load segment has.** -/
def NoFileAlias (f : File) : Prop :=
  ∀ a n p, f.findLoadSegment a n = some p → (p.pFlags &&& PF_W) == 0 → ∀ q ∈ f.loadSegments, (q.pFlags &&& PF_W) != 0 →
    q.pOffset + q.pFilesz ≤ p.pOffset + (a - p.pVaddr) ∨ p.pOffset + (a - p.pVaddr) + n ≤ q.pOffset

/-- The test on the program headers. -/
def noAliasOk (ph : List Phdr) : Bool :=
  (ph.filter fun p ↦ p.pType == PT_LOAD).all fun p ↦ (p.pFlags &&& PF_W) != 0 ||
    (ph.filter fun p ↦ p.pType == PT_LOAD).all fun q ↦ (q.pFlags &&& PF_W) == 0 || Nat.ble (p.pOffset + p.pFilesz) q.pOffset || Nat.ble (q.pOffset + q.pFilesz) p.pOffset

theorem noAlias_of {f : File} {ph : List Phdr} (h : f.phdrs = ph) (hk : noAliasOk ph = true) : NoFileAlias f := by
  intro a n p hp hw q hq hqw
  have hpm : p ∈ f.loadSegments := List.mem_of_find?_eq_some hp
  have hr := List.find?_some hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
  have hk' := List.all_eq_true.mp hk p (by unfold File.loadSegments at hpm; rwa [h] at hpm)
  have hw' : ((p.pFlags &&& PF_W) != 0) = false := by
    unfold bne
    rw [hw]
    rfl
  rw [hw', Bool.false_or] at hk'
  have hk'' := List.all_eq_true.mp hk' q (by unfold File.loadSegments at hq; rwa [h] at hq)
  have e : ((q.pFlags &&& PF_W) == 0) = false := by simpa [bne] using hqw
  rw [e, Bool.false_or] at hk''
  simp only [Bool.or_eq_true, Nat.ble_eq] at hk''
  omega

end

#guard_axioms noAlias_of

end ProverAsm.P02CertSrc
