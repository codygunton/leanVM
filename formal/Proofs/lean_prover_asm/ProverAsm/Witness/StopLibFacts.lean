module

public import ProverAsm.Contract.Prove.LayoutPlaced
public import ProverAsm.Runtime.X64.EnvLookup.Env
public import ProverAsm.Runtime.X64.Topology.All
public import ProverAsm.Witness.Place.Lists
public import ProverAsm.Witness.CallHost
public import ProverAsm.Witness.StopLib
public import ProverAsm.Witness.Place.Entry
import ProverAsm.Witness.PlaceCells
import ProverAsm.Heavy
public meta import ProverAsm.Witness.Place.All
public meta import ProverAsm.Witness.StopLib

/-!
# The linked facts of the host with the smallest kernel (x86-64)

\`hostS\` (\`Witness/StopLib.lean\`): the addresses (\`hostFactsS\`), the code of \`TOPOLOGY\`'s setup (\`setupCodeS\`), and that each step keeps the direction flag (\`dfKeptS\`). They are proved as for \`ColdLib.host2\`.
-/

namespace ProverAsm.Witness.StopLib

open NativeRustcX64 NativeRustc.ElfWitness ProverAsm.Runtime ProverAsm.Runtime.LibcWitness ProverAsm.Statement.X64
open ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Witness ProverAsm.Witness.CallHost ProverAsm.Witness.Place ProverAsm.Witness.Place.All ProverAsm.Witness.Place.Entry
open ProverAsm.Witness.PlaceHost ProverAsm.Witness.LibHost ProverAsm.Witness.CallLabels ProverAsm.Witness.SeqHost ProverAsm.Witness.PlaceCells

public section

attribute [local instance high] hostS
attribute [local instance high] instLabelsOfHost

/-! ## The addresses -/

/-- **Each label of the image has its window.** -/
theorem windowsS : CallWindows := fun _ hl ↦ lib_data _ _ _ labelsS hl

/-- The labels of the thread-locals' offsets and of the GOT slots have their addresses. -/
theorem cellsS {l : Label} {k : Nat} (h : (l, k) ∈ cellsAt) : addrOf l = BitVec.ofNat 64 k :=
  lib_cell (cells := Place.Cells.fns) (rest := functions) _ _ _ labelsS (by decide +kernel) h

/-- The targets with no code are labels of this library too. -/
theorem stubsS_in : ∀ l ∈ stubLabels, l ∈ progLabels libS := by heavy_decide

theorem nearS {l : Label} (h : l ∈ progLabels (joined functions) ∨ l ∈ progLabels libS) : (addrOf l).toNat < 2 ^ 31 := by
  refine lib_near _ _ _ labelsS labels_len ?_
  rw [progLabels_append]
  refine h.elim (fun h ↦ List.mem_append_left _ (labels_code ?_)) fun h ↦ List.mem_append_right _ h
  unfold codes
  rw [joined_append, progLabels_append]
  exact List.mem_append_right _ h

theorem cxaS_in : "__cxa_thread_atexit_impl" ∈ progLabels libS := by heavy_decide

/-- **The host has all addresses that the entry needs.** -/
theorem hostFactsS : EntryProve.HostFacts slotOf (startOf cellsAt) where
  data l hl := (windowsS l (prove_mem hl)).trans (congrArg _ (idx_prove hl))
  few := prove_few
  slot l hl := ⟨cellsS (slots_in l hl).1, (slots_in l hl).2⟩
  slots := slots_total
  cell c hc := ⟨cellsS (locals_in.1 c hc), locals_low c hc⟩
  cells := locals_in.2
  near j hj l hl := by
    obtain ⟨l', hl', e⟩ := List.mem_map.mp (targets_all j hj l hl)
    obtain rfl := labelKey_inj e
    exact nearS ((List.mem_append.mp hl').imp (targets_in l') (stubsS_in l'))
  cxa h := by
    have h1 := lib_after (Nat.le_trans (joined_bytes codes) size_ok) few_ok libS_size labelsS cxaS_in
    rw [show addrOf "__cxa_thread_atexit_impl" = 0 from h] at h1
    exact absurd h1 (by decide)

/-! ## The code of the setup -/

theorem inRuntime1 : ∀ f ∈ Place.Runtime1.fns, f ∈ functions := fun f h ↦ by
  unfold functions
  simp only [List.mem_append]
  tauto

theorem inIsa1 : ∀ f ∈ Place.Isa1.fns, f ∈ functions := fun f h ↦ by
  unfold functions
  simp only [List.mem_append]
  tauto

theorem inStd1 : ∀ f ∈ Place.Std1.fns, f ∈ functions := fun f h ↦ by
  unfold functions
  simp only [List.mem_append]
  tauto

theorem inPool1 : ∀ f ∈ Place.Pool1.fns, f ∈ functions := fun f h ↦ by
  unfold functions
  simp only [List.mem_append]
  tauto

theorem mountS : Topo.Mount.MountCode where
  find := placedS (f := Place.Runtime1.fFindMountpoint) (inRuntime1 _ (List.mem_of_getElem? (i := 16) rfl))
  openC := placedS (f := Place.Runtime1.fFileOpenC) (inRuntime1 _ (List.mem_of_getElem? (i := 14) rfl))
  intr := placedS (f := Place.Runtime1.fIsInterrupted) (inRuntime1 _ (List.mem_of_getElem? (i := 38) rfl))
  reserve := placedS (f := Place.Runtime1.fReserveStd) (inRuntime1 _ (List.mem_of_getElem? (i := 58) rfl))
  grow := placedS (f := Place.Runtime1.fFinishGrowStd) (inRuntime1 _ (List.mem_of_getElem? (i := 20) rfl))
  utf8 := placedS (f := Place.Isa1.fConvertsFromUtf8) (inIsa1 _ (List.mem_of_getElem? (i := 2) rfl))
  trim := placedS (f := Place.Runtime1.fTrimStd) (inRuntime1 _ (List.mem_of_getElem? (i := 74) rfl))
  memchr := placedS (f := Place.Runtime1.fMemchrAligned) (inRuntime1 _ (List.mem_of_getElem? (i := 41) rfl))
  split := placedS (f := Place.Runtime1.fSplitNextBack) (inRuntime1 _ (List.mem_of_getElem? (i := 64) rfl))
  strip := placedS (f := Place.Runtime1.fPathStripPrefix) (inRuntime1 _ (List.mem_of_getElem? (i := 50) rfl))
  starts := placedS (f := Place.Runtime1.fPathStartsWith) (inRuntime1 _ (List.mem_of_getElem? (i := 49) rfl))
  next := placedS (f := Place.Runtime1.fPathNext) (inRuntime1 _ (List.mem_of_getElem? (i := 46) rfl))
  eq := placedS (f := Place.Runtime1.fPathComponentEq) (inRuntime1 _ (List.mem_of_getElem? (i := 45) rfl))
  asPath := placedS (f := Place.Runtime1.fPathAsPath) (inRuntime1 _ (List.mem_of_getElem? (i := 43) rfl))
  parse := placedS (f := Place.Runtime1.fPathParseBack) (inRuntime1 _ (List.mem_of_getElem? (i := 48) rfl))
  toVec := placedS (f := Place.Runtime1.fToVecU8) (inRuntime1 _ (List.mem_of_getElem? (i := 73) rfl))

theorem fmtS : X64.Fmt.FmtPlaced where
  inner := placedS (f := Place.Runtime1.fFormatInner) (inRuntime1 _ (List.mem_of_getElem? (i := 32) rfl))
  write := placedS (f := Place.Runtime1.fFmtWrite) (inRuntime1 _ (List.mem_of_getElem? (i := 30) rfl))
  writeStr := placedS (f := Place.Runtime1.fStringWriteStr) (inRuntime1 _ (List.mem_of_getElem? (i := 68) rfl))
  reserve := placedS (f := Place.Runtime1.fReserveAlloc) (inRuntime1 _ (List.mem_of_getElem? (i := 54) rfl))
  grow := placedS (f := Place.Isa1.fRawVecInnerFinishGrow) (inIsa1 _ (List.mem_of_getElem? (i := 37) rfl))
  pad := placedS (f := Place.Runtime1.fFmtPad) (inRuntime1 _ (List.mem_of_getElem? (i := 22) rfl))
  padIntegral := placedS (f := Place.Runtime1.fFmtPadIntegral) (inRuntime1 _ (List.mem_of_getElem? (i := 23) rfl))
  writePrefix := placedS (f := Place.Runtime1.fFmtWritePrefix) (inRuntime1 _ (List.mem_of_getElem? (i := 31) rfl))
  strVerifier := placedS (f := Place.Runtime1.fFmtStrVerifier) (inRuntime1 _ (List.mem_of_getElem? (i := 26) rfl))
  strCore := placedS (f := Place.Runtime1.fFmtStrCore) (inRuntime1 _ (List.mem_of_getElem? (i := 25) rfl))
  string := placedS (f := Place.Runtime1.fFmtString) (inRuntime1 _ (List.mem_of_getElem? (i := 27) rfl))
  usize := placedS (f := Place.Runtime1.fFmtUsize) (inRuntime1 _ (List.mem_of_getElem? (i := 29) rfl))
  u32 := placedS (f := Place.Runtime1.fFmtU32) (inRuntime1 _ (List.mem_of_getElem? (i := 28) rfl))

/-- **The code of \`TOPOLOGY\`'s setup is placed.** -/
theorem setupCodeS : Topo.SetupCode where
  init := placedS (f := Place.Pool1.fTopologyTopologyClosure0) (inPool1 _ (List.mem_of_getElem? (i := 17) rfl))
  closure := placedS (f := Place.Pool1.fTopologyTopologyClosure02) (inPool1 _ (List.mem_of_getElem? (i := 18) rfl))
  core := placedS (f := Place.Pool1.fTopologyPerfCores) (inPool1 _ (List.mem_of_getElem? (i := 16) rfl))
  mount := mountS
  format := fmtS
  alloc := placedS (f := Place.Isa1.fRustcRustAlloc) (inIsa1 _ (List.mem_of_getElem? (i := 42) rfl))
  once := placedS (f := Place.Isa1.fOnceCall) (inIsa1 _ (List.mem_of_getElem? (i := 27) rfl))
  keys := placedS (f := Place.Isa1.fLinuxHashmapRandomKeys) (inIsa1 _ (List.mem_of_getElem? (i := 25) rfl))
  error := placedS (f := Place.Isa1.fErrorError) (inIsa1 _ (List.mem_of_getElem? (i := 3) rfl))
  device := placedS (f := Place.Runtime1.fDeviceInit) (inRuntime1 _ (List.mem_of_getElem? (i := 10) rfl))
  fromVec := placedS (f := Place.Runtime1.fCStringFromVec) (inRuntime1 _ (List.mem_of_getElem? (i := 4) rfl))
  cstrNew := placedS (f := Place.Runtime1.fCStringNew) (inRuntime1 _ (List.mem_of_getElem? (i := 5) rfl))
  cstrOpen := placedS (f := Place.Runtime1.fCStrOpen) (inRuntime1 _ (List.mem_of_getElem? (i := 2) rfl))
  cstrStat := placedS (f := Place.Runtime1.fCStrStat) (inRuntime1 _ (List.mem_of_getElem? (i := 3) rfl))
  statx := placedS (f := Place.Runtime1.fTryStatx) (inRuntime1 _ (List.mem_of_getElem? (i := 75) rfl))
  metadata := placedS (f := Place.Runtime1.fFsMetadata) (inRuntime1 _ (List.mem_of_getElem? (i := 34) rfl))
  kind := placedS (f := Place.Runtime1.fDecodeErrorKind) (inRuntime1 _ (List.mem_of_getElem? (i := 9) rfl))
  fsExists := placedS (f := Place.Runtime1.fFsExists) (inRuntime1 _ (List.mem_of_getElem? (i := 33) rfl))
  capacity := placedS (f := Place.Runtime1.fBufferCapacity) (inRuntime1 _ (List.mem_of_getElem? (i := 1) rfl))
  probeRef := placedS (f := Place.Runtime1.fSmallProbeRef) (inRuntime1 _ (List.mem_of_getElem? (i := 61) rfl))
  probeFile := placedS (f := Place.Runtime1.fSmallProbeFile) (inRuntime1 _ (List.mem_of_getElem? (i := 60) rfl))
  toEnd := placedS (f := Place.Runtime1.fReadToEnd) (inRuntime1 _ (List.mem_of_getElem? (i := 51) rfl))
  fileRead := placedS (f := Place.Runtime1.fFileReadToString) (inRuntime1 _ (List.mem_of_getElem? (i := 15) rfl))
  readInner := placedS (f := Place.Runtime1.fReadToStringInner) (inRuntime1 _ (List.mem_of_getElem? (i := 52) rfl))
  quota := placedS (f := Place.Runtime1.fCgroupQuotaV1) (inRuntime1 _ (List.mem_of_getElem? (i := 8) rfl))
  mount0 := placedS (f := Place.Runtime1.fCgroupMount0) (inRuntime1 _ (List.mem_of_getElem? (i := 6) rfl))
  mount1 := placedS (f := Place.Runtime1.fCgroupMount1) (inRuntime1 _ (List.mem_of_getElem? (i := 7) rfl))
  nextBack := placedS (f := Place.Runtime1.fPathNextBack) (inRuntime1 _ (List.mem_of_getElem? (i := 47) rfl))
  boundary := placedS (f := Place.Runtime1.fOsStrBoundary) (inRuntime1 _ (List.mem_of_getElem? (i := 42) rfl))
  pop := placedS (f := Place.Runtime1.fPathBufPop) (inRuntime1 _ (List.mem_of_getElem? (i := 44) rfl))
  trim := placedS (f := Place.Std1.fTrimMatchesIsWhitespace) (inStd1 _ (List.mem_of_getElem? (i := 43) rfl))
  hashOne := placedS (f := Place.Std1.fStringString2) (inStd1 _ (List.mem_of_getElem? (i := 42) rfl))
  hashWrite := placedS (f := Place.Std1.fHasherWrite) (inStd1 _ (List.mem_of_getElem? (i := 14) rfl))
  rehash := placedS (f := Place.Std1.fMakeHasherClosure0) (inStd1 _ (List.mem_of_getElem? (i := 17) rfl))
  reserveUsize := placedS (f := Place.Std1.fAllocGlobal3) (inStd1 _ (List.mem_of_getElem? (i := 2) rfl))
  growUsize := placedS (f := Place.Std1.fRawVecInnerFinishGrow3) (inStd1 _ (List.mem_of_getElem? (i := 33) rfl))

/-! ## The functions for a thread's attributes -/

theorem attrInit_in : ∃ k, Placed Threads.attrInitCode k := threads_in (infix_left (infix_left (self_infix _)))
theorem attrStack_in : ∃ k, Placed Threads.attrStackCode k := threads_in (infix_left (infix_right (self_infix _)))
theorem attrDestroy_in : ∃ k, Placed Threads.attrDestroyCode k := threads_in (infix_right (infix_left (infix_left (self_infix _))))

theorem sysconf_in : ∃ k, Placed Threads.sysconfCode k := threads_in (infix_right (infix_right (infix_left (infix_left (self_infix _)))))
theorem dlsym_in : ∃ k, Placed Threads.dlsymCode k := threads_in (infix_right (infix_right (infix_left (infix_right (self_infix _)))))
theorem minStack_in : ∃ k, Placed Threads.minStackCode k := threads_in (infix_right (infix_right (infix_right (infix_left (self_infix _)))))
theorem create_in : ∃ k, Placed Threads.createCode k := threads_in (infix_right (infix_right (infix_right (infix_right (self_infix _)))))

/-- `TOPOLOGY`'s words do not wrap. -/
theorem topology_wrapS : NoWrap (addrOf topologyLabel) topoBytes := by
  rw [show addrOf topologyLabel = _ from lib_data _ _ _ labelsS (by decide +kernel)]
  unfold NoWrap
  decide +kernel

theorem libS_noDf : libS.all noDf = true := by heavy_decide

/-- **Each step of the host keeps the direction flag.** -/
theorem dfKeptS : DfKept :=
  dfKept_of_noDf hostS (fun _ h ↦ h) (show (placeProg codes callLabels ++ libS).all noDf = true from place_noDf codes_noDf libS_noDf)

end

#guard_axioms hostFactsS
#guard_axioms setupCodeS
#guard_axioms dfKeptS

end ProverAsm.Witness.StopLib
