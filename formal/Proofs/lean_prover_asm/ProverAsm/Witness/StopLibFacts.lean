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

/-- The functions that the two setups run. -/
@[expose] def setupFns : List Fn := Place.Runtime1.fns ++ (Place.Isa1.fns ++ (Place.Pool1.fns ++ Place.Std1.fns))

theorem setup_in {f : Fn} (h : f ∈ setupFns) : f ∈ functions :=
  (List.mem_append.1 h).elim (inRuntime1 f) fun h ↦ (List.mem_append.1 h).elim (inIsa1 f) fun h ↦ (List.mem_append.1 h).elim (inPool1 f) (inStd1 f)

/-- The code that reads the mounts, on a host with each of `setupFns`. -/
theorem mount_of [Host] (h : ∀ {f : Fn}, f ∈ setupFns → ∃ k, NativeRustcX64.Placed f.code k) : Topo.Mount.MountCode where
  find := h (f := Place.Runtime1.fFindMountpoint) (List.mem_append_left _ (List.mem_of_getElem? (i := 16) rfl))
  openC := h (f := Place.Runtime1.fFileOpenC) (List.mem_append_left _ (List.mem_of_getElem? (i := 14) rfl))
  intr := h (f := Place.Runtime1.fIsInterrupted) (List.mem_append_left _ (List.mem_of_getElem? (i := 38) rfl))
  reserve := h (f := Place.Runtime1.fReserveStd) (List.mem_append_left _ (List.mem_of_getElem? (i := 58) rfl))
  grow := h (f := Place.Runtime1.fFinishGrowStd) (List.mem_append_left _ (List.mem_of_getElem? (i := 20) rfl))
  utf8 := h (f := Place.Isa1.fConvertsFromUtf8) (List.mem_append_right _ (List.mem_append_left _ (List.mem_of_getElem? (i := 2) rfl)))
  trim := h (f := Place.Runtime1.fTrimStd) (List.mem_append_left _ (List.mem_of_getElem? (i := 74) rfl))
  memchr := h (f := Place.Runtime1.fMemchrAligned) (List.mem_append_left _ (List.mem_of_getElem? (i := 41) rfl))
  split := h (f := Place.Runtime1.fSplitNextBack) (List.mem_append_left _ (List.mem_of_getElem? (i := 64) rfl))
  strip := h (f := Place.Runtime1.fPathStripPrefix) (List.mem_append_left _ (List.mem_of_getElem? (i := 50) rfl))
  starts := h (f := Place.Runtime1.fPathStartsWith) (List.mem_append_left _ (List.mem_of_getElem? (i := 49) rfl))
  next := h (f := Place.Runtime1.fPathNext) (List.mem_append_left _ (List.mem_of_getElem? (i := 46) rfl))
  eq := h (f := Place.Runtime1.fPathComponentEq) (List.mem_append_left _ (List.mem_of_getElem? (i := 45) rfl))
  asPath := h (f := Place.Runtime1.fPathAsPath) (List.mem_append_left _ (List.mem_of_getElem? (i := 43) rfl))
  parse := h (f := Place.Runtime1.fPathParseBack) (List.mem_append_left _ (List.mem_of_getElem? (i := 48) rfl))
  toVec := h (f := Place.Runtime1.fToVecU8) (List.mem_append_left _ (List.mem_of_getElem? (i := 73) rfl))

/-- The code of `format!`, on such a host. -/
theorem fmt_of [Host] (h : ∀ {f : Fn}, f ∈ setupFns → ∃ k, NativeRustcX64.Placed f.code k) : X64.Fmt.FmtPlaced where
  inner := h (f := Place.Runtime1.fFormatInner) (List.mem_append_left _ (List.mem_of_getElem? (i := 32) rfl))
  write := h (f := Place.Runtime1.fFmtWrite) (List.mem_append_left _ (List.mem_of_getElem? (i := 30) rfl))
  writeStr := h (f := Place.Runtime1.fStringWriteStr) (List.mem_append_left _ (List.mem_of_getElem? (i := 68) rfl))
  reserve := h (f := Place.Runtime1.fReserveAlloc) (List.mem_append_left _ (List.mem_of_getElem? (i := 54) rfl))
  grow := h (f := Place.Isa1.fRawVecInnerFinishGrow) (List.mem_append_right _ (List.mem_append_left _ (List.mem_of_getElem? (i := 37) rfl)))
  pad := h (f := Place.Runtime1.fFmtPad) (List.mem_append_left _ (List.mem_of_getElem? (i := 22) rfl))
  padIntegral := h (f := Place.Runtime1.fFmtPadIntegral) (List.mem_append_left _ (List.mem_of_getElem? (i := 23) rfl))
  writePrefix := h (f := Place.Runtime1.fFmtWritePrefix) (List.mem_append_left _ (List.mem_of_getElem? (i := 31) rfl))
  strVerifier := h (f := Place.Runtime1.fFmtStrVerifier) (List.mem_append_left _ (List.mem_of_getElem? (i := 26) rfl))
  strCore := h (f := Place.Runtime1.fFmtStrCore) (List.mem_append_left _ (List.mem_of_getElem? (i := 25) rfl))
  string := h (f := Place.Runtime1.fFmtString) (List.mem_append_left _ (List.mem_of_getElem? (i := 27) rfl))
  usize := h (f := Place.Runtime1.fFmtUsize) (List.mem_append_left _ (List.mem_of_getElem? (i := 29) rfl))
  u32 := h (f := Place.Runtime1.fFmtU32) (List.mem_append_left _ (List.mem_of_getElem? (i := 28) rfl))

/-- **The code of \`TOPOLOGY\`'s setup is placed** on a host with each of `setupFns`. -/
theorem setupCode_of [Host] (h : ∀ {f : Fn}, f ∈ setupFns → ∃ k, NativeRustcX64.Placed f.code k) : Topo.SetupCode where
  init := h (f := Place.Pool1.fTopologyTopologyClosure0) (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_of_getElem? (i := 17) rfl))))
  closure := h (f := Place.Pool1.fTopologyTopologyClosure02) (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_of_getElem? (i := 18) rfl))))
  core := h (f := Place.Pool1.fTopologyPerfCores) (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_of_getElem? (i := 16) rfl))))
  mount := mount_of h
  format := fmt_of h
  alloc := h (f := Place.Isa1.fRustcRustAlloc) (List.mem_append_right _ (List.mem_append_left _ (List.mem_of_getElem? (i := 42) rfl)))
  once := h (f := Place.Isa1.fOnceCall) (List.mem_append_right _ (List.mem_append_left _ (List.mem_of_getElem? (i := 27) rfl)))
  keys := h (f := Place.Isa1.fLinuxHashmapRandomKeys) (List.mem_append_right _ (List.mem_append_left _ (List.mem_of_getElem? (i := 25) rfl)))
  error := h (f := Place.Isa1.fErrorError) (List.mem_append_right _ (List.mem_append_left _ (List.mem_of_getElem? (i := 3) rfl)))
  device := h (f := Place.Runtime1.fDeviceInit) (List.mem_append_left _ (List.mem_of_getElem? (i := 10) rfl))
  fromVec := h (f := Place.Runtime1.fCStringFromVec) (List.mem_append_left _ (List.mem_of_getElem? (i := 4) rfl))
  cstrNew := h (f := Place.Runtime1.fCStringNew) (List.mem_append_left _ (List.mem_of_getElem? (i := 5) rfl))
  cstrOpen := h (f := Place.Runtime1.fCStrOpen) (List.mem_append_left _ (List.mem_of_getElem? (i := 2) rfl))
  cstrStat := h (f := Place.Runtime1.fCStrStat) (List.mem_append_left _ (List.mem_of_getElem? (i := 3) rfl))
  statx := h (f := Place.Runtime1.fTryStatx) (List.mem_append_left _ (List.mem_of_getElem? (i := 75) rfl))
  metadata := h (f := Place.Runtime1.fFsMetadata) (List.mem_append_left _ (List.mem_of_getElem? (i := 34) rfl))
  kind := h (f := Place.Runtime1.fDecodeErrorKind) (List.mem_append_left _ (List.mem_of_getElem? (i := 9) rfl))
  fsExists := h (f := Place.Runtime1.fFsExists) (List.mem_append_left _ (List.mem_of_getElem? (i := 33) rfl))
  capacity := h (f := Place.Runtime1.fBufferCapacity) (List.mem_append_left _ (List.mem_of_getElem? (i := 1) rfl))
  probeRef := h (f := Place.Runtime1.fSmallProbeRef) (List.mem_append_left _ (List.mem_of_getElem? (i := 61) rfl))
  probeFile := h (f := Place.Runtime1.fSmallProbeFile) (List.mem_append_left _ (List.mem_of_getElem? (i := 60) rfl))
  toEnd := h (f := Place.Runtime1.fReadToEnd) (List.mem_append_left _ (List.mem_of_getElem? (i := 51) rfl))
  fileRead := h (f := Place.Runtime1.fFileReadToString) (List.mem_append_left _ (List.mem_of_getElem? (i := 15) rfl))
  readInner := h (f := Place.Runtime1.fReadToStringInner) (List.mem_append_left _ (List.mem_of_getElem? (i := 52) rfl))
  quota := h (f := Place.Runtime1.fCgroupQuotaV1) (List.mem_append_left _ (List.mem_of_getElem? (i := 8) rfl))
  mount0 := h (f := Place.Runtime1.fCgroupMount0) (List.mem_append_left _ (List.mem_of_getElem? (i := 6) rfl))
  mount1 := h (f := Place.Runtime1.fCgroupMount1) (List.mem_append_left _ (List.mem_of_getElem? (i := 7) rfl))
  nextBack := h (f := Place.Runtime1.fPathNextBack) (List.mem_append_left _ (List.mem_of_getElem? (i := 47) rfl))
  boundary := h (f := Place.Runtime1.fOsStrBoundary) (List.mem_append_left _ (List.mem_of_getElem? (i := 42) rfl))
  pop := h (f := Place.Runtime1.fPathBufPop) (List.mem_append_left _ (List.mem_of_getElem? (i := 44) rfl))
  trim := h (f := Place.Std1.fTrimMatchesIsWhitespace) (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_of_getElem? (i := 43) rfl))))
  hashOne := h (f := Place.Std1.fStringString2) (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_of_getElem? (i := 42) rfl))))
  hashWrite := h (f := Place.Std1.fHasherWrite) (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_of_getElem? (i := 14) rfl))))
  rehash := h (f := Place.Std1.fMakeHasherClosure0) (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_of_getElem? (i := 17) rfl))))
  reserveUsize := h (f := Place.Std1.fAllocGlobal3) (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_of_getElem? (i := 2) rfl))))
  growUsize := h (f := Place.Std1.fRawVecInnerFinishGrow3) (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_of_getElem? (i := 33) rfl))))

theorem mountS : Topo.Mount.MountCode := mount_of fun h ↦ placedS (setup_in h)

theorem fmtS : X64.Fmt.FmtPlaced := fmt_of fun h ↦ placedS (setup_in h)

/-- **The code of `TOPOLOGY`'s setup is placed.** -/
theorem setupCodeS : Topo.SetupCode := setupCode_of fun h ↦ placedS (setup_in h)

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
