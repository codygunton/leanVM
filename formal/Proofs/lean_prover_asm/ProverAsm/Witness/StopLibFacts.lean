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
  lib_cell (cells := Place.Cells.fns) (rest := kept) _ _ _ labelsS (by decide +kernel) h

/-- The targets with no code are labels of this library too. -/
theorem stubsS_in : ∀ l ∈ stubLabels, l ∈ progLabels libS := by decide +kernel

theorem nearS {l : Label} (h : l ∈ progLabels (joined kept) ∨ l ∈ progLabels libS) : (addrOf l).toNat < 2 ^ 31 := by
  refine lib_near _ _ _ labelsS labels_len ?_
  rw [progLabels_append]
  refine h.elim (fun h ↦ List.mem_append_left _ (labels_code ?_)) fun h ↦ List.mem_append_right _ h
  unfold codesS
  rw [joined_append, progLabels_append]
  exact List.mem_append_right _ h

theorem cxaS_in : "__cxa_thread_atexit_impl" ∈ progLabels libS := by decide +kernel

/-- A function with the label of \`raw_vec::handle_error\` is that one. -/
theorem handle_one {f : Fn} (hf : f ∈ functions) (h : f.sym = handleL) : f = Isa1.fRawVecHandleError := by
  refine Classical.byContradiction fun hne ↦ ?_
  have : Std.Symm (Function.onFun List.Disjoint fun f : Fn ↦ f.own) := ⟨fun _ _ h _ h1 h2 ↦ h h2 h1⟩
  have hs := (List.nodup_flatMap.1 labels_ok.own).2.forall (List.mem_append_right _ hf) halt_mem hne
  exact hs (a := labelKey f.sym) List.mem_cons_self (h ▸ List.mem_cons_self)

theorem target_off : ∀ l ∈ progLabels Isa1.fRawVecHandleError.code, l ∉ targets := by decide +kernel

/-- The jump tables' targets are in the functions that are kept. -/
theorem targets_kept : ∀ l ∈ targets, l ∈ progLabels (joined kept) := fun l hl ↦ by
  have h := targets_in l hl
  unfold joined progLabels at h ⊢
  rw [List.mem_filterMap] at h ⊢
  obtain ⟨d, hd, e⟩ := h
  obtain ⟨f, hf, hd⟩ := List.mem_flatMap.1 hd
  refine ⟨d, List.mem_flatMap.2 ⟨f, List.mem_filter.2 ⟨hf, bne_iff_ne.2 fun hs ↦ ?_⟩, hd⟩, e⟩
  obtain rfl := handle_one hf hs
  exact target_off l (List.mem_filterMap.2 ⟨d, hd, e⟩) hl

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
    exact nearS ((List.mem_append.mp hl').imp (targets_kept l') (stubsS_in l'))
  cxa h := by
    have h1 := lib_after (Nat.le_trans (joined_bytes codesS) sizeS) few_ok libS_size labelsS cxaS_in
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
  find := placedS (f := Place.Runtime1.fFindMountpoint) (inRuntime1 _ (List.mem_of_getElem? (i := 13) rfl)) (by decide +kernel)
  openC := placedS (f := Place.Runtime1.fFileOpenC) (inRuntime1 _ (List.mem_of_getElem? (i := 11) rfl)) (by decide +kernel)
  intr := placedS (f := Place.Runtime1.fIsInterrupted) (inRuntime1 _ (List.mem_of_getElem? (i := 33) rfl)) (by decide +kernel)
  reserve := placedS (f := Place.Runtime1.fReserveStd) (inRuntime1 _ (List.mem_of_getElem? (i := 52) rfl)) (by decide +kernel)
  grow := placedS (f := Place.Runtime1.fFinishGrowStd) (inRuntime1 _ (List.mem_of_getElem? (i := 17) rfl)) (by decide +kernel)
  utf8 := placedS (f := Place.Isa1.fConvertsFromUtf8) (inIsa1 _ (List.mem_of_getElem? (i := 2) rfl)) (by decide +kernel)
  trim := placedS (f := Place.Runtime1.fTrimStd) (inRuntime1 _ (List.mem_of_getElem? (i := 64) rfl)) (by decide +kernel)
  memchr := placedS (f := Place.Runtime1.fMemchrAligned) (inRuntime1 _ (List.mem_of_getElem? (i := 35) rfl)) (by decide +kernel)
  split := placedS (f := Place.Runtime1.fSplitNextBack) (inRuntime1 _ (List.mem_of_getElem? (i := 57) rfl)) (by decide +kernel)
  strip := placedS (f := Place.Runtime1.fPathStripPrefix) (inRuntime1 _ (List.mem_of_getElem? (i := 44) rfl)) (by decide +kernel)
  starts := placedS (f := Place.Runtime1.fPathStartsWith) (inRuntime1 _ (List.mem_of_getElem? (i := 43) rfl)) (by decide +kernel)
  next := placedS (f := Place.Runtime1.fPathNext) (inRuntime1 _ (List.mem_of_getElem? (i := 40) rfl)) (by decide +kernel)
  eq := placedS (f := Place.Runtime1.fPathComponentEq) (inRuntime1 _ (List.mem_of_getElem? (i := 39) rfl)) (by decide +kernel)
  asPath := placedS (f := Place.Runtime1.fPathAsPath) (inRuntime1 _ (List.mem_of_getElem? (i := 37) rfl)) (by decide +kernel)
  parse := placedS (f := Place.Runtime1.fPathParseBack) (inRuntime1 _ (List.mem_of_getElem? (i := 42) rfl)) (by decide +kernel)
  toVec := placedS (f := Place.Runtime1.fToVecU8) (inRuntime1 _ (List.mem_of_getElem? (i := 63) rfl)) (by decide +kernel)

theorem fmtS : X64.Fmt.FmtPlaced where
  inner := placedS (f := Place.Runtime1.fFormatInner) (inRuntime1 _ (List.mem_of_getElem? (i := 27) rfl)) (by decide +kernel)
  write := placedS (f := Place.Runtime1.fFmtWrite) (inRuntime1 _ (List.mem_of_getElem? (i := 25) rfl)) (by decide +kernel)
  writeStr := placedS (f := Place.Runtime1.fStringWriteStr) (inRuntime1 _ (List.mem_of_getElem? (i := 61) rfl)) (by decide +kernel)
  reserve := placedS (f := Place.Runtime1.fReserveAlloc) (inRuntime1 _ (List.mem_of_getElem? (i := 48) rfl)) (by decide +kernel)
  grow := placedS (f := Place.Isa1.fRawVecInnerFinishGrow) (inIsa1 _ (List.mem_of_getElem? (i := 37) rfl)) (by decide +kernel)
  pad := placedS (f := Place.Runtime1.fFmtPad) (inRuntime1 _ (List.mem_of_getElem? (i := 18) rfl)) (by decide +kernel)
  padIntegral := placedS (f := Place.Runtime1.fFmtPadIntegral) (inRuntime1 _ (List.mem_of_getElem? (i := 19) rfl)) (by decide +kernel)
  writePrefix := placedS (f := Place.Runtime1.fFmtWritePrefix) (inRuntime1 _ (List.mem_of_getElem? (i := 26) rfl)) (by decide +kernel)
  strVerifier := placedS (f := Place.Runtime1.fFmtStrVerifier) (inRuntime1 _ (List.mem_of_getElem? (i := 21) rfl)) (by decide +kernel)
  strCore := placedS (f := Place.Runtime1.fFmtStrCore) (inRuntime1 _ (List.mem_of_getElem? (i := 20) rfl)) (by decide +kernel)
  string := placedS (f := Place.Runtime1.fFmtString) (inRuntime1 _ (List.mem_of_getElem? (i := 22) rfl)) (by decide +kernel)
  usize := placedS (f := Place.Runtime1.fFmtUsize) (inRuntime1 _ (List.mem_of_getElem? (i := 24) rfl)) (by decide +kernel)
  u32 := placedS (f := Place.Runtime1.fFmtU32) (inRuntime1 _ (List.mem_of_getElem? (i := 23) rfl)) (by decide +kernel)

/-- **The code of \`TOPOLOGY\`'s setup is placed.** -/
theorem setupCodeS : Topo.SetupCode where
  init := placedS (f := Place.Pool1.fTopologyTopologyClosure0) (inPool1 _ (List.mem_of_getElem? (i := 17) rfl)) (by decide +kernel)
  closure := placedS (f := Place.Pool1.fTopologyTopologyClosure02) (inPool1 _ (List.mem_of_getElem? (i := 18) rfl)) (by decide +kernel)
  core := placedS (f := Place.Pool1.fTopologyPerfCores) (inPool1 _ (List.mem_of_getElem? (i := 16) rfl)) (by decide +kernel)
  mount := mountS
  format := fmtS
  alloc := placedS (f := Place.Isa1.fRustcRustAlloc) (inIsa1 _ (List.mem_of_getElem? (i := 42) rfl)) (by decide +kernel)
  once := placedS (f := Place.Isa1.fOnceCall) (inIsa1 _ (List.mem_of_getElem? (i := 27) rfl)) (by decide +kernel)
  keys := placedS (f := Place.Isa1.fLinuxHashmapRandomKeys) (inIsa1 _ (List.mem_of_getElem? (i := 25) rfl)) (by decide +kernel)
  error := placedS (f := Place.Isa1.fErrorError) (inIsa1 _ (List.mem_of_getElem? (i := 3) rfl)) (by decide +kernel)
  device := placedS (f := Place.Runtime1.fDeviceInit) (inRuntime1 _ (List.mem_of_getElem? (i := 9) rfl)) (by decide +kernel)
  fromVec := placedS (f := Place.Runtime1.fCStringFromVec) (inRuntime1 _ (List.mem_of_getElem? (i := 3) rfl)) (by decide +kernel)
  cstrNew := placedS (f := Place.Runtime1.fCStringNew) (inRuntime1 _ (List.mem_of_getElem? (i := 4) rfl)) (by decide +kernel)
  cstrOpen := placedS (f := Place.Runtime1.fCStrOpen) (inRuntime1 _ (List.mem_of_getElem? (i := 1) rfl)) (by decide +kernel)
  cstrStat := placedS (f := Place.Runtime1.fCStrStat) (inRuntime1 _ (List.mem_of_getElem? (i := 2) rfl)) (by decide +kernel)
  statx := placedS (f := Place.Runtime1.fTryStatx) (inRuntime1 _ (List.mem_of_getElem? (i := 65) rfl)) (by decide +kernel)
  metadata := placedS (f := Place.Runtime1.fFsMetadata) (inRuntime1 _ (List.mem_of_getElem? (i := 29) rfl)) (by decide +kernel)
  kind := placedS (f := Place.Runtime1.fDecodeErrorKind) (inRuntime1 _ (List.mem_of_getElem? (i := 8) rfl)) (by decide +kernel)
  fsExists := placedS (f := Place.Runtime1.fFsExists) (inRuntime1 _ (List.mem_of_getElem? (i := 28) rfl)) (by decide +kernel)
  capacity := placedS (f := Place.Runtime1.fBufferCapacity) (inRuntime1 _ (List.mem_of_getElem? (i := 0) rfl)) (by decide +kernel)
  probeRef := placedS (f := Place.Runtime1.fSmallProbeRef) (inRuntime1 _ (List.mem_of_getElem? (i := 55) rfl)) (by decide +kernel)
  probeFile := placedS (f := Place.Runtime1.fSmallProbeFile) (inRuntime1 _ (List.mem_of_getElem? (i := 54) rfl)) (by decide +kernel)
  toEnd := placedS (f := Place.Runtime1.fReadToEnd) (inRuntime1 _ (List.mem_of_getElem? (i := 45) rfl)) (by decide +kernel)
  fileRead := placedS (f := Place.Runtime1.fFileReadToString) (inRuntime1 _ (List.mem_of_getElem? (i := 12) rfl)) (by decide +kernel)
  readInner := placedS (f := Place.Runtime1.fReadToStringInner) (inRuntime1 _ (List.mem_of_getElem? (i := 46) rfl)) (by decide +kernel)
  quota := placedS (f := Place.Runtime1.fCgroupQuotaV1) (inRuntime1 _ (List.mem_of_getElem? (i := 7) rfl)) (by decide +kernel)
  mount0 := placedS (f := Place.Runtime1.fCgroupMount0) (inRuntime1 _ (List.mem_of_getElem? (i := 5) rfl)) (by decide +kernel)
  mount1 := placedS (f := Place.Runtime1.fCgroupMount1) (inRuntime1 _ (List.mem_of_getElem? (i := 6) rfl)) (by decide +kernel)
  nextBack := placedS (f := Place.Runtime1.fPathNextBack) (inRuntime1 _ (List.mem_of_getElem? (i := 41) rfl)) (by decide +kernel)
  boundary := placedS (f := Place.Runtime1.fOsStrBoundary) (inRuntime1 _ (List.mem_of_getElem? (i := 36) rfl)) (by decide +kernel)
  pop := placedS (f := Place.Runtime1.fPathBufPop) (inRuntime1 _ (List.mem_of_getElem? (i := 38) rfl)) (by decide +kernel)
  trim := placedS (f := Place.Std1.fTrimMatchesIsWhitespace) (inStd1 _ (List.mem_of_getElem? (i := 43) rfl)) (by decide +kernel)
  hashOne := placedS (f := Place.Std1.fStringString2) (inStd1 _ (List.mem_of_getElem? (i := 42) rfl)) (by decide +kernel)
  hashWrite := placedS (f := Place.Std1.fHasherWrite) (inStd1 _ (List.mem_of_getElem? (i := 14) rfl)) (by decide +kernel)
  rehash := placedS (f := Place.Std1.fMakeHasherClosure0) (inStd1 _ (List.mem_of_getElem? (i := 17) rfl)) (by decide +kernel)
  reserveUsize := placedS (f := Place.Std1.fAllocGlobal3) (inStd1 _ (List.mem_of_getElem? (i := 2) rfl)) (by decide +kernel)
  growUsize := placedS (f := Place.Std1.fRawVecInnerFinishGrow3) (inStd1 _ (List.mem_of_getElem? (i := 33) rfl)) (by decide +kernel)

/-! ## The functions for a thread's attributes -/

theorem threads_in {F : List Directive} {j : Nat} (h : F.IsInfixAt Threads.threadsCode j) : ∃ k, Placed F k := libS_part (infix_right (infix_right (infix_right (infix_left (infix_left h)))))

theorem attrInit_in : ∃ k, Placed Threads.attrInitCode k := threads_in (infix_left (infix_left (self_infix _)))
theorem attrStack_in : ∃ k, Placed Threads.attrStackCode k := threads_in (infix_left (infix_right (self_infix _)))
theorem attrDestroy_in : ∃ k, Placed Threads.attrDestroyCode k := threads_in (infix_right (infix_left (infix_left (self_infix _))))

theorem libS_noDf : libS.all noDf = true := by decide +kernel

theorem codesS_noDf : (codesS.all fun f ↦ f.code.all noDf) = true := List.all_eq_true.2 fun f hf ↦ List.all_eq_true.1 codes_noDf f (codesS_sub.subset hf)

/-- **Each step of the host keeps the direction flag.** -/
theorem dfKeptS : DfKept :=
  dfKept_of_noDf hostS (show (placeProg codesS callLabels ++ libS).all noDf = true from place_noDf codesS_noDf libS_noDf)

end

#guard_axioms hostFactsS
#guard_axioms setupCodeS
#guard_axioms dfKeptS

end ProverAsm.Witness.StopLib
