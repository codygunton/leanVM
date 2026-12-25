module

public import ProverAsm.Witness.EntryImg.HostSecs
public import ProverAsm.Witness.EntryImg.HostLabels
public import ProverAsm.Runtime.LibcWitness.Together

/-!
# The joint witness: its host

`jhost neg`: the `Host` of `jspec` at `jlay neg`, the thread-locals' offsets those of one of the two modes of a link
(`modOff`: `__tls_get_addr` called, or relaxed, where the offsets are negative). The two hosts differ in these offsets
only: both have the witness's `__tls_get_addr`. On them the runtime's contracts hold at every budget
(`runtimeContracts`, from the lemmas of `LibcWitness/Together.lean`'s `contracts_hold`, stated over any host that
places the witness's C library,
as lane A's `EntryJoint.runtimeContracts` takes them on `LibcWitness.host`), and its labels are as `Layout.lean` puts
them (`labelPlan`).

Why not `LibcWitness.host` itself: it has no label for the entries' tables, `tls_index`es and most statics, and the
address of an unresolved label is opaque, so nothing can be proved of `ImageData` or `EntryImg` there. `jhost` runs
the same code at the same addresses, and adds the labels.

`jhost` holds none of the pinned prover's functions, so it does not meet the end statements' `AllPlaced`. Four of the
runtime's contracts are at labels of pinned functions (`drain`, `Once::call` and the two `OnceLock` initializers); here
the witness's own routines meet them.
-/

@[expose] public section

namespace ProverAsm.Witness.EntryImg

open NativeRustcX64 NativeRustcX64.BinaryBridge ProverAsm.Runtime ProverAsm.Runtime.LibcWitness
open ProverAsm.Statement ProverAsm.Statement.X64

/-! The number of the read-only sections, one lemma for each mode: the kernel builds the whole list each time. -/

private theorem jlay_rodataLen_kept : (jlay false).rodataAddrs.length = jspec.rodataSecs.length := by
  decide +kernel

private theorem jlay_rodataLen_relaxed : (jlay true).rodataAddrs.length = jspec.rodataSecs.length := by
  decide +kernel

private theorem jlay_rodataLen (neg : Bool) : (jlay neg).rodataAddrs.length = jspec.rodataSecs.length := by
  cases neg
  · exact jlay_rodataLen_kept
  · exact jlay_rodataLen_relaxed

private theorem jlay_instrLen (neg : Bool) : (jlay neg).instrSizes.length = jspec.codeFns.length :=
  List.length_map _

/-- The layout passes `mkX64Host`'s checks, each decided by the kernel. -/
theorem jlay_structuralOk (neg : Bool) : (jlay neg).structuralOk jspec = true :=
  structuralOk_of_linear jspec (jlay neg) rfl (jlay_instrLen neg) (jlay_rodataLen neg) rfl rfl
    (jlay_flatLen neg) (jlay_linearSecs neg) (jlay_labels neg)

/-- **The joint witness's host**, in the mode `neg` of the link. Not an instance: each use names it. -/
@[instance_reducible]
def jhost (neg : Bool) : Host := mkX64Host jspec (jlay neg) (jlay_structuralOk neg)

/-- Its labels. -/
abbrev jlabels (neg : Bool) : Kraken.Labels := @instLabelsOfHost (jhost neg)

/-! ## The runtime's contracts -/

theorem jhost_dfKept (neg : Bool) : @DfKept (jhost neg) :=
  @dfKept_of_all (jhost neg) (mkX64Host_prog_all jspec (jlay neg) (jlay_structuralOk neg) noZmmsDf (by decide +kernel)
    (fun _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ _ ↦ rfl))

theorem jhost_libc (neg : Bool) : ∃ k, @Placed (jhost neg) libc k :=
  (X64ElfLayout.structuralOk_layout jspec (jlay neg) (jlay_structuralOk neg)).1 0 (by decide)

theorem jhost_memcpy (neg : Bool) : ∃ k, @Placed (jhost neg) Common.Memcpy.code k :=
  (X64ElfLayout.structuralOk_layout jspec (jlay neg) (jlay_structuralOk neg)).1 1 (by decide)

theorem jhost_memset (neg : Bool) : ∃ k, @Placed (jhost neg) Common.Memset.code k :=
  (X64ElfLayout.structuralOk_layout jspec (jlay neg) (jlay_structuralOk neg)).1 2 (by decide)

/-! ## The labels -/

/-- The labels `ls` are at the addresses `as`. -/
def LabelsAt [Kraken.Labels] (ls : List Label) (as : List Nat) : Prop :=
  ∀ j (hj : j < ls.length), addrOf ls[j] = BitVec.ofNat 64 (as.getD j 0)

theorem LabelsAt.left [Kraken.Labels] {ls ls' : List Label} {as as' : List Nat} (h : LabelsAt (ls ++ ls') (as ++ as'))
    (hl : as.length = ls.length) : LabelsAt ls as := fun j hj ↦ by
  have hh := h j (by rw [List.length_append]; omega)
  rw [List.getElem_append_left hj, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
    ← List.getD_eq_getElem?_getD] at hh
  exact hh

theorem LabelsAt.right [Kraken.Labels] {ls ls' : List Label} {as as' : List Nat} (h : LabelsAt (ls ++ ls') (as ++ as'))
    (hl : as.length = ls.length) : LabelsAt ls' as' := fun j hj ↦ by
  have hj' : ls.length + j < (ls ++ ls').length := by rw [List.length_append]; omega
  have hh := h (ls.length + j) hj'
  have e1 : (ls ++ ls')[ls.length + j]'hj' = ls'[j] := by
    rw [List.getElem_append_right (Nat.le_add_right _ _)]
    simp
  have e2 : (as ++ as').getD (ls.length + j) 0 = as'.getD j 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), ← List.getD_eq_getElem?_getD,
      show ls.length + j - as.length = j by omega]
  rw [e1, e2] at hh
  exact hh

/-- The labels of `l` at `f 0`, `f 1`, …. -/
theorem LabelsAt.map [Kraken.Labels] {α : Type} {l : List α} {g : α → Label} {n : Nat} {f : Nat → Nat}
    (h : LabelsAt (l.map g) ((List.range n).map f)) (hn : l.length = n) {j : Nat} (hj : j < l.length) :
    addrOf (g l[j]) = BitVec.ofNat 64 (f j) := by
  have hh := h j (by rw [List.length_map]; exact hj)
  have hjn : j < n := hn ▸ hj
  have e : ((List.range n).map f).getD j 0 = f j := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hjn, Option.map_some,
      Option.getD_some]
  rw [List.getElem_map, e] at hh
  exact hh

/-- A layout whose read-only sections are the labels `ls`, one zero byte each, puts them at its addresses. -/
theorem labelsAt_of_secs {spec : X64ElfSpec} {lay : X64ElfLayout} (hst : lay.structuralOk spec = true)
    {ls : List Label} (hs : spec.rodataSecs = ls.map fun l ↦ (l, [0])) :
    @LabelsAt (@instLabelsOfHost (mkX64Host spec lay hst)) ls lay.rodataAddrs := fun j hj ↦ by
  have hl : j < spec.rodataSecs.length := by rw [hs, List.length_map]; exact hj
  have h := (X64ElfLayout.structuralOk_layout spec lay hst).2.1 j hl
  have e : spec.rodataSecs[j].1 = ls[j] := by simp [hs]
  rw [e] at h
  exact congrArg Int64.toBitVec h

/-- The runtime's GOT slots: the `j`-th of `runtimeSyms` at `0xA000 + 8 j`. -/
theorem jhost_got (neg : Bool) : ∀ l ∈ runtimeSyms,
    @gotAddr (jlabels neg) l = BitVec.ofNat 64 (0xA000 + 8 * runtimeSyms.idxOf l) := by
  have h := (X64ElfLayout.structuralOk_layout jspec (jlay neg) (jlay_structuralOk neg)).2.2
  have hc : ∀ l ∈ runtimeSyms, (Int64.ofNat (((jlay neg).lookupGot l).getD 0)).toBitVec =
      BitVec.ofNat 64 (0xA000 + 8 * runtimeSyms.idxOf l) := by cases neg <;> decide +kernel
  have hs : ∀ l ∈ runtimeSyms, ((jlay neg).lookupGot l).isSome = true := by cases neg <;> decide +kernel
  intro l hl
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (hs l hl)
  have hcl := hc l hl
  rw [ha, Option.getD_some] at hcl
  exact (congrArg Int64.toBitVec (h l a ha)).trans hcl

/-- **The host's labels are as the layout puts them.** -/
theorem labelPlan (neg : Bool) : @LabelPlan (jlabels neg) := by
  have h0 : @LabelsAt (jlabels neg) secLabels (secAddrs neg) := labelsAt_of_secs (jlay_structuralOk neg) rfl
  unfold secLabels secAddrs at h0
  have h1 := @LabelsAt.left (jlabels neg) _ _ _ _ h0 rfl
  have h2 := @LabelsAt.right (jlabels neg) _ _ _ _ h0 rfl
  have ht := @LabelsAt.left (jlabels neg) _ _ _ _ h2 (by rw [List.length_map, List.length_range, tls_length])
  have h3 := @LabelsAt.right (jlabels neg) _ _ _ _ h2 (by rw [List.length_map, List.length_range, tls_length])
  have hd := @LabelsAt.left (jlabels neg) _ _ _ _ h3 (by rw [List.length_map, List.length_map])
  have h4 := @LabelsAt.right (jlabels neg) _ _ _ _ h3 (by rw [List.length_map, List.length_map])
  have hr := @LabelsAt.left (jlabels neg) _ _ _ _ h4 (by rw [List.length_map, List.length_map, List.length_range])
  have hl := @LabelsAt.right (jlabels neg) _ _ _ _ h4 (by rw [List.length_map, List.length_map, List.length_range])
  have hs : @addrOf (jlabels neg) scratchDtpoffLabel = BitVec.ofNat 64 (modOff neg) := h1 0 (by decide)
  have hr5 : ∀ j (hj : j < [scratchDtpoffLabel, spawnHooksDtpoffLabel, inTaskDtpoffLabel, workerIdDtpoffLabel,
      keysDtpoffLabel].length) {o : Nat}, [modOff neg, modOff neg + 0x28, modOff neg + 0x58, modOff neg + 0x60,
      modOff neg + 0x78].getD j 0 = modOff neg + o → @addrOf (jlabels neg) [scratchDtpoffLabel, spawnHooksDtpoffLabel,
      inTaskDtpoffLabel, workerIdDtpoffLabel, keysDtpoffLabel][j] =
        @addrOf (jlabels neg) scratchDtpoffLabel + BitVec.ofNat 64 o := by
    intro j hj o ho
    rw [hs, ← BitVec.ofNat_add, ← ho]
    exact h1 j hj
  refine @LabelPlan.mk (jlabels neg) (fun j hj ↦ @LabelsAt.map (jlabels neg) _ _ _ _ _ hr rfl j hj)
    (fun j hj ↦ @LabelsAt.map (jlabels neg) _ _ _ _ _ hl rfl j hj) (fun j hj ↦ ?_) (fun i hi ↦ ?_)
    ⟨neg, hs⟩ (hr5 1 (by decide) rfl) (hr5 2 (by decide) rfl) (hr5 3 (by decide) rfl) (hr5 4 (by decide) rfl)
    (jhost_got neg)
  · have hh := ht j hj
    have hj9 : j < 9 := tls_length ▸ hj
    have e : ((List.range 9).map tlsAddr).getD j 0 = tlsAddr j := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj9,
        Option.map_some, Option.getD_some]
    rw [e] at hh
    exact hh
  · have hi' : i < (List.range 15).length := by rw [List.length_range]; exact hi
    have hh := @LabelsAt.map (jlabels neg) _ _ _ _ _ hd List.length_range i hi'
    rw [List.getElem_range] at hh
    exact hh

/-- **The runtime's contracts hold on any host that places the witness's C library** and rustc's `memcpy` and
`memset`, keeps the direction flag, and has `TOPOLOGY`, `POOL` and `GLOBAL_PANIC_COUNT` where that library has them. -/
theorem contracts_of [Host] {k kc ks : Nat} (hp : Placed libc k) (hmc : Placed Common.Memcpy.code kc)
    (hms : Placed Common.Memset.code ks) (hdf : DfKept)
    (htopo : @addrOf instLabelsOfHost topologyLabel = topoW) (hpool : @addrOf instLabelsOfHost poolLabel = poolW)
    (hpanic : @addrOf instLabelsOfHost globalPanicCountLabel = panicW) (S Sw : Nat) (cell : BitVec 64) (off : Nat) :
    RuntimeContracts wrt S Sw tb0 cell off := by
  have hmemcpy := NativeRustcX64.Mem.Memcpy.memcpy_spec hmc
  have hmemset := NativeRustcX64.Mem.Memset.memset_spec hms
  exact ⟨⟨memcpy_contract hdf hmemcpy, memmove_spec hp hdf, memset_contract hdf hmemset, bcmp_spec hp,
      malloc_spec hp hdf, calloc_spec hp hdf hmemset, realloc_spec hp hdf hmemcpy, posixMemalign_spec hp hdf,
      free_spec hp hdf, futexWake_spec hp hdf, tlsGetAddr_spec hp hdf wrt, tlsGetAddr_plt hp, log10_spec hp,
      cxaThreadAtexit_spec hp hdf, topologyInit_spec hp htopo, poolInit_spec hp htopo hpool hpanic, drain_spec hp hdf,
      onceCall_spec hp hdf, envVarDbgProf_spec hp hdf⟩,
    fun _ _ _ ↦ drain_spec hp hdf, fun _ ↦ onceCall_spec hp hdf⟩

/-- **The runtime's contracts hold on `jhost`** at every stack budget `S` and `Sw`, with the dispatcher's block of
thread-local storage at `tb0`, for every `WORKER_ID` cell and every `@DTPOFF` of `SCRATCH`. The witness's C library
meets them; that a real C library meets them at a given budget is not claimed. -/
theorem runtimeContracts (neg : Bool) (S Sw : Nat) (cell : BitVec 64) (off : Nat) :
    @RuntimeContracts (jhost neg) wrt S Sw tb0 cell off := by
  obtain ⟨_, hp⟩ := jhost_libc neg
  obtain ⟨_, hmc⟩ := jhost_memcpy neg
  obtain ⟨_, hms⟩ := jhost_memset neg
  have hat : ∀ {i : Nat} {l : Label}, i < 15 → (dat i).1 = l →
      @addrOf (jlabels neg) l = BitVec.ofNat 64 (datAddr i) := by
    intro i l hi hl
    rw [← hl]
    exact @LabelPlan.dat (jlabels neg) (labelPlan neg) i hi
  exact @contracts_of (jhost neg) _ _ _ hp hmc hms (jhost_dfKept neg) (hat (i := 1) (by decide) dat1_eq)
    (hat (i := 5) (by decide) (congrArg Prod.fst dat5_eq)) (hat (i := 2) (by decide) (congrArg Prod.fst dat2_eq))
    S Sw cell off

/-- **`SCRATCH`'s offset is a negative one in the relaxed mode**, `-0xA0` modulo `2 ^ 64`, and `0` in the other. -/
theorem jhost_scratchOff (neg : Bool) : @hostScratchOff (jlabels neg) = modOff neg := by
  have h0 : @LabelsAt (jlabels neg) secLabels (secAddrs neg) := labelsAt_of_secs (jlay_structuralOk neg) rfl
  unfold secLabels secAddrs at h0
  have h1 := @LabelsAt.left (jlabels neg) _ _ _ _ h0 rfl
  have hs : @addrOf (jlabels neg) scratchDtpoffLabel = BitVec.ofNat 64 (modOff neg) := h1 0 (by decide)
  refine (congrArg BitVec.toNat hs).trans ((BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt ?_))
  cases neg <;> decide +kernel

#guard_axioms runtimeContracts
#guard_axioms jhost_scratchOff
#guard_axioms labelPlan

end ProverAsm.Witness.EntryImg

end
