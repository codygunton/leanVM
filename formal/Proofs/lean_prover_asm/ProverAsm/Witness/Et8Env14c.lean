module

public import Bridge.ProverAsm.Statement.Prove
public import ProverAsm.Witness.EntryImg.Labels

/-!
# Scratch (EndTheorem8): the reviewer's checks of decision 14 (c)'s held draft

NOT FOR LANDING. Proof-side checks only. The draft's definitions (`drafts/decision14c-atenvstop.diff`
rev 2, `Statement/Runtime/Basic.lean` hunk) are copied here verbatim under this namespace, so that no
trusted file changes.

- `today_handleError`: today's `AtAllocFailure` (`Statement/Prove.lean`, no guard) holds at
  `raw_vec::handle_error` whatever RDI is, on every host.
- `draft_pos`: the draft's `AtEnvStop` holds at `handle_error` with RDI ≠ 0, on every host.
- `draft_neg_of_ne`: the draft's `AtEnvStop` fails at `handle_error` with RDI = 0 on a host whose label
  of `handle_error` differs from each other entry's (`DistinctEntries`); `draft_env_of_alloc_eq`: only
  then.
- `entryImg_coincide`, `entryImg_handleError_env`, `entryImg_not_distinct`: on 13(a)'s witness labels
  (`EntryImg.labelsI`) every other entry shares `handle_error`'s address, so the draft's `AtEnvStop`
  holds there at RDI = 0.
- `labelsD`, `labelsD_distinct`, `labelsD_neg`: the same labels with the stop entries at addresses of
  their own (rev 2's witness hunk), on which the negative check holds.
- `orSelf`, `allocDrain_collapse`: rev 2's drain stops in `Stp ∨ AtAllocFailure`; at the job's
  `Stp := AtAllocFailure` that is `AtAllocFailure`, `SpecOrAlloc`'s predicate (lane A's
  `DrainStopsAlloc` as an instance).
- `atAllocFailure_atStop`: the guarded `AtAllocFailure` is still a stop entry (`SpecOrAlloc.orStop`).
-/

@[expose] public section

namespace ProverAsm.Scratch.Et8Env

open NativeRustcX64 ProverAsm.Runtime

/-! ## The draft's definitions (rev 2), verbatim -/

def SpecOrStopIn [Host] (Stp : MachineState → Prop) (entry : Int64) (P : MachineData → Prop)
    (Q : MachineData → MachineData → Prop) : Prop :=
  ∀ m, P m → Eventually (step1 Host.exe)
    (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Q m st.data) ∨ Stp st)
    ⟨m, entry⟩

def allocFailureEntries : List Label := [
    "_RNvNtCsgFX3jaOk65H_5alloc5alloc18handle_alloc_error",
    "_RNvCs5fGHjzWXRav_7___rustc26___rust_alloc_error_handler",
    "_RNvNtCs8ZKwes1zzDd_3std5alloc8rust_oom"]

def handleErrorLabel : Label := "_RNvNtCsgFX3jaOk65H_5alloc7raw_vec12handle_error"

def AtAllocFailure [Kraken.Labels] (st : MachineState) : Prop :=
  (∃ l ∈ allocFailureEntries, st.pc = Kraken.label! l) ∨
    (st.pc = Kraken.label! handleErrorLabel ∧ reg st.data .rdi ≠ 0)

structure EnvSite where
  entry : Label
  ret : Label
  back : Nat

def envSites : List EnvSite := [
    ⟨"_RNvNtCs8ZKwes1zzDd_3std7process5abort", ".LParallelPoolClosure02_144", 0⟩,
    ⟨"_RNvNtCskADBYZwJmSU_4core9panicking9panic_fmt", ".LLinuxHashmapRandomKeys_46", 0⟩,
    ⟨"_RNvNtCskADBYZwJmSU_4core6result13unwrap_failed", ".LLinuxHashmapRandomKeys_41", 2⟩,
    ⟨"_RNvNtCskADBYZwJmSU_4core9panicking9panic_fmt", ".LStdioEprint_15", 0⟩]

def AtEnvSite [Kraken.Labels] (st : MachineState) (s : EnvSite) : Prop :=
  st.pc = Kraken.label! s.entry ∧ retOf st.data = Kraken.label! s.ret - Int64.ofNat s.back

def AtEnvStop [Kraken.Labels] (st : MachineState) : Prop :=
  AtAllocFailure st ∨ ∃ s ∈ envSites, AtEnvSite st s

def SpecOrAlloc [Host] (entry : Int64) (P : MachineData → Prop)
    (Q : MachineData → MachineData → Prop) : Prop :=
  SpecOrStopIn AtAllocFailure entry P Q

/-! ## The checks -/

/-- Every entry besides `handle_error`: the three allocation failure entries and the envSites' entries. -/
def otherEntries : List Label := allocFailureEntries ++ envSites.map (·.entry)

/-- The host's label of `handle_error` differs from every other entry's. -/
def DistinctEntries [Kraken.Labels] : Prop :=
  ∀ l ∈ otherEntries, Kraken.label! handleErrorLabel ≠ Kraken.label! l

/-- **Today's form**: `raw_vec::handle_error` is one of today's `allocFailureEntries`, so today's
`AtAllocFailure` holds there whatever RDI is (its `CapacityOverflow` arm included), on every host. -/
theorem today_handleError [Kraken.Labels] (st : MachineState)
    (h : st.pc = Kraken.label! handleErrorLabel) : ProverAsm.Statement.AtAllocFailure st :=
  ⟨handleErrorLabel, by simp [ProverAsm.Statement.allocFailureEntries, handleErrorLabel], h⟩

/-- **Positive**: the draft's `AtEnvStop` holds at `handle_error` with RDI ≠ 0, on every host. -/
theorem draft_pos [Kraken.Labels] (st : MachineState) (h : st.pc = Kraken.label! handleErrorLabel)
    (hr : reg st.data .rdi ≠ 0) : AtEnvStop st :=
  .inl (.inr ⟨h, hr⟩)

/-- **Negative, given distinct labels**: at `handle_error` with RDI = 0 the draft's `AtEnvStop` fails
on a host whose `handle_error` label is no other entry's. -/
theorem draft_neg_of_ne [Kraken.Labels] (hd : DistinctEntries) (st : MachineState)
    (h : st.pc = Kraken.label! handleErrorLabel) (hr : reg st.data .rdi = 0) : ¬ AtEnvStop st := by
  rintro ((⟨l, hl, he⟩ | ⟨-, hne⟩) | ⟨s, hs, he, -⟩)
  · exact hd l (List.mem_append_left _ hl) (h.symm.trans he)
  · exact hne hr
  · exact hd s.entry (List.mem_append_right _ (List.mem_map_of_mem hs)) (h.symm.trans he)

/-- **The negative check needs the distinct labels** of the allocation entries: a host on which
`handle_error` shares one's address puts every state at `handle_error` in the draft's `AtEnvStop`,
RDI = 0 included. -/
theorem draft_env_of_alloc_eq [Kraken.Labels] {l : Label} (hl : l ∈ allocFailureEntries)
    (heq : Kraken.label! handleErrorLabel = Kraken.label! l) (st : MachineState)
    (h : st.pc = Kraken.label! handleErrorLabel) : AtEnvStop st :=
  .inl (.inl ⟨l, hl, h.trans heq⟩)

/-- The guarded `AtAllocFailure` is a stop entry. -/
theorem atAllocFailure_atStop [Kraken.Labels] {st : MachineState} (h : AtAllocFailure st) :
    AtStop st := by
  rcases h with ⟨l, hl, hpc⟩ | ⟨hpc, -⟩
  · refine ⟨l, ?_, hpc⟩
    simp only [allocFailureEntries, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl <;> simp [stopEntries]
  · exact ⟨_, by simp [stopEntries, handleErrorLabel], hpc⟩

/-- A stop predicate or itself is the predicate. -/
theorem orSelf [Host] {Stp : MachineState → Prop} {e : Int64} {P : MachineData → Prop}
    {Q : MachineData → MachineData → Prop} (h : SpecOrStopIn (fun st ↦ Stp st ∨ Stp st) e P Q) :
    SpecOrStopIn Stp e P Q :=
  fun m hm ↦ (h m hm).mono fun _ h ↦ h.imp_right (·.elim id id)

/-- **Rev 2's drain at a job stopping only on allocation failures is `SpecOrAlloc`**: the drain's
stop predicate `Stp ∨ AtAllocFailure` at `Stp := AtAllocFailure`. -/
theorem allocDrain_collapse [Host] {e : Int64} {P : MachineData → Prop}
    {Q : MachineData → MachineData → Prop}
    (h : SpecOrStopIn (fun st ↦ AtAllocFailure st ∨ AtAllocFailure st) e P Q) : SpecOrAlloc e P Q :=
  orSelf h

/-! ## 13(a)'s witness labels (`EntryImg.labelsI`) -/

/-- On 13(a)'s witness labels every other entry shares `handle_error`'s address (`0x1000000`). -/
theorem entryImg_coincide :
    ∀ l ∈ otherEntries, @Kraken.label! ProverAsm.Witness.EntryImg.labelsI handleErrorLabel =
      @Kraken.label! ProverAsm.Witness.EntryImg.labelsI l := by
  decide +kernel

/-- So on those labels the draft's `AtEnvStop` holds at `handle_error` whatever RDI is. -/
theorem entryImg_handleError_env (st : MachineState)
    (h : st.pc = @Kraken.label! ProverAsm.Witness.EntryImg.labelsI handleErrorLabel) :
    @AtEnvStop ProverAsm.Witness.EntryImg.labelsI st :=
  @draft_env_of_alloc_eq ProverAsm.Witness.EntryImg.labelsI _ List.mem_cons_self
    (entryImg_coincide _ List.mem_cons_self) st h

/-- And `DistinctEntries` fails there. -/
theorem entryImg_not_distinct : ¬ @DistinctEntries ProverAsm.Witness.EntryImg.labelsI :=
  fun hd ↦ hd _ List.mem_cons_self (entryImg_coincide _ List.mem_cons_self)

/-! ## The witness labels with the stop entries apart (rev 2's witness hunk) -/

/-- The stop entries the enumeration names, `handle_error` first. -/
def stopLabels : List Label := handleErrorLabel :: otherEntries

/-- `EntryImg.labelAt` with each stop entry at an address of its own (`0x5000000 + 16 j`), a window
no table, static, `tls_index` or GOT slot of the witness uses. -/
def labelAtD (l : Label) : Int64 :=
  if l ∈ stopLabels then Int64.ofNat (0x5000000 + 16 * stopLabels.idxOf l)
  else ProverAsm.Witness.EntryImg.labelAt l

/-- The witness's labels, the stop entries apart. -/
@[instance_reducible] def labelsD : Kraken.Labels := ⟨fun l ↦ some (labelAtD l)⟩

/-- On those labels the stop entries are apart. -/
theorem labelsD_distinct : @DistinctEntries labelsD := by
  unfold DistinctEntries
  decide +kernel

/-- **Negative check on the witness with distinct labels.** -/
theorem labelsD_neg (st : MachineState)
    (h : st.pc = @Kraken.label! labelsD handleErrorLabel) (hr : reg st.data .rdi = 0) :
    ¬ @AtEnvStop labelsD st :=
  @draft_neg_of_ne labelsD labelsD_distinct st h hr

/-- The other labels are `EntryImg`'s: the change moves no table, static, `tls_index` or GOT slot. -/
theorem labelsD_other {l : Label} (h : l ∉ stopLabels) :
    @Kraken.label! labelsD l = @Kraken.label! ProverAsm.Witness.EntryImg.labelsI l := by
  show labelAtD l = ProverAsm.Witness.EntryImg.labelAt l
  simp [labelAtD, h]

end ProverAsm.Scratch.Et8Env

end
