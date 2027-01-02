module

public import ProverAsm.Runtime.LibcWitness.AnswersCold
public import ProverAsm.Runtime.LibcWitness.ContractGrant
public import ProverAsm.Runtime.LibcWitness.ContractHost
public import ProverAsm.Runtime.LibcWitness.HoleLib
public import ProverAsm.Runtime.X64.EnvLookup.Env
public import ProverAsm.Witness.AloneLabels
public import ProverAsm.Witness.ColdLib
public import ProverAsm.Witness.ColdLibFacts
public import ProverX64V3Clmul.Runtime.BodyOff
public import ProverX64V3Clmul.Runtime.TraceBack
import ProverAsm.Runtime.LibcWitness.Pinned.Getenv
import ProverAsm.Witness.PlacedLists
import ProverAsm.Heavy
public meta import ProverAsm.Runtime.LibcWitness.ContractHost
public meta import ProverAsm.Runtime.LibcWitness.ContractLib
public meta import ProverAsm.Witness.AloneLabels
public meta import ProverAsm.Witness.ColdLib
public meta import ProverX64V3Clmul.Runtime.BodyOff

/-!
# The model host with a C library beside it (x86-64)

`host2` (`Witness/ColdLib.lean`) has each pinned function and a C library as code. **`hostM rt tb gives`** is its program beside the library that does what its contracts allow (`contractHost`), for the runtime `rt`, whose thread's block is at `tb`. Of the answers that the contracts allow it gives
those in `gives`; and an `open64` of a path that is not `/dev/urandom` stops, so that `TOPOLOGY`'s setup has its contract.

The premises of the end theorems on the host hold there together:

- `placedM`, `listM`, `moreM`: each pinned function is placed;
- `answersM`: `LibraryAnswers`, and `pltM`, the linkage table's entry;
- **`codeM`**: `RuntimeCode`: the two setups, `drain` and `Once::call` are the pinned code;
- `getenvM`: `DBG_PROF` is not set;
- **`aloneM`**: no other label of the program is at a stop entry;
- `traceM`: there is an execution from each state.

`labelsM`, `addrM`: it has `host2`'s labels and addresses, so what is said of the data only is the same there.

**It is a model.** No thread is ever made on it, a cold setup of `TOPOLOGY` stops, and any request for memory may be refused, if `gives` does not say otherwise.
-/

namespace ProverAsm.Witness.ColdLib

open NativeRustcX64 NativeRustc.ElfWitness ProverAsm.Runtime ProverAsm.Runtime.LibcWitness ProverAsm.Runtime.LibcWitness.Threads
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced)
open ProverAsm.Runtime.Hrk (ErrnoOwned)
open ProverAsm.Runtime.Spawn ProverAsm.Runtime.X64 ProverAsm.Runtime.X64.PoolInit
open ProverAsm.Witness ProverAsm.Witness.CallHost ProverAsm.Witness.Place ProverAsm.Witness.Place.All
open ProverAsm.Witness.PlaceHost ProverAsm.Witness.LibHost ProverAsm.Witness.CallLabels ProverAsm.Witness.SeqHost
open ProverX64V3Clmul.DispKit (InBody LibraryAnswers RuntimeCode Trace stopLabels trace_exists)

@[expose] public section

/-- **An `open64` of a path that is not `/dev/urandom` stops**: its byte `12` is not the end of the string. -/
def OpensStop [Kraken.Labels] (s t : MachineState) : Prop := s.pc = Kraken.label! "open64" → ∀ b, s.data.dmem.get? (reg s.data .rdi + 12#64) = some b → b ≠ 0 → t.pc = Kraken.label! "abort"

/-- **`host2`'s program beside the library of contracts.** -/
@[instance_reducible] noncomputable def hostM (rt : Runtime) (tb : BitVec 64) (gives : MachineState → MachineState → Prop) : Host := contractHost host2 rt tb bumpW fun s t ↦ gives s t ∧ @OpensStop (@instLabelsOfHost host2) s t

/-- The code of `host2`'s own C library. -/
def LibCode (a : Int64) : Prop := ∃ k, @NativeRustcX64.Placed host2 (libcOf libNames) k ∧ @InBody host2 k (libcOf libNames).length a

/-- **Each `malloc` that has room is granted**, if it returns outside the library. -/
def GrantsM (B : Nat) (s t : MachineState) : Prop := @Grants host2 B LibCode s t

end

public section

/-! ## The stop entries -/

/-- The place of each stop entry: in the library's text (`inl`), or the function among `codes` that begins with it (`inr`). -/
@[expose] def stopSpots : List (Nat ⊕ Nat) :=
  [.inl 206, .inr 467, .inl 501, .inr 333, .inl 503, .inl 505, .inl 507, .inr 290, .inr 323, .inr 326, .inl 509, .inl 511, .inl 513, .inr 318, .inl 515, .inl 517, .inr 267, .inl 519, .inl 521, .inl 523, .inl 525, .inl 527, .inl 529, .inl 531, .inl 533, .inl 563, .inl 535, .inl 537, .inl 539, .inl 541, .inr 331, .inl 543, .inr 303, .inl 545, .inl 547, .inl 549, .inr 291, .inl 551, .inl 553, .inl 555, .inl 557, .inl 559, .inl 561, .inr 290, .inr 333, .inr 291, .inr 326]

/-- The place has the label, between two directives that have bytes. -/
@[expose] def spotAt (l : Label) : Nat ⊕ Nat → Bool
  | .inl i => midOk l lib2 i
  | .inr i => decide (i < 500) && match codes[i]? with | some f => headOk l f.code | none => false

private theorem alone_checks : ((codes.take 500).all fun f ↦ lastOk f.code) = true ∧ stopLabels.length = stopSpots.length ∧ ((stopLabels.zip stopSpots).all fun p ↦ spotAt p.1 p.2) = true := by
  refine ⟨?_, rfl, ?_⟩ <;> heavy_decide

/-- **No other label of `host2`'s program is at a stop entry.** -/
theorem alone2 : @LabelsAlone host2 stopLabels := by
  refine alone_of (hb := lib_lt (Nat.le_trans (joined_bytes codes) size_ok) few_ok lib2_size) (lib_nodup labels2) fun l hl ↦ ?_
  obtain ⟨h1, h2, h3⟩ := alone_checks
  obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hl
  have h := List.all_eq_true.1 h3 (stopLabels[n], stopSpots[n]) (List.mem_of_getElem (i := n) (h := by rw [List.length_zip]; omega) (List.getElem_zip ..))
  generalize stopSpots[n] = p at h
  rcases p with i | i
  · exact atLabel_lib h
  · obtain ⟨hi, h⟩ := Bool.and_eq_true_iff.1 h
    split at h
    · next f e =>
      have hm : f ∈ codes.take 500 := List.mem_of_getElem? (i := i) (by rw [List.getElem?_take, ite_eq_left (of_decide_eq_true hi)]; exact e)
      have h := atLabel_code (hs := codes.drop 500) (L := callLabels) (lib := lib2) (List.all_eq_true.1 h1) hm h
      rwa [List.take_append_drop] at h
    · cases h

/-! ## The entries of the library -/

theorem spots2 : spotsOk lib2 = true := by heavy_decide

theorem lib2_in : ∃ k, @NativeRustcX64.Placed host2 lib2 k := lib2_part (self_infix _)

/-- **The library's functions have different labels' addresses.** -/
theorem differ2 : ∀ f g : LibcWitness.Fn, @Kraken.Labels.label! (@instLabelsOfHost host2) f.label = @Kraken.Labels.label! (@instLabelsOfHost host2) g.label → f = g :=
  let ⟨_, hG⟩ := lib2_in; @entries_differ host2 _ _ hG spots2

private theorem heads : (functions.all fun f ↦ match f.code[0]? with | some (Kraken.Directive.label _) => true | _ => false) = true := by heavy_decide

private theorem lib2_head : ∃ l, lib2[0]? = some (Kraken.Directive.label l) := by
  have h : (match lib2[0]? with | some (Kraken.Directive.label _) => true | _ => false) = true := by decide +kernel
  split at h
  · next l e => exact ⟨l, e⟩
  · cases h

private theorem no_label {p : List Directive} {l : Label} (h : l ∉ progLabels p) : p.any (·.isLabel l) = false := by
  refine Bool.eq_false_iff.2 fun hx ↦ h ?_
  obtain ⟨d, hd, e⟩ := List.any_eq_true.1 hx
  obtain rfl := (Kraken.Directive.isLabel_iff ..).1 e
  obtain ⟨j, hj, e⟩ := List.getElem_of_mem hd
  exact mem_label ((List.getElem?_eq_getElem hj).trans (congrArg some e))

/-- **No function shares its first label with a library apart from the code**, nor the library its first label with a function. -/
theorem fn_apart_of {lib : Program} (hl : ∃ l, lib[0]? = some (Kraken.Directive.label l)) (hc : ∀ l ∈ progLabels lib, ownOf l ∉ codes.flatMap (·.own)) {f : SeqHost.Fn} (hf : f ∈ functions) : apart f.code lib = true := by
  have own : ∀ {l}, l ∈ progLabels f.code → ownOf l ∈ codes.flatMap (·.own) := fun h ↦ joined_owned (joined_label h (List.mem_append_right _ hf))
  obtain ⟨l', hl'⟩ := hl
  have h := List.all_eq_true.1 heads f hf
  split at h
  · next l e =>
    unfold apart
    rw [e, hl']
    show (!f.code.any (·.isLabel l') && !lib.any (·.isLabel l)) = true
    rw [no_label fun h ↦ hc _ (mem_label hl') (own h), no_label fun h ↦ hc _ h (own (mem_label e))]
    rfl
  · cases h

/-- **No function has an entry of the library.** -/
theorem fn_off {f : SeqHost.Fn} (hf : f ∈ functions) {k : Nat} (hp : @NativeRustcX64.Placed host2 f.code k) :
    ∀ i < f.code.length, 0 < @Kraken.Layout.size _ _ (@Host.prog host2) (@Host.layout host2) (k + i) → ¬ @LibEntry (@instLabelsOfHost host2) (@Host.addrOf host2 (k + i)) :=
  let ⟨_, hG⟩ := lib2_in; fun _ hi hz ↦ @entries_off host2 _ _ hG spots2 _ _ hp (fn_apart_of lib2_head code2 hf) _ hi hz

section
variable {rt : Runtime} {tb : BitVec 64} {gives : MachineState → MachineState → Prop}

/-! ## The program -/

theorem labelsM : @instLabelsOfHost (hostM rt tb gives) = @instLabelsOfHost host2 := contract_labels

theorem addrM (k : Nat) : @Host.addrOf (hostM rt tb gives) k = @Host.addrOf host2 k := contract_addrOf k

/-- **Each pinned function is placed**, where it is at `host2`. -/
theorem placedM_at {f : SeqHost.Fn} (hf : f ∈ functions) {k : Nat} (h : @NativeRustcX64.Placed host2 f.code k) : @NativeRustcX64.Placed (hostM rt tb gives) f.code k := contract_placed h (fn_off hf h)

theorem placedM {f : SeqHost.Fn} (hf : f ∈ functions) : ∃ k, @NativeRustcX64.Placed (hostM rt tb gives) f.code k := (placed2 hf).imp fun _ ↦ placedM_at hf

theorem listM : @ListPlaced (hostM rt tb gives) := @PlacedLists.list_of (hostM rt tb gives) fun _ h ↦ placedM h

theorem moreM : @MorePlaced (hostM rt tb gives) := @PlacedLists.more_of (hostM rt tb gives) fun _ h ↦ placedM h

/-- **A part of `host2`'s library with no entry in it is placed.** -/
theorem partM {F : List Directive} {j : Nat} (hj : F.IsInfixAt lib2 j) (ho : spotsOff lib2 j F.length = true) : ∃ k, @NativeRustcX64.Placed (hostM rt tb gives) F k := by
  obtain ⟨b, hG⟩ : ∃ b, @NativeRustcX64.Placed host2 lib2 b := lib2_in
  have hG1 : lib2.IsInfixAt (placeProg codes callLabels ++ lib2) b := hG.1
  have hi : F.IsInfixAt (placeProg codes callLabels ++ lib2) (b + j) := by
    rcases eq_or_ne F [] with rfl | h0
    · exact List.nil_prefix
    · exact hj.trans hG1 h0
  have hp : @NativeRustcX64.Placed host2 F (b + j) := seq_placed (hb := lib_lt (Nat.le_trans (joined_bytes codes) size_ok) few_ok lib2_size) (lib_nodup labels2) hi
  exact ⟨b + j, contract_placed hp fun i hi hz ↦ @entries_off_part host2 _ _ hG spots2 _ _ ho _ hi hz⟩

theorem aloneM : @LabelsAlone (hostM rt tb gives) stopLabels := by
  obtain ⟨h1, h2⟩ := (let _ := host2; LabelsAlone.mask (M := AtBad LibEntry) alone2)
  exact @LabelsAlone.mk (hostM rt tb gives) _ h1 h2

/-! ## The library -/

theorem meetsM : @Meets (hostM rt tb gives) rt tb bumpW := contract_meets

private theorem differM : ∀ f g : LibcWitness.Fn, @Kraken.Labels.label! (@instLabelsOfHost (hostM rt tb gives)) f.label = @Kraken.Labels.label! (@instLabelsOfHost (hostM rt tb gives)) g.label → f = g := by
  rw [labelsM]; exact differ2

theorem refusesM : @Host.refuses (hostM rt tb gives) := trivial

/-- **The library answers each call with its return, as the contract of the function says**, for calls with any stack. -/
theorem answersM (S : Nat) : @LibraryAnswers (hostM rt tb gives) rt S tb := @Meets.answers (hostM rt tb gives) _ _ _ _ meetsM differM refusesM

theorem pltM : @PltJmp (hostM rt tb gives) "__tls_get_addr" := @Meets.plt (hostM rt tb gives) _ _ _ meetsM

/-- **The library's answers**: what the contracts allow, and `gives` leaves. -/
theorem ansM {s t : MachineState} : (@Host.library (hostM rt tb gives)).ans s t ↔ @Allowed (@instLabelsOfHost host2) rt tb bumpW s t ∧ gives s t ∧ @OpensStop (@instLabelsOfHost host2) s t := by
  show @Allowed (@instLabelsOfHost (hostM rt tb gives)) rt tb bumpW s t ∧ _ ↔ _
  rw [labelsM]

/-- A call of `open64` stops, if its path is not `/dev/urandom`. -/
private theorem opensM : @TopoStop.OpenStops (hostM rt tb gives) := by
  intro m b hb hz
  refine Eventually.step _ (fun t : MachineState ↦ t.pc = @Kraken.Labels.label! (@instLabelsOfHost host2) "abort") (fun _ ↦ Or.inl ⟨@Meets.entry (hostM rt tb gives) _ _ _ meetsM .open64, fun t ht ↦ ?_⟩) fun t ht ↦ Eventually.done _ ?_
  · refine ht.2.2 ?_ b hb hz
    show @Kraken.Labels.label! (@instLabelsOfHost (hostM rt tb gives)) _ = _
    rw [labelsM]
  · refine ⟨"abort", List.mem_cons_self, ?_⟩
    rw [labelsM]; exact ht

private theorem moreM_part {F : List Directive} {j : Nat} (h : F.IsInfixAt more j) (ho : spotsOff lib2 ((libcOf libNames ++ Common.Memcpy.code).length + (Common.Memset.code.length + j)) F.length = true) : ∃ k, @NativeRustcX64.Placed (hostM rt tb gives) F k :=
  partM (infix_right (infix_right (infix_left h))) ho

private theorem threadsM_part {F : List Directive} {j : Nat} (h : F.IsInfixAt threadsCode j) (ho : spotsOff lib2 ((libcOf libNames ++ Common.Memcpy.code).length + (Common.Memset.code.length + (All.more.length + j))) F.length = true) :
    ∃ k, @NativeRustcX64.Placed (hostM rt tb gives) F k := partM (infix_right (infix_right (infix_right (infix_left (infix_left h))))) ho

private theorem getenvM_in : ∃ k, @NativeRustcX64.Placed (hostM rt tb gives) getenvCode k := moreM_part (infix_left (self_infix _)) (by heavy_decide)

/-- **The environment does not set `DBG_PROF`.** -/
theorem getenvM (rt' : Runtime) (S : Nat) : @GetenvDbgProfSpec (hostM rt tb gives) rt' S := let ⟨_, h⟩ := getenvM_in; @getenv_anyHost (hostM rt tb gives) _ h rt' S

/-- **The code of a cold setup** is on the host. -/
theorem coldCodeM : ∃ k, @ColdCode (hostM rt tb gives) k := by
  have p1 : ∀ {f : SeqHost.Fn}, f ∈ Place.Pool1.fns → ∃ k, @NativeRustcX64.Placed (hostM rt tb gives) f.code k := fun h ↦ placedM (in_Pool1 h)
  have i1 : ∀ {f : SeqHost.Fn}, f ∈ Place.Isa1.fns → ∃ k, @NativeRustcX64.Placed (hostM rt tb gives) f.code k := fun h ↦ placedM (in_Isa1 h)
  have r1 : ∀ {f : SeqHost.Fn}, f ∈ Place.Runtime1.fns → ∃ k, @NativeRustcX64.Placed (hostM rt tb gives) f.code k := fun h ↦ placedM (in_Runtime1 h)
  obtain ⟨k, hk⟩ := p1 (f := Place.Pool1.fParallelPoolClosure02) (by simp [Place.Pool1.fns])
  have grow := i1 (f := Place.Isa1.fRawVecInnerFinishGrow) (by simp [Place.Isa1.fns])
  exact ⟨k, @ColdCode.mk (hostM rt tb gives) k
    (@SetupPlaced.mk (hostM rt tb gives) k (p1 (f := Place.Pool1.fParallelPoolClosure0) (by simp [Place.Pool1.fns])) (i1 (f := Place.Isa1.fOnceCall) (by simp [Place.Isa1.fns])) (@LoopPlaced.mk (hostM rt tb gives) k hk
      (@SpawnPlaced.mk (hostM rt tb gives) (r1 (f := Place.Runtime1.fThreadNew) (by simp [Place.Runtime1.fns])) (r1 (f := Place.Runtime1.fCStringFromVec) (by simp [Place.Runtime1.fns])) grow
        (r1 (f := Place.Runtime1.fRegister) (by simp [Place.Runtime1.fns])) (r1 (f := Place.Runtime1.fSpawnHooksDrop) (by simp [Place.Runtime1.fns])))
      (@Fmt.FmtPlaced.mk (hostM rt tb gives) (r1 (f := Place.Runtime1.fFormatInner) (by simp [Place.Runtime1.fns])) (r1 (f := Place.Runtime1.fFmtWrite) (by simp [Place.Runtime1.fns]))
        (r1 (f := Place.Runtime1.fStringWriteStr) (by simp [Place.Runtime1.fns])) (r1 (f := Place.Runtime1.fReserveAlloc) (by simp [Place.Runtime1.fns])) grow (r1 (f := Place.Runtime1.fFmtPad) (by simp [Place.Runtime1.fns]))
        (r1 (f := Place.Runtime1.fFmtPadIntegral) (by simp [Place.Runtime1.fns])) (r1 (f := Place.Runtime1.fFmtWritePrefix) (by simp [Place.Runtime1.fns])) (r1 (f := Place.Runtime1.fFmtStrVerifier) (by simp [Place.Runtime1.fns]))
        (r1 (f := Place.Runtime1.fFmtStrCore) (by simp [Place.Runtime1.fns])) (r1 (f := Place.Runtime1.fFmtString) (by simp [Place.Runtime1.fns])) (r1 (f := Place.Runtime1.fFmtUsize) (by simp [Place.Runtime1.fns]))
        (r1 (f := Place.Runtime1.fFmtU32) (by simp [Place.Runtime1.fns])))
      (r1 (f := Place.Runtime1.fGetenv0) (by simp [Place.Runtime1.fns]))))
    (p1 (f := Place.Pool1.fParallelDrain) (by simp [Place.Pool1.fns]))
    ⟨p1 (f := Place.Pool1.fTopologyTopologyClosure0) (by simp [Place.Pool1.fns]), p1 (f := Place.Pool1.fTopologyTopologyClosure02) (by simp [Place.Pool1.fns]), p1 (f := Place.Pool1.fTopologyPerfCores) (by simp [Place.Pool1.fns]),
      r1 (f := Place.Runtime1.fFileOpenC) (by simp [Place.Runtime1.fns])⟩
    getenvM_in opensM (moreM_part (infix_right (infix_right (self_infix _))) (by heavy_decide))
    ⟨threadsM_part (infix_left (infix_left (self_infix _))) (by heavy_decide), threadsM_part (infix_left (infix_right (self_infix _))) (by heavy_decide), threadsM_part (infix_right (infix_left (infix_left (self_infix _)))) (by heavy_decide),
      threadsM_part (infix_right (infix_right (infix_left (infix_left (self_infix _))))) (by heavy_decide), threadsM_part (infix_right (infix_right (infix_left (infix_right (self_infix _))))) (by heavy_decide),
      threadsM_part (infix_right (infix_right (infix_right (infix_left (self_infix _))))) (by heavy_decide), threadsM_part (infix_right (infix_right (infix_right (infix_right (self_infix _))))) (by heavy_decide)⟩
    (partM (infix_right (infix_right (infix_right (infix_left (infix_right (infix_left (self_infix _))))))) (by heavy_decide))⟩

/-- **What the end theorems ask of the runtime beside the C library**, for each runtime `rt` of the witness's kind. `Sl`: the library's stack in the pool's setup. -/
theorem codeM (hcur : rt.current = @addrOf (@instLabelsOfHost host2) currentDtpoffLabel) (hpre : ∀ σ, rt.pre σ) (hown : OwnFixed rt) {Sl lib Sc Sw : Nat} (h1 : Sl + 400 ≤ Sc) (h2 : 416 ≤ Sc) (h3 : Sc + 896 ≤ rt.budget)
    (hstk : StackLeft rt Sc Sw lib) (off : Nat) : @RuntimeCode (hostM rt tb gives) rt rt.budget Sw tb (tb + @addrOf (@instLabelsOfHost (hostM rt tb gives)) workerIdDtpoffLabel) off := by
  obtain ⟨k, hk⟩ := coldCodeM (rt := rt) (tb := tb) (gives := gives)
  refine @runtimeCode_cold (hostM rt tb gives) k rt tb hk answersM pltM ?_ hpre hown ?_ ?_ Sl lib Sc Sw h1 h2 h3 hstk off <;> rw [labelsM]
  · exact hcur
  · exact topology_wrap2
  · exact pool_ne2

/-- **The library's entries are below `2 ^ 31`.** So a return address above is none. -/
theorem lowM {a : Int64} (h : (@Host.library (hostM rt tb gives)).entry a) : a.toBitVec.toNat < 2 ^ 31 := by
  obtain ⟨f, rfl⟩ := contract_entry.1 h
  obtain ⟨_, h⟩ := spot_label spots2 f
  exact @near2 f.label (.inr (mem_label h))

/-- **No stop entry is an entry of the library.** -/
theorem stops_offM {l : Label} (hl : l ∈ stopLabels) : ¬ (@Host.library (hostM rt tb gives)).entry (@Kraken.Labels.label! (@instLabelsOfHost (hostM rt tb gives)) l) := by
  rw [labelsM]
  intro h
  obtain ⟨f, e⟩ := contract_entry.1 h
  obtain ⟨i, hi⟩ := spot_label spots2 f
  obtain ⟨b, hG⟩ := lib2_in
  have hp : (@Host.prog host2)[b + i]? = some (.label f.label) := hG.1.getElem?_of hi rfl
  have el : @Kraken.Labels.label! (@instLabelsOfHost host2) f.label = @Host.addrOf host2 (b + i) := by
    let _ := host2
    exact hG.label hi
  have hm : f.label ∈ stopLabels := (@LabelsAlone.alone host2 _ alone2) l hl (b + i) f.label hp (el.symm.trans e.symm)
  have no : ∀ f ∈ LibcWitness.Fn.all, f.label ∉ stopLabels := by decide +kernel
  exact no f (by cases f <;> simp [LibcWitness.Fn.all]) hm

/-! ## Executions -/

/-- **There is an execution from each state**, where `gives` leaves an answer to each call. `hopen`: to `open64` it leaves each one. -/
theorem traceM (hfree : ∀ (σ : RtState) d b, rt.Inv σ d → rt.Inv { σ with live := σ.live.erase b } d) (herr : ∀ σ d, rt.Inv σ d → ErrnoOwned σ d bumpW)
    (hgives : ∀ s, (∃ t, @Allowed (@instLabelsOfHost host2) rt tb bumpW s t) → ∃ t, @Allowed (@instLabelsOfHost host2) rt tb bumpW s t ∧ gives s t)
    (hopen : ∀ s t, s.pc = @Kraken.Labels.label! (@instLabelsOfHost host2) "open64" → gives s t) (s : MachineState) : ∃ r, @Trace (hostM rt tb gives) r ∧ r 0 = s := by
  refine @trace_exists (hostM rt tb gives) (fun s hs ↦ contract_answers (K := host2) differ2 hfree herr (fun s h ↦ ?_) s hs) s
  by_cases hc : s.pc = @Kraken.Labels.label! (@instLabelsOfHost host2) "open64" ∧ ∃ b, s.data.dmem.get? (reg s.data .rdi + 12#64) = some b ∧ b ≠ 0
  · -- a path that is not `/dev/urandom`: the contract says nothing of the answer
    obtain ⟨hpc, b, hb, hz⟩ := hc
    refine ⟨⟨s.data, @Kraken.Labels.label! (@instLabelsOfHost host2) "abort"⟩, ⟨rfl, fun f hf ↦ ?_⟩, hopen _ _ hpc, fun _ _ _ _ ↦ rfl⟩
    obtain rfl : LibcWitness.Fn.open64 = f := differ2 _ _ (hpc.symm.trans hf)
    intro S σ ⟨_, _, h, _⟩
    have h := h 12 (by decide)
    rw [hb] at h
    exact absurd (Option.some.inj h) hz
  · obtain ⟨t, h1, h2⟩ := hgives s h
    exact ⟨t, h1, h2, fun hpc b hb hz ↦ absurd ⟨hpc, b, hb, hz⟩ hc⟩

/-- **There is an execution from each state** of the witness's runtime, beside the library that grants each `malloc` that has room. -/
theorem traceG {B : Nat} (s : MachineState) : ∃ r, @Trace (hostM (wrt B) tb (GrantsM B)) r ∧ r 0 = s := by
  obtain ⟨kl, hp⟩ := libc_in
  exact traceM wrt_erase wrt_errno (fun s hs ↦ @grants_exists host2 _ kl _ _ _ _ (fun _ h ↦ h.elim) dfKept2 hp (fun i hi hz ↦ ⟨kl, hp, i, hi, hz, rfl⟩) differ2 s hs) (fun s t h h' ↦ nomatch differ2 .open64 .malloc (h.symm.trans h')) s

end

end

end ProverAsm.Witness.ColdLib

#guard_axioms ProverAsm.Witness.ColdLib.aloneM
#guard_axioms ProverAsm.Witness.ColdLib.answersM
#guard_axioms ProverAsm.Witness.ColdLib.codeM
#guard_axioms ProverAsm.Witness.ColdLib.traceM
