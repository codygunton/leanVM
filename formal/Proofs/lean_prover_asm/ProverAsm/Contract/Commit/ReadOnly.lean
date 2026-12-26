module

public import ProverAsm.Commit.X64.NotWritten
public import ProverAsm.Contract.Commit.TransformEntry
public import ProverAsm.Contract.Commit.TransformJobs

/-!
# The read-only regions keep their bytes over a whole call

`RegionsRo`'s second list holds regions that may share bytes. That is sound only while no code writes them, and "no
code" means every thread, at every moment of the call. This file proves it for the three contracts with such a list:
`commit_keeping` (`CommitPre`), `transform` (`TransformPre` and its entry facts) and `replicate` (`ReplicateFnPre`).

What a call may write is one set, fixed at its entry `m`: `DispatchMem` (the stack below RSP, the runtime's memory, what
was unmapped, the pool's memory, the workers' scratches; a nested dispatch's workers write nothing else for themselves)
and the regions the contract names as written. The lemmas have two parts:

- `…_not_written`: no byte of the read-only list is in that set, whichever thread writes;
- `…_kept`: so in every memory that differs from the entry's only there, at the return or in between, each byte of the
  list is the entry's. `commit_ro_post` and `replicate_ro_post` apply it to the postconditions.

`transform` also calls the caller's sink, which may read tables of its own that the linker merged with `transform`'s.
The sink's bytes are in the set of `transform`, and there its invariant gives the bytes (`TransformEntryAt.roJ`).
-/

namespace ProverAsm.Contract.Commit.ReadOnly

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit
open ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit ProverAsm.Contract.Commit.TransformFacts
open ProverAsm.Contract.Commit.TransformJobs

public section

variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches}
  {m : MachineData}

/-! ## `commit_keeping` -/

/-- `CommitPre`'s read-only regions. -/
abbrev commitRoL : List (BitVec 64 × Nat) :=
  tableRegions commitTables ++ vtableRegions (dispatchVtables (commitVtables ++ transformVtables)) ++
    [(TranscriptTier.rcAddr, TranscriptTier.rcSize), claimOnceSlot] ++
    tlsIndexRegions [addrOf inTaskTlsIndexLabel, addrOf scratchTlsIndexLabel]

/-- What `commit_keeping` may write from its start `m`, in all its threads and at any moment: `CommitPost`'s frame, and
`IN_TASK`'s byte, which a dispatch sets and clears. -/
def CommitMem (S : Nat) (σ : RtState) (pool wp : BitVec 64) (T : Nat) (sc : Scratches) (loc : CommitLoc)
    (m : MachineData) (p : BitVec 64) : Prop :=
  DispatchMem S σ pool wp T sc m p ∨ InRegions (loc.results m) p ∨ InRegions (loc.frame m) p ∨
    InRange (sc.tbs 0 + addrOf inTaskDtpoffLabel) 1 p

/-- **`commit_keeping` writes no byte of its read-only regions**, in any thread, nested dispatches included. -/
theorem commit_ro_not_written {loc : CommitLoc} {msg : List K}
    (h : CommitPre rt S σ T pool wp cell sc loc msg m) {t : BitVec 64 × Nat} (ht : t ∈ commitRoL) {p : BitVec 64}
    (hp : InRange t.1 t.2 p) : ¬ CommitMem S σ pool wp T sc loc m p := by
  obtain ⟨-, -, -, hRt, -, -, -, -, -, -, -, -, -, -, -, -, hR, -, -, hap, hsp, -, hro, hin, -⟩ := h
  have hsafe : Mapped m.dmem t.1 t.2 ∧
      ∀ i < t.2, ¬ σ.own (t.1 + BitVec.ofNat 64 i) ∧ ¬ PoolMem pool wp T m.dmem (t.1 + BitVec.ofNat 64 i) := by
    rcases List.mem_append.mp ht with ht | ht
    · refine hro t (List.mem_append_left _ ?_)
      rcases List.mem_append.mp ht with ht | ht
      · exact List.mem_append_left _ ht
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ ht)
    · simp only [tlsIndexRegions, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · exact hin.1 _ (List.mem_append_right _ (by simp [tlsIndexRegions]))
      · exact hro _ (List.mem_append_right _ (by simp [tlsIndexRegions]))
  have hfull : t ∈ (loc.msg m, 8 * msg.length) :: loc.results m ++ tableRegions commitTables ++
      vtableRegions (dispatchVtables (commitVtables ++ transformVtables)) ++
      [(TranscriptTier.rcAddr, TranscriptTier.rcSize), claimOnceSlot] ++ [(sc.tbs 0 + addrOf inTaskDtpoffLabel, 1)] ++
      tlsIndexRegions [addrOf inTaskTlsIndexLabel, addrOf scratchTlsIndexLabel] := by
    rcases List.mem_append.mp ht with ht | ht
    · refine List.mem_append_left _ (List.mem_append_left _ ?_)
      rcases List.mem_append.mp ht with ht | ht
      · refine List.mem_append_left _ ?_
        rcases List.mem_append.mp ht with ht | ht
        · exact List.mem_append_left _ (List.mem_append_right _ ht)
        · exact List.mem_append_right _ ht
      · exact List.mem_append_right _ ht
    · exact List.mem_append_right _ ht
  have hpm : ¬ PoolMem pool wp T m.dmem p := by
    obtain ⟨i, hi, rfl⟩ := Fragment.off_of_inRange (hR.entry (List.mem_append_right _ ht)).1.1 hp
    exact (hsafe.2 i hi).2
  obtain ⟨h1, h2⟩ := hR.not_written (sc := sc) hRt.1 ht hsafe.1 hp hpm fun hs ↦
    hsp p hs ⟨t, List.mem_append_left _ hfull, hp⟩
  rintro (hw | ⟨r, hr, hw⟩ | hw | hw)
  · exact h1 hw
  · exact h2 ⟨r, List.mem_append_left _ (List.mem_cons_of_mem _ hr), hw⟩
  · exact hap p hw ⟨t, hfull, hp⟩
  · exact h2 ⟨(sc.tbs 0 + addrOf inTaskDtpoffLabel, 1), List.mem_append_right _ (List.mem_singleton_self _), hw⟩

/-- **In every memory that `commit_keeping` may leave, at any moment, its read-only regions hold the start's bytes.** -/
theorem commit_ro_kept {loc : CommitLoc} {msg : List K} (h : CommitPre rt S σ T pool wp cell sc loc msg m)
    {d : DataMem} (hd : SameOutside m.dmem d (CommitMem S σ pool wp T sc loc m)) {p : BitVec 64}
    (hp : InRegions commitRoL p) : d.get? p = m.dmem.get? p :=
  let ⟨_, ht, hin⟩ := hp
  hd p (commit_ro_not_written h ht hin)

/-- **At `commit_keeping`'s end** its read-only regions hold the start's bytes. -/
theorem commit_ro_post {loc : CommitLoc} {msg : List K} {m' : MachineData}
    (h : CommitPre rt S σ T pool wp cell sc loc msg m) (hq : CommitPost rt S σ T pool wp cell sc loc msg m m')
    {p : BitVec 64} (hp : InRegions commitRoL p) : m'.dmem.get? p = m.dmem.get? p := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hs, -⟩ := hq
  exact commit_ro_kept h (fun q hq ↦ hs q fun hw ↦ hq (hw.imp_right (·.imp_right .inl))) hp

/-! ## `transform` -/

/-- What `transform` may write from its entry `m`, in all its threads, the sink's calls included: code that dispatches,
the result, the window, the source and `IN_TASK`'s byte (`transformWrites`), the sink's bytes `J`, its heap's blocks and
where its model places the blocks it allocates. -/
def TransformMem (S : Nat) (σ : RtState) (pool wp : BitVec 64) (T : Nat) (sc : Scratches) (a : TransformArgs)
    (j : SinkJob) (J : BitVec 64 → Prop) (H : DataMem → List (BitVec 64 × Nat)) (m : MachineData) (p : BitVec 64) :
    Prop :=
  DispatchMem S σ pool wp T sc m p ∨ InRegions (transformWrites m a sc) p ∨ J p ∨ HeapAt H m.dmem p ∨ j.Fresh p

variable {exe : Executable} {Ss : Nat} {a : TransformArgs} {j : SinkJob} {J : BitVec 64 → Prop}
  {H : DataMem → List (BitVec 64 × Nat)} {jt : Label × List UInt8} {ev tb : BitVec 64}

/-- **`transform` writes no byte of its read-only regions**, in any thread, nested dispatches included, but where the
sink's own bytes `J` meet them. -/
theorem transform_ro_not_written (h : TransformPreAt rt S σ T pool wp cell sc a j J H m)
    (hE : TransformEntryAt exe rt S Ss σ T pool wp cell sc a j J H jt ev tb m) {t : BitVec 64 × Nat}
    (ht : t ∈ entryRo a jt) {p : BitVec 64} (hp : InRange t.1 t.2 p) (hJ : ¬ J p) :
    ¬ TransformMem S σ pool wp T sc a j J H m p := by
  obtain ⟨-, -, hRt, -, -, -, -, -, -, -, _, _, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    hvt, -, -, -, -, hro, hin, -⟩ := h
  have hm : Mapped m.dmem t.1 t.2 := by
    rcases List.mem_cons.mp ht with rfl | ht
    · exact hvt.1.1
    rcases List.mem_append.mp ht with ht | ht
    · rcases List.mem_append.mp ht with ht | ht
      · rcases List.mem_append.mp ht with ht | ht
        · exact (hro t (List.mem_append_left _ (List.mem_append_left _ ht))).1
        · exact (hin.1 t (List.mem_append_left _ ht)).1
      · simp only [tlsIndexRegions, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl
        · exact hin.2.2.1
        · exact (hro _ (List.mem_append_right _ (by simp [tlsIndexRegions]))).1
    · exact (hE.jtSafe t ht).1
  have hall : InRegions (entryRw sc a ev tb m ++ entryRo a jt) p := ⟨t, List.mem_append_right _ ht, hp⟩
  have hH : Held σ S T pool wp cell sc a jt ev tb m p := .inr (.inl hall)
  have hms : (m.dmem.get? p).isSome := by
    obtain ⟨i, hi, rfl⟩ := Fragment.off_of_inRange (hE.rw.entry (List.mem_append_right _ ht)).1.1 hp
    exact hm i hi
  obtain ⟨h1, h2⟩ := hE.rw.not_written (sc := sc) hRt.1 ht hm hp (fun h ↦ hE.shared p (.inl h) hall)
    fun h ↦ hE.scr p h hall
  rintro (hw | ⟨r, hr, hw⟩ | hw | hw | hw)
  · exact h1 hw
  · refine h2 ⟨r, ?_, hw⟩
    simp only [transformWrites, List.mem_cons, List.not_mem_nil, or_false] at hr
    refine List.mem_cons_of_mem _ (List.mem_append.mpr ?_)
    rcases hr with rfl | rfl | rfl | rfl
    · exact .inl (by simp [TransformArgs.regions])
    · exact .inl (by simp [TransformArgs.regions])
    · exact .inl (by simp [TransformArgs.regions])
    · exact .inr List.mem_cons_self
  · exact hJ hw
  · exact hE.heap p hH hw
  · exact hE.fresh p hms hH hw

/-- **In every memory that `transform` may leave, at any moment, its read-only regions hold the entry's bytes**, for
memory that meets the sink's invariant (every claim keeps it: `SinkAdmissible`). -/
theorem transform_ro_kept (h : TransformPreAt rt S σ T pool wp cell sc a j J H m)
    (hE : TransformEntryAt exe rt S Ss σ T pool wp cell sc a j J H jt ev tb m) {d : DataMem}
    (hd : SameOutside m.dmem d (TransformMem S σ pool wp T sc a j J H m)) (hI : j.Inv d) {p : BitVec 64}
    (hp : InRegions (entryRo a jt) p) : d.get? p = m.dmem.get? p := by
  by_cases hJ : J p
  · exact hE.roJ d p hI hp hJ
  · obtain ⟨t, ht, hin⟩ := hp
    exact hd p (transform_ro_not_written h hE ht hin hJ)

/-! ## `replicate` -/

/-- `ReplicateFnPre`'s read-only regions. -/
abbrev replicateRoL : List (BitVec 64 × Nat) :=
  tlsIndexRegions [addrOf inTaskTlsIndexLabel] ++ vtableRegions (dispatchVtables replicateVtables)

/-- What `replicate` may write from its entry `m`, in all its threads: code that dispatches, the window's words and
`IN_TASK`'s byte, which it sets and clears. -/
def ReplicateMem (S : Nat) (σ : RtState) (pool wp : BitVec 64) (T : Nat) (sc : Scratches) (numNtts held : Nat)
    (m : MachineData) (p : BitVec 64) : Prop :=
  DispatchMem S σ pool wp T sc m p ∨
    InRegions [winRegion (reg m .rdi) numNtts held, (sc.tbs 0 + addrOf inTaskDtpoffLabel, 1)] p

/-- **`replicate` writes no byte of its read-only regions**, in any thread. -/
theorem replicate_ro_not_written {numNtts held msgRows : Nat} {msgW : List K}
    (h : ReplicateFnPre rt S σ T pool wp cell sc numNtts held msgRows msgW m) {t : BitVec 64 × Nat}
    (ht : t ∈ replicateRoL) {p : BitVec 64} (hp : InRange t.1 t.2 p) :
    ¬ ReplicateMem S σ pool wp T sc numNtts held m p := by
  obtain ⟨-, -, hRt, -, -, -, -, -, -, -, -, -, -, hin, hR, hsp, -⟩ := h
  have hsafe := hin.1 t (List.mem_append.mpr (List.mem_append.mp ht).symm)
  have hall : t ∈ replRegions m numNtts held msgW (sc.tbs 0) ++ vtableRegions (dispatchVtables replicateVtables) := by
    unfold replRegions
    rw [List.append_assoc]
    exact List.mem_append_right _ ht
  have hpm : ¬ PoolMem pool wp T m.dmem p := by
    obtain ⟨i, hi, rfl⟩ := Fragment.off_of_inRange (hR.entry (List.mem_append_right _ ht)).1.1 hp
    exact (hsafe.2 i hi).2
  obtain ⟨h1, h2⟩ := hR.not_written (sc := sc) hRt.1 ht hsafe.1 hp hpm fun hs ↦ hsp p hs ⟨t, hall, hp⟩
  rintro (hw | ⟨r, hr, hw⟩)
  · exact h1 hw
  · refine h2 ⟨r, ?_, hw⟩
    unfold replRw
    rcases List.mem_cons.mp hr with rfl | hr
    · exact List.mem_append_left _ List.mem_cons_self
    · exact List.mem_append_right _ hr

/-- **In every memory that `replicate` may leave, at any moment, its read-only regions hold the entry's bytes.** -/
theorem replicate_ro_kept {numNtts held msgRows : Nat} {msgW : List K}
    (h : ReplicateFnPre rt S σ T pool wp cell sc numNtts held msgRows msgW m) {d : DataMem}
    (hd : SameOutside m.dmem d (ReplicateMem S σ pool wp T sc numNtts held m)) {p : BitVec 64}
    (hp : InRegions replicateRoL p) : d.get? p = m.dmem.get? p :=
  let ⟨_, ht, hin⟩ := hp
  hd p (replicate_ro_not_written h ht hin)

/-- **At `replicate`'s return** its read-only regions hold the entry's bytes. -/
theorem replicate_ro_post {numNtts firstRow held msgRows : Nat} {msgW : List K} {m' : MachineData}
    (h : ReplicateFnPre rt S σ T pool wp cell sc numNtts held msgRows msgW m)
    (hq : ReplicateFnPost rt S σ T pool wp cell sc numNtts firstRow held msgRows msgW m m') {p : BitVec 64}
    (hp : InRegions replicateRoL p) : m'.dmem.get? p = m.dmem.get? p := by
  obtain ⟨σ', lines', ⟨-, -, -, hs⟩, -⟩ := hq
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hnw, -⟩ := id h
  have hn : 8 * (held * numNtts) ≤ 2 ^ 64 := by
    unfold NoWrap at hnw
    omega
  refine replicate_ro_kept h (fun q hout ↦ ?_) hp
  rw [hs q fun hw ↦ hout (hw.elim (fun h ↦ .inl h.1) False.elim)]
  unfold writeWin
  have hw : ¬ (q - reg m .rdi).toNat < 8 * (held * numNtts) :=
    fun hw ↦ hout (.inr ⟨_, List.mem_cons_self, hw⟩)
  rw [get?_writeBytes _ _ _ _ _ hn, ite_eq_right hw]

end

#guard_axioms commit_ro_post
#guard_axioms transform_ro_kept
#guard_axioms replicate_ro_post

end ProverAsm.Contract.Commit.ReadOnly
