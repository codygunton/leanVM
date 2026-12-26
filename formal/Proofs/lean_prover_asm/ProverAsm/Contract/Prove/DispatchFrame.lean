module

public import ProverAsm.Contract.Prove.Dispatch
public import ProverAsm.EntryChain
public import ProverAsm.Runtime.FirstDispatch
public import ProverAsm.Runtime.Hole
public import ProverAsm.Runtime.StdStatics
public import ProverX64V3Clmul.Runtime.Join

/-!
# The pool's environment across writes elsewhere

A walk's writes, or a copy's, off the bytes a dispatch reads keep the pool's state (`PoolEnv.State.keep`,
`PoolEnv.Held.keep`), the runtime unchanged, and the bytes a dispatch reads and writes
(`PoolEnv.bytes_congr`, `PoolEnv.writes_congr`).
-/

namespace ProverAsm.Contract.Prove.PoolEnv

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Build.X64

public section

variable [Kraken.Labels] {E : PoolEnv} {d d' : DataMem}

/-- `d'` agrees with `d` on the bytes the environment of `E` reads in `d`. -/
@[expose] def Same (E : PoolEnv) (d d' : DataMem) : Prop :=
  ∀ q, E.Reads d q → d'.get? q = d.get? q

/-- With two threads or more, the workers' array is among the bytes read. -/
theorem Same.array (h : E.Same d d') (hT : 2 ≤ E.T) (q : BitVec 64) (hq : InRange E.wp (workerBytes * E.T) q) :
    d'.get? q = d.get? q :=
  h q (.inl (.inl (.inl (.inl (.inl ⟨hT, .inr (.inl hq)⟩)))))

/-- `TABLES`' 56 bytes and its buffers are among the bytes read. -/
theorem Same.tables (h : E.Same d d') (q : BitVec 64)
    (hq : InRange (addrOf gPowTablesLabel) 56 q ∨ InRegions (gPowBlocks d) q) : d'.get? q = d.get? q :=
  h q (.inl (.inl (.inr (.inr (hq.elim .inl fun hq ↦ .inr (.inl hq))))))

/-- `TABLES`' 56 bytes agree. -/
theorem Same.tables56 (h : E.Same d d') : ProverAsm.Statement.X64.Agree d d' (addrOf gPowTablesLabel) 56 :=
  ProverAsm.Statement.X64.agree_of_mem (rs := [(addrOf gPowTablesLabel, 56)])
    (Q := fun q ↦ InRange (addrOf gPowTablesLabel) 56 q) (fun q hq ↦ h.tables q (.inl hq))
    (fun _ ⟨r, hr, hq⟩ ↦ by
      rw [List.mem_singleton] at hr
      subst hr
      exact hq) (List.mem_singleton_self _)

/-- **The bytes a dispatch writes** are the same in memory that agrees on the bytes it reads. -/
theorem writes_congr (h : E.Same d d') (p : BitVec 64) : E.Writes d' p ↔ E.Writes d p := by
  unfold Writes
  rw [ProverX64V3Clmul.Runtime.poolMem_congr_of h.array p]

/-- **The bytes a dispatch reads or writes** are the same in memory that agrees on the bytes it reads. -/
theorem bytes_congr (h : E.Same d d') (p : BitVec 64) : E.Bytes d' p ↔ E.Bytes d p := by
  unfold Bytes Reads EnvReads ProveStateReads ProveUninitReads PoolReads DispatchReads
  rw [writes_congr h p, ProverX64V3Clmul.Runtime.poolMem_congr_of h.array p,
    ProverAsm.Statement.X64.gPowBlocks_congr h.tables56]

/-- What `ProveState` and `ProveStateUninit` share (`IN_TASK`, `TABLES`, the hole). -/
private theorem shared_keep {σ : RtState} {m m' : MachineData} (h : E.Same m.dmem m'.dmem)
    (hk : Kept m.dmem m'.dmem) (hh : HoleKept m m')
    (hin : ProverAsm.Runtime.WordAt m.dmem (E.tb + addrOf inTaskDtpoffLabel) 1 0) (hg : GPowTablesAt σ m.dmem)
    (hhu : HoleUnmapped m.dmem) :
    ProverAsm.Runtime.WordAt m'.dmem (E.tb + addrOf inTaskDtpoffLabel) 1 0 ∧ GPowTablesAt σ m'.dmem ∧
      HoleUnmapped m'.dmem :=
  ⟨hin.of_agree fun _ hi ↦ h _ (.inl (.inl (.inr (.inl (inRange_add hi))))),
    ProverAsm.Statement.X64.GPowTablesAt.of_agree hg hk h.tables56 fun _ hr ↦
      ProverAsm.Statement.X64.agree_of_mem h.tables (fun _ hq ↦ .inr hq) hr,
    HoleUnmapped.of_kept hhu hh⟩

/-- **`ProveState` across writes elsewhere.** -/
theorem proveState_keep {σ : RtState} {m m' : MachineData}
    (hst : ProveState σ E.T E.pool E.wp E.cell E.tb E.sc m) (h : E.Same m.dmem m'.dmem)
    (hk : Kept m.dmem m'.dmem) (hh : HoleKept m m') (hla : LiveApart σ m'.dmem) :
    ProveState σ E.T E.pool E.wp E.cell E.tb E.sc m' := by
  obtain ⟨htb, hpr, hin, hg, hrs, hap, hhu, hmap⟩ := hst
  obtain ⟨hin', hg', hhu'⟩ := shared_keep h hk hh hin hg hhu
  refine ⟨htb, PoolReady.of_agree hpr ⟨rfl, rfl⟩ hla (fun q _ hq ↦ hk q hq)
    (fun q hq _ ↦ h q (.inl (.inl (.inl hq)))) (fun _ hb ↦ hb) (fun _ hb ↦ hb)
    (fun _ ho ↦ .inl ho), hin', hg', fun r hr ↦ ⟨fun i hi ↦ hk _ ((hrs r hr).1 i hi), fun i hi ↦
      ⟨((hrs r hr).2 i hi).1, fun hp ↦
        ((hrs r hr).2 i hi).2 ((ProverX64V3Clmul.Runtime.poolMem_congr_of h.array _).mp hp)⟩⟩,
    hap, hhu', fun q hq ↦ hk _ (hmap q ?_)⟩
  unfold EnvReads ProveStateReads ProveUninitReads PoolReads DispatchReads at hq ⊢
  rwa [ProverX64V3Clmul.Runtime.poolMem_congr_of h.array q,
    ProverAsm.Statement.X64.gPowBlocks_congr h.tables56] at hq

/-- **A pool not set up across writes elsewhere** (`PoolFresh`): memory that keeps what the setup and a closure run in
place read. -/
theorem poolFresh_keep {σ : RtState} (hf : PoolFresh σ E.cell E.sc d) (h : E.Same d d') (hk : Kept d d') :
    PoolFresh σ E.cell E.sc d' := by
  obtain ⟨hs, hnp, hpm, hpnw, hga, hcell, hcnw, hw, htls, hcg⟩ := hf
  refine ⟨ProverAsm.Runtime.WordAt.of_agree hs fun i hi ↦ h _ (.inl (.inr (.inr (.inl ?_)))),
    ProverX64V3Clmul.Runtime.NoPanic.of_agree hnp fun _ hi ↦
      h _ (.inl (.inr (.inr (.inr (.inl (inRange_add hi)))))),
    fun i hi ↦ hk _ (hpm i hi), hpnw, hga, hcell, hcnw,
    hw.of_agree fun _ hi ↦ h _ (.inl (.inr (.inr (.inr (.inr (.inl (inRange_add hi))))))), fun i hi ↦ ?_, hcg⟩
  rotate_left
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := htls i hi
    exact ⟨h1.of_sameOutside (R := fun q ↦ ¬ InRange (scratchCell (E.sc.tbs i) E.sc.off) scratchCellBytes q)
      hk (fun q hq ↦ h q (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, List.mem_flatMap.mpr
        ⟨i, List.mem_range.mpr hi, List.mem_cons_self⟩, Classical.not_not.mp hq⟩)))))))))
      fun _ hj _ hR ↦ hR (inRange_add hj), h2, h3, h4, h5,
      fun p hp ↦ ⟨hk p (h6 p hp).1, (h6 p hp).2⟩, h7⟩
  rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact inRange_add (by omega)

/-- **`ProveStateUninit` across writes elsewhere.** -/
theorem proveStateUninit_keep {σ : RtState} {T : Nat} {m m' : MachineData}
    (hst : ProveStateUninit σ T E.cell E.tb E.sc m) (h : E.Same m.dmem m'.dmem)
    (hk : Kept m.dmem m'.dmem) (hh : HoleKept m m') : ProveStateUninit σ T E.cell E.tb E.sc m' := by
  obtain ⟨htb, htopo, hfr, hnw, hga, hin, hg, hro, hap, hhu, hmap⟩ := hst
  obtain ⟨hin', hg', hhu'⟩ := shared_keep h hk hh hin hg hhu
  refine ⟨htb, htopo.imp (fun ht ↦ ⟨ProverX64V3Clmul.Runtime.TopologyAt.of_agree ht.1 fun _ hi ↦
      h _ (.inl (.inr (.inl (inRange_add (Nat.lt_of_lt_of_le hi (by decide)))))), ht.2⟩) (fun hf ↦
      ProverAsm.Runtime.WordAt.of_agree hf fun i hi ↦ h _ (.inl (.inr (.inl ?_)))),
    poolFresh_keep hfr h hk, hnw, hga, hin', hg', fun r hr ↦ ⟨fun i hi ↦ hk _ ((hro r hr).1 i hi), (hro r hr).2⟩,
    hap, hhu', fun q hq ↦ hk _ (hmap q ?_)⟩
  · rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact inRange_add (by omega)
  · unfold ProveUninitReads at hq ⊢
    rwa [ProverAsm.Statement.X64.gPowBlocks_congr h.tables56] at hq

/-- **A byte of the runtime's or unmapped is no GOT slot's**, so the pool set up in the run is off them. -/
theorem gotApart_fresh {σ : RtState} (hg : GotSlots σ d) {p : BitVec 64} (h : σ.own p ∨ (d.get? p).isNone) :
    GotApart p 1 := by
  intro l hl i hi hq
  have h0 : (gotAddr l + BitVec.ofNat 64 i - p).toNat = 0 := Nat.lt_one_iff.mp hq
  have e := BitVec.sub_add_cancel (gotAddr l + BitVec.ofNat 64 i) p
  rw [BitVec.eq_of_toNat_eq (x := gotAddr l + BitVec.ofNat 64 i - p) (y := 0#64) h0, BitVec.zero_add] at e
  subst e
  obtain ⟨⟨hm, -⟩, -, hno⟩ := hg.1 l hl
  rcases h with h | h
  · exact hno i hi h
  · have := hm i hi
    rw [Option.isNone_iff_eq_none.mp h] at this
    cases this

/-- **std's statics between two uses, across writes elsewhere.** -/
theorem stdHeld_keep {σ : RtState} (hs : StdHeld σ d) (h : E.Same d d') (hk : Kept d d') : StdHeld σ d' := by
  obtain ⟨hl, ⟨⟨a, ha, ha'⟩, ⟨b, hb, hb'⟩, hv⟩, hr⟩ := hs
  have key : ∀ r ∈ stdHeldRegions, ∀ i < r.2, d'.get? (r.1 + BitVec.ofNat 64 i) = d.get? (r.1 + BitVec.ofNat 64 i) :=
    fun r hr i hi ↦ h _ (.inr (.inl ⟨r, hr, inRange_add hi⟩))
  have k1 := key (addrOf envLockLabel, 12) List.mem_cons_self
  have k2 := key (addrOf hrkAvail, 1) (List.mem_cons_of_mem _ List.mem_cons_self)
  have k3 := key (addrOf hrkInsecure, 1) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have k4 := key (addrOf hrkDevice, 8)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  have k5 : ∀ i < 4, d'.get? (addrOf hrkDevice + BitVec.ofNat 64 i) = d.get? (addrOf hrkDevice + BitVec.ofNat 64 i) :=
    fun i hi ↦ k4 i (Nat.lt_of_lt_of_le hi (show 4 ≤ 8 by decide))
  exact ⟨ProverAsm.Runtime.WordAt.of_agree hl fun i hi ↦ k1 i (Nat.lt_of_lt_of_le hi (show 4 ≤ 12 by decide)),
    ⟨⟨a, ha, ProverAsm.Runtime.WordAt.of_agree ha' k2⟩, ⟨b, hb, ProverAsm.Runtime.WordAt.of_agree hb' k3⟩,
      hv.imp (ProverAsm.Runtime.WordAt.of_agree · k5) (ProverAsm.Runtime.WordAt.of_agree · k5)⟩,
    fun r hr' ↦ ⟨fun i hi ↦ hk _ ((hr r hr').1 i hi), (hr r hr').2⟩⟩

/-- The bytes `ProveStateUninit` reads are the same in memory that agrees on the bytes a dispatch reads. -/
theorem uninitReads_congr (h : E.Same d d') (p : BitVec 64) :
    ProveUninitReads E.cell E.tb E.sc d' p ↔ ProveUninitReads E.cell E.tb E.sc d p := by
  unfold ProveUninitReads
  rw [ProverAsm.Statement.X64.gPowBlocks_congr h.tables56]

omit [Kraken.Labels] in
/-- A byte `k` past a base, as an offset. -/
private theorem add_two (a : BitVec 64) (k i : Nat) :
    a + BitVec.ofNat 64 k + BitVec.ofNat 64 i = a + BitVec.ofNat 64 (k + i) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-- **The loaded image, across writes elsewhere.** -/
theorem setupImage_keep {σ : RtState} (hu : E.up = false) (hs : SetupImage σ d) (h : E.Same d d') (hk : Kept d d') :
    SetupImage σ d' := by
  obtain ⟨hr, hap, hI, hw⟩ := hs
  have ro : ∀ r ∈ imageRo, ∀ i < r.2, d'.get? (r.1 + BitVec.ofNat 64 i) = d.get? (r.1 + BitVec.ofNat 64 i) :=
    fun r hr i hi ↦ h _ (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
      ⟨r, List.mem_append_right _ hr, inRange_add hi⟩))))))))))
  have slots : ∀ r ∈ ProverAsm.Statement.X64.setupSlotRegions, ∀ i < r.2,
      d'.get? (r.1 + BitVec.ofNat 64 i) = d.get? (r.1 + BitVec.ofNat 64 i) :=
    fun r hr i hi ↦ h _ (.inr (.inr (.inl ⟨hu, .inr ⟨r, hr, inRange_add hi⟩⟩)))
  refine ⟨fun r hr' ↦ ⟨fun i hi ↦ hk _ ((hr r hr').1 i hi), (hr r hr').2⟩, hap, fun m' hm' ↦ ?_, fun l hl ↦ ?_⟩
  · subst hm'
    obtain ⟨h1, h2⟩ := hI { m' with dmem := d } rfl
    refine ⟨ProverAsm.Statement.X64.imageData_of_agree h1 fun r hr ↦ ro r ?_,
      ProverAsm.Statement.X64.setupSlots_of_agree h2 slots⟩
    rcases List.mem_append.mp hr with hr | hr
    · exact List.mem_append_left _ (List.mem_append_right _ hr)
    · exact List.mem_append_right _ hr
  · have hmem : (addrOf l, 16) ∈ imageRo := by
      have hl' : l ∈ ProverAsm.Statement.X64.tlsIndexSyms :=
        (by decide : ∀ l ∈ setupTlsIndexes, l ∈ ProverAsm.Statement.X64.tlsIndexSyms) l hl
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr
        ⟨addrOf l, List.mem_map.mpr ⟨l, hl', rfl⟩, rfl⟩))
    refine ProverAsm.Runtime.WordAt.of_agree (hw l hl) fun i hi ↦ ?_
    rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, add_two]
    exact ro _ hmem (8 + i) (show 8 + i < 16 by omega)

/-- The threads' words in memory that agrees on them. -/
theorem threadImage_of_agree (h : ThreadImage d) (hag : ∀ q, ThreadRo q → d'.get? q = d.get? q) :
    ThreadImage d' := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨fun l hl ↦ ProverAsm.Runtime.WordAt.of_agree (h1 l hl) fun i hi ↦
      hag _ (.inl (.inl ⟨l, hl, inRange_add hi⟩)),
    ProverAsm.Runtime.WordAt.of_agree h2 fun i hi ↦ hag _ (.inl (.inr (.inl ?_))),
    ProverAsm.Runtime.WordAt.of_agree h3 fun i hi ↦ hag _ (.inl (.inr (.inr ?_))),
    fun l hl ↦ ProverAsm.Runtime.WordAt.of_agree (h4 l hl) fun i hi ↦ hag _ ?_⟩
  · rw [show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl, add_two]
    exact inRange_add (by omega)
  · rw [show (32#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl, add_two]
    exact inRange_add (by omega)
  · rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, add_two]
    exact .inr ⟨l, hl, inRange_add (by omega)⟩

/-- **What the setups ask of std, across writes elsewhere.** -/
theorem setupReady_keep {σ : RtState} (hu : E.up = false) (hs : SetupReady σ E.cell E.tb E.sc d) (h : E.Same d d')
    (hk : Kept d d') : SetupReady σ E.cell E.tb E.sc d' := by
  obtain ⟨hstd, hr, h1, h2, hm, h3⟩ := hs
  refine ⟨StdUsable.of_agree hstd fun p hp ↦ h p (.inr (.inr (.inl ⟨hu, .inl ?_⟩))), fun r hr' ↦ ?_, h1, h2,
    setupImage_keep hu hm h hk, h3⟩
  · rcases hp with ⟨r, hr', hq⟩ | ⟨r, hr', hq⟩
    · exact ⟨r, List.mem_append_right _ hr', hq⟩
    · exact ⟨r, List.mem_append_left _ hr', hq⟩
  · obtain ⟨a, b, c, e⟩ := hr r hr'
    exact ⟨fun i hi ↦ hk _ (a i hi), b, c, fun p hp ↦ ⟨(e p hp).1,
      fun hq ↦ (e p hp).2.1 ((uninitReads_congr h p).mp hq), (e p hp).2.2⟩⟩

/-- The threads' memory across writes elsewhere. -/
theorem threadsOk_keep {σ : RtState} (ht : E.ThreadsOk σ d) (h : E.Same d d') (hk : Kept d d') : E.ThreadsOk σ d' :=
  ⟨ht.1, fun h2 ↦ ⟨fun q hq ↦ hk q ((ht.2.1 h2).1 q hq), (ht.2.1 h2).2.1,
    threadImage_of_agree (ht.2.1 h2).2.2 fun q hq ↦
      h q (.inr (.inr (.inr (.inr ⟨h2, hq⟩))))⟩, ht.2.2⟩

/-- **The pool's state across writes elsewhere**: memory that keeps the bytes the environment reads and the mapped
bytes, and leaves the hole alone. -/
theorem State.keep {σ : RtState} {m m' : MachineData} (hst : E.State σ m) (h : E.Same m.dmem m'.dmem)
    (hk : Kept m.dmem m'.dmem) (hh : HoleKept m m') (hla : LiveApart σ m'.dmem) : E.State σ m' :=
  ⟨hst.1.imp (fun ⟨hu, hT, hst, ht⟩ ↦ ⟨hu, hT, proveState_keep hst h hk hh hla, threadsOk_keep ht h hk⟩)
    fun ⟨hu, hT, hst, hs⟩ ↦ ⟨hu, hT, proveStateUninit_keep hst h hk hh, setupReady_keep hu hs h hk⟩,
    stdHeld_keep hst.2 h hk⟩

/-- **The pool held across writes elsewhere**, set up or not. -/
theorem Held.keep {σ : RtState} (hst : E.Held σ d) (h : E.Same d d') (hk : Kept d d')
    (hh : ∀ p, InHole p → (d.get? p).isNone → (d'.get? p).isNone) (hla : LiveApart σ d') : E.Held σ d' :=
  ⟨ProverX64V3Clmul.Runtime.TopologyAt.of_agree hst.1 fun _ hi ↦
      h _ (.inl (.inr (.inl (inRange_add (Nat.lt_of_lt_of_le hi (by decide)))))),
    fun m' hm' ↦ by
      subst hm'
      exact State.keep (hst.2 { m' with dmem := d } rfl) h hk hh hla⟩

/-- **The dispatch's bytes off a callee's memory**: a callee whose stack is on the first call's, its objects on the
stack or among the first call's, in memory that keeps the bytes the environment reads. -/
theorem Off.keep {S S' : Nat} {rs rs' : List (BitVec 64 × Nat)} {σ : RtState} {m m' : MachineData}
    (ho : E.Off S rs σ m d) (h : E.Same d d') (hscr : ∀ p, scratchRet m' S' p → scratchRet m S p)
    (hrs : ∀ p, InRegions rs' p → scratchRet m S p ∨ InRegions rs p) : E.Off S' rs' σ m' d' :=
  ⟨fun p hp ↦ by
    obtain ⟨h1, h2, h3⟩ := ho.1 p ((bytes_congr h p).mp hp)
    exact ⟨h1, fun hs ↦ h2 (hscr p hs), fun hr ↦ (hrs p hr).elim h2 h3⟩,
  fun p hp ↦ ho.2 p ((writes_congr h p).mp hp)⟩

end

end ProverAsm.Contract.Prove.PoolEnv
