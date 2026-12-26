module

public import ProverAsm.EntryChain
public import ProverAsm.Heavy

/-!
# The workers' scratches off what a dispatch reads

`StaticsOk` keeps the scratches of a pool's workers off the memory the statics hold (`ScratchesOff`, for the pool's
memory, `TABLES`' buffers and `TABLE`'s blocks) and the other workers' `SCRATCH` cells off the dispatcher's thread-local
cells (`WorkersOffTls`). This file shows what they give and what proves them at a return.

- **Users.** `scratch_off_of_entry`: at the entry no byte of a scratch is one of the pool's memory, the image's (every
  static and vtable), `WORKER_ID`'s or a GOT slot's. `sharedApart_of_entry`: hence, with the threads' memory
  (`WorkersMem`), `SharedApart`, for a call that writes
  the call's objects; `entry_sharedApart` takes only the entry's premise.
- **Producers.** `workersFresh_off` and `workersFresh_offPool`: the pool's setup gives them for the workers it starts.
  `scratch_off_new`: memory that the runtime hands out is off the scratches in place (the pool's own blocks, a table
  built during the call). `scratch_off_of_rtStep`, `scratch_off_of_dispatchRt`: a dispatch keeps them, since a new line
  comes from the runtime's memory, from unmapped memory, from an old line or from a block that the call freed.
-/

namespace ProverAsm.ScratchClause

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.X64
open ProverAsm.Statement.TranscriptTier
open ProverAsm.Statement.Commit.X64 (Scratches SharedApart DispatchRt PoolReadyCore)

public section

/-- `ScratchesOff` of `T` workers' scratches, by worker. -/
theorem scratchesOff_iff {off : Nat} {sc : Scratches} {T : Nat} {H : BitVec 64 → Prop} :
    ScratchesOff off (scratchedOf sc T) H ↔
      ∀ i < T, ∀ p, InScratch (scratchCell (sc.tbs i) off) (sc.lines i) p → ¬ H p := by
  unfold ScratchesOff scratchedOf
  refine ⟨fun h i hi ↦ h (sc.tbs i, sc.lines i) (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩), fun h s hs ↦ ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hs
  exact h i (List.mem_range.mp hi)

/-- A byte of the workers' scratches is one worker's. -/
theorem inScratch_of_regions {sc : Scratches} {T : Nat} {p : BitVec 64}
    (h : ProverAsm.Statement.Commit.X64.InRegions (sc.regions T) p) :
    ∃ i < T, InScratch (scratchCell (sc.tbs i) sc.off) (sc.lines i) p := by
  obtain ⟨r, hr, hp⟩ := h
  obtain ⟨i, hi, hr⟩ := List.mem_flatMap.mp hr
  refine ⟨i, List.mem_range.mp hi, ?_⟩
  rcases List.mem_cons.mp hr with rfl | hr
  · exact .inl hp
  · obtain rfl := List.mem_singleton.mp hr
    exact .inr hp

theorem regions_of_inScratch {sc : Scratches} {T i : Nat} {p : BitVec 64} (hi : i < T)
    (h : InScratch (scratchCell (sc.tbs i) sc.off) (sc.lines i) p) :
    ProverAsm.Statement.Commit.X64.InRegions (sc.regions T) p := by
  rcases h with h | h
  · exact ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_self⟩, h⟩
  · exact ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_of_mem _
      (List.mem_singleton_self _)⟩, h⟩

/-! ## What they give at the entry -/

section
variable [Kraken.Labels]

/-- `WORKER_ID` is off the dispatcher's own `SCRATCH` cell, at the linked addresses (`ImageSectionsApart`). -/
theorem worker_off_scratch0 (hA : ImageSectionsApart) {tb p : BitVec 64}
    (h : InRange (scratchCell tb hostScratchOff) scratchCellBytes p) : ¬ InRange (hostWorkerCell tb) 8 p := by
  have hp : InRange (addrOf scratchDtpoffLabel) scratchCellBytes (p - tb) →
      ¬ InRange (addrOf workerIdDtpoffLabel) 8 (p - tb) :=
    (List.pairwise_cons.mp hA.2.2.2).1 (addrOf workerIdDtpoffLabel, 8) List.mem_cons_self (p - tb)
  unfold scratchCell hostScratchOff at h
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at h
  unfold hostWorkerCell
  unfold InRange at h hp ⊢
  rw [BitVec.sub_sub, BitVec.sub_sub] at hp
  exact hp h

/-- Every byte of the image is mapped, none of the runtime's and no GOT slot's. -/
theorem image_byte {σ : RtState} {d : DataMem} (h : ImageSafe σ d) {q : BitVec 64} (hq : InRegions imageRegions q) :
    (d.get? q).isSome ∧ ¬ σ.own q ∧ GotApart q 1 := by
  obtain ⟨r, hr, hq⟩ := hq
  obtain ⟨h1, -, h3, h4⟩ := h.1 r hr
  have e : r.1 + BitVec.ofNat 64 (q - r.1).toNat = q := ProverAsm.Runtime.eq_add_off
  have h1 := h1 _ hq
  have h4 := (h4 _ hq).1
  rw [e] at h1 h4
  refine ⟨h1, h4, fun l hl i hi hin ↦ h3 l hl i hi ?_⟩
  have e' : gotAddr l + BitVec.ofNat 64 i = q := by
    unfold InRange at hin
    bv_omega
  rw [e']
  exact hq

variable {σ : RtState} {tb buf : BitVec 64} {stackSize unit cap : Nat} {L : ScratchList}
  {M Lv R : BitVec 64 → Prop} {m : MachineData} {S T : Nat} {pool wp : BitVec 64} {sc : Scratches}

/-- **At the entry no byte of a worker's scratch is one that a dispatch reads**: the pool's memory, the image
(`TOPOLOGY`, `POOL`, the panic counter, the vtables), `WORKER_ID` and the GOT slots. `StaticsOk`'s `ScratchesOff`
and `WorkersOffTls` (`hP`, `hW`) are used for the pool's memory and for `WORKER_ID` against the other workers'
cells; the rest is `StaticsOk`'s and `EntryImg`'s. -/
theorem scratch_off_of_entry
    (hE : EntryImg tb (hostWorkerCell tb) hostScratchOff L M Lv stackSize unit R buf cap σ m)
    (ho : sc.off = hostScratchOff) (hr : PoolReadyCore σ T pool wp (hostWorkerCell tb) sc m.dmem)
    (hL : L = scratchedOf sc T) (hM : ∀ p, InRegions (sc.regions T) p → M p)
    (hP : ScratchesOff hostScratchOff L (PoolMem pool wp T m.dmem))
    (hW : WorkersOffTls tb (hostWorkerCell tb) hostScratchOff L) {i : Nat} (hi : i < T) {q : BitVec 64}
    (hq : InScratch (scratchCell (sc.tbs i) sc.off) (sc.lines i) q) :
    ¬ PoolMem pool wp T m.dmem q ∧ ¬ InRegions imageRegions q ∧ ¬ InRange (hostWorkerCell tb) 8 q ∧ GotApart q 1 := by
  obtain ⟨⟨hsafe, -⟩, -, -, hMS, hLv, -, hTL⟩ := hE
  subst hL
  have hmem : ((sc.tbs i, sc.lines i) : BitVec 64 × BitVec 64 × Nat) ∈ scratchedOf sc T :=
    List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩
  have hs := hMS q (hM q (regions_of_inScratch hi hq))
  rw [ho] at hq
  refine ⟨hP _ hmem q hq, hs.2.2, fun hc ↦ ?_, hs.2.1⟩
  have hT : TlsCells tb (hostWorkerCell tb) hostScratchOff q := .inr (.inl hc)
  rcases hq with hq | hq
  · by_cases h : sc.tbs i = tb
    · rw [h] at hq
      exact worker_off_scratch0 hsafe.2 hq hc
    · exact hW _ hmem h q hq hT
  · exact hTL q hT (hLv _ ((hr.2.2.2.1 i hi).2.1 (ProverAsm.Statement.X64.line_pos hq)) q hq)

/-- **`SharedApart` at the entry**, for a call that writes only the call's objects (`hrs`), from `StaticsOk`'s
`ScratchesOff`, `WorkersOffTls` and `WorkersMem` (`hP`, `hW`, `hX`), and the words that the threads' code reads (`hTI`,
`threadImage_of_image`). -/
theorem sharedApart_of_entry
    (hE : EntryImg tb (hostWorkerCell tb) hostScratchOff L M Lv stackSize unit R buf cap σ m)
    (hla : LiveApart σ m.dmem) (hst : StackOk m stackSize) (hS : S ≤ stackSize) (ho : sc.off = hostScratchOff)
    (hr : PoolReadyCore σ T pool wp (hostWorkerCell tb) sc m.dmem) (hL : L = scratchedOf sc T)
    (hM : ∀ p, PoolMem pool wp T m.dmem p ∨ InRegions (sc.regions T) p → M p)
    (hP : ScratchesOff hostScratchOff L (PoolMem pool wp T m.dmem))
    (hW : WorkersOffTls tb (hostWorkerCell tb) hostScratchOff L)
    (hX : WorkersMem σ T sc.tbs tb (hostWorkerCell tb) hostScratchOff M) (hTI : ThreadImage m.dmem)
    {rs : List (BitVec 64 × Nat)}
    (hrs : ∀ p, ProverAsm.Statement.Commit.X64.InRegions rs p → CallObjects m stackSize unit R buf cap p) :
    SharedApart σ S pool wp T (hostWorkerCell tb) sc rs m := by
  have hoff := fun i (hi : i < T) q hq ↦
    scratch_off_of_entry (i := i) (q := q) hE ho hr hL (fun p hp ↦ hM p (.inr hp)) hP hW hi hq
  have hthr := fun q ↦ workerMem_apart (q := q) hE hla hr (fun p hp ↦ hM p (.inr hp)) hX hE.2.1.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨⟨hsafe, hcall, -⟩, hstat, hobj, hMS, -⟩ := hE
  have hMT : ∀ p, TlsCells tb (hostWorkerCell tb) hostScratchOff p → M p := hstat.2.2.2.2.2.2.2.2.2.2.2
  have hstk : ∀ q, scratchRet m S q → CallObjects m stackSize unit R buf cap q := fun q hq ↦
    .inr (.inr (.inr (scratchRet_widen hst hS hq)))
  have himg : ∀ {q n k} {a : BitVec 64}, InRange a n q → (a, k) ∈ imageRegions → n ≤ k → InRegions imageRegions q :=
    fun hq hr hk ↦ ⟨_, hr, Nat.lt_of_lt_of_le hq hk⟩
  have key : ∀ q, PoolMem pool wp T m.dmem q ∨ InRegions imageRegions q ∨ InRange (hostWorkerCell tb) 8 q →
      ¬ scratchRet m S q ∧ ¬ σ.own q ∧ GotApart q 1 ∧
        ¬ ProverAsm.Statement.Commit.X64.InRegions (sc.regions T ++ rs) q := by
    intro q hq
    have hcase : (InRegions imageRegions q ∨ M q) := by
      rcases hq with h | h | h
      · exact .inr (hM q (.inl h))
      · exact .inl h
      · exact .inr (hMT q (.inr (.inl h)))
    have hno : ¬ CallObjects m stackSize unit R buf cap q := fun hc ↦
      hcase.elim (fun h ↦ hcall q h hc) (hobj q hc)
    have hrt : ¬ σ.own q ∧ GotApart q 1 := hcase.elim (fun h ↦ (image_byte hsafe h).2) fun h ↦
      ⟨(hMS q h).1, (hMS q h).2.1⟩
    refine ⟨fun h ↦ hno (hstk q h), hrt.1, hrt.2, fun ⟨r, hr, hqr⟩ ↦ ?_⟩
    rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨i, hi, hs⟩ := inScratch_of_regions ⟨r, hr, hqr⟩
      obtain ⟨h1, h2, h3, -⟩ := hoff i hi q hs
      exact hq.elim h1 fun h ↦ h.elim h2 h3
    · exact hno (hrs q ⟨r, hr, hqr⟩)
  refine ⟨fun q hq h ↦ ?_,
    Nat.le_trans (Nat.add_le_add_left (show topoBytes ≤ 24 by decide) _) (hsafe.1 _ topo_mem).2.1,
    Nat.le_trans (Nat.add_le_add_left (show poolStaticBytes ≤ 16 by decide) _) (hsafe.1 _ pool_mem).2.1,
    fun q hq ↦ hq.elim (fun hq ↦ key q ?_) fun hq ↦ ?_, fun _ q hq ↦ ?_,
    startReady_of_entry hsafe hla hMS hMT hr hX hTI⟩
  · have hs := (hr.2.1 hq.1).statics q hq
    rcases h with h | h | h | h
    · exact hs.1 (.inl h)
    · exact hs.1 (.inr (.inl h))
    · exact hs.1 (.inr (.inr h))
    · exact hs.2 h
  · rcases hq with h | h | h | h | h
    · exact .inl h
    · exact .inr (.inl (himg h topo_mem (by decide)))
    · exact .inr (.inl (himg h pool_mem (by decide)))
    · exact .inr (.inr h)
    · exact .inr (.inl (himg h panic_mem (le_refl _)))
  · obtain ⟨h1, h2, h3, h4, -⟩ := hthr q hq
    refine ⟨fun h ↦ h4 (hstk q h), h1, h2, fun ⟨r, hr, hqr⟩ ↦ ?_⟩
    exact (List.mem_append.mp hr).elim (fun hr ↦ h3 ⟨r, hr, hqr⟩) fun hr ↦ h4 (hrs q ⟨r, hr, hqr⟩)
  · obtain ⟨h1, h2, h3, h4⟩ := key q (.inr (.inl (threadRo_image hq)))
    exact ⟨h1, h2, h3, fun ⟨r, hr, hqr⟩ ↦ h4 ⟨r, List.mem_append_left _ hr, hqr⟩,
      fun r hr hqr ↦ absurd ⟨r, List.mem_append_right _ hr, hqr⟩ h4⟩

/-- **At an entry whose pool is set up, `SharedApart` holds** for every call that writes only the call's objects. -/
theorem entry_sharedApart (hE : EntryImg tb (hostWorkerCell tb) hostScratchOff L M Lv stackSize unit R buf cap σ m)
    (hla : LiveApart σ m.dmem) (hst : StackOk m stackSize) (hS : S ≤ stackSize) (hTI : ThreadImage m.dmem) :
    PoolUninit m.dmem ∨ ∃ T pool wp sc, sc.tbs 0 = tb ∧ sc.off = hostScratchOff ∧ L = scratchedOf sc T ∧
      PoolReadyCore σ T pool wp (hostWorkerCell tb) sc m.dmem ∧
      ∀ rs, (∀ p, ProverAsm.Statement.Commit.X64.InRegions rs p → CallObjects m stackSize unit R buf cap p) →
        SharedApart σ S pool wp T (hostWorkerCell tb) sc rs m :=
  hE.2.1.2.1.imp And.left fun ⟨T, pool, wp, sc, h0, ho, hr, _, hM, hL, hP, hW, hX, _⟩ ↦
    ⟨T, pool, wp, sc, h0, ho, hL, hr, fun _ hrs ↦
      sharedApart_of_entry hE hla hst hS ho hr hL hM hP hW hX hTI hrs⟩

/-! ## `SCRATCH`'s `tls_index` -/

/-- `SCRATCH` lies at the entry's offset: `hostScratchOff` is its label's address as a number. -/
theorem scratchDtpoff_host : ScratchDtpoff hostScratchOff := by
  unfold ScratchDtpoff hostScratchOff
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- A byte of the first `n` bytes of a static of `proverData` is in the statics' section. -/
private theorem static_data {l : Label} {n : Nat}
    (h : ∃ t ∈ proverData, t.1 = l ∧ n ≤ (t.2.map BinaryBridge.RelroItem.size).sum) {q : BitVec 64}
    (hq : InRange (addrOf l) n q) : InRegions (relroRegions proverData) q := by
  obtain ⟨t, ht, rfl, hn⟩ := h
  exact ⟨_, List.mem_map.mpr ⟨t, ht, rfl⟩, Nat.lt_of_lt_of_le hq hn⟩

/-- **`SCRATCH`'s `tls_index` at a call that reaches `SCRATCH` through `__tls_get_addr`** (`ScratchIndexPre`: `rows`'
claims and the opener), from the end statements' premises at any state that keeps them: the image safe (`ImageSafe`),
the loader's offset words and the `tls_index`es off the statics (`LoaderTls`), the statics' memory off the image
(`StaticsMemSafe`) with the pool, the scratches, the dispatcher's thread-locals and the workers' memory in it
(`WorkersMem`). The call's stack and the regions `rs` it writes are off the image: each is the caller's own or a live
block (`image_byte`). `CxaThreadAtexitLinked` is a fact of the link. -/
theorem scratchIndex_of_image {rs : List (BitVec 64 × Nat)} (hI : ImageSafe σ m.dmem) (hL : LoaderTls m)
    (hcx : CxaThreadAtexitLinked) (hMS : StaticsMemSafe σ M)
    (hMT : ∀ p, TlsCells tb (hostWorkerCell tb) hostScratchOff p → M p) (htb : sc.tbs 0 = tb)
    (ho : sc.off = hostScratchOff) (hr : PoolReadyCore σ T pool wp (hostWorkerCell tb) sc m.dmem)
    (hM : ∀ p, PoolMem pool wp T m.dmem p ∨ InRegions (sc.regions T) p → M p)
    (hW : WorkersMem σ T sc.tbs tb (hostWorkerCell tb) hostScratchOff M)
    (hsw : NoWrap (rspOf m - BitVec.ofNat 64 S) (S + 8)) (hstk : ∀ q, scratchRet m S q → ¬ InRegions imageRegions q)
    (hrs : ∀ q, ProverAsm.Statement.Commit.X64.InRegions rs q → ¬ InRegions imageRegions q) :
    ProverAsm.Statement.Commit.X64.ScratchIndexPre S σ T pool wp (hostWorkerCell tb) sc rs m := by
  have hl : scratchTlsIndexLabel ∈ tlsIndexSyms := by decide
  have hmem := tlsIndex_image hl
  have him : ∀ {q}, InRange (addrOf scratchTlsIndexLabel) 16 q → InRegions imageRegions q := fun hq ↦ ⟨_, hmem, hq⟩
  have hnM : ∀ {q}, InRange (addrOf scratchTlsIndexLabel) 16 q → ¬ M q := fun hq h ↦ (hMS _ h).2.2 (him hq)
  -- the index is in no static
  have hnD : ∀ {q}, InRange (addrOf scratchTlsIndexLabel) 16 q → ¬ InRegions (relroRegions proverData) q := fun hq ↦
    hL.2 _ ⟨_, List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨_, hl, rfl⟩, rfl⟩, hq⟩
  have h1 : ∀ {q}, ProverAsm.Statement.Commit.X64.InRegions
      (tlsIndexRegions [addrOf scratchTlsIndexLabel]) q → InRange (addrOf scratchTlsIndexLabel) 16 q :=
    fun ⟨r, hr, hq⟩ ↦ by
      obtain rfl := List.mem_singleton.mp hr
      exact hq
  obtain ⟨hmap, hnw, -, hown⟩ := hI.1 _ hmem
  refine ⟨⟨hmap, hnw, hL.1 _ hl⟩, fun r hr' ↦ ?_, ⟨hnw, ?_⟩, fun p hp hq ↦ hnM (h1 hq) (hM p (.inr hp)),
    fun p hp hq ↦ hrs p hq (him (h1 hp)), fun q hq hq' ↦ ?_, ho ▸ scratchDtpoff_host, hcx⟩
  · obtain rfl := List.mem_singleton.mp hr'
    exact ⟨hmap, fun i hi ↦ ⟨(hown i hi).1, fun hp ↦
      hnM (ProverAsm.Runtime.inRange_add hi) (hM _ (.inl hp))⟩⟩
  · -- a common byte would be the lower end of one of the two
    by_contra hA
    unfold Apart at hA
    push Not at hA
    unfold NoWrap at hnw hsw
    have hS := (rspOf m - BitVec.ofNat 64 S).isLt
    have hx := (addrOf scratchTlsIndexLabel).isLt
    by_cases hle : (addrOf scratchTlsIndexLabel).toNat ≤ (rspOf m - BitVec.ofNat 64 S).toNat
    · refine hstk (rspOf m - BitVec.ofNat 64 S) ?_ (him ?_)
      · unfold scratchRet InRange
        rw [BitVec.sub_self]
        exact Nat.succ_pos _
      · unfold InRange
        rw [BitVec.toNat_sub]
        omega
    · refine hstk (addrOf scratchTlsIndexLabel) ?_ (him ?_)
      · unfold scratchRet InRange
        rw [BitVec.toNat_sub]
        omega
      · unfold InRange
        rw [BitVec.sub_self]
        decide
  · have hi := h1 hq'
    have hP := hr.2.2.2.2.2.2.1
    have hcell : InRange (hostWorkerCell tb) 8 q → M q := fun h ↦ hMT q (.inr (.inl h))
    rcases hq with (h | h | h | h | h) | ⟨i, hiT, ⟨h2, h0, h4, h⟩ | h⟩ | ⟨-, h⟩
    · exact hnM hi (hM q (.inl h))
    · exact hnD hi (static_data (by decide +kernel) h)
    · exact hnD hi (static_data (by decide +kernel) h)
    · exact hnM hi (hcell h)
    · exact hnD hi (static_data (by decide +kernel) h)
    · rw [((hP h2).2.2.2 i h0 hiT).2.2 h4] at h
      exact hnM hi ((hW i h0 hiT).1 q (.inl h))
    · rcases Nat.eq_zero_or_pos i with rfl | h0
      · exact hnM hi (hcell (by unfold hostWorkerCell; rwa [← htb]))
      · exact hnM hi ((hW i h0 hiT).1 q (.inr (.inl h)))
    · rcases lateMem_cases hW (.inl h) with h | ⟨l, hl', h⟩
      · exact hnM hi h
      · exact hnD hi (startStatics_data hl' h)

end

/-! ## What proves them at a return -/

/-- **The workers the setup starts** have their scratches off every byte `H` that was mapped and none of the
runtime's at the setup's call: the dispatcher's thread-local cells and the tables' blocks. -/
theorem workersFresh_off [Kraken.Labels] {S T off : Nat} {σ σ' : RtState} {p wp : BitVec 64} {tbs : Nat → BitVec 64}
    {m m' : MachineData} (h : WorkersFresh S σ σ' p wp T tbs off m m') {H : BitVec 64 → Prop}
    (hH : ∀ q, H q → ¬ σ.own q ∧ (m.dmem.get? q).isSome) {i : Nat} (h0 : 0 < i) (hi : i < T) {q : BitVec 64}
    (hq : InScratch (scratchCell (tbs i) off) scratchEmpty q) : ¬ H q := fun hh ↦ by
  obtain ⟨h1, h2⟩ := hH q hh
  rcases hq with hq | hq
  · rcases ((h i h0 hi).2.1 q hq).1 with h3 | h3
    · exact h1 h3
    · rw [Option.isNone_iff_eq_none.mp h3] at h2
      exact Bool.false_ne_true h2
  · exact Nat.not_lt_zero _ hq

/-- … and off the new pool's memory. -/
theorem workersFresh_offPool [Kraken.Labels] {S T off : Nat} {σ σ' : RtState} {p wp : BitVec 64} {tbs : Nat → BitVec 64}
    {m m' : MachineData} (h : WorkersFresh S σ σ' p wp T tbs off m m') {i : Nat} (h0 : 0 < i) (hi : i < T)
    {q : BitVec 64} (hq : InScratch (scratchCell (tbs i) off) scratchEmpty q) : ¬ PoolMem p wp T m'.dmem q := by
  rcases hq with hq | hq
  · exact ((h i h0 hi).2.1 q hq).2.2.2.1
  · exact absurd hq (Nat.not_lt_zero _)

/-- **Memory the runtime hands out is off the scratches in place**: the new pool's against the dispatcher's scratch, a
table's blocks built during the call against every worker's. -/
theorem scratch_off_new [Kraken.Labels] {σ : RtState} {T off : Nat}
    {tbs : Nat → BitVec 64} {lines : Nat → BitVec 64 × Nat}
    {d : DataMem} (hs : TlsScratch σ T tbs off lines d) (hla : LiveApart σ d) {H : BitVec 64 → Prop}
    (hH : ∀ q, H q → σ.own q ∨ (d.get? q).isNone) {i : Nat} (hi : i < T) {q : BitVec 64}
    (hq : InScratch (scratchCell (tbs i) off) (lines i) q) : ¬ H q := fun hh ↦ by
  obtain ⟨⟨-, -, -, -, -, -, -, hml, hmc, -⟩, hl, -, ho, -⟩ := hs i hi
  have key : ∀ {a : BitVec 64} {n : Nat}, Mapped d a n → InRange a n q → ¬ (d.get? q).isNone := fun hm hin hn ↦ by
    have h1 := hm _ hin
    rw [ProverAsm.Runtime.eq_add_off, Option.isNone_iff_eq_none.mp hn] at h1
    exact Bool.false_ne_true h1
  rcases hq with hq | hq
  · exact (hH q hh).elim (ho q hq).1 (key hmc hq)
  · refine (hH q hh).elim (fun h ↦ ?_) (key hml hq)
    have h1 := hla.1 _ (hl (ProverAsm.Statement.X64.line_pos hq)) _ hq
    rw [ProverAsm.Runtime.eq_add_off] at h1
    exact h1 h

/-- A new line from the memory a dispatch may change (`RtMem`) is off what the old scratches were off, for bytes `H`
that were mapped and none of the runtime's. -/
theorem line_off_of_rtMem {σ : RtState} {T off : Nat} {tbs : Nat → BitVec 64} {lines : Nat → BitVec 64 × Nat}
    {d : DataMem} {H : BitVec 64 → Prop} (hH : ∀ q, H q → ¬ σ.own q ∧ (d.get? q).isSome)
    (h0 : ∀ i < T, ∀ q, InScratch (scratchCell (tbs i) off) (lines i) q → ¬ H q) {q : BitVec 64}
    (hq : RtMem σ T lines d q) : ¬ H q := fun hh ↦ by
  obtain ⟨h1, h2⟩ := hH q hh
  rcases hq with h | h | ⟨i, hi, h⟩
  · exact h1 h
  · rw [Option.isNone_iff_eq_none.mp h] at h2
    exact Bool.false_ne_true h2
  · exact h0 i hi q (.inr h) hh

/-- **The pool's dispatch keeps the scratches off `H`** (`RtStep`, `drain`'s post): the cells do not move, and each new
line comes from `RtMem`. -/
theorem scratch_off_of_rtStep [Kraken.Labels] {rt : Runtime} {σ σ' : RtState} {T off : Nat} {tbs : Nat → BitVec 64}
    {lines lines' : Nat → BitVec 64 × Nat} {m m' : MachineData} (h : RtStep rt T tbs off σ lines σ' lines' m m')
    {H : BitVec 64 → Prop} (hH : ∀ q, H q → ¬ σ.own q ∧ (m.dmem.get? q).isSome)
    (h0 : ∀ i < T, ∀ q, InScratch (scratchCell (tbs i) off) (lines i) q → ¬ H q) :
    ∀ i < T, ∀ q, InScratch (scratchCell (tbs i) off) (lines' i) q → ¬ H q := fun i hi q hq ↦
  hq.elim (fun hq ↦ h0 i hi q (.inl hq)) fun hq ↦ line_off_of_rtMem hH h0 (h.2.2.1 i hi q hq)

/-- **A call that dispatches keeps them off `H`** (`DispatchRt`), if the blocks it frees are off `H`. -/
theorem scratch_off_of_dispatchRt [Kraken.Labels] {rt : Runtime} {σ σ' : RtState} {pool wp cell : BitVec 64} {T : Nat}
    {sc : Scratches} {freed : List (BitVec 64 × Nat)} {lines' : Nat → BitVec 64 × Nat} {m m' : MachineData}
    (h : DispatchRt rt σ σ' pool wp cell T sc freed lines' m m') {H : BitVec 64 → Prop}
    (hH : ∀ q, H q → ¬ σ.own q ∧ (m.dmem.get? q).isSome)
    (hf : ∀ q, ProverAsm.Statement.Commit.X64.InRegions freed q → ¬ H q)
    (h0 : ∀ i < T, ∀ q, InScratch (scratchCell (sc.tbs i) sc.off) (sc.lines i) q → ¬ H q) :
    ∀ i < T, ∀ q, InScratch (scratchCell (sc.tbs i) sc.off) (lines' i) q → ¬ H q := fun i hi q hq ↦
  hq.elim (fun hq ↦ h0 i hi q (.inl hq)) fun hq ↦
    (h.2.2.2.2.1 i hi q hq).elim (fun hq ↦ line_off_of_rtMem hH h0 hq) (hf q)

end

#guard_axioms scratch_off_of_entry
#guard_axioms sharedApart_of_entry
#guard_axioms entry_sharedApart
#guard_axioms workersFresh_off
#guard_axioms workersFresh_offPool
#guard_axioms scratch_off_new
#guard_axioms scratch_off_of_rtStep
#guard_axioms scratch_off_of_dispatchRt
#guard_axioms scratchDtpoff_host
#guard_axioms scratchIndex_of_image

end ProverAsm.ScratchClause
