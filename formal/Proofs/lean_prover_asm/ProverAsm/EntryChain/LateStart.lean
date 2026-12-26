module

public import ProverAsm.EntryChain
public import ProverAsm.Runtime.Late
public import ProverAsm.Heavy

/-!
# A pool thread that starts between two calls

A pool worker may start, or go to sleep, at any time after the pool's setup, so also between a return of one entry
point and the next call. It writes its own memory, the pool's array, three of std's statics and the runtime's memory
(`Late`). `BetweenCalls` allows this and nothing else. The next call's premises still hold:

- `StaticsOk.late`: the statics after such a change, their memory the mapped bytes of what it was;
- `LeftWith.late`: what the return left (`LeftForNext`), after such a change;
- `entryPre_of_left_late`: `entryPre_of_left` with such a change before the caller's own writes.
-/

namespace ProverAsm.Statement.X64

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.TranscriptTier

public section

section Threads

variable [Kraken.Labels]

/-- **What the pool's threads may do between two calls**, from the memory `d` to `d'`: nothing; or, with the pool set up
and two threads or more, a change that `Late` allows. -/
@[expose] def BetweenCalls (rt : Runtime) (cell : BitVec 64) (d d' : DataMem) : Prop :=
  d' = d ∨ (¬ PoolUninit d ∧ ∀ (σ : RtState) (T : Nat) (pool wp : BitVec 64) (sc : Commit.X64.Scratches),
    RtAt rt σ d → Commit.X64.PoolReadyCore σ T pool wp cell sc d →
      2 ≤ T ∧ ∃ σ', Late rt T wp sc.tbs σ d σ' d')

omit [Kraken.Labels] in
theorem mapped_range {d : DataMem} {a q : BitVec 64} {n : Nat} (hm : Mapped d a n) (h : InRange a n q) :
    (d.get? q).isSome := by
  obtain ⟨i, hi, rfl⟩ := range_offset h
  exact hm i hi

/-- The buffers of `TABLES` are live blocks. -/
theorem gPowBlocks_live {σ : RtState} {d : DataMem} (hG : Build.X64.GPowTablesAt σ d) {b : BitVec 64 × Nat}
    (hb : b ∈ Build.X64.gPowBlocks d) : b ∈ σ.live := by
  obtain ⟨-, -, -, -, hst⟩ := hG
  simp only [Build.X64.gPowBlocks] at hb
  split at hb
  · rename_i hbt
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hb
    rcases hst with h3 | ⟨-, hv⟩
    · exact absurd (h3.2.symm.trans hbt) (by decide)
    · obtain ⟨buf, cap, hc, hp, -, -, hlive, -⟩ := hv k (List.mem_range.mp hk)
      have e1 := (ProverAsm.Bus.X64.wordAt_of_usizeAt hp).2
      have e2 := (ProverAsm.Bus.X64.wordAt_of_usizeAt hc).2
      simp only [ProverAsm.Statement.Commit.off] at e1 e2 ⊢
      rw [e1, e2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      exact hlive
  · exact absurd hb List.not_mem_nil

section
variable {rt : Runtime} {σ : RtState} {tb cell : BitVec 64} {off : Nat} {L : ScratchList} {M : BitVec 64 → Prop}
  {d d' : DataMem}

/-- **The statics after a late start**: they hold again, for the runtime's new state, their memory the bytes of `M` that
were mapped. -/
theorem StaticsOk.late (h : StaticsOk σ tb cell off L M d) (hr : RtAt rt σ d) (hI : ImageSafe σ d)
    (hMS : StaticsMemSafe σ M) (hTl : ∀ b ∈ σ.live, ∀ p, InRange b.1 b.2 p → ¬ TlsCells tb cell off p)
    (hTI : ∀ p, Commit.X64.InRegions (tlsIndexRegions (tlsIndexSyms.map addrOf)) p →
      ¬ Commit.X64.InRegions (relroRegions proverData) p)
    (hu : ¬ PoolUninit d)
    (hl : ∀ (T : Nat) (pool wp : BitVec 64) (sc : Commit.X64.Scratches),
      Commit.X64.PoolReadyCore σ T pool wp cell sc d → 2 ≤ T ∧ ∃ σ', Late rt T wp sc.tbs σ d σ' d') :
    ∃ σ', RtAt rt σ' d' ∧ σ'.live = σ.live ∧ (∀ q, σ'.own q → σ.own q ∨ (d.get? q).isNone) ∧ Kept d d' ∧
      (∀ q, InHole q → (d.get? q).isNone → (d'.get? q).isNone) ∧
      StaticsOk σ' tb cell off L (fun p ↦ M p ∧ (d.get? p).isSome) d' := by
  obtain ⟨htopo, hpool, htab, htabM, hdlog, hpanic, hlock, ⟨⟨a, ha, hr1⟩, ⟨b, hb, hr2⟩, hr3⟩, hin, hkm, hkn, htls⟩ := h
  obtain ⟨T, pool, wp, sc, htb, hoff, hpr, hro, hpm, hL, hsP, hsW, hsX, hTO, hmade, hsh⟩ :=
    hpool.resolve_left fun h ↦ hu h.1
  subst hoff hL
  obtain ⟨hT, σ', hl⟩ := hl T pool wp sc hpr
  have hla := hr.2.1
  have hS := hpr.2.2.2.1
  have hP : PoolLive σ pool wp T d := hpr.2.2.2.2.2.2.1 hT
  have hO := late_of_entry hI hla hMS htls hTl htb hpr hsX
  have lmap : ∀ {b : BitVec 64 × Nat} {q : BitVec 64}, b ∈ σ.live → InRange b.1 b.2 q → (d.get? q).isSome :=
    fun hb hq ↦ mapped_range (hla.2.2 _ hb).1 hq
  have hown : ∀ {q}, (d.get? q).isSome → ¬ σ.own q → ¬ σ'.own q := fun hm ho h ↦
    (hl.own _ h).elim ho fun hn ↦ by
      rw [Option.isNone_iff_eq_none.mp hn] at hm
      exact absurd hm Bool.false_ne_true
  have hreads : ∀ q, DispatchReads pool wp T cell d q → ¬ σ.own q := by
    rintro q (h | h | h | h | h)
    · exact (hMS q (hpm q (.inl h))).1
    · exact (image_byte hI ⟨_, topo_mem, Nat.lt_of_lt_of_le h (show topoBytes ≤ 24 by decide)⟩).2.1
    · exact (image_byte hI ⟨_, pool_mem, Nat.lt_of_lt_of_le h (show poolStaticBytes ≤ 16 by decide)⟩).2.1
    · exact (hMS q (htls q (.inr (.inl h)))).1
    · exact (image_byte hI ⟨_, panic_mem, h⟩).2.1
  have C : LateCtx rt T pool wp cell _ sc.tbs σ σ' d d' := ⟨hT, hr, hpr.2.1 hT, hP, hO.1 hT, hreads, hl⟩
  -- what the pool's threads may write: a live block, a thread's word, or a static of the threads'
  have hfree : ∀ {q}, LateFree σ wp T sc.tbs q → PoolBytes σ pool wp T d q ∨
      (∃ i, 0 < i ∧ i < T ∧ ThreadWord sc.tbs i q) ∨ ∃ l ∈ startStatics, InRange (addrOf l.1) l.2 q := by
    rintro q (((⟨i, h0, hi, hq | hq⟩ | hq) | ⟨i, h0, hi, hq⟩) | ⟨i, -, hi, hq⟩)
    · exact .inl (.inr ⟨i, h0, hi, hq⟩)
    · exact .inr (.inl ⟨i, h0, hi, .inr ⟨h0, hq⟩⟩)
    · exact .inr (.inr hq)
    · exact .inr (.inl ⟨i, h0, hi, .inl hq⟩)
    · exact .inl (.inl ⟨hT, .inr (.inl (C.arrIn hi hq))⟩)
  have hbytesM : ∀ {q}, PoolBytes σ pool wp T d q → M q := fun hq ↦
    hq.elim (fun h ↦ hpm _ (.inl h)) fun ⟨i, h0, hi, h⟩ ↦ (hsX i h0 hi).1 _ (.inl h)
  have hfreeM : ∀ {q}, LateFree σ wp T sc.tbs q → M q ∨ ∃ l ∈ startStatics, InRange (addrOf l.1) l.2 q := fun hq ↦
    (hfree hq).elim (fun h ↦ .inl (hbytesM h)) fun h ↦
      h.imp_left fun ⟨i, h0, hi, hw⟩ ↦ (hsX i h0 hi).1 _ (.inr hw)
  -- a static that is none of the threads' keeps its bytes
  have hstat : ∀ {l : Label} {n : Nat},
      (∃ t ∈ proverData, t.1 = l ∧ (t.2.map BinaryBridge.RelroItem.size).sum = n) → (∀ s ∈ startStatics, s.1 ≠ l) →
      Agree d d' (addrOf l) n := fun {l n} hl' hne i hi ↦ by
    have hq := ProverAsm.Runtime.inRange_add (a := addrOf l) hi
    have him : Commit.X64.InRegions imageRegions (addrOf l + BitVec.ofNat 64 i) := ⟨_, static_mem_image hl', hq⟩
    refine hl.eq (image_byte hI him).1 (image_byte hI him).2.1 fun hf ↦ ?_
    rcases hfreeM hf with hm | ⟨s, hs, hqs⟩
    · exact (hMS _ hm).2.2 him
    · have key : ∀ s ∈ startStatics,
          ∃ t ∈ proverData, t.1 = s.1 ∧ (t.2.map BinaryBridge.RelroItem.size).sum = s.2 := by decide +kernel
      have ha := statics_apart hI.2 (key s hs) hl' (hne s hs)
      have r1 := range_nat (hI.1 _ (startStatics_image hs)).2.1 hqs
      have r2 := range_nat (hI.1 _ (static_mem_image hl')).2.1 hq
      unfold Apart at ha
      dsimp only at r1 r2
      omega
  have hfresh : ∀ {l : Label}, Fresh d l → (∀ s ∈ startStatics, s.1 ≠ l) → Fresh d' l := fun {l} hf hne t ht e ↦ by
    subst e
    exact (hf t ht rfl).of_agree (hstat ⟨t, ht, rfl, rfl⟩ hne)
  -- a live block that is none of the pool's keeps its bytes
  have hblk : ∀ {b : BitVec 64 × Nat}, b ∈ σ.live → (∀ q, InRange b.1 b.2 q → ¬ PoolBytes σ pool wp T d q) →
      Agree d d' b.1 b.2 := fun {b} hb hno i hi ↦ by
    have hq := ProverAsm.Runtime.inRange_add (a := b.1) hi
    refine hl.eq (lmap hb hq) (hla.1 b hb i hi) fun hf ↦ ?_
    rcases hfree hf with hp | ⟨j, h0, hj, hw⟩ | ⟨s, hs, hqs⟩
    · exact hno _ hq hp
    · exact (hS j hj).2.2.2.2.2.2 _ (.inr hw) b hb hq
    · exact (image_byte hI ⟨_, startStatics_image hs, hqs⟩).2.2.2 b hb hq
  -- the dispatcher's thread-local cells keep their bytes
  have hcells : ∀ {q}, TlsCells tb cell sc.off q → (d.get? q).isSome → d'.get? q = d.get? q := fun {q} hq hm ↦ by
    refine hl.eq hm (hMS q (htls q hq)).1 fun hf ↦ ?_
    rcases hfree hf with hp | ⟨j, h0, hj, hw⟩ | ⟨s, hs, hqs⟩
    · obtain ⟨b, hb, hqb⟩ := poolBytes_live (fun _ ↦ hP) hp
      exact hTl b hb q hqb hq
    · exact (hsX j h0 hj).2.1 q hw hq
    · exact (hMS q (htls q hq)).2.2 ⟨_, startStatics_image hs, hqs⟩
  have hgp : Agree d d' (addrOf Build.X64.gPowTablesLabel) 56 := hstat (by decide +kernel) (by decide)
  have hdt : Agree d d' (addrOf Build.X64.dlogTableLabel) 664 := hstat (by decide +kernel) (by decide)
  have hgb := gPowBlocks_congr hgp
  have hgagree : ∀ r ∈ Build.X64.gPowBlocks d, Agree d d' r.1 r.2 := fun r hr ↦
    hblk (gPowBlocks_live htab hr) fun q hq hp ↦ (hTO q hp).1 ⟨r, hr, hq⟩
  have hbuilt : ∀ {h}, DlogBuilt σ d h → DlogBuilt σ' d' h := fun {h} hD ↦ by
    obtain ⟨h1, h2, h3, h4, h5⟩ := hD.of_agree hl.kept hdt fun r hr ↦
      hblk (hD.2.2.2.1 r hr).1 fun q hq hp ↦ (hTO q hp).2 h hD ⟨r, hr, hq⟩
    exact ⟨h1, h2, h3, fun b hb ↦ ⟨by rw [hl.live]; exact (h4 b hb).1, (h4 b hb).2⟩, h5⟩
  have hdl : ∀ h', DlogBuilt σ' d' h' → DlogBuilt σ d h' := fun h' H ↦ by
    rcases hdlog with hf | ⟨h, hD, -⟩
    · exact absurd H (dlog_not_built (hfresh hf (by decide)))
    · rw [H.unique (hbuilt hD)]
      exact hD
  -- the pool's memory grows by the threads' records only
  have grow : ∀ q, PoolMem pool wp T d' q → PoolBytes σ pool wp T d q := by
    rintro q ⟨-, hq | hq | ⟨i, hi, hw, hq⟩⟩
    · exact .inl ⟨hT, .inl hq⟩
    · exact .inl ⟨hT, .inr (.inl hq)⟩
    · replace hq : InRange (threadOf d' wp i + BitVec.ofNat 64 threadParker) 4 q := hq
      rcases C.st i hi hw with ⟨s1, s2⟩ | ⟨s1, s2⟩
      · rw [s2] at hq
        exact .inl ⟨hT, .inr (.inr ⟨i, hi, s1, hq⟩)⟩
      · rw [s2] at hq
        exact .inr ⟨i, s1, hi, by unfold InRange threadParker threadBytes at *; bv_omega⟩
  have hbytes : ∀ {q}, PoolBytes σ pool wp T d q → M q ∧ (d.get? q).isSome := fun hq ↦ by
    obtain ⟨b, hb, hqb⟩ := poolBytes_live (fun _ ↦ hP) hq
    exact ⟨hbytesM hq, lmap hb hqb⟩
  have hregm : ∀ q, Commit.X64.InRegions (sc.regions T) q → (d.get? q).isSome := by
    rintro q ⟨r, hr, hq⟩
    obtain ⟨i, hi, hr⟩ := List.mem_flatMap.mp hr
    have hi := List.mem_range.mp hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact mapped_range (hS i hi).1.2.2.2.2.2.2.2.2.1 hq
    · exact lmap ((hS i hi).2.1 (line_pos hq)) hq
  have hcellR : ∀ {i : Nat} {q : BitVec 64}, i < T → InRange (scratchCell (sc.tbs i) sc.off) scratchCellBytes q →
      Commit.X64.InRegions (sc.regions T) q := fun hi hq ↦
    ⟨_, List.mem_flatMap.mpr ⟨_, List.mem_range.mpr hi, List.mem_cons_self⟩, hq⟩
  -- the pool after the late start
  have hready : Commit.X64.PoolReady σ T pool wp cell sc d := ⟨hpr, hMS.cellsGot (fun p hp ↦ hpm p (.inr hp))
    (threadWord_mem hpr.2.2.2.2.1 htls hsX), hO.1, fun h2 ↦ ⟨hO.2 h2, hmade, fun q hq ↦
      threadRo_off_writes hI hMS hsX hTI (fun p hp ↦ hpm p (.inl hp)) hq⟩⟩
  have hcore := (ProverAsm.Runtime.PoolReady.late hT hr hready hreads (fun q hf i hi hq ↦ by
    rcases hfree hf with hp | ⟨j, h0, hj, hw⟩ | ⟨s, hs, hqs⟩
    · obtain ⟨b, hb, hqb⟩ := poolBytes_live (fun _ ↦ hP) hp
      exact (hS i hi).2.2.2.2.2.2 q (.inl hq) b hb hqb
    · exact ((hS j hj).2.2.2.2.2.1 q hw).2.2 i hi hq
    · exact (hMS q (hpm q (.inr (hcellR hi hq)))).2.2 ⟨_, startStatics_image hs, hqs⟩) hl).1
  have h0T : 0 < T := by omega
  have htlsm : ∀ p, TlsCells tb cell sc.off p → (d.get? p).isSome := by
    rintro p (h | h | h | h | h)
    · rw [← htb] at h
      exact hregm p (hcellR h0T h)
    · exact mapped_range hpr.2.2.1.1 h
    · exact mapped_range hin.1 h
    · exact mapped_range hkm h
    · exact mapped_range hsh h
  have hgt := ProverAsm.Statement.X64.GPowTablesAt.of_agree htab hl.kept hgp hgagree
  refine ⟨σ', hl.rt, hl.live, hl.own, hl.kept, hl.hole, ?_, .inr ⟨T, pool, wp, sc, htb, rfl, hcore, ?_, ?_, rfl, ?_,
    hsW, ?_, ?_, ?_, fun i hi ↦ hl.kept _ (hsh i hi)⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_,
    wordAt_of_agree hpanic (hstat (by decide +kernel) (by decide)),
    wordAt_of_agree hlock ((hstat (n := 12) (by decide +kernel) (by decide)).mono (by decide)),
    ⟨⟨a, ha, wordAt_of_agree hr1 (hstat (by decide +kernel) (by decide))⟩,
      ⟨b, hb, wordAt_of_agree hr2 (hstat (by decide +kernel) (by decide))⟩, ?_⟩,
    wordAt_of_agree hin fun i hi ↦ hcells (.inr (.inr (.inl (ProverAsm.Runtime.inRange_add hi)))) (hin.1 i hi),
    fun i hi ↦ hl.kept _ (hkm i hi), hkn, fun p hp ↦ ⟨htls p hp, htlsm p hp⟩⟩
  · have ht : Agree d d' (addrOf topologyLabel) 24 := hstat (by decide +kernel) (by decide)
    exact htopo.imp (fun h ↦ hfresh h (by decide)) fun ⟨T', hT', h⟩ ↦
      ⟨T', hT', ProverX64V3Clmul.Runtime.TopologyAt.of_agree h (ht.mono (by decide))⟩
  · intro r hr
    refine ⟨fun i hi ↦ hl.kept _ ((hro r hr).1 i hi), fun i hi ↦ ?_⟩
    have him := image_byte hI ⟨r, hr, ProverAsm.Runtime.inRange_add hi⟩
    refine ⟨hown him.1 him.2.1, fun hp ↦ ?_⟩
    obtain ⟨b, hb, hqb⟩ := poolBytes_live (fun _ ↦ hP) (grow _ hp)
    exact him.2.2.2 b hb hqb
  · exact fun p hp ↦ hp.elim (fun h ↦ hbytes (grow p h)) fun h ↦ ⟨hpm p (.inr h), hregm p h⟩
  · intro s hs p hsc hp
    rcases grow p hp with hp | ⟨i, h0, hi, hp⟩
    · exact hsP s hs p hsc hp
    · refine record_off_regions hla hS (hP.2.2.2 i h0 hi).1 hp ?_
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hs
      rcases hsc with hc | hc
      · exact ⟨_, List.mem_flatMap.mpr ⟨j, hj, List.mem_cons_self⟩, hc⟩
      · exact ⟨_, List.mem_flatMap.mpr ⟨j, hj, List.mem_cons_of_mem _ List.mem_cons_self⟩, hc⟩
  · exact hsX.keep hl.threads fun i h0 hi p hp ↦ ⟨(hsX i h0 hi).1 p hp, hp.elim
      (fun h ↦ lmap (hP.2.2.2 i h0 hi).1 h) fun h ↦ ((hS i hi).2.2.2.2.2.1 p h).1⟩
  · intro p hp
    have hp : PoolBytes σ pool wp T d p := hp.elim (grow p) fun ⟨i, h0, hi, h⟩ ↦
      .inr ⟨i, h0, hi, by rw [← congrFun hl.threads.2 i]; exact h⟩
    exact ⟨by rw [hgb]; exact (hTO p hp).1, fun h' H ↦ (hTO p hp).2 h' (hdl h' H)⟩
  · intro i h0 hi
    rw [congrFun hl.threads.1 i]
    exact hmade i h0 hi
  · exact fun i hi ↦ hown (htab.2.1 i hi) (htab.1 i hi)
  · have h2 := hgt.2
    rw [← hl.live] at h2
    exact h2
  · rw [hgb]
    exact fun p ⟨r, hr, hq⟩ ↦ ⟨htabM.1 p ⟨r, hr, hq⟩, lmap (gPowBlocks_live htab hr) hq⟩
  · rw [hgb]
    exact htabM.2
  · exact hdlog.imp (fun h ↦ hfresh h (by decide)) fun ⟨h, hD, hDM, hDs⟩ ↦
      ⟨h, hbuilt hD, fun p ⟨r, hr, hq⟩ ↦ ⟨hDM p ⟨r, hr, hq⟩, lmap (hD.2.2.2.1 r hr).1 hq⟩, hDs⟩
  · have hD : Agree d d' (addrOf hrkDevice) 4 := (hstat (n := 8) (by decide +kernel) (by decide)).mono (by decide)
    exact hr3.imp (fun h ↦ wordAt_of_agree h hD) fun h ↦ wordAt_of_agree h hD

/-- **What a return left for the next call, after a late start**: the memory at the entry `m0` stayed mapped (`hk0`, any
return's), and the pool's threads did what `BetweenCalls` allows. -/
theorem LeftWith.late {own Lv X : BitVec 64 → Prop} {m0 : MachineData}
    (h : LeftWith rt tb cell off own M Lv X m0 d) (hk0 : Kept m0.dmem d) (hb : BetweenCalls rt cell d d')
    (hTI : ∀ p, Commit.X64.InRegions (tlsIndexRegions (tlsIndexSyms.map addrOf)) p →
      ¬ Commit.X64.InRegions (relroRegions proverData) p) :
    LeftWith rt tb cell off own M Lv X m0 d' := by
  rcases hb with rfl | ⟨hu, hb⟩
  · exact h
  obtain ⟨σ, L', M', hrt, hsafe, hstat, hMsafe, hown, hM, hlive, htlsl, hgap⟩ := h
  obtain ⟨σ', hrt', hlv, hown', hk, hhole, hstat'⟩ :=
    hstat.late hrt hsafe hMsafe htlsl hTI hu fun T pool wp sc ↦ hb σ T pool wp sc hrt
  have hno : ∀ {q}, (d.get? q).isSome → ¬ σ.own q → ¬ σ'.own q := fun hm ho h ↦
    (hown' _ h).elim ho fun hn ↦ by
      rw [Option.isNone_iff_eq_none.mp hn] at hm
      exact absurd hm Bool.false_ne_true
  refine ⟨σ', L', _, hrt', ⟨fun r hr ↦ ?_, hsafe.2⟩, hstat', fun p hp ↦ ⟨hno hp.2 (hMsafe p hp.1).1,
    (hMsafe p hp.1).2⟩, fun p hp ↦ ?_, fun p hp ↦ hM p hp.1, by rw [hlv]; exact hlive, by rw [hlv]; exact htlsl,
    fun p hp ↦ hhole p hp (hgap p hp)⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hsafe.1 r hr
    exact ⟨fun i hi ↦ hk _ (h1 i hi), h2, h3, fun i hi ↦ ⟨hno (h1 i hi) (h4 i hi).1, by rw [hlv]; exact (h4 i hi).2⟩⟩
  · rcases hown' p hp with h | h
    · exact hown p h
    · refine .inr (.inl (Option.isNone_iff_eq_none.mpr (Option.eq_none_iff_forall_ne_some.mpr fun v hv ↦ ?_)))
      have hm := hk0 p (by rw [hv]; rfl)
      rw [Option.isNone_iff_eq_none.mp h] at hm
      exact Bool.false_ne_true hm

end

end Threads

/-- **`entryPre_of_left` with a pool thread that starts between the calls**: from the return's memory `d` the pool's
threads made `d'` (`BetweenCalls`), and then the caller wrote its own memory only (`hk`, `hag`). The released bytes are
those of the return's memory. -/
theorem entryPre_of_left_late [Host] {S Sw stackSize unit : Nat} {rt : Runtime} {tb cell : BitVec 64}
    {off : Nat} {L : ScratchList} {own M Lv : BitVec 64 → Prop} {m0 : MachineData} {d d' : DataMem}
    (hc : RuntimeContracts rt S Sw tb cell off) (hl : LeftForNext rt tb cell off L own M Lv m0 d)
    {x : Input} {R : BitVec 64 → Prop} {buf : BitVec 64} {cap : Nat} {m : MachineData} {retAddr : Int64}
    (hk0 : Kept m0.dmem d) (hb : BetweenCalls rt cell d d')
    (hTI : ∀ p, Commit.X64.InRegions (tlsIndexRegions (tlsIndexSyms.map addrOf)) p →
      ¬ Commit.X64.InRegions (relroRegions proverData) p)
    (hk : Kept d' m.dmem) (hag : ∀ p, Held own M Lv m0 p → m.dmem.get? p = d'.get? p)
    (hobj : ∀ p, CallObjects m stackSize unit R buf cap p → ¬ Held own M Lv m0 p) (hS : S ≤ stackSize)
    (hin : InputAt R m.dmem (reg m .rdi) x) (hout : OutputAt m.dmem (reg m .rsi) buf cap unit)
    (hst : StackOk m stackSize) (halign : (rspOf m).toNat % 16 = 8) (hdf : m.df = false)
    (hret : BytesAt m.dmem (rspOf m)
      (LeanVM.Protocol.KeccakHash.wordBytes (UInt64.ofBitVec retAddr.toBitVec)))
    (hR : ∀ p, R p → ¬ InRange (reg m .rsi) 32 p ∧ ¬ InRange buf (unit * cap) p ∧
      ¬ InRange (rspOf m - BitVec.ofNat 64 stackSize) (stackSize + 8) p)
    (hO : ∀ p, InRange (reg m .rsi) 32 p → ¬ InRange buf (unit * cap) p ∧
      ¬ InRange (rspOf m - BitVec.ofNat 64 stackSize) (stackSize + 8) p)
    (hB : ∀ p, InRange buf (unit * cap) p → ¬ InRange (rspOf m - BitVec.ofNat 64 stackSize) (stackSize + 8) p) :
    ∃ own' L' M' Lv', EntryPre S Sw stackSize unit rt tb cell off
        (EntryImg tb cell off L' M' Lv' stackSize unit R buf cap) x R own' buf cap m retAddr ∧
      (∀ p, own' p → own p ∨ (m0.dmem.get? p).isNone ∨ (M p ∧ ReleasedLine off L d p)) ∧
      (∀ p, M' p → M p ∨ own p ∨ (m0.dmem.get? p).isNone) ∧
      ∀ p, Lv' p → Lv p ∨ own p ∨ (m0.dmem.get? p).isNone :=
  entryPre_of_leftWith hc (hl.leftWith.late hk0 hb hTI) hk hag hobj hS hin hout hst halign hdf hret hR hO hB

end

end ProverAsm.Statement.X64

#guard_axioms ProverAsm.Statement.X64.StaticsOk.late
#guard_axioms ProverAsm.Statement.X64.LeftWith.late
#guard_axioms ProverAsm.Statement.X64.entryPre_of_left_late
