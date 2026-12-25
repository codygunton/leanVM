module

public import Bridge.ProverAsm.StatementX64.Image
public import ProverAsm.Runtime.DispatchRt
public import ProverAsm.Bus.X64.Kit
public import ProverAsm.Runtime.Ranges
public import ProverAsm.Runtime.StdStatics

/-!
# Two calls of the entries in a row

The end statements (`ProverAsm.Statement.X64.ProveCorrectOn`, `ExecuteCorrectOn`) take the runtime's
state, the image and the program's statics at the call (`RuntimeOk`, `EntryImg`), and give at a return
what the next call needs of them (`LeftForNext`). `entryPre_of_left` is the chain: from a return's
`LeftForNext` and the runtime's contracts, a next call whose state keeps what the runtime, the statics,
the image and the GOT hold (`Held`), and whose objects are none of those bytes, meets the entries'
premise `EntryPre` with its image premise `EntryImg`, for a runtime and statics' memory that again grow
only from what the runtime held or was unmapped at the first call.

The restriction: the next call's objects (its input's areas, output, buffer and stack) are memory the
caller held at the first call's entry (`Held`'s complement). A caller that allocates new objects between
the two calls, from memory the runtime owned, is not covered: that needs the caller's own code between the
calls to follow the runtime's contracts.
-/

namespace ProverAsm.Statement.X64

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Hints

public section

/-! ## Bytes that agree -/

/-- The `n` bytes from `a` are the same in `d'` as in `d`. -/
def Agree (d d' : DataMem) (a : BitVec 64) (n : Nat) : Prop :=
  ∀ i < n, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)

theorem Agree.mono {d d' : DataMem} {a : BitVec 64} {n w : Nat} (h : Agree d d' a n) (hw : w ≤ n) :
    Agree d d' a w := fun i hi ↦ h i (by omega)

theorem Agree.sub {d d' : DataMem} {a : BitVec 64} {n : Nat} (h : Agree d d' a n) {k w : Nat}
    (hk : k + w ≤ n) : Agree d d' (a + BitVec.ofNat 64 k) w := fun i hi ↦ by
  have := h (k + i) (by omega)
  rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this

/-- A region of a list whose bytes all agree agrees. -/
theorem agree_of_mem {d d' : DataMem} {Q : BitVec 64 → Prop}
    (hag : ∀ p, Q p → d'.get? p = d.get? p) {rs : List (BitVec 64 × Nat)}
    (hQ : ∀ p, InRegions rs p → Q p) {r : BitVec 64 × Nat} (hr : r ∈ rs) : Agree d d' r.1 r.2 :=
  fun _ hi ↦ hag _ (hQ _ ⟨r, hr, ProverAsm.Runtime.inRange_add hi⟩)

theorem BytesAt.of_agree' {d d' : DataMem} {a : BitVec 64} {bs : List UInt8} (h : BytesAt d a bs)
    (hag : Agree d d' a bs.length) : BytesAt d' a bs := fun i hi ↦ (hag i hi).trans (h i hi)

theorem wordAt_of_agree {d d' : DataMem} {a : BitVec 64} {n v : Nat} (h : ProverAsm.Runtime.WordAt d a n v)
    (hag : Agree d d' a n) : ProverAsm.Runtime.WordAt d' a n v :=
  ProverAsm.Runtime.WordAt.of_agree h hag

theorem wordBytes_length' (w : UInt64) : (LeanVM.Protocol.KeccakHash.wordBytes w).length = 8 := by
  simp [LeanVM.Protocol.KeccakHash.wordBytes]

theorem usizeAt_of_agree {d d' : DataMem} {a : BitVec 64} {n : Nat}
    (h : ProverAsm.Statement.Commit.UsizeAt d a n) (hag : Agree d d' a 8) :
    ProverAsm.Statement.Commit.UsizeAt d' a n :=
  ⟨h.1, BytesAt.of_agree' h.2 (hag.mono (by rw [wordBytes_length']))⟩

theorem ks_length' (xs : List LeanVM.Parameters.K) :
    (xs.flatMap LeanVM.Parameters.K.toBytes).length = 8 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons, List.length_append, ih, List.length_cons]
    simp only [LeanVM.Parameters.K.toBytes, LeanVM.Protocol.KeccakHash.wordBytes, List.length_map,
      List.length_range]
    omega

/-! ## The image's regions -/

section Labels

variable [Kraken.Labels]

omit [Kraken.Labels] in
theorem sum_take_add_le {α : Type} (f : α → Nat) :
    ∀ (l : List α) (k : Nat) (hk : k < l.length), ((l.take k).map f).sum + f l[k] ≤ (l.map f).sum
  | [], _, hk => absurd hk (by simp)
  | _ :: _, 0, _ => by simp
  | a :: l, k + 1, hk => by
    have := sum_take_add_le f l k (by simp at hk; omega)
    simp only [List.take_succ_cons, List.map_cons, List.sum_cons, List.getElem_cons_succ]
    omega

/-- A relocated table survives a change of memory that keeps its bytes. -/
theorem RelroAt.of_agree {d d' : DataMem} {t : Label × List BinaryBridge.RelroItem} (h : RelroAt d t)
    (hag : Agree d d' (Kraken.label! t.1).toBitVec (t.2.map BinaryBridge.RelroItem.size).sum) :
    RelroAt d' t := by
  simp only [RelroAt] at h ⊢
  intro k hk
  have hs := hag.sub (sum_take_add_le BinaryBridge.RelroItem.size t.2 k hk)
  have hk' := h k hk
  revert hs hk'
  generalize t.2[k] = it
  cases it with
  | bytes bs => exact fun hs hb ↦ BytesAt.of_agree' hb hs
  | sym l => exact fun hs hw ↦ wordAt_of_agree hw hs
  | rel32 l => exact fun hs hw ↦ wordAt_of_agree hw hs

/-- A static's region is one of the image's. -/
theorem data_mem_image {t : Label × List BinaryBridge.RelroItem} (ht : t ∈ proverData) :
    ((Kraken.label! t.1).toBitVec, (t.2.map BinaryBridge.RelroItem.size).sum) ∈ imageRegions :=
  List.mem_append_right _ (List.mem_map_of_mem (f := fun t ↦
    ((Kraken.label! t.1).toBitVec, (t.2.map BinaryBridge.RelroItem.size).sum)) ht)

theorem static_mem_image {l : Label} {n : Nat}
    (h : ∃ t ∈ proverData, t.1 = l ∧ (t.2.map BinaryBridge.RelroItem.size).sum = n) :
    (addrOf l, n) ∈ imageRegions := by
  obtain ⟨t, ht, rfl, rfl⟩ := h
  exact data_mem_image ht

theorem topo_mem : (addrOf topologyLabel, 24) ∈ imageRegions :=
  static_mem_image (by decide +kernel)

theorem pool_mem : (addrOf poolLabel, 16) ∈ imageRegions :=
  static_mem_image (by decide +kernel)

theorem panic_mem : (addrOf globalPanicCountLabel, 8) ∈ imageRegions :=
  static_mem_image (by decide +kernel)

theorem tables_mem : (addrOf Build.X64.gPowTablesLabel, 56) ∈ imageRegions :=
  static_mem_image (by decide +kernel)

theorem dlog_mem : (addrOf Build.X64.dlogTableLabel, 664) ∈ imageRegions :=
  static_mem_image (by decide +kernel)

theorem spawnMin_mem : (addrOf spawnMinLabel, 8) ∈ imageRegions :=
  static_mem_image (by decide +kernel)

theorem threadIdCounter_mem : (addrOf threadIdCounterLabel, 8) ∈ imageRegions :=
  static_mem_image (by decide +kernel)

theorem minStackDlsym_mem : (addrOf minStackDlsymLabel, 8) ∈ imageRegions :=
  static_mem_image (by decide +kernel)

theorem envLock_mem : (addrOf envLockLabel, 12) ∈ imageRegions :=
  static_mem_image (by decide +kernel)

theorem statxState_mem : (addrOf statxStateLabel, 1) ∈ imageRegions :=
  static_mem_image (by decide +kernel)

theorem dtorsKey_mem : (addrOf dtorsKeyLabel, 16) ∈ imageRegions :=
  static_mem_image (by decide +kernel)

theorem hrkAvail_mem : (addrOf hrkAvail, 1) ∈ imageRegions :=
  static_mem_image (by decide +kernel)

theorem hrkInsecure_mem : (addrOf hrkInsecure, 1) ∈ imageRegions :=
  static_mem_image (by decide +kernel)

theorem hrkDevice_mem : (addrOf hrkDevice, 8) ∈ imageRegions :=
  static_mem_image (by decide +kernel)

/-- Each of `std`'s private statics starts one of the image's regions, or is `SPAWN_HOOKS`. -/
theorem stdStatics_cases {tb : BitVec 64} {r : BitVec 64 × Nat} (hr : r ∈ stdStatics tb) :
    (∃ n, r.2 ≤ n ∧ (r.1, n) ∈ imageRegions) ∨ r = (spawnHooksCell tb, 16) := by
  simp only [stdStatics, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [.inl ⟨8, Nat.le_refl 8, spawnMin_mem⟩, .inl ⟨8, Nat.le_refl 8, threadIdCounter_mem⟩,
    .inl ⟨8, Nat.le_refl 8, minStackDlsym_mem⟩, .inl ⟨12, Nat.le_refl 12, envLock_mem⟩,
    .inl ⟨1, Nat.le_refl 1, statxState_mem⟩, .inl ⟨16, Nat.le_add_right 8 8, dtorsKey_mem⟩, .inr rfl]

/-- A byte of `std`'s private statics is the statics' memory's or the image's. -/
theorem stdStatic_held {tb cell : BitVec 64} {off : Nat} {M : BitVec 64 → Prop} (hM : ∀ p, TlsCells tb cell off p → M p)
    {p : BitVec 64} (h : StdStatic tb p) : M p ∨ InRegions imageRegions p := by
  obtain ⟨r, hr, hp⟩ := h
  rcases stdStatics_cases hr with ⟨n, hn, h⟩ | rfl
  · exact .inr ⟨(r.1, n), h, Nat.lt_of_lt_of_le hp hn⟩
  · exact .inl (hM p (.inr (.inr (.inr (.inr hp)))))

/-- A static as the image holds it survives a change of memory that keeps the image's bytes. -/
theorem Fresh.of_agree {d d' : DataMem} {l : Label} (h : Fresh d l)
    (hag : ∀ p, InRegions imageRegions p → d'.get? p = d.get? p) : Fresh d' l := fun t ht hl ↦
  (h t ht hl).of_agree (agree_of_mem hag (fun _ h ↦ h) (data_mem_image ht))

/-! ## `bounded_dlog`'s `TABLE` -/

omit [Kraken.Labels] in
theorem VecHdrAt.of_agree' {d d' : DataMem} {a : BitVec 64} {h : VecHdr} {len : Nat}
    (hv : VecHdrAt d a h len) (hag : Agree d d' a 24) : VecHdrAt d' a h len :=
  ⟨wordAt_of_agree hv.1 (hag.mono (by omega)), wordAt_of_agree hv.2.1 (hag.sub (k := 8) (by omega)),
    wordAt_of_agree hv.2.2.1 (hag.sub (k := 16) (by omega)), hv.2.2.2⟩

omit [Kraken.Labels] in
theorem IndexAt.of_agree {d d' : DataMem} {a : BitVec 64} {h : IndexHdr} {t : Index}
    (hI : IndexAt d a h t) (ha : Agree d d' a 56) (hs : Agree d d' h.slots (16 * t.slots.size))
    (ht : Agree d d' h.tags t.slots.size) : IndexAt d' a h t := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hI
  refine ⟨VecHdrAt.of_agree' h1 (ha.mono (by omega)), VecHdrAt.of_agree' h2 (ha.sub (k := 24) (by omega)),
    wordAt_of_agree h3 (ha.sub (k := 48) (by omega)), fun i hi ↦ ?_, h5,
    BytesAt.of_agree' h6 (ht.mono (by simp [h5]))⟩
  have hs' := hs.sub (k := 16 * i) (w := 12) (by omega)
  exact ⟨wordAt_of_agree (h4 i hi).1 (hs'.mono (by omega)),
    wordAt_of_agree (h4 i hi).2 (hs'.sub (k := 8) (by omega))⟩

omit [Kraken.Labels] in
theorem GPowAt.of_agree {d d' : DataMem} {a : BitVec 64} {h : GPowHdr} {t : GPow}
    (hG : GPowAt d a h t) (ha : Agree d d' a 648)
    (hb : ∀ r ∈ h.blocks t, Agree d d' r.1 r.2) : GPowAt d' a h t := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hG
  have hcap : t.strides.size ≤ h.cap.toNat := h1.2.2.2
  have hstr : Agree d d' h.strides (8 * h.cap.toNat) := hb _ List.mem_cons_self
  have hblk : ∀ r ∈ h.index.blocks t.index.slots.size ++ h.coarse.blocks t.coarse.slots.size,
      Agree d d' r.1 r.2 := fun r hr ↦ hb r (List.mem_cons_of_mem _ hr)
  refine ⟨VecHdrAt.of_agree' h1 (ha.mono (by omega)), h2, fun j hj ↦ ?_,
    IndexAt.of_agree h4 (ha.sub (k := 24) (by omega))
      (hblk (h.index.slots, 16 * t.index.slots.size) (by simp [IndexHdr.blocks]))
      (hblk (h.index.tags, t.index.slots.size) (by simp [IndexHdr.blocks])),
    IndexAt.of_agree h5 (ha.sub (k := 80) (by omega))
      (hblk (h.coarse.slots, 16 * t.coarse.slots.size) (by simp [IndexHdr.blocks]))
      (hblk (h.coarse.tags, t.coarse.slots.size) (by simp [IndexHdr.blocks])),
    h6, fun i hi ↦ wordAt_of_agree (h7 i hi) (ha.sub (k := 136 + 8 * i) (by omega))⟩
  exact wordAt_of_agree (h3 j hj) (hstr.sub (k := 8 * j) (by omega))

theorem DlogBuilt.of_agree {σ : RtState} {d d' : DataMem} {h : GPowHdr} (hD : DlogBuilt σ d h)
    (hk : Kept d d') (ha : Agree d d' (addrOf Build.X64.dlogTableLabel) 664)
    (hb : ∀ r ∈ h.blocks dlogBaby, Agree d d' r.1 r.2) : DlogBuilt σ d' h := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hD
  exact ⟨wordAt_of_agree h1 (ha.sub (k := 656) (by omega)), h2.of_agree (ha.mono (by omega)) hb,
    wordAt_of_agree h3 (ha.sub (k := 648) (by omega)),
    fun b hbm ↦ ⟨(h4 b hbm).1, fun i hi ↦ hk _ ((h4 b hbm).2.1 i hi), (h4 b hbm).2.2⟩, h5⟩

/-! ## `g_pow`'s `TABLES` -/

theorem gPowBlocks_congr {d d' : DataMem} (ha : Agree d d' (addrOf Build.X64.gPowTablesLabel) 56) :
    Build.X64.gPowBlocks d' = Build.X64.gPowBlocks d := by
  have hw : ∀ k n, k + n ≤ 56 → wordOf d' (addrOf Build.X64.gPowTablesLabel + BitVec.ofNat 64 k) n =
      wordOf d (addrOf Build.X64.gPowTablesLabel + BitVec.ofNat 64 k) n := fun k n hkn ↦
    wordOf_congr fun i hi ↦ ha.sub hkn i hi
  have hb : Build.X64.TablesBuilt d' ↔ Build.X64.TablesBuilt d := by
    unfold Build.X64.TablesBuilt
    rw [hw 48 4 (by omega)]
  by_cases h : Build.X64.TablesBuilt d
  · have h' := hb.mpr h
    simp only [Build.X64.gPowBlocks, h, h', ↓reduceIte, ProverAsm.Statement.Commit.off]
    refine List.map_congr_left fun k hk ↦ ?_
    have hk2 : k < 2 := List.mem_range.mp hk
    rw [hw (24 * k + 8) 8 (by omega), hw (24 * k) 8 (by omega)]
  · have h' : ¬ Build.X64.TablesBuilt d' := fun h1 ↦ h (hb.mp h1)
    simp only [Build.X64.gPowBlocks, h, h', ↓reduceIte]

theorem GPowTablesAt.of_agree {σ : RtState} {d d' : DataMem} (hG : Build.X64.GPowTablesAt σ d)
    (hk : Kept d d') (ha : Agree d d' (addrOf Build.X64.gPowTablesLabel) 56)
    (hb : ∀ r ∈ Build.X64.gPowBlocks d, Agree d d' r.1 r.2) : Build.X64.GPowTablesAt σ d' := by
  obtain ⟨hown, hmap, hnw, hal, hst⟩ := hG
  refine ⟨hown, fun i hi ↦ hk _ (hmap i hi), hnw, hal, ?_⟩
  rcases hst with h3 | ⟨h0, hv⟩
  · exact .inl (wordAt_of_agree h3 (ha.sub (k := 48) (by omega)))
  refine .inr ⟨wordAt_of_agree h0 (ha.sub (k := 48) (by omega)), fun k hk2 ↦ ?_⟩
  obtain ⟨buf, cap, hc, hp, hl, hle, hlive, hks⟩ := hv k hk2
  have hbuf : ((buf, 8 * cap) : BitVec 64 × Nat) ∈ Build.X64.gPowBlocks d := by
    simp only [Build.X64.gPowBlocks]
    split
    swap
    · exact absurd h0.2 ‹_›
    refine List.mem_map.mpr ⟨k, List.mem_range.mpr hk2, ?_⟩
    have e1 := (ProverAsm.Bus.X64.wordAt_of_usizeAt hp).2
    have e2 := (ProverAsm.Bus.X64.wordAt_of_usizeAt hc).2
    simp only [ProverAsm.Statement.Commit.off] at e1 e2 ⊢
    rw [e1, e2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hbk := hb _ hbuf
  refine ⟨buf, cap, usizeAt_of_agree hc (ha.sub (by omega)), usizeAt_of_agree hp (ha.sub (by omega)),
    usizeAt_of_agree hl (ha.sub (by omega)), hle, hlive, hks.1, BytesAt.of_agree' hks.2 (hbk.mono ?_)⟩
  rw [ks_length', List.length_map, List.length_range]
  omega

/-! ## The statics -/

/-- `hashmap_random_keys`' statics stay valid under a change of memory that keeps the image's bytes. -/
theorem randomStatics_of_agree {d d' : DataMem} (h : RandomStatics d)
    (hag : ∀ p, InRegions imageRegions p → d'.get? p = d.get? p) : RandomStatics d' := by
  have key : ∀ {l : Label} {n : Nat}, (addrOf l, n) ∈ imageRegions → Agree d d' (addrOf l) n :=
    fun hr ↦ agree_of_mem hag (fun _ h ↦ h) hr
  have hD : Agree d d' (addrOf hrkDevice) 4 := (key hrkDevice_mem).mono (Nat.le_add_right 4 4)
  obtain ⟨⟨a, ha, h1⟩, ⟨b, hb, h2⟩, h3⟩ := h
  exact ⟨⟨a, ha, wordAt_of_agree h1 (key hrkAvail_mem)⟩, ⟨b, hb, wordAt_of_agree h2 (key hrkInsecure_mem)⟩,
    h3.imp (fun h ↦ wordAt_of_agree h hD) fun h ↦ wordAt_of_agree h hD⟩

/-- **The statics survive** a change of memory that keeps their memory `M` and the image. -/
theorem StaticsOk.of_agree {σ : RtState} {tb cell : BitVec 64} {off : Nat} {L : ScratchList} {M : BitVec 64 → Prop}
    {d d' : DataMem} (hS : StaticsOk σ tb cell off L M d) (hk : Kept d d')
    (hag : ∀ p, M p ∨ InRegions imageRegions p → d'.get? p = d.get? p) :
    StaticsOk σ tb cell off L M d' := by
  have hM : ∀ p, M p → d'.get? p = d.get? p := fun p hp ↦ hag p (.inl hp)
  have hI : ∀ p, InRegions imageRegions p → d'.get? p = d.get? p := fun p hp ↦ hag p (.inr hp)
  have himg : ∀ {r}, r ∈ imageRegions → Agree d d' r.1 r.2 := fun hr ↦ agree_of_mem hI (fun _ h ↦ h) hr
  have hMr : ∀ {a n}, (∀ p, InRange a n p → M p) → Agree d d' a n := fun h i hi ↦
    hM _ (h _ (ProverAsm.Runtime.inRange_add hi))
  obtain ⟨htopo, hpool, htab, htabM, hdlog, hpanic, hlock, hrnd, hin, hkm, hkn, htls⟩ := hS
  have hcell : Agree d d' cell 8 := hMr fun p hp ↦ htls p (.inr (.inl hp))
  refine ⟨?_, ?_, GPowTablesAt.of_agree htab hk (himg tables_mem)
      (fun r hr ↦ agree_of_mem hM htabM.1 hr), ?_, ?_,
    wordAt_of_agree hpanic (himg panic_mem), wordAt_of_agree hlock ((himg envLock_mem).mono (Nat.le_add_right 4 8)),
    randomStatics_of_agree hrnd hI,
    wordAt_of_agree hin (hMr fun p hp ↦ htls p (.inr (.inr (.inl hp)))), fun i hi ↦ hk _ (hkm i hi), hkn,
    htls⟩
  · rcases htopo with h | ⟨T, h⟩
    · exact .inl (h.of_agree hI)
    · exact .inr ⟨T, ProverX64V3Clmul.Runtime.TopologyAt.of_agree h fun i hi ↦
        himg topo_mem i (by unfold topoBytes at hi; omega)⟩
  · rcases hpool with ⟨hu, hf, hw, hcn, hstd, hsm, hsn, line, hts, hl⟩ | ⟨T, pool, wp, sc, htb, hoff, hpr, hro, hpm, hL,
      hsP, hsW⟩
    · refine .inl ⟨?_, hf.of_agree hI, wordAt_of_agree hw hcell, hcn,
        hstd.of_agree fun p hp ↦ hag p (stdStatic_held htls hp), fun i hi ↦ hk _ (hsm i hi), hsn, line,
        fun i hi ↦ ?_, hl⟩
      · obtain ⟨s, hs, hs0⟩ := hu
        exact ⟨s, wordAt_of_agree hs ((himg pool_mem).sub (k := 8) (by omega)), hs0⟩
      obtain ⟨h1, h2, h3, h4⟩ := hts i hi
      refine ⟨ProverAsm.Runtime.ScratchAt.of_sameOutside h1 hk (R := fun q ↦ d'.get? q ≠ d.get? q)
        (fun q hq ↦ not_not.mp hq) fun j hj _ e ↦ e (hM _ (htls _ (.inl ?_))), h2, h3, h4⟩
      have hi0 : i = 0 := by omega
      subst hi0
      exact ProverAsm.Runtime.inRange_add hj
    · have harr : 2 ≤ T → ∀ q, InRange wp (workerBytes * T) q → d'.get? q = d.get? q := fun h2 q hq ↦
        hM q (hpm q (.inl ⟨h2, .inr (.inl hq)⟩))
      have hpmc := ProverX64V3Clmul.Runtime.poolMem_congr_of (p := pool) harr
      refine .inr ⟨T, pool, wp, sc, htb, hoff, ProverAsm.Runtime.PoolReadyCore.of_agree_lines hpr hk ?_
        (fun _ _ _ hb ↦ hb) (fun _ hb _ ↦ hb) (fun _ _ hq ↦ .inl hq), ?_, ?_, hL,
        fun s hs q hq h ↦ hsP s hs q hq ((hpmc q).mp h), hsW⟩
      · intro q hq _
        rcases hq with (h | h | h | h | h) | ⟨i, hi, h⟩
        · exact hM q (hpm q (.inl h))
        · exact hI q ⟨_, topo_mem, by
            show InRange (addrOf topologyLabel) 24 q
            unfold InRange topoBytes at *; omega⟩
        · exact hI q ⟨_, pool_mem, by
            show InRange (addrOf poolLabel) 16 q
            unfold InRange poolStaticBytes at *; omega⟩
        · exact hM q (htls q (.inr (.inl h)))
        · exact hI q ⟨_, panic_mem, h⟩
        · refine hM q (hpm q (.inr ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_self⟩, h⟩))
      · intro r hr
        obtain ⟨hmap, hb⟩ := hro r hr
        exact ⟨fun i hi ↦ hk _ (hmap i hi), fun i hi ↦
          ⟨(hb i hi).1, fun h ↦ (hb i hi).2 ((hpmc _).mp h)⟩⟩
      · intro q hq
        rcases hq with h | h
        · exact hpm q (.inl ((hpmc q).mp h))
        · exact hpm q (.inr h)
  · rw [gPowBlocks_congr (himg tables_mem)]
    exact htabM
  · rcases hdlog with h | ⟨h, hD, hDM, hDs⟩
    · exact .inl (h.of_agree hI)
    · exact .inr ⟨h, hD.of_agree hk (himg dlog_mem) (fun r hr ↦ agree_of_mem hM hDM hr), hDM, hDs⟩

/-! ## The linked addresses

The end statements take `WORKER_ID` at `hostWorkerCell tb` and `SCRATCH` at `hostScratchOff`. So `transform`'s and
the commitment's `ScratchDtpoff` holds with no premise (`scratchDtpoff_of_host`), and so does what `PoolReadyCore`
states of `WORKER_ID`'s address (`hostWorkerCell_eq`, `StaticsOk.cell_noWrap`), also for a pool that the call itself
sets up. -/

/-- **`SCRATCH` is at the offset that the code adds.** -/
theorem scratchDtpoff_host : ScratchDtpoff hostScratchOff := by
  unfold ScratchDtpoff hostScratchOff
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- `scratchDtpoff_host` for the workers' scratches of a pool whose offset is the linked one. -/
theorem scratchDtpoff_of_host {sc : Commit.X64.Scratches} (h : sc.off = hostScratchOff) : ScratchDtpoff sc.off := by
  rw [h]
  exact scratchDtpoff_host

/-- **`WORKER_ID` is where `PoolReadyCore` states it**, for a pool whose worker `0` has its block at `tb`. -/
theorem hostWorkerCell_eq {tb : BitVec 64} {sc : Commit.X64.Scratches} (h : sc.tbs 0 = tb) :
    hostWorkerCell tb = sc.tbs 0 + addrOf workerIdDtpoffLabel := by
  subst h
  rfl

/-- **`WORKER_ID` does not wrap around**, the pool set up or not. -/
theorem StaticsOk.cell_noWrap {σ : RtState} {tb cell : BitVec 64} {off : Nat} {L : ScratchList}
    {M : BitVec 64 → Prop} {d : DataMem} (h : StaticsOk σ tb cell off L M d) : NoWrap cell 8 :=
  h.2.1.elim (fun h ↦ h.2.2.2.1) fun ⟨_, _, _, _, _, _, hr, _⟩ ↦ hr.2.2.2.2.2.1

/-! ## A released scratch line

A pass that needs a longer scratch line gives the old one back to the allocator, so a return may leave the runtime
bytes of a line that the statics held at the entry (`LeftForNext`, `ReleasedLine`). It may leave it no other byte of
theirs: `EntryImg.line_off` and `EntryImg.line_off_blocks` show that no byte of such a line is one of the image's
(every static), of the dispatcher's thread-local cells or of another block the statics hold. -/

omit [Kraken.Labels] in
/-- A line that holds a byte has a positive capacity. -/
theorem line_pos {line : BitVec 64 × Nat} {p : BitVec 64}
    (h : InRange (lineBlock line).1 (lineBlock line).2 p) : 0 < line.2 := by
  refine Nat.pos_of_ne_zero fun h0 ↦ ?_
  have h' : (p - line.1).toNat < lineBytes * line.2 := h
  rw [h0] at h'
  exact absurd h' (Nat.not_lt_zero _)

/-- **A scratch's line at an entry**: in the statics' memory, and a live block if it holds a line. -/
theorem StaticsOk.line {σ : RtState} {tb cell : BitVec 64} {off : Nat} {L : ScratchList} {M : BitVec 64 → Prop}
    {d : DataMem} (h : StaticsOk σ tb cell off L M d) {s : BitVec 64 × BitVec 64 × Nat} (hs : s ∈ L) :
    (∀ p, InRange (lineBlock s.2).1 (lineBlock s.2).2 p → M p) ∧ (0 < s.2.2 → lineBlock s.2 ∈ σ.live) := by
  rcases h.2.1 with ⟨-, -, -, -, -, -, -, line, htl, hM, rfl⟩ |
    ⟨T, pool, wp, sc, -, -, hr, -, hM, rfl, -, -⟩
  · obtain rfl := List.mem_singleton.mp hs
    exact ⟨hM, (htl 0 Nat.zero_lt_one).2.1⟩
  · unfold scratchedOf at hs
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hs
    exact ⟨fun p hp ↦ hM p (.inr ⟨_, List.mem_flatMap.mpr ⟨i, hi, List.mem_cons_of_mem _
      (List.mem_singleton_self _)⟩, hp⟩), (hr.2.2.2.1 i (List.mem_range.mp hi)).2.1⟩

omit [Kraken.Labels] in
/-- **The runtime owns no byte of the line that a scratch holds**, if that line is live or empty (`TlsScratch`). -/
theorem not_own_of_holdsLine {σ : RtState} {d : DataMem} {cell p : BitVec 64} {line line' : BitVec 64 × Nat}
    (hla : LiveApart σ d) (hsc : ScratchAt d cell line') (hlive : 0 < line'.2 → lineBlock line' ∈ σ.live)
    (h : HoldsLine d cell line) (hp : InRange (lineBlock line).1 (lineBlock line).2 p) : ¬ σ.own p := by
  obtain rfl : line = line' :=
    Prod.ext (BitVec.eq_of_toNat_eq (h.2.2.symm.trans hsc.2.2.1.2)) (h.1.2.symm.trans hsc.2.1.2)
  have hn := hla.1 _ (hlive (line_pos hp)) (p - (lineBlock line).1).toNat hp
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at hn
  exact hn

section
variable {σ : RtState} {tb cell buf : BitVec 64} {off stackSize unit cap : Nat} {L : ScratchList}
  {M Lv R : BitVec 64 → Prop} {m : MachineData} {s : BitVec 64 × BitVec 64 × Nat} {p : BitVec 64}

/-- **No byte of a scratch line is a static's or a thread-local cell's**: `POOL`, `TOPOLOGY`, `TABLE`, `TABLES` and the
rest of the image, `WORKER_ID`, `IN_TASK`, `KEYS` and the `SCRATCH` cell itself. It is in a block live at the entry. -/
theorem EntryImg.line_off (hE : EntryImg tb cell off L M Lv stackSize unit R buf cap σ m) (hs : s ∈ L)
    (hp : InRange (lineBlock s.2).1 (lineBlock s.2).2 p) :
    ¬ InRegions imageRegions p ∧ ¬ TlsCells tb cell off p ∧ Lv p := by
  obtain ⟨-, hS, -, hMS, hLv, -, hT⟩ := hE
  obtain ⟨hM, hl⟩ := hS.line hs
  have hv := hLv _ (hl (line_pos hp)) p hp
  exact ⟨(hMS p (hM p hp)).2.2, fun ht ↦ hT p ht hv, hv⟩

/-- **No byte of a scratch line is in another block the statics hold**: `TABLES`' buffers, `TABLE`'s blocks, and the
memory of a pool that is set up (`StaticsOk`'s `ScratchesOff`). -/
theorem EntryImg.line_off_blocks (hE : EntryImg tb cell off L M Lv stackSize unit R buf cap σ m) (hs : s ∈ L)
    (hp : InRange (lineBlock s.2).1 (lineBlock s.2).2 p) :
    ¬ InRegions (Build.X64.gPowBlocks m.dmem) p ∧
      (Fresh m.dmem Build.X64.dlogTableLabel ∨
        ∃ h, DlogBuilt σ m.dmem h ∧ ¬ InRegions (h.blocks dlogBaby) p) ∧
      (PoolUninit m.dmem ∨ ∃ T pool wp sc, sc.tbs 0 = tb ∧ sc.off = off ∧
        Commit.X64.PoolReadyCore σ T pool wp cell sc m.dmem ∧ L = scratchedOf sc T ∧ ¬ PoolMem pool wp T m.dmem p) :=
  have hS := hE.2.1
  ⟨hS.2.2.2.1.2 s hs p (.inr hp), hS.2.2.2.2.1.imp id fun ⟨h, hD, _, ho⟩ ↦ ⟨h, hD, ho s hs p (.inr hp)⟩,
    hS.2.1.imp And.left fun ⟨T, pool, wp, sc, h0, h1, hr, _, _, hL, hP, _⟩ ↦
      ⟨T, pool, wp, sc, h0, h1, hr, hL, hP s hs p (.inr hp)⟩⟩

end

omit [Kraken.Labels] in
/-- A line's block is no thread's block: `48` is no multiple of `64`. -/
theorem lineBlock_ne_thread (line : BitVec 64 × Nat) (a : BitVec 64) : lineBlock line ≠ (a, threadBytes) := fun h ↦ by
  have e : 64 * line.2 = 48 := congrArg Prod.snd h
  omega

/-! ## The `SCRATCH` cells off the GOT

The code writes the `SCRATCH` cells and calls through the GOT, so `PoolReady` and `drain`'s contract ask that
the two be apart (`CellsGot`). The entries' premises state only `PoolReadyCore`, and give the rest: the cells are
bytes of the statics' memory `M` (`StaticsOk`), and no byte of `M` is a GOT slot's (`StaticsMemSafe`). The
conclusions are about addresses alone, so what holds at the entry holds at every later dispatch on the same
cells. The workers of a pool that the call itself sets up get it from `cellsGot_of_poolInit`, with worker `0`'s
from here. -/

/-- Bytes of the statics' memory hold no byte of a GOT slot. -/
theorem StaticsMemSafe.gotApart {σ : RtState} {M : BitVec 64 → Prop} (hs : StaticsMemSafe σ M)
    {a : BitVec 64} {n : Nat} (hM : ∀ p, InRange a n p → M p) : GotApart a n :=
  GotApart.of_bytes fun p hp ↦ (hs p (hM p hp)).2.1

/-- **The dispatcher's `SCRATCH` cell is apart from the GOT slots**, its thread-local cells in the statics'
memory. -/
theorem StaticsMemSafe.cellGot {σ : RtState} {M : BitVec 64 → Prop} (hs : StaticsMemSafe σ M)
    {tb cell : BitVec 64} {off : Nat} (hM : ∀ p, TlsCells tb cell off p → M p) :
    GotApart (scratchCell tb off) scratchCellBytes := hs.gotApart fun p hp ↦ hM p (.inl hp)

/-- **The `SCRATCH` cells of `T` workers are apart from the GOT slots**, their scratches in the statics'
memory. -/
theorem StaticsMemSafe.cellsGot {σ : RtState} {M : BitVec 64 → Prop} (hs : StaticsMemSafe σ M) {T : Nat}
    {sc : Commit.X64.Scratches} (hM : ∀ p, InRegions (sc.regions T) p → M p) : CellsGot T sc.tbs sc.off :=
  fun i hi ↦ hs.gotApart fun p hp ↦
    hM p ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_self⟩, hp⟩

/-- `StaticsMemSafe.cellGot` at the entry. -/
theorem StaticsOk.cellGot {σ : RtState} {tb cell : BitVec 64} {off : Nat} {L : ScratchList} {M : BitVec 64 → Prop}
    {d : DataMem} (h : StaticsOk σ tb cell off L M d) (hs : StaticsMemSafe σ M) :
    GotApart (scratchCell tb off) scratchCellBytes := hs.cellGot h.2.2.2.2.2.2.2.2.2.2.2

/-- **At the entry the pool is not set up, or it is ready for a call that dispatches** (`PoolReady`): the entry's
premises state its core (`PoolReadyCore`), and the workers' `SCRATCH` cells, in the statics' memory, are apart from
the GOT slots. -/
theorem StaticsOk.poolReady {σ : RtState} {tb cell : BitVec 64} {off : Nat} {L : ScratchList} {M : BitVec 64 → Prop}
    {d : DataMem} (h : StaticsOk σ tb cell off L M d) (hs : StaticsMemSafe σ M) :
    PoolUninit d ∨ ∃ T pool wp sc, sc.tbs 0 = tb ∧ sc.off = off ∧ Commit.X64.PoolReady σ T pool wp cell sc d :=
  h.2.1.imp And.left fun ⟨T, pool, wp, sc, h0, ho, hr, _, hM, _, _, _⟩ ↦
    ⟨T, pool, wp, sc, h0, ho, hr, hs.cellsGot fun p hp ↦ hM p (.inr hp)⟩

/-- **The workers' `SCRATCH` cells of a pool that the call sets up are apart from the GOT slots**: worker `0`'s is the
dispatcher's at the entry, the new workers' are where `PoolInitSpec`, called from the runtime at `σ1` in `m`, puts
them (`WorkersFresh`). -/
theorem StaticsOk.cellsGot_of_poolInit {σ σ1 σ2 : RtState} {tb cell : BitVec 64} {off S T : Nat}
    {L : ScratchList} {M : BitVec 64 → Prop} {d : DataMem} {p wp : BitVec 64} {tbs : Nat → BitVec 64}
    {m m' : MachineData} (h : StaticsOk σ tb cell off L M d) (hs : StaticsMemSafe σ M) (hg : GotSlots σ1 m.dmem)
    (hw : WorkersFresh S σ1 σ2 p wp T tbs off m m') : CellsGot T (fun i ↦ if i = 0 then tb else tbs i) off :=
  ProverAsm.Runtime.cellsGot_of_poolInit (h.cellGot hs) hg hw

/-- **A byte that a call's statics may grow into is no GOT slot's**: one of the statics' memory at the entry
`m0`, or one that the runtime owned or that was unmapped there (`LeftForNext` bounds the memory `M'` it leaves
so). -/
theorem gotApart_of_grown {σ : RtState} {M : BitVec 64 → Prop} (hs : StaticsMemSafe σ M) {d : DataMem}
    (hg : GotSlots σ d) {p : BitVec 64} (h : M p ∨ σ.own p ∨ (d.get? p).isNone) : GotApart p 1 :=
  h.elim (fun h ↦ (hs p h).2.1) (gotApart_of_ownOrNone hg)

/-! ## The chain -/

/-- The bytes that a return leaves to the runtime, the statics, the image and the GOT, from the first
call's entry state `m0` at which the runtime owned `own`, the statics held `M` and the live heap blocks
were within `Lv`: what the runtime owned, what was unmapped, what the statics held, the image's regions,
the runtime's GOT slots, the hole (the `2^62` bytes from `2^62`, which `HoleUnmapped` says are unmapped)
and the live blocks' bytes. -/
@[expose] def Held (own M Lv : BitVec 64 → Prop) (m0 : MachineData) (p : BitVec 64) : Prop :=
  own p ∨ (m0.dmem.get? p).isNone ∨ M p ∨ InRegions imageRegions p ∨
    (∃ l ∈ runtimeSyms, InRange (gotAddr l) 8 p) ∨ InHole p ∨ Lv p

omit [Kraken.Labels] in
theorem scratchRet_widen {m : MachineData} {S S' : Nat} (hst : StackOk m S) (hle : S' ≤ S)
    {q : BitVec 64} (h : scratchRet m S' q) : scratchRet m S q := by
  have h1 := hst.1
  have hr := (rspOf m).isLt
  unfold scratchRet InRange at *
  have e : ∀ X, X ≤ S → (rspOf m - BitVec.ofNat 64 X).toNat = (rspOf m).toNat - X := fun X hX ↦ by
    have hX : X < 2 ^ 64 := by omega
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hX]; omega),
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hX]
  rw [BitVec.toNat_sub, e S' hle] at h
  rw [BitVec.toNat_sub, e S le_rfl]
  have := q.isLt
  omega

/-! ## The image's bytes at a return

`ImageData` at a return comes from `ImageData` at the entry and `Returns`' frame alone (`SameOutside`),
not from `LeftForNext`: the read-only and relocated tables are none of the frame's bytes. The output's
words, the buffer and the stack are the call's objects, apart from the image (`ImageApart`); the runtime's
memory is not the image's (`ImageSafe`); the statics' memory `M` is not the image's (`StaticsMemSafe`); the
statics' own regions (`proverData`) are apart from the read-only and relocated tables
(`ImageSectionsApart`, whose allowed overlap, two read-only tables sharing bytes, stays inside the
read-only tables and is not in the frame either); the image is mapped at the entry, so none of it was
unmapped. -/

/-- `ImageData` survives a change of memory that keeps the read-only and relocated tables' bytes. -/
theorem imageData_of_agree {m m' : MachineData} (h : ImageData m)
    (hag : ∀ r ∈ tableRegions proverRodata ++ relroRegions proverRelro, Agree m.dmem m'.dmem r.1 r.2) :
    ImageData m' :=
  ⟨fun t ht ↦ ⟨BytesAt.of_agree' (h.1 t ht).1 (hag _ (List.mem_append_left _
      (List.mem_map_of_mem (f := fun t : Label × List UInt8 ↦ ((Kraken.label! t.1).toBitVec, t.2.length)) ht))),
    (h.1 t ht).2⟩,
   fun t ht ↦ RelroAt.of_agree (h.2 t ht) (hag _ (List.mem_append_right _
      (List.mem_map_of_mem (f := fun t : Label × List BinaryBridge.RelroItem ↦
        ((Kraken.label! t.1).toBitVec, (t.2.map BinaryBridge.RelroItem.size).sum)) ht)))⟩

omit [Kraken.Labels] in
/-- The output's words `2` and `3` (`OutRegion`'s first part, from `outp + 16`) are in its 32 bytes. -/
theorem inRange_at16 {o b : BitVec 64} (h : InRange (o + BitVec.ofNat 64 16) 16 b) : InRange o 32 b := by
  unfold InRange at h ⊢
  have e : b - o = b - (o + BitVec.ofNat 64 16) + BitVec.ofNat 64 16 := by
    rw [← BitVec.sub_sub, BitVec.sub_add_cancel]
  rw [e, BitVec.toNat_add, BitVec.toNat_ofNat]
  generalize (b - (o + BitVec.ofNat 64 16)).toNat = y at h ⊢
  have h16 : 16 % 2 ^ 64 = 16 := Nat.mod_eq_of_lt (by norm_num)
  have hy : y + 16 < 2 ^ 64 := Nat.lt_of_lt_of_le (Nat.add_lt_add_right h 16) (by norm_num)
  rw [h16, Nat.mod_eq_of_lt hy]
  omega

/-- **No byte of the read-only or relocated tables is in `Returns`' frame** (with the statics' write set
`StaticsMem M`), for a call whose entry `m0` meets `EntryImg`'s `ImageApart` and `StaticsMemSafe` at the
runtime state `σ` owning `own`. -/
theorem ro_not_frame {σ : RtState} {m0 : MachineData} {stackSize unit : Nat}
    {R own M : BitVec 64 → Prop} {buf : BitVec 64} {cap : Nat}
    (hA : ImageApart σ m0 stackSize unit R buf cap) (hMS : StaticsMemSafe σ M) (hown : own = σ.own)
    {r : BitVec 64 × Nat} (hr : r ∈ tableRegions proverRodata ++ relroRegions proverRelro) {i : Nat}
    (hi : i < r.2) :
    ¬ (OutRegion (reg m0 .rsi) buf cap unit (r.1 + BitVec.ofNat 64 i) ∨
      InRange (rspOf m0 - BitVec.ofNat 64 stackSize) stackSize (r.1 + BitVec.ofNat 64 i) ∨
      own (r.1 + BitVec.ofNat 64 i) ∨ StaticsMem M (r.1 + BitVec.ofNat 64 i) ∨
      (m0.dmem.get? (r.1 + BitVec.ofNat 64 i)).isNone) := by
  subst hown
  have hpr : InRange r.1 r.2 (r.1 + BitVec.ofNat 64 i) := ProverAsm.Runtime.inRange_add hi
  have himg : r ∈ imageRegions := by
    rcases List.mem_append.mp hr with h | h
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h))
    · exact List.mem_append_left _ (List.mem_append_right _ h)
  have hI : InRegions imageRegions (r.1 + BitVec.ofNat 64 i) := ⟨r, himg, hpr⟩
  obtain ⟨hsafe, hobj, -⟩ := hA
  have hcall := hobj _ hI
  obtain ⟨hmap, -, -, hnot⟩ := hsafe.1 r himg
  rintro (h | h | h | h | h)
  · rcases h with h | h
    · exact hcall (.inr (.inl (inRange_at16 h)))
    · exact hcall (.inr (.inr (.inl h)))
  · exact hcall (.inr (.inr (.inr (Nat.lt_of_lt_of_le h (Nat.le_add_right _ _)))))
  · exact (hnot i hi).1 h
  · rcases h with h | ⟨r', hr', h'⟩
    · exact (hMS _ h).2.2 hI
    · rcases List.mem_append.mp hr with h0 | h0
      · exact hsafe.2.1 _ ⟨r, h0, hpr⟩ ⟨r', List.mem_append_right _ hr', h'⟩
      · exact hsafe.2.2.1 _ ⟨r, h0, hpr⟩ ⟨r', hr', h'⟩
  · have hm := hmap i hi
    revert h hm
    cases m0.dmem.get? (r.1 + BitVec.ofNat 64 i) <;> simp

end Labels

/-- **The image's bytes at a return**: `Returns` with the statics' write set `StaticsMem M`, from an entry
meeting `ImageData` and `EntryImg`'s `ImageApart` and `StaticsMemSafe` (the runtime state `σ` owning
`own`), returns with `ImageData` too. It uses `Returns`' frame only (`ro_not_frame`), not `LeftForNext`, so
the next call's `ImageData` (`imageData_of_agree` on the bytes `Held` keeps) is derived, not assumed. -/
theorem Returns.imageData [Host] {entry : Label} {stackSize unit : Nat} {own M : BitVec 64 → Prop}
    {buf : BitVec 64} {cap : Nat} {m0 : MachineData} {retAddr : Int64} {post : MachineData → Prop}
    {σ : RtState} {R : BitVec 64 → Prop}
    (h : Returns entry stackSize unit own (StaticsMem M) buf cap m0 retAddr post) (hI : ImageData m0)
    (hA : ImageApart σ m0 stackSize unit R buf cap) (hMS : StaticsMemSafe σ M) (hown : own = σ.own) :
    Returns entry stackSize unit own (StaticsMem M) buf cap m0 retAddr fun m ↦ post m ∧ ImageData m := by
  unfold Returns at h ⊢
  refine Eventually.mono h fun st hs ↦ ?_
  rcases hs with ⟨h1, h2, h3, h4, h5, h6⟩ | h7
  · exact .inl ⟨h1, h2, ⟨h3, imageData_of_agree hI fun r hr i hi ↦ h6 _ (ro_not_frame hA hMS hown hr hi)⟩,
      h4, h5, h6⟩
  · exact .inr h7

/-- **The next call's image bytes**: a return's memory `d` with `ImageData` (`Returns.imageData`) and a
next entry state `m` that keeps `Held`'s bytes (the image's among them) meets `ImageData`. -/
theorem imageData_next [Kraken.Labels] {own M Lv : BitVec 64 → Prop} {m0 m1 m : MachineData}
    (hI : ImageData m1)
    (hag : ∀ p, Held own M Lv m0 p → m.dmem.get? p = m1.dmem.get? p) : ImageData m :=
  imageData_of_agree hI fun r hr _ hi ↦ hag _ (.inr (.inr (.inr (.inl ⟨r, by
    rcases List.mem_append.mp hr with h | h
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h))
    · exact List.mem_append_left _ (List.mem_append_right _ h), ProverAsm.Runtime.inRange_add hi⟩))))

/-- **No byte of a call's stack is one that its return may leave to the runtime or the statics** (`Held`): not the
runtime's, not unmapped, not the statics', the image's, a GOT slot's, the hole's or a live block's. So the memory that
the runtime takes during a first call (from `Held`, by `LeftForNext`) is off the first call's stack, and a second call
whose stack is part of it has `entryPre_of_left`'s `hobj` there. A second call whose stack goes further down needs that
hypothesis of the further bytes: the first call says nothing of them. -/
theorem stack_not_held [Host] {S Sw stackSize unit : Nat} {rt : Runtime} {tb cell : BitVec 64} {off : Nat}
    {L : ScratchList} {own M Lv : BitVec 64 → Prop} {x : Input} {R : BitVec 64 → Prop} {buf : BitVec 64} {cap : Nat}
    {m0 : MachineData} {retAddr : Int64}
    (hPre : EntryPre S Sw stackSize unit rt tb cell off (EntryImg tb cell off L M Lv stackSize unit R buf cap) x R own
      buf cap m0 retAddr) {p : BitVec 64}
    (hp : InRange (rspOf m0 - BitVec.ofNat 64 stackSize) (stackSize + 8) p) : ¬ Held own M Lv m0 p := by
  unfold EntryPre at hPre
  obtain ⟨-, -, hst, -, -, -, ⟨-, σ, -, -, hE⟩, -, -, -, hSt, hhole⟩ := hPre
  obtain ⟨⟨-, hImg, hGot⟩, -, hM, -, -, hLv, -⟩ := hE
  have back : ∀ a : BitVec 64, a + BitVec.ofNat 64 (p - a).toNat = p := fun a ↦ by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
  have hmap : ¬ (m0.dmem.get? p).isNone := fun hn ↦ by
    have h := hst.2.2 _ hp
    rw [back] at h
    rw [Option.isNone_iff_eq_none] at hn
    rw [hn] at h
    cases h
  rintro (h | h | h | h | ⟨l, hl, h⟩ | h | h)
  · exact hSt p hp h
  · exact hmap h
  · exact hM p (.inr (.inr (.inr hp))) h
  · exact hImg p h (.inr (.inr (.inr hp)))
  · refine hGot p (.inr (.inr hp)) l hl _ h ?_
    rw [back]
    unfold InRange
    rw [BitVec.sub_self]
    decide
  · exact hmap (hhole p h)
  · exact hLv p hp h

/-- **Two calls in a row.** A return's `LeftForNext` (from the first call's entry `m0`, the runtime
owning `own`, the statics holding `M` and the live blocks within `Lv`, at the memory `d`), the runtime's
contracts, and a next entry
state `m` that keeps `d`'s mapped bytes and the bytes `Held` holds, with the next call's input, output,
buffer, stack and return address in place and its objects (`CallObjects`) none of `Held`'s bytes, give the
entries' premise `EntryPre` with `EntryImg`, for a runtime owning `own'`, statics holding `M'` and live
blocks within `Lv'` that again come only from what the runtime owned, what the statics held (for `M'`),
what the live blocks held (for `Lv'`), or unmapped memory at `m0`; the runtime may also own bytes of a
scratch line that the call released (`ReleasedLine`), which were the statics'.

Restriction: the next call's objects are memory the caller held at `m0` (none of `Held`'s bytes). A
caller that allocates new objects between the calls, from memory the runtime owned, is not covered; that
needs the caller's code between the calls to follow the runtime's contracts. -/
theorem entryPre_of_left [Host] {S Sw stackSize unit : Nat} {rt : Runtime} {tb cell : BitVec 64}
    {off : Nat} {L : ScratchList} {own M Lv : BitVec 64 → Prop} {m0 : MachineData} {d : DataMem}
    (hc : RuntimeContracts rt S Sw tb cell off) (hl : LeftForNext rt tb cell off L own M Lv m0 d)
    {x : Input} {R : BitVec 64 → Prop} {buf : BitVec 64} {cap : Nat} {m : MachineData} {retAddr : Int64}
    (hk : Kept d m.dmem) (hag : ∀ p, Held own M Lv m0 p → m.dmem.get? p = d.get? p)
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
      ∀ p, Lv' p → Lv p ∨ own p ∨ (m0.dmem.get? p).isNone := by
  obtain ⟨σ', L', M', hrt, hsafe, hstat, hMsafe, hown, hM, hlive, htlsl, hgap⟩ := hl
  have hnown : ∀ p, CallObjects m stackSize unit R buf cap p → ¬ σ'.own p := fun p hp ho ↦
    hobj p hp (by rcases hown p ho with h | h | h; exacts [.inl h, .inr (.inl h), .inr (.inr (.inl h.1))])
  have hnM : ∀ p, CallObjects m stackSize unit R buf cap p → ¬ M' p := fun p hp hm ↦
    hobj p hp (by rcases hM p hm with h | h | h; exacts [.inr (.inr (.inl h)), .inl h, .inr (.inl h)])
  have hstk : ∀ p, scratchRet m S p → CallObjects m stackSize unit R buf cap p := fun p hp ↦
    .inr (.inr (.inr (scratchRet_widen hst hS hp)))
  have hrt' : RtAt rt σ' m.dmem := ProverX64V3Clmul.Runtime.RtAt.of_same hrt hk
    (W := fun q ↦ ¬ Held own M Lv m0 q) (fun p hp ↦ hag p (not_not.mp hp))
    (fun q hq ho ↦ hq (by rcases hown q ho with h | h | h; exacts [.inl h, .inr (.inl h), .inr (.inr (.inl h.1))]))
    fun l hl' i hi h ↦ h (.inr (.inr (.inr (.inr (.inl ⟨l, hl', ProverAsm.Runtime.inRange_add hi⟩)))))
  refine ⟨σ'.own, L', M', fun p ↦ ∃ b ∈ σ'.live, InRange b.1 b.2 p, ?_, hown, hM,
    fun p ⟨b, hb, hp⟩ ↦ hlive b hb p hp⟩
  unfold EntryPre
  exact ⟨hin, hout, hst, halign, hdf, hret, ⟨hc, σ', ⟨ProverX64V3Clmul.Runtime.StackOk.mono hst hS, hrt'.1, hrt'.2.1,
      fun p hp ↦ hnown p (hstk p hp), hrt'.2.2, fun l hl' i hi hp ↦ hobj _ (hstk _ hp)
        (.inr (.inr (.inr (.inr (.inl ⟨l, hl', ProverAsm.Runtime.inRange_add hi⟩)))))⟩, rfl,
      ⟨⟨fun r hr ↦ ⟨fun i hi ↦ hk _ ((hsafe.1 r hr).1 i hi), (hsafe.1 r hr).2⟩, hsafe.2⟩,
        fun p hp hc ↦ hobj p hc (.inr (.inr (.inr (.inl hp)))),
        fun p hp l hl' i hi h ↦ by
          have e : gotAddr l + BitVec.ofNat 64 i = p := by
            unfold InRange at h
            bv_omega
          exact hobj p (.inr hp) (.inr (.inr (.inr (.inr (.inl ⟨l, hl', e ▸ ProverAsm.Runtime.inRange_add hi⟩)))))⟩,
      hstat.of_agree hk (fun p hp ↦ hag p (by
        rcases hp with hp | hp
        · rcases hM p hp with h | h | h
          exacts [.inr (.inr (.inl h)), .inl h, .inr (.inl h)]
        · exact .inr (.inr (.inr (.inl hp))))),
      hnM, hMsafe, fun b hb p hp ↦ ⟨b, hb, hp⟩, fun p hp ⟨b, hb, hpb⟩ ↦ hobj p (.inr (.inr (.inr hp))) (by
        rcases hlive b hb p hpb with h | h | h
        exacts [.inr (.inr (.inr (.inr (.inr (.inr h))))), .inl h, .inr (.inl h)]),
        fun p hp ⟨b, hb, hpb⟩ ↦ htlsl b hb p hpb hp⟩,
      fun p hp ↦ ⟨(hR p hp).1, (hR p hp).2.1, (hR p hp).2.2, hnown p (.inl hp)⟩,
      fun p hp ↦ ⟨(hO p hp).1, (hO p hp).2, hnown p (.inr (.inl hp))⟩,
      fun p hp ↦ ⟨hB p hp, hnown p (.inr (.inr (.inl hp)))⟩,
      fun p hp ↦ hnown p (.inr (.inr (.inr hp))),
      fun p hp ↦ by rw [hag p (.inr (.inr (.inr (.inr (.inr (.inl hp))))))]; exact hgap p hp⟩

end

end ProverAsm.Statement.X64
