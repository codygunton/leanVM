module

public import ProverAsm.Runtime.X64.Topology.Premises
public import ProverAsm.Runtime.X64.Hrk.Kit

/-!
# The image facts of `TOPOLOGY`'s setup, from its entry to `perf_cores`

`TopologyInitSpec` states what the setup reads of the loaded image at the setup's entry (`TopoKeys`). `perf_cores` is
called two frames deeper, after writes on the stack and in `TOPOLOGY`. `TopoKeys.frame` carries the facts there: none of
the bytes they speak of is on the stack or in `TOPOLOGY`.
-/

namespace ProverAsm.Runtime.Topo

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.Hrk
open NativeRustcX64.Sym (addr_add)

public section

/-- A word inside a region whose bytes are the same. -/
theorem word_sub {d d' : DataMem} {b : BitVec 64} {o n v N : Nat} (h : WordAt d (b + BitVec.ofNat 64 o) n v)
    (hle : o + n ≤ N) (he : ∀ i < N, d'.get? (b + BitVec.ofNat 64 i) = d.get? (b + BitVec.ofNat 64 i)) :
    WordAt d' (b + BitVec.ofNat 64 o) n v :=
  h.of_agree fun i hi ↦ by rw [addr_add]; exact he _ (by omega)

/-- A word at the start of such a region. -/
theorem word_sub0 {d d' : DataMem} {b : BitVec 64} {n v N : Nat} (h : WordAt d b n v) (hle : n ≤ N)
    (he : ∀ i < N, d'.get? (b + BitVec.ofNat 64 i) = d.get? (b + BitVec.ofNat 64 i)) : WordAt d' b n v :=
  h.of_agree fun i hi ↦ he _ (by omega)

/-- The bytes at the start of such a region. -/
theorem bytes_sub {d d' : DataMem} {b : BitVec 64} {bs : List UInt8} {N : Nat} (h : BytesAt d b bs)
    (hle : bs.length ≤ N) (he : ∀ i < N, d'.get? (b + BitVec.ofNat 64 i) = d.get? (b + BitVec.ofNat 64 i)) :
    BytesAt d' b bs := fun i hi ↦ (he _ (by omega)).trans (h i hi)

section
variable [Kraken.Labels] {S S' : Nat} {σ : RtState} {tb : BitVec 64} {m m' : MachineData} {d d' : DataMem}

theorem jumpTab_sub {t : Label} {n N : Nat} {f : Nat → Label} (h : JumpTab d t n f) (hle : 4 * n ≤ N)
    (he : ∀ i < N, d'.get? ((Kraken.label! t).toBitVec + BitVec.ofNat 64 i) =
      d.get? ((Kraken.label! t).toBitVec + BitVec.ofNat 64 i)) : JumpTab d' t n f := fun i hi ↦
  let ⟨v, h1, h2⟩ := h i hi
  ⟨v, word_sub h1 (N := N) (by omega) he, h2⟩

/-! ## The regions, by name -/

theorem hrkRegions_write {r : BitVec 64 × Nat} (h : r ∈ hrkWrites) : r ∈ hrkRegions := List.mem_append_left _ h

theorem hrkRegions_sym {l : Label} (h : l ∈ hrkLibcSyms ++ ["getrandom"]) : (gotAddr l, 8) ∈ hrkRegions :=
  List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨l, h, rfl⟩)))

theorem hrkRegions_vtable : ((Kraken.label! hrkDeviceVtable).toBitVec + 32#64, 8) ∈ hrkRegions :=
  List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self))

theorem hrkRegions_osTable : ((Kraken.label! hrkOsTable).toBitVec, 24) ∈ hrkRegions :=
  List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_cons_of_mem _ List.mem_cons_self)))

theorem hrkRegions_image {r : BitVec 64 × Nat} (h : r ∈ hrkImageReads) : r ∈ hrkRegions :=
  List.mem_append_right _ (List.mem_append_right _ h)

theorem topoReads_got {l : Label} (h : l ∈ topoLibcSyms ++ ["statx"]) : (gotAddr l, 8) ∈ topoImageReads :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨l, h, rfl⟩))

theorem topoReads_tls : ((Kraken.label! keysTlsIndexLabel).toBitVec, 16) ∈ topoImageReads :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _))

theorem topoReads_lab {l : Label} {n : Nat} (h : (l, n) ∈ topoImageOwn ++ topoImageCallees) :
    ((Kraken.label! l).toBitVec, n) ∈ topoImageReads :=
  List.mem_append_right _ (List.mem_map.mpr ⟨(l, n), h, rfl⟩)

omit [Kraken.Labels] in
theorem mem_strings : ∀ s ∈ topoStrings, (s.1, s.2.length) ∈ topoImageOwn ++ topoImageCallees := by decide +kernel

omit [Kraken.Labels] in
theorem mem_vectors : ∀ v ∈ topoVectors, (v.1, 16) ∈ topoImageOwn ++ topoImageCallees := by decide +kernel

/-! ## Memory that changes elsewhere -/

/-- `hashmap_random_keys`' statics keep their values while none of their bytes changes. -/
theorem randomStatics_of_agree (h : RandomStatics d)
    (he : ∀ r ∈ hrkWrites, ∀ i < r.2, d'.get? (r.1 + BitVec.ofNat 64 i) = d.get? (r.1 + BitVec.ofNat 64 i)) :
    RandomStatics d' := by
  obtain ⟨⟨b, hb, h1⟩, ⟨c, hc, h2⟩, h3⟩ := h
  have m1 : ((Kraken.label! hrkAvail).toBitVec, 1) ∈ hrkWrites := by simp [hrkWrites, getrandomStatics, hrkAvail]
  have m2 : ((Kraken.label! hrkInsecure).toBitVec, 1) ∈ hrkWrites := by
    simp [hrkWrites, getrandomStatics, hrkInsecure]
  have m3 : ((Kraken.label! hrkDevice).toBitVec, 8) ∈ hrkWrites := by simp [hrkWrites, getrandomStatics, hrkDevice]
  have w3 : ∀ {v : Nat}, WordAt d (Kraken.label! hrkDevice).toBitVec 4 v →
      WordAt d' (Kraken.label! hrkDevice).toBitVec 4 v := fun hw ↦ word_sub0 hw (show 4 ≤ 8 by decide) (he _ m3)
  exact ⟨⟨b, hb, h1.of_agree (he _ m1)⟩, ⟨c, hc, h2.of_agree (he _ m2)⟩, h3.imp w3 w3⟩

/-- std's private statics stay usable while the lock and the statics of `topoKeptStatics` do not change. -/
theorem stdUsable_of_agree (h : StdUsable tb d)
    (hE : ∀ i < 12, d'.get? (addrOf envLockLabel + BitVec.ofNat 64 i) =
      d.get? (addrOf envLockLabel + BitVec.ofNat 64 i))
    (hD : ∀ i < 8, d'.get? (addrOf minStackDlsymLabel + BitVec.ofNat 64 i) =
      d.get? (addrOf minStackDlsymLabel + BitVec.ofNat 64 i))
    (hH : ∀ i < 16, d'.get? (spawnHooksCell tb + BitVec.ofNat 64 i) = d.get? (spawnHooksCell tb + BitVec.ofNat 64 i))
    (hM : ∀ i < 8, d'.get? (addrOf spawnMinLabel + BitVec.ofNat 64 i) = d.get? (addrOf spawnMinLabel + BitVec.ofNat 64 i)) :
    StdUsable tb d' := by
  obtain ⟨h1, h2, h3, ⟨b, hb, h4⟩, h5⟩ := h
  exact ⟨word_sub0 h1 (show 4 ≤ 12 by decide) hE,
    h2.imp (fun h ↦ h.of_agree hD) fun h ↦ h.imp (fun h ↦ h.of_agree hD) fun h ↦ h.of_agree hD,
    word_sub0 h3 (show 8 ≤ 16 by decide) hH, ⟨b, hb, word_sub (o := 8) h4 (show 8 + 1 ≤ 16 by decide) hH⟩,
    h5.imp (fun h ↦ h.of_agree hM) fun h ↦ h.of_agree hM⟩

/-- **The image facts at a deeper call**: from `m` to `m'` nothing is unmapped, memory changed only on `m`'s stack and
in `TOPOLOGY`, and the stack of the call at `m'` is inside `m`'s. -/
theorem _root_.ProverAsm.Runtime.TopoKeys.frame (h : TopoKeys S σ tb m) (hk : Kept m.dmem m'.dmem)
    (hs : SameOutside m.dmem m'.dmem fun p ↦ scratchRet m S p ∨ InRange (addrOf topologyLabel) 24 p)
    (ht : ∀ p, InRange (addrOf topologyLabel) 24 p → ∀ r ∈ hrkRegions, ¬ InRange r.1 r.2 p)
    (hr : ∀ p, scratchRet m' S' p → scratchRet m S p) (h16 : (rspOf m').toNat % 16 = 8) : TopoKeys S' σ tb m' := by
  obtain ⟨k1, k2, k3, k4, hst, ⟨st, cl, os, gt, pw, ap, ns, -, ga, op, j1, j2, mc, mo, pe⟩, std, im⟩ := h
  obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14, i15, i16, i17, i18, i19⟩ := im
  have hH : ∀ r ∈ hrkRegions, ∀ i < r.2,
      m'.dmem.get? (r.1 + BitVec.ofNat 64 i) = m.dmem.get? (r.1 + BitVec.ofNat 64 i) := fun r hr i hi ↦
    hs _ fun h ↦ h.elim ((ns r hr).2 i hi).1 fun h ↦ ht _ h r hr (inRange_at (ns r hr).1 hi)
  have hI : ∀ r ∈ topoImageReads, ∀ i < r.2,
      m'.dmem.get? (r.1 + BitVec.ofNat 64 i) = m.dmem.get? (r.1 + BitVec.ofNat 64 i) := fun r hr i hi ↦ by
    have h3 := (i1 r hr).2.2 _ (inRange_at (i1 r hr).2.1 hi)
    exact hs _ fun h ↦ h.elim h3.1 h3.2.2.1
  have hL : ∀ {l : Label} {n : Nat}, (l, n) ∈ topoImageOwn ++ topoImageCallees → ∀ i < n,
      m'.dmem.get? ((Kraken.label! l).toBitVec + BitVec.ofNat 64 i) =
        m.dmem.get? ((Kraken.label! l).toBitVec + BitVec.ofNat 64 i) := fun h ↦ hI _ (topoReads_lab h)
  have hG := hH _ (hrkRegions_sym (List.mem_append_right _ (List.mem_singleton_self "getrandom")))
  refine ⟨fun i hi ↦ hk _ (k1 i hi), k2, k3, fun p hp ↦ ⟨fun s ↦ (k4 p hp).1 (hr p s), (k4 p hp).2⟩,
    fun r hm ↦ ?_, ⟨randomStatics_of_agree st fun r hm ↦ hH r (hrkRegions_write hm),
      cl.of_agree (hH _ hrkRegions_vtable),
      word_sub (o := 16) os (show 16 + 8 ≤ 24 by decide) (hH _ hrkRegions_osTable),
      ⟨fun l hl ↦ WordAt.of_agree (gt.1 l hl) (hH _ (hrkRegions_sym (List.mem_append_left _ hl))),
        Or.imp (fun h ↦ WordAt.of_agree h hG) (fun h ↦ WordAt.of_agree h hG) gt.2⟩, pw, ap,
      fun r hm ↦ ⟨(ns r hm).1, fun i hi ↦ ⟨fun s ↦ ((ns r hm).2 i hi).1 (hr _ s), ((ns r hm).2 i hi).2⟩⟩, h16, ga,
      WordAt.of_agree op (hH (gotAddr "open64", 8) (hrkRegions_image ?_)),
      jumpTab_sub j1 (show 4 * 38 ≤ 152 by decide)
        (hH ((Kraken.label! ".LJTI1119_0").toBitVec, 152) (hrkRegions_image ?_)),
      jumpTab_sub j2 (show 4 * 38 ≤ 152 by decide)
        (hH ((Kraken.label! ".LJTI1119_1").toBitVec, 152) (hrkRegions_image ?_)), fun i hi ↦ hk _ (mc i hi),
      fun i hi ↦ hk _ (mo i hi), pe⟩,
    ⟨fun r hm ↦ ⟨fun i hi ↦ hk _ ((std.1 r hm).1 i hi), (std.1 r hm).2⟩, std.2.1, fun p hp ↦
      ⟨fun s ↦ (std.2.2 p hp).1 (hr p s), (std.2.2 p hp).2⟩⟩, fun r hm ↦ ?_,
    fun l hl ↦ WordAt.of_agree (i2 l hl) (hI _ (topoReads_got (List.mem_append_left _ hl))), ?_,
    word_sub (o := 8) i4 (show 8 + 8 ≤ 16 by decide) (hI _ topoReads_tls), i5, i6, i7, fun l hl ↦ ?_, fun i hi ↦ ?_,
    bytes_sub i10 (N := 61) (by decide +kernel) (hL (by decide +kernel)),
    bytes_sub i11 (N := 256) (by decide +kernel) (hL (by decide +kernel)),
    bytes_sub i12 (N := 200) (by decide +kernel) (hL (by decide +kernel)),
    fun s hm ↦ bytes_sub (i13 s hm) (Nat.le_refl _) (hL (mem_strings s hm)),
    fun v hm ↦ ⟨word_sub0 (i14 v hm).1 (show 8 ≤ 16 by decide) (hL (mem_vectors v hm)),
      word_sub (o := 8) (i14 v hm).2 (show 8 + 8 ≤ 16 by decide) (hL (mem_vectors v hm))⟩,
    word_sub (o := 24) i15 (N := 48) (by decide) (hL (by decide +kernel)),
    fun i hi ↦ word_sub (i16 i hi) (N := 32) (by omega) (hL (by decide +kernel)),
    word_sub (o := 8) i17 (show 8 + 8 ≤ 24 by decide) (hH _ hrkRegions_osTable),
    jumpTab_sub i18 (N := 16) (by decide) (hL (by decide +kernel)),
    jumpTab_sub i19 (N := 24) (by decide) (hL (by decide +kernel))⟩
  · obtain ⟨a, b, c⟩ := hst r hm
    exact ⟨fun i hi ↦ hk _ (a i hi), b, fun i hi ↦ ⟨fun s ↦ (c i hi).1 (hr _ s), (c i hi).2⟩⟩
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ List.mem_cons_self
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  · obtain ⟨a, b, c⟩ := i1 r hm
    exact ⟨fun i hi ↦ hk _ (a i hi), b, fun p hp ↦ ⟨fun s ↦ (c p hp).1 (hr p s), (c p hp).2⟩⟩
  · have hx := hI _ (topoReads_got (List.mem_append_right _ (List.mem_singleton_self "statx")))
    exact Or.imp (fun h ↦ WordAt.of_agree h hx) (fun h ↦ WordAt.of_agree h hx) i3
  · have h8 := i8 l hl
    simp only [topoMountLabels, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl
    · exact (hL (n := 14) (by decide +kernel) 1 (by decide)).trans h8
    · exact (hL (n := 18) (by decide +kernel) 1 (by decide)).trans h8
    · exact (hL (n := 26) (by decide +kernel) 1 (by decide)).trans h8
  · have h3 : topoMountFns.length = 3 := rfl
    exact word_sub (i9 i hi) (N := 24) (by omega) (hL (by decide +kernel))

end

end

end ProverAsm.Runtime.Topo
