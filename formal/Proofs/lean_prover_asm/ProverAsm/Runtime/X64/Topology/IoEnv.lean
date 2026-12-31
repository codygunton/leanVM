module

public import ProverAsm.Runtime.X64.Topology.IoContract
public import ProverAsm.Runtime.X64.Topology.Body
public import ProverAsm.Runtime.X64.Topology.Top.Keys

/-!
# The image facts of `TOPOLOGY`'s setup at an inner call

`TopoKeys` states what the setup reads of the image and which statics it writes. A function that has these facts at its
entry has them at each call it makes: `TopoKeys.move` for any stretch that leaves the bytes read and takes none of the
named bytes for the runtime, `Body.keys` for a function's state (`Topology/Body.lean`) whose writes are its stack, bytes
that are not named, and the named statics that the setup may write (`Statics`). `Body.keysIo` is its case of a function
that writes no more than `IoG`: `hashmap_random_keys`' statics keep their values.
-/

namespace ProverAsm.Runtime.Topo

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.KeccakGkr (toNat_sub_of_le scratchRet_iff scratch_iff stackOk_mapped not_isNone_of_isSome)

@[expose] public section

/-- **The named bytes that the setup may write.** -/
def Statics [Kraken.Labels] (tb p : BitVec 64) : Prop :=
  (∃ r ∈ hrkWrites, InRange r.1 r.2 p) ∨ StdStatic tb p ∨ InRange (hashKeysCell tb) keysBytes p

end

public section

section
variable [Kraken.Labels] {S S' j : Nat} {rt : Runtime} {σ σ' σ0 : RtState} {tb p : BitVec 64} {m m' m0 : MachineData}

theorem hrkRegions_read {r : BitVec 64 × Nat} (h : r ∈ hrkReads) : r ∈ hrkRegions := List.mem_append_right _ h

theorem hrkReads_sym {l : Label} (h : l ∈ hrkLibcSyms) : (gotAddr l, 8) ∈ hrkReads :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨l, List.mem_append_left _ h, rfl⟩))

theorem hrkReads_getrandom : (gotAddr "getrandom", 8) ∈ hrkReads :=
  List.mem_append_left _ (List.mem_append_right _
    (List.mem_map.mpr ⟨_, List.mem_append_right _ (List.mem_singleton_self _), rfl⟩))

theorem hrkReads_vtable : ((Kraken.label! hrkDeviceVtable).toBitVec + 32#64, 8) ∈ hrkReads :=
  List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self)

theorem hrkReads_osTable : ((Kraken.label! hrkOsTable).toBitVec, 24) ∈ hrkReads :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self))

theorem hrkReads_image {r : BitVec 64 × Nat} (h : r ∈ hrkImageReads) : r ∈ hrkReads := List.mem_append_right _ h

/-- **The image facts after a stretch** that unmaps nothing, leaves the bytes that are only read, takes no named byte
for the runtime, and whose stack is inside the first one's. -/
theorem _root_.ProverAsm.Runtime.TopoKeys.move (h : TopoKeys S σ tb m) (hk : ∀ p, Named tb p → (m.dmem.get? p).isSome → (m'.dmem.get? p).isSome)
    (hI : ∀ r ∈ topoImageReads, ∀ i < r.2,
      m'.dmem.get? (r.1 + BitVec.ofNat 64 i) = m.dmem.get? (r.1 + BitVec.ofNat 64 i))
    (hH : ∀ r ∈ hrkReads, ∀ i < r.2,
      m'.dmem.get? (r.1 + BitVec.ofNat 64 i) = m.dmem.get? (r.1 + BitVec.ofNat 64 i))
    (hst' : RandomStatics m'.dmem) (ho : ∀ p, Named tb p → σ'.own p → σ.own p)
    (hr : ∀ p, scratchRet m' S' p → scratchRet m S p) (h16 : (rspOf m').toNat % 16 = 8) : TopoKeys S' σ' tb m' := by
  obtain ⟨k1, k2, k3, k4, hst, ⟨-, cl, os, gt, pw, ap, ns, -, ga, op, j1, j2, mc, mo, pe⟩, ⟨s1, s2, s3⟩, im⟩ := h
  obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14, i15, i16, i17, i18, i19⟩ := im
  have hL : ∀ {l : Label} {n : Nat}, (l, n) ∈ topoImageOwn ++ topoImageCallees → ∀ i < n,
      m'.dmem.get? ((Kraken.label! l).toBitVec + BitVec.ofNat 64 i) =
        m.dmem.get? ((Kraken.label! l).toBitVec + BitVec.ofNat 64 i) := fun h ↦ hI _ (topoReads_lab h)
  have oI : ∀ r ∈ topoImageReads, ∀ p, InRange r.1 r.2 p → σ'.own p → σ.own p := fun r hr p hp ↦
    ho p (.inl ⟨r, hr, hp⟩)
  have oH : ∀ r ∈ hrkRegions, ∀ p, InRange r.1 r.2 p → σ'.own p → σ.own p := fun r hr p hp ↦
    ho p (.inr (.inl ⟨r, hr, hp⟩))
  have hG := hH _ hrkReads_getrandom
  have nK : ∀ i < keysBytes, Named tb (hashKeysCell tb + BitVec.ofNat 64 i) := fun i hi ↦ .inr (.inr (.inr (inRange_at k2 hi)))
  have nH : ∀ r ∈ hrkRegions, ∀ i < r.2, Named tb (r.1 + BitVec.ofNat 64 i) := fun r hr i hi ↦ .inr (.inl ⟨r, hr, inRange_at (ns r hr).1 hi⟩)
  refine ⟨fun i hi ↦ hk _ (nK i hi) (k1 i hi), k2, k3, fun p hp ↦ ⟨fun s ↦ (k4 p hp).1 (hr p s),
      fun o ↦ (k4 p hp).2.1 (ho p (.inr (.inr (.inr hp))) o), (k4 p hp).2.2⟩,
    fun r hm ↦ ?_, ⟨hst', cl.of_agree (hH _ hrkReads_vtable),
      word_sub (o := 16) os (show 16 + 8 ≤ 24 by decide) (hH _ hrkReads_osTable),
      ⟨fun l hl ↦ WordAt.of_agree (gt.1 l hl) (hH _ (hrkReads_sym hl)),
        Or.imp (fun h ↦ WordAt.of_agree h hG) (fun h ↦ WordAt.of_agree h hG) gt.2⟩, pw, ap,
      fun r hm ↦ ⟨(ns r hm).1, fun i hi ↦ ⟨fun s ↦ ((ns r hm).2 i hi).1 (hr _ s),
        fun o ↦ ((ns r hm).2 i hi).2 (oH r hm _ (inRange_at (ns r hm).1 hi) o)⟩⟩, h16, ga,
      WordAt.of_agree op (hH (gotAddr "open64", 8) (hrkReads_image ?_)),
      jumpTab_sub j1 (show 4 * 38 ≤ 152 by decide)
        (hH ((Kraken.label! ".LJTI1119_0").toBitVec, 152) (hrkReads_image ?_)),
      jumpTab_sub j2 (show 4 * 38 ≤ 152 by decide)
        (hH ((Kraken.label! ".LJTI1119_1").toBitVec, 152) (hrkReads_image ?_)), fun i hi ↦ hk _ (nH (_, 16) (hrkRegions_read (hrkReads_image (by simp [hrkImageReads]))) i hi) (mc i hi),
      fun i hi ↦ hk _ (nH (_, 24) (hrkRegions_read hrkReads_osTable) i hi) (mo i hi), pe⟩,
    ⟨fun r hm ↦ ⟨fun i hi ↦ hk _ (.inr (.inr (.inl ⟨r, hm, inRange_at (s1 r hm).2.1 hi⟩))) ((s1 r hm).1 i hi), (s1 r hm).2⟩, s2, fun p hp ↦
      ⟨fun s ↦ (s3 p hp).1 (hr p s), fun o ↦ (s3 p hp).2.1 (ho p (.inr (.inr (.inl hp))) o), (s3 p hp).2.2⟩⟩,
    fun r hm ↦ ?_,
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
    word_sub (o := 8) i17 (show 8 + 8 ≤ 24 by decide) (hH _ hrkReads_osTable),
    jumpTab_sub i18 (N := 16) (by decide) (hL (by decide +kernel)),
    jumpTab_sub i19 (N := 24) (by decide) (hL (by decide +kernel))⟩
  · obtain ⟨a, b, c⟩ := hst r hm
    exact ⟨fun i hi ↦ hk _ (nH r (hrkRegions_write hm) i hi) (a i hi), b, fun i hi ↦ ⟨fun s ↦ (c i hi).1 (hr _ s),
      fun o ↦ (c i hi).2 (oH r (hrkRegions_write hm) _ (inRange_at b hi) o)⟩⟩
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ List.mem_cons_self
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  · obtain ⟨a, b, c⟩ := i1 r hm
    exact ⟨fun i hi ↦ hk _ (.inl ⟨r, hm, inRange_at b hi⟩) (a i hi), b, fun p hp ↦ ⟨fun s ↦ (c p hp).1 (hr p s),
      fun o ↦ (c p hp).2.1 (oI r hm p hp o), (c p hp).2.2⟩⟩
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

/-! ## The named bytes at the entry -/

/-- A byte of a region that `hashmap_random_keys` reads or writes is mapped, but for the two whose bytes the image facts
do not name; so the regions are taken one by one. -/
theorem hrkReads_mapped (h : TopoKeys S σ tb m) {r : BitVec 64 × Nat} (hr : r ∈ hrkReads) :
    Mapped m.dmem r.1 r.2 := by
  obtain ⟨-, -, -, -, -, ⟨-, cl, -, gt, -, -, -, -, -, op, j1, j2, mc, mo, -⟩, -, -⟩ := h
  have tab : ∀ {t : Label} {f : Nat → Label}, JumpTab m.dmem t 38 f →
      Mapped m.dmem (Kraken.label! t).toBitVec 152 := fun {t f} hj i hi ↦ by
    obtain ⟨v, h1, -⟩ := hj (i / 4) (by omega)
    have h2 := h1.1 (i % 4) (Nat.mod_lt _ (by decide))
    rwa [NativeRustcX64.Sym.addr_add, Nat.div_add_mod] at h2
  simp only [hrkReads, hrkLibcSyms, hrkImageReads, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
    List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cl.1
  · exact mo
  · exact (gt.1 _ (by simp [hrkLibcSyms])).1
  · exact (gt.1 _ (by simp [hrkLibcSyms])).1
  · exact gt.2.elim (fun h ↦ h.1) fun h ↦ h.1
  · exact op.1
  · exact tab j1
  · exact tab j2
  · exact mc

/-- **A named byte** is data memory at the entry, off the stack and not the runtime's. -/
theorem _root_.ProverAsm.Runtime.TopoKeys.named (h : TopoKeys S σ tb m) (hp : Named tb p) :
    (m.dmem.get? p).isSome ∧ ¬ scratchRet m S p ∧ ¬ σ.own p := by
  have h' := h
  obtain ⟨k1, k2, -, k4, hst, ⟨-, -, -, -, -, -, ns, -⟩, ⟨s1, -, s3⟩, im⟩ := h
  have hin : ∀ {a : BitVec 64} {n : Nat}, InRange a n p → Mapped m.dmem a n → (m.dmem.get? p).isSome := fun hq hm ↦ by
    obtain ⟨i, hi, rfl⟩ := inRange_off hq
    exact hm i hi
  rcases hp with ⟨r, hr, hq⟩ | ⟨r, hr, hq⟩ | hq | hq
  · obtain ⟨a, -, c⟩ := im.1 r hr
    exact ⟨hin hq a, (c p hq).1, (c p hq).2.1⟩
  · obtain ⟨i, hi, hpi⟩ := inRange_off hq
    have h1 := (ns r hr).2 i hi
    refine ⟨hin hq ?_, hpi ▸ h1.1, hpi ▸ h1.2⟩
    rcases List.mem_append.mp hr with hr | hr
    · exact (hst r hr).1
    · exact hrkReads_mapped h' hr
  · obtain ⟨r, hr, hq'⟩ := hq
    exact ⟨hin hq' (s1 r hr).1, (s3 p ⟨r, hr, hq'⟩).1, (s3 p ⟨r, hr, hq'⟩).2.1⟩
  · exact ⟨hin hq k1, (k4 p hq).1, (k4 p hq).2.1⟩

/-- **A byte that the setup only reads** is not one it writes. -/
theorem _root_.ProverAsm.Runtime.TopoKeys.read_static (h : TopoKeys S σ tb m)
    (hp : (∃ r ∈ topoImageReads, InRange r.1 r.2 p) ∨ ∃ r ∈ hrkReads, InRange r.1 r.2 p) : ¬ Statics tb p := by
  obtain ⟨-, -, -, k4, -, ⟨-, -, -, -, -, ap, ns, -⟩, ⟨-, -, s3⟩, im⟩ := h
  rcases hp with ⟨r, hr, hq⟩ | ⟨r, hr, hq⟩
  · have h6 := ((im.1 r hr).2.2 p hq).2.2.2
    exact fun h ↦ h.elim (fun ⟨w, hw, h⟩ ↦ h6 ⟨w, mem_hrk hw, h⟩) fun h ↦
      h.elim (fun ⟨w, hw, h⟩ ↦ h6 ⟨w, mem_std hw, h⟩) fun h ↦ h6 ⟨_, mem_keys, h⟩
  · have hrr := hrkRegions_read hr
    refine fun h ↦ h.elim (fun ⟨w, hw, h⟩ ↦ ?_) fun h ↦ h.elim (fun h ↦ (s3 p h).2.2 (.inr ⟨r, hrr, hq⟩))
      fun h ↦ (k4 p h).2.2.2 r hrr hq
    exact not_inRange_of_apart (ns w (hrkRegions_write hw)).1 (ns r hrr).1 (ap w hw r hr) h hq

/-- What the file functions write is static. -/
theorem IoG.statics (h : IoG p) : Statics tb p :=
  h.elim (fun h ↦ .inl ⟨((Kraken.label! hrkOsFunctions).toBitVec, 8), by simp [hrkWrites], h⟩)
    fun h ↦ .inr (.inl ⟨(addrOf statxStateLabel, 1), by simp [stdStatics], h⟩)

theorem Statics.named (h : Statics tb p) : Named tb p :=
  h.elim (fun ⟨r, hr, h⟩ ↦ .inr (.inl ⟨r, hrkRegions_write hr, h⟩)) fun h ↦ .inr (.inr h)

/-! ## In a function's body -/

section
variable {take L R : List Blk} {W : BitVec 64 → Prop}

/-- **The image facts at a call** of a function that has them at its entry. -/
theorem Body.keys (hB : Body rt σ0 take W R m0 σ L m) (h0 : RtPre rt S σ0 m0) (h : TopoKeys S σ0 tb m0)
    (ht : ∀ p, InBlks take p → ¬ Named tb p) (hW : ∀ p, W p → scratch m0 S p ∨ ¬ Named tb p ∨ Statics tb p)
    (hst : RandomStatics m.dmem) (hr : rspOf m = rspOf m0 - BitVec.ofNat 64 j) (hj : j + S' ≤ S)
    (h16 : (rspOf m).toNat % 16 = 8) : TopoKeys S' σ tb m := by
  have hz : ∀ p, Named tb p → ¬ Zone σ0 take m0 p := fun p hp hz ↦ by
    obtain ⟨h1, -, h3⟩ := h.named hp
    rcases hz with hz | hz | hz
    · exact h3 hz
    · exact not_isNone_of_isSome h1 hz
    · exact ht p hz hp
  have key : ∀ p, (∃ r ∈ topoImageReads, InRange r.1 r.2 p) ∨ (∃ r ∈ hrkReads, InRange r.1 r.2 p) →
      m.dmem.get? p = m0.dmem.get? p := fun p hp ↦ by
    have hn : Named tb p := hp.imp id fun ⟨r, hr, h⟩ ↦ .inl ⟨r, hrkRegions_read hr, h⟩
    refine hB.get_eq (hz p hn) fun hw ↦ ?_
    rcases hW p hw with hw | hw | hw
    · refine (h.named hn).2.1 ?_
      rw [scratch_iff h0.1.1] at hw
      rw [scratchRet_iff h0.1.1 h0.1.2.1]
      omega
    · exact hw hn
    · exact h.read_static hp hw
  refine h.move (fun p hp ↦ hB.kept p (hz p hp)) (fun r hr i hi ↦ key _ (.inl ⟨r, hr, inRange_at (h.2.2.2.2.2.2.2.1 r hr).2.1 hi⟩))
    (fun r hr i hi ↦ key _ (.inr ⟨r, hr, inRange_at (h.2.2.2.2.2.1.2.2.2.2.2.2.1 r (hrkRegions_read hr)).1 hi⟩)) hst
    (fun p hp ho ↦ (hB.own p ho).elim id fun h' ↦ absurd (.inr h') (hz p hp)) (fun p hp ↦ ?_) h16
  exact scratchRet_down h0.1 hr hj hp

/-- **The image facts at a call** of a function that writes no more of the statics than `IoG`. -/
theorem Body.keysIo (hB : Body rt σ0 take W R m0 σ L m) (h0 : RtPre rt S σ0 m0) (h : TopoKeys S σ0 tb m0)
    (ht : ∀ p, InBlks take p → ¬ Named tb p) (hW : ∀ p, W p → scratch m0 S p ∨ ¬ Named tb p ∨ IoG p)
    (hr : rspOf m = rspOf m0 - BitVec.ofNat 64 j) (hj : j + S' ≤ S) (h16 : (rspOf m).toNat % 16 = 8) :
    TopoKeys S' σ tb m := by
  refine hB.keys h0 h ht (fun p hp ↦ (hW p hp).imp id fun h ↦ h.imp id IoG.statics) ?_ hr hj h16
  have hw : ∀ r ∈ getrandomStatics, r ∈ hrkWrites := fun r hr ↦ List.mem_append_left _ hr
  have hosf : ((Kraken.label! hrkOsFunctions).toBitVec, 8) ∈ hrkWrites := by simp [hrkWrites]
  have pw : ∀ r ∈ getrandomStatics, Apart r.1 r.2 (Kraken.label! hrkOsFunctions).toBitVec 8 := fun r hr ↦
    (List.pairwise_append.mp h.2.2.2.2.2.1.2.2.2.2.1).2.2 r hr _ (List.mem_singleton_self _)
  have key : ∀ r ∈ getrandomStatics, ∀ i < r.2,
      m.dmem.get? (r.1 + BitVec.ofNat 64 i) = m0.dmem.get? (r.1 + BitVec.ofNat 64 i) := fun r hr i hi ↦ by
    have hnw := (h.2.2.2.2.1 r (hw r hr)).2.1
    have hin := inRange_at hnw hi
    have hn : Named tb (r.1 + BitVec.ofNat 64 i) := .inr (.inl ⟨r, hrkRegions_write (hw r hr), hin⟩)
    obtain ⟨h1, h2, h3⟩ := h.named hn
    refine hB.get_eq (fun hz ↦ ?_) fun hp ↦ ?_
    · rcases hz with hz | hz | hz
      · exact h3 hz
      · exact not_isNone_of_isSome h1 hz
      · exact ht _ hz hn
    · rcases hW _ hp with hp | hp | hp | hp
      · refine h2 ?_
        rw [scratch_iff h0.1.1] at hp
        rw [scratchRet_iff h0.1.1 h0.1.2.1]
        omega
      · exact hp hn
      · exact not_inRange_of_apart hnw (h.2.2.2.2.1 _ hosf).2.1 (pw r hr) hin hp
      · exact (h.2.2.2.2.2.2.1.2.2 _ ⟨(addrOf statxStateLabel, 1), by simp [stdStatics], hp⟩).2.2
          (.inr ⟨r, hrkRegions_write (hw r hr), hin⟩)
  obtain ⟨⟨b, hb, h1⟩, ⟨c, hc, h2⟩, h3⟩ := h.2.2.2.2.2.1.1
  have m1 : ((Kraken.label! hrkAvail).toBitVec, 1) ∈ getrandomStatics := by simp [getrandomStatics, hrkAvail]
  have m2 : ((Kraken.label! hrkInsecure).toBitVec, 1) ∈ getrandomStatics := by simp [getrandomStatics, hrkInsecure]
  have m3 : ((Kraken.label! hrkDevice).toBitVec, 8) ∈ getrandomStatics := by simp [getrandomStatics, hrkDevice]
  have w3 : ∀ {v : Nat}, WordAt m0.dmem (Kraken.label! hrkDevice).toBitVec 4 v →
      WordAt m.dmem (Kraken.label! hrkDevice).toBitVec 4 v := fun hw ↦ word_sub0 hw (show 4 ≤ 8 by decide) (key _ m3)
  exact ⟨⟨b, hb, h1.of_agree (key _ m1)⟩, ⟨c, hc, h2.of_agree (key _ m2)⟩, h3.imp w3 w3⟩

end

end

end

end ProverAsm.Runtime.Topo
