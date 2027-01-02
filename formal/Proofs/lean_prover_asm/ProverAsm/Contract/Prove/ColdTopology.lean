module

public import ProverAsm.Contract.Prove.ColdStatics
public import ProverAsm.Bus.X64.Kit
import ProverAsm.Heavy

/-!
# `TOPOLOGY`'s setup from the loaded image

`topologyPre_of_cold`: at a call of `TOPOLOGY`'s setup in the state `ColdAt`, the precondition of `TopologyInitSpec`
holds: what it asks of the image and the loader (`RandomInit`, `TopoImage`, `OnceVtable`, `OnceErrnoSlot`) comes from
the lists of the image (`setupImage`).
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.Commit.X64 (InRegions)

public section

/-! ## The lists -/

private theorem hrk_lists : (hrkDeviceVtable, 32, hrkDeviceClosure) ∈ setupImage.slots ∧
    (hrkOsTable, 16, hrkIsInterrupted) ∈ setupImage.slots ∧ (hrkOsTable, 24) ∈ setupImage.reads ∧
    (".LCPI1124_0", 16) ∈ setupImage.reads ∧ (∀ l ∈ hrkLibcSyms, l ∈ setupImage.got) ∧ "open64" ∈ setupImage.got ∧
    "getrandom" ∈ setupImage.weak := by decide +kernel

private theorem hrk_jumps : (".LJTI1119_0", (List.range 38).map hrkJump) ∈ setupImage.jumps ∧
    (".LJTI1119_1", (List.range 38).map hrkJumpSys) ∈ setupImage.jumps := by decide +kernel

private theorem topo_lists : (∀ l ∈ topoLibcSyms, l ∈ setupImage.got) ∧ "statx" ∈ setupImage.weak ∧
    keysTlsIndexLabel ∈ setupImage.tls ∧ (∀ r ∈ topoImageOwn ++ topoImageCallees, r ∈ setupImage.reads) := by
  decide +kernel

private theorem topo_aligns : (∀ l ∈ topoAligned16, (l, 16) ∈ setupImage.aligns) ∧
    (".LCPI584_9", 32) ∈ setupImage.aligns ∧ (∀ l ∈ topoMessages, (l, 4) ∈ setupImage.aligns) := by decide +kernel

private theorem topo_parts : (∀ l ∈ topoMountLabels, (l, 1, [115]) ∈ setupImage.parts) ∧
    (topoTemplateLabel, 0, topoTemplate) ∈ setupImage.parts ∧
    (".Lanon.0f363c1c2085502831f1e7e323c26323.199", 0, topoUtf8Widths) ∈ setupImage.parts ∧
    (".Lanon.0f363c1c2085502831f1e7e323c26323.194", 0, topoDigits) ∈ setupImage.parts := by decide +kernel

private theorem topo_strings : ∀ s ∈ topoStrings, (s.1, 0, s.2) ∈ setupImage.parts := by decide +kernel

private theorem topo_vectors :
    ∀ v ∈ topoVectors, (v.1, 0, wordLE v.2.1 ++ wordLE v.2.2) ∈ setupImage.parts := by decide +kernel

private theorem topo_empty : (topoEmptySet, 8, List.replicate 24 0) ∈ setupImage.parts := by decide +kernel

private theorem topo_slots : (topoStrWriteTable, 24, topoWriteStr) ∈ setupImage.slots ∧
    (hrkOsTable, 8, "_RNvNtNtNtNtCs8ZKwes1zzDd_3std3sys2io5error4unix17decode_error_kind") ∈ setupImage.slots ∧
    (topoOnceVtableLabel, 32, topoOnceClosureLabel) ∈ setupImage.slots ∧
    ∀ i (h : i < topoMountFns.length), (topoMountTable, 8 * i, topoMountFns[i]) ∈ setupImage.slots := by decide +kernel

private theorem topo_jumps :
    (".LJTI1108_0", [".LFsExists_3", ".LFsExists_4", ".LFsExists_2", ".LFsExists_5"]) ∈ setupImage.jumps ∧
      (".LJTI977_0", [".LPathComponentEq_3", ".LPathComponentEq_12", ".LPathComponentEq_11", ".LPathComponentEq_3",
        ".LPathComponentEq_12", ".LPathComponentEq_11"]) ∈ setupImage.jumps := by decide +kernel

private theorem vectors_small : ∀ v ∈ topoVectors, v.2.1 < 2 ^ 64 ∧ v.2.2 < 2 ^ 64 := by decide

theorem errno_got : "__errno_location" ∈ setupImage.got := by decide +kernel

/-! ## Bytes and words -/

section
variable [Host] {I : Image} {rt : Runtime} {σ : RtState} {tb : BitVec 64} {off S : Nat}
  {line : BitVec 64 × Nat} {m : MachineData} {d : DataMem}

/-- A read-only object is one of the fixed bytes. -/
theorem reads_fixed {l : Label × Nat} (hl : l ∈ I.reads) : (addrOf l.1, l.2) ∈ I.fixed :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _
    (List.mem_append_right _ (List.mem_map.mpr ⟨l, hl, rfl⟩))))

/-- A relocated word that the setups read. -/
theorem slot_at (h : FileAt I d) (hI : setupImage.Sub I) {a b : Label} {n : Nat} (hs : (a, n, b) ∈ setupImage.slots) :
    ProverAsm.Runtime.WordAt d (addrOf a + BitVec.ofNat 64 n) 8 (addrOf b).toNat := h.slot (a, n, b) (hI.slots hs)

/-- A part at the start of its object. -/
theorem part_zero (h : FileAt I d) {l : Label} {bs : List UInt8} (hp : (l, 0, bs) ∈ I.parts) :
    BytesAt d (addrOf l) bs := fun i hi => by
  have := h.part _ hp i hi
  rwa [show addrOf l + BitVec.ofNat 64 0 = addrOf l from BitVec.add_zero _] at this

omit [Host] in
/-- The two words of 16 bytes. -/
theorem two_words {a : BitVec 64} {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64)
    (h : BytesAt d a (wordLE x ++ wordLE y)) :
    ProverAsm.Runtime.WordAt d a 8 x ∧ ProverAsm.Runtime.WordAt d (a + 8#64) 8 y := by
  have l1 : (wordLE x).length = 8 := NativeRustc.length_wordBytes _
  have l2 : (wordLE y).length = 8 := NativeRustc.length_wordBytes _
  refine ⟨ProverAsm.Bus.X64.wordAt_of_usizeAt ⟨hx, fun i hi => ?_⟩,
    ProverAsm.Bus.X64.wordAt_of_usizeAt ⟨hy, fun i hi => ?_⟩⟩
  · have hi : i < (wordLE x).length := hi
    rw [h i (by rw [List.length_append]; omega), List.getElem_append_left hi]
    rfl
  · have hi : i < (wordLE y).length := hi
    have := h (8 + i) (by rw [List.length_append]; omega)
    rw [show a + 8#64 + BitVec.ofNat 64 i = a + BitVec.ofNat 64 (8 + i) from ProverAsm.Runtime.add_ofNat_add a 8 i,
      this, List.getElem_append_right (by omega)]
    simp only [l1, Nat.add_sub_cancel_left]
    rfl

/-- A jump table of the image, for a target function that agrees with its list. -/
theorem jumpTab_of (h : FileAt I d) {t : Label} {ts : List Label} (hj : (t, ts) ∈ I.jumps) {n : Nat}
    {target : Nat → Label} (hn : n ≤ ts.length) (he : ∀ i (hi : i < ts.length), ts[i] = target i) :
    JumpTab d t n target := fun i hi => by
  obtain ⟨v, h1, h2⟩ := h.jump _ hj i (Nat.lt_of_lt_of_le hi hn)
  exact ⟨v, h1, h2.trans (congrArg addrOf (he i _))⟩

omit [Host] in
/-- A word of zeros in a part of zeros. -/
theorem zero_word {a : BitVec 64} {n k : Nat} (h : BytesAt d a (List.replicate n 0)) (hk : k + 8 ≤ n) :
    ProverAsm.Runtime.WordAt d (a + BitVec.ofNat 64 k) 8 0 := by
  refine ProverAsm.Runtime.wordAt_of_digits (by decide) fun i hi => ?_
  rw [ProverAsm.Runtime.add_ofNat_add, h (k + i) (by rw [List.length_replicate]; omega), List.getElem_replicate]
  simp

/-! ## What the setups ask of the image -/

/-- **A read-only object at a setup's call.** -/
theorem ColdAt.fixed_ok (h : ColdAt I rt σ tb off line m) (hl : ImageLink I tb) (hs : SetupStack I S σ tb line m)
    {r : BitVec 64 × Nat} (hr : r ∈ I.fixed) : Mapped m.dmem r.1 r.2 ∧ NoWrap r.1 r.2 ∧
      ∀ q, InRange r.1 r.2 q → ¬ scratchRet m S q ∧ ¬ σ.own q :=
  ⟨(h.image r (fixed_region hr)).1, hl.noWrap (fixed_region (tb := tb) hr), fun _ hq =>
    ⟨(h.byte hs (fixed_region hr) hq).2.2, (h.byte hs (fixed_region hr) hq).2.1⟩⟩

/-- What `hashmap_random_keys` only reads is fixed by the image. -/
theorem hrkReads_fixed (hI : setupImage.Sub I) : ∀ r ∈ hrkReads, r ∈ I.fixed := by
  obtain ⟨h1, -, h3, h4, h5, h6, h7⟩ := hrk_lists
  have j1 := (jump_fixed (I := I) (hI.jumps hrk_jumps.1) :)
  have j2 := (jump_fixed (I := I) (hI.jumps hrk_jumps.2) :)
  simp only [List.length_map, List.length_range, Nat.reduceMul] at j1 j2
  unfold hrkReads hrkImageReads
  refine List.forall_mem_append.mpr ⟨List.forall_mem_append.mpr ⟨?_, ?_⟩, ?_⟩
  · exact List.forall_mem_cons.mpr ⟨(slot_fixed (I := I) (hI.slots h1) :), List.forall_mem_cons.mpr ⟨(reads_fixed (I := I) (hI.reads h3) :),
      fun _ h => absurd h List.not_mem_nil⟩⟩
  · intro r hr
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hr
    rcases List.mem_append.mp hl with hl | hl
    · exact (got_fixed (I := I) (hI.got (h5 l hl)) :)
    · obtain rfl := List.mem_singleton.mp hl
      exact weak_fixed (hI.weak h7)
  · exact List.forall_mem_cons.mpr ⟨(got_fixed (I := I) (hI.got h6) :), List.forall_mem_cons.mpr ⟨j1, List.forall_mem_cons.mpr ⟨j2,
      List.forall_mem_cons.mpr ⟨(reads_fixed (I := I) (hI.reads h4) :), fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩

theorem hrkReads_pos : ∀ r ∈ hrkReads, 0 < r.2 := by
  unfold hrkReads hrkImageReads hrkLibcSyms
  simp

theorem hrkWrites_eq : hrkWrites = hrkObjs.map (·.at tb) := rfl

/-- **`hashmap_random_keys`' part.** -/
theorem randomInit_of (h : ColdAt I rt σ tb off line m) (hl : ImageLink I tb) (hs : SetupStack I S σ tb line m)
    (hI : setupImage.Sub I) : RandomInit S σ m := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hrk_lists
  have hsub : hrkObjs ⊆ setupObjs := by decide +kernel
  have hw : ∀ r ∈ hrkWrites, ∃ o ∈ hrkObjs, o.at tb = r := fun r hr => List.mem_map.mp (hrkWrites_eq (tb := tb) ▸ hr)
  have hreg : ∀ r ∈ hrkWrites, r ∈ imageRegions I tb := fun r hr => by
    obtain ⟨o, ho, rfl⟩ := hw r hr
    exact Obj.region (setupObj_in hI (hsub ho))
  have w1 := slot_at h.file hI h1
  have w2 := slot_at h.file hI h2
  have hpw := objs_pairwise hl hI hsub (by decide +kernel)
  refine ⟨h.random, w1, w2,
    ⟨fun l hl' => h.loader.got l (hI.got (h5 l hl')), h.loader.weak _ (hI.weak h7)⟩,
    hpw, fun w hw' r hr => ?_, fun r hr => ?_, hs.align,
    fun w hw' => hl.got (hreg w hw'), h.loader.got _ (hI.got h6), ?_, ?_,
    (h.image _ (fixed_region ((reads_fixed (I := I) (hI.reads h4) :)))).1, (h.image _ (fixed_region ((reads_fixed (I := I) (hI.reads h3) :)))).1,
    hl.path⟩
  · obtain ⟨o, ho, rfl⟩ := hw w hw'
    have hf := hrkReads_fixed hI r hr
    refine Fragment.apart_of_disjoint ?_ (hrkReads_pos r hr) (hl.noWrap (hreg _ hw'))
      (hl.noWrap (fixed_region (tb := tb) hf)) fun q hq hq' => obj_fixed hl (setupObj_in hI (hsub ho)) hf hq' hq
    rw [Obj.size_at]
    exact setupObjs_pos o (hsub ho)
  · have hr' : r ∈ imageRegions I tb := (List.mem_append.mp hr).elim (hreg r) fun hr =>
      fixed_region (hrkReads_fixed hI r hr)
    exact ⟨hl.noWrap hr', fun i hi => ⟨(h.byte hs hr' (ProverAsm.Runtime.inRange_add hi)).2.2,
      (h.byte hs hr' (ProverAsm.Runtime.inRange_add hi)).2.1⟩⟩
  · exact jumpTab_of h.file (hI.jumps hrk_jumps.1) (by simp) fun i hi => by simp
  · exact jumpTab_of h.file (hI.jumps hrk_jumps.2) (by simp) fun i hi => by simp

/-- What `TOPOLOGY`'s setup only reads is fixed by the image. -/
theorem topoReads_fixed (hI : setupImage.Sub I) : ∀ r ∈ topoImageReads, r ∈ I.fixed := by
  obtain ⟨h1, h2, h3, h4⟩ := topo_lists
  unfold topoImageReads
  refine List.forall_mem_append.mpr ⟨List.forall_mem_append.mpr ⟨fun r hr => ?_, fun r hr => ?_⟩, fun r hr => ?_⟩
  · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hr
    rcases List.mem_append.mp hl with hl | hl
    · exact (got_fixed (I := I) (hI.got (h1 l hl)) :)
    · obtain rfl := List.mem_singleton.mp hl
      exact weak_fixed (hI.weak h2)
  · obtain rfl := List.mem_singleton.mp hr
    exact (tls_fixed (I := I) (hI.tls h3) :)
  · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hr
    exact (reads_fixed (I := I) (hI.reads (h4 l hl)) :)

theorem topoStatics_eq : topoStatics tb = topoObjs.map (·.at tb) := rfl

theorem topoKept_eq : topoKeptStatics tb = topoKeptObjs.map (·.at tb) := rfl

theorem spawnStatics_eq : spawnStatics tb = spawnObjs.map (·.at tb) := rfl

/-- A byte of a list of objects. -/
theorem inStatics_objs {os : List Obj} {q : BitVec 64} (h : InStatics (os.map (·.at tb)) q) :
    ∃ o ∈ os, InRange (o.at tb).1 (o.at tb).2 q := by
  obtain ⟨r, hr, hq⟩ := h
  obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hr
  exact ⟨o, ho, hq⟩

/-- What the program only reads is off the objects of the setups. -/
theorem fixed_objs (hl : ImageLink I tb) (hI : setupImage.Sub I) {os : List Obj} (ho : os ⊆ setupObjs)
    {r : BitVec 64 × Nat} (hr : r ∈ I.fixed) {q : BitVec 64} (hq : InRange r.1 r.2 q) :
    ¬ InStatics (os.map (·.at tb)) q := fun h => by
  obtain ⟨o, hm, hin⟩ := inStatics_objs h
  exact obj_fixed hl (setupObj_in hI (ho hm)) hr hq hin

/-- An object is off a list of others. -/
theorem obj_objs (hl : ImageLink I tb) (hI : setupImage.Sub I) {o : Obj} (ho : o ∈ setupObjs) {os : List Obj}
    (hs : os ⊆ setupObjs) (hn : o ∉ os) {q : BitVec 64} (hq : InRange (o.at tb).1 (o.at tb).2 q) :
    ¬ InStatics (os.map (·.at tb)) q := fun h => by
  obtain ⟨b, hb, hin⟩ := inStatics_objs h
  exact obj_disjoint hl (setupObj_in hI ho) (setupObj_in hI (hs hb)) (fun e => hn (e ▸ hb)) hq hin

omit [Host] in
theorem ne_of_list {os : List Obj} {a b : Obj} (h : b ∈ os) (hn : a ∉ os) : a ≠ b := fun e => hn (e ▸ h)

omit [Host] in
theorem topology_obj : Obj.static (topologyLabel, 24) ∈ setupObjs := by decide +kernel

omit [Host] in
theorem pool_obj : Obj.static (poolLabel, 16) ∈ setupObjs := by decide +kernel

omit [Host] in
theorem panic_obj : Obj.static (globalPanicCountLabel, 8) ∈ setupObjs := by decide +kernel

/-- **`TOPOLOGY`'s part.** -/
theorem topoImage_of (h : ColdAt I rt σ tb off line m) (hl : ImageLink I tb) (hs : SetupStack I S σ tb line m)
    (hI : setupImage.Sub I) : TopoImage S σ tb m := by
  obtain ⟨h1, h2, h3, -⟩ := topo_lists
  obtain ⟨h5, h6, h7⟩ := topo_aligns
  obtain ⟨h8, h9, h10, h11⟩ := topo_parts
  obtain ⟨s1, s2, -, s4⟩ := topo_slots
  have hsub : topoObjs ⊆ setupObjs := by decide +kernel
  have w1 := slot_at h.file hI s1
  have w2 := slot_at h.file hI s2
  have w4 := fun i hi => slot_at h.file hI (s4 i hi)
  refine ⟨fun r hr => ?_, fun l hl' => h.loader.got l (hI.got (h1 l hl')), h.loader.weak _ (hI.weak h2),
    h.loader.tls _ (hI.tls h3), fun l hl' => (hl.link.align _ (hI.aligns (h5 l hl')) :), (hl.link.align _ (hI.aligns h6) :),
    fun l hl' => (hl.link.align _ (hI.aligns (h7 l hl')) :), fun l hl' => ?_,
    w4,
    part_zero h.file (hI.parts h9), part_zero h.file (hI.parts h10), part_zero h.file (hI.parts h11),
    fun s hs' => part_zero h.file (hI.parts (topo_strings s hs')), fun v hv => ?_, w1, fun i hi => ?_,
    w2, ?_, ?_⟩
  · have hf := topoReads_fixed hI r hr
    obtain ⟨a, b, c⟩ := h.fixed_ok hl hs hf
    exact ⟨a, b, fun q hq => ⟨(c q hq).1, (c q hq).2, obj_fixed hl (setupObj_in hI topology_obj) hf hq,
      fixed_objs hl hI hsub hf hq⟩⟩
  · have := h.file.part _ (hI.parts (h8 l hl')) 0 Nat.one_pos
    rwa [BitVec.add_zero] at this
  · exact two_words (vectors_small v hv).1 (vectors_small v hv).2 (part_zero h.file (hI.parts (topo_vectors v hv)))
  · have := zero_word (h.file.part _ (hI.parts topo_empty)) (show 8 * i + 8 ≤ 24 by omega)
    rwa [ProverAsm.Runtime.add_ofNat_add, show 8 + 8 * i = 8 * (i + 1) by omega] at this
  · refine jumpTab_of h.file (hI.jumps topo_jumps.1) (Nat.le_refl 4) fun i hi => ?_
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    rfl
  · refine jumpTab_of h.file (hI.jumps topo_jumps.2) (Nat.le_refl 6) fun i hi => ?_
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    rfl

/-- **The vtable that a setup hands to `Once::call`.** -/
theorem onceVtable_of (h : ColdAt I rt σ tb off line m) (hl : ImageLink I tb) (hs : SetupStack I S σ tb line m)
    (hI : setupImage.Sub I) {vt cl s : Label} {n o : Nat} (hv : (vt, 32, cl) ∈ setupImage.slots)
    (ho : Obj.static (s, n) ∈ setupObjs) (hn : o + 4 ≤ n) :
    OnceVtable S σ vt cl (addrOf s + BitVec.ofNat 64 o) m := by
  have hf := (slot_fixed (I := I) (hI.slots hv) :)
  obtain ⟨-, b, c⟩ := h.fixed_ok hl hs hf
  have w := slot_at h.file hI hv
  refine ⟨w, b, fun q hq => ⟨(c q hq).1, (c q hq).2, fun hx => ?_⟩⟩
  refine obj_fixed hl (setupObj_in hI ho) hf hq ?_
  have hw : NoWrap (addrOf s) n := hl.noWrap (Obj.region (setupObj_in hI ho))
  have hx : (q - (addrOf s + BitVec.ofNat 64 o)).toNat < 4 := hx
  show (q - addrOf s).toNat < n
  unfold NoWrap at hw
  have e : q - addrOf s = q - (addrOf s + BitVec.ofNat 64 o) + BitVec.ofNat 64 o := by
    rw [← BitVec.sub_sub, BitVec.sub_add_cancel]
  rw [e, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show o < 2 ^ 64 by omega)]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (by omega)

/-- `__errno_location`'s slot. -/
theorem errnoSlot_of (h : ColdAt I rt σ tb off line m) (hl : ImageLink I tb) (hs : SetupStack I S σ tb line m)
    (hI : setupImage.Sub I) : OnceErrnoSlot S m := by
  obtain ⟨a, b, c⟩ := h.fixed_ok hl hs ((got_fixed (I := I) (hI.got errno_got) :))
  exact ⟨a, b, fun i hi => (c _ (ProverAsm.Runtime.inRange_add hi)).1⟩

/-- An object of the setups is apart from that slot. -/
theorem errno_apart (hl : ImageLink I tb) (hI : setupImage.Sub I) {o : Obj} (ho : o ∈ setupObjs) :
    Apart (o.at tb).1 (o.at tb).2 (gotAddr "__errno_location") 8 := by
  have hf := (got_fixed (I := I) (hI.got errno_got) :)
  refine Fragment.apart_of_disjoint ?_ (by decide) (hl.noWrap (Obj.region (setupObj_in hI ho)))
    (hl.noWrap (fixed_region (tb := tb) hf)) fun q hq hq' => obj_fixed hl (setupObj_in hI ho) hf hq' hq
  rw [Obj.size_at]
  exact setupObjs_pos o ho

/-- The runtime at a setup's call. -/
theorem ColdAt.rtPre (h : ColdAt I rt σ tb off line m) (hs : SetupStack I S σ tb line m) : RtPre rt S σ m :=
  ⟨hs.stack, h.run.1, h.run.2.1, fun q hq => (hs.off q hq).1, h.run.2.2, hs.got⟩

theorem ColdAt.main (h : ColdAt I rt σ tb off line m) : σ.tls 0 = tb := (h.scratch 0 Nat.one_pos).2.2.2.2.1

/-- **The precondition of `TOPOLOGY`'s setup.** -/
theorem topologyPre_of_cold (h : ColdAt I rt σ tb off line m) (hl : ImageLink I tb) (hs : SetupStack I S σ tb line m)
    (hI : setupImage.Sub I)
    (ht : ProverAsm.Runtime.WordAt m.dmem (addrOf topologyLabel + 16#64) 4 3 ∨ ∃ T < 2 ^ 64, TopologyAt T m.dmem) :
    RtPre rt S σ m ∧ σ.tls 0 = tb ∧ Mapped m.dmem (addrOf topologyLabel) 24 ∧
      NoWrap (addrOf topologyLabel) 24 ∧
      (∀ p, InRange (addrOf topologyLabel) 24 p → ¬ scratchRet m S p ∧ ¬ σ.own p ∧
        ∀ r ∈ hrkReads, ¬ InRange r.1 r.2 p) ∧
      GotApart (addrOf topologyLabel) 24 ∧
      (ProverAsm.Runtime.WordAt m.dmem (addrOf topologyLabel + 16#64) 4 3 ∨ ∃ T < 2 ^ 64, TopologyAt T m.dmem) ∧
      StaticsReady S σ (topoStatics tb)
        (fun p ↦ InRange (addrOf topologyLabel) 24 p ∨ ∃ r ∈ hrkReads, InRange r.1 r.2 p) m ∧
      StaticsReady S σ (topoKeptStatics tb)
        (fun p ↦ InRange (addrOf topologyLabel) 24 p ∨ InStatics (topoStatics tb) p) m ∧ StdUsable tb m.dmem ∧
      OnceVtable S σ topoOnceVtableLabel topoOnceClosureLabel (addrOf topologyLabel + 16#64) m ∧ RandomInit S σ m ∧
      TopoImage S σ tb m ∧ OnceErrnoSlot S m ∧ Apart (addrOf topologyLabel) 24 (gotAddr "__errno_location") 8 ∧
      m.df = false ∧ (rspOf m).toNat % 16 = 8 := by
  have hr : (addrOf topologyLabel, 24) ∈ imageRegions I tb := Obj.region (setupObj_in hI topology_obj)
  have hsub : topoObjs ⊆ setupObjs := by decide +kernel
  have hsub' : topoKeptObjs ⊆ setupObjs := by decide +kernel
  have h1 : ∀ R, (∀ o ∈ topoObjs, ∀ q, InRange (o.at tb).1 (o.at tb).2 q → ¬ R q) →
      StaticsReady S σ (topoStatics tb) R m := fun R hR => by
    rw [topoStatics_eq]
    exact staticsReady_of h hl hs hI hsub (by decide +kernel) hR
  have h2 : ∀ R, (∀ o ∈ topoKeptObjs, ∀ q, InRange (o.at tb).1 (o.at tb).2 q → ¬ R q) →
      StaticsReady S σ (topoKeptStatics tb) R m := fun R hR => by
    rw [topoKept_eq]
    exact staticsReady_of h hl hs hI hsub' (by decide +kernel) hR
  refine ⟨h.rtPre hs, h.main, (h.image _ hr).1, hl.noWrap hr, fun q hq => ⟨(h.byte hs hr hq).2.2, (h.byte hs hr hq).2.1,
      fun r hr' hx => obj_fixed hl (setupObj_in hI topology_obj) (hrkReads_fixed hI r hr') hx hq⟩, hl.got hr, ht,
    h1 _ fun o ho q hq hx => ?_,
    h2 _ fun o ho q hq hx => ?_, h.std,
    onceVtable_of h hl hs hI topo_slots.2.2.1 topology_obj (by decide), randomInit_of h hl hs hI,
    topoImage_of h hl hs hI, errnoSlot_of h hl hs hI, errno_apart hl hI topology_obj, hs.df, hs.align⟩
  · rcases hx with hx | ⟨r, hr', hx⟩
    · exact obj_disjoint hl (setupObj_in hI topology_obj) (setupObj_in hI (hsub ho))
        (ne_of_list ho (by decide +kernel)) hx hq
    · exact obj_fixed hl (setupObj_in hI (hsub ho)) (hrkReads_fixed hI r hr') hx hq
  · rcases hx with hx | hx
    · exact obj_disjoint hl (setupObj_in hI topology_obj) (setupObj_in hI (hsub' ho))
        (ne_of_list ho (by decide +kernel)) hx hq
    · have hd : ∀ o ∈ topoKeptObjs, o ∉ topoObjs := by decide +kernel
      exact obj_objs hl hI (hsub' ho) hsub (hd o ho) hq (topoStatics_eq ▸ hx)

end

end

#guard_axioms topologyPre_of_cold

end ProverAsm.Contract.Prove.EntryImage
