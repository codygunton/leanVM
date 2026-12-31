module

public import ProverX64V3Clmul.Runtime.RealRun.Setup

/-!
# `RandomInit` and `TopoImage` at a stop

The facts of the loaded image that `TOPOLOGY`'s setup and `hashmap_random_keys` read. Each check with the lemma that its `true` gives the premise.

- `randomInitB` (`randomInit_of`): `RandomInit S σ m`.
- `topoImageRestB` (`topoImageRest_of`): `TopoImageRest`, `TopoImage` but its three parts on a `tls_index`. **A `tls_index` (a `…@TLSLD` label) is in the program only if the
  linker kept the local-dynamic access; if it relaxed it, there is no such address** (`Pool.lean`). `TopoImage` has the 16 bytes of `KEYS`' index in `topoImageReads`,
  and the word at its offset `8`: those two parts are `not checked`. The `tls_index`es of `workerConsts` (`CURRENT`, `WORKER_ID`) and of `SPAWN_HOOKS` are in its
  `GotApart` part: these three are left out too.
-/

namespace ProverX64V3Clmul.Runtime.RealRun

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.X64
open ProverAsm.Statement.Commit.X64 (InRegions RegionsApart)
open ProverX64V3Clmul.Runtime

@[expose] public section

section
variable [Kraken.Labels]

/-- `RandomStatics` at the stop. -/
def randomStaticsB (s : Stop) : Bool :=
  (wordAtB s (addrOf hrkAvail) 1 0 || wordAtB s (addrOf hrkAvail) 1 1) &&
    (wordAtB s (addrOf hrkInsecure) 1 0 || wordAtB s (addrOf hrkInsecure) 1 1) &&
    (wordAtB s (addrOf hrkDevice) 4 3 || wordAtB s (addrOf hrkDevice) 4 0)

/-- The `n` words of 4 bytes of a table at `t` give the offsets of `target i` from `t`. -/
def jumpTabB (s : Stop) (t : Label) (n : Nat) (target : Nat → Label) : Bool :=
  (List.range n).all fun i ↦
    let a := addrOf t + BitVec.ofNat 64 (4 * i)
    wordAtB s a 4 (wordVal s a 4) && decide (wordVal s a 4 < 2 ^ 32) &&
      decide (addrOf t + (BitVec.ofNat 32 (wordVal s a 4)).signExtend 64 = addrOf (target i))

/-- `HrkImage` at the stop. -/
def hrkImageB (s : Stop) : Bool :=
  decide ((s.reg .rsp).toNat % 16 = 8) && hrkWrites.all (fun w ↦ gotApartB w.1 w.2) && slotBoundB s "open64" &&
    jumpTabB s ".LJTI1119_0" 38 hrkJump && jumpTabB s ".LJTI1119_1" 38 hrkJumpSys &&
    mappedAtB s (addrOf ".LCPI1124_0") 16 && mappedAtB s (addrOf hrkOsTable) 24 && decide (addrOf hrkPathError ≠ 0)

/-- `RandomInit S σ m` at the stop. -/
def randomInitB (R : Rec) (s : Stop) (tl : List (BitVec 64 × Nat)) (S : Nat) : Bool :=
  randomStaticsB s && wordAtB s (addrOf hrkDeviceVtable + 32#64) 8 (addrOf hrkDeviceClosure).toNat &&
    wordAtB s (addrOf hrkOsTable + 16#64) 8 (addrOf hrkIsInterrupted).toNat &&
    hrkLibcSyms.all (slotBoundB s) && (slotBoundB s "getrandom" || wordAtB s (gotAddr "getrandom") 8 0) &&
    decide (hrkWrites.Pairwise fun r r' ↦ apartB r.1 r.2 r'.1 r'.2 = true) &&
    hrkWrites.all (fun w ↦ hrkReads.all fun r ↦ apartB w.1 w.2 r.1 r.2) &&
    hrkRegions.all (fun r ↦ noWrapB r.1 r.2 && decide (r.2 < 2 ^ 64) && ownedOffTB R s tl S r.1 r.2) && hrkImageB s

/-- The regions of `topoImageReads` but `KEYS`' `tls_index`. -/
def topoImageReadsRest : List (BitVec 64 × Nat) :=
  (topoLibcSyms ++ ["statx"]).map (fun l ↦ (gotAddr l, 8)) ++ (topoImageOwn ++ topoImageCallees).map fun r ↦ (addrOf r.1, r.2)

/-- One region of `TopoImage`'s first part. -/
def ReadClause (S : Nat) (σ : RtState) (tb : BitVec 64) (m : MachineData) (r : BitVec 64 × Nat) : Prop :=
  Mapped m.dmem r.1 r.2 ∧ NoWrap r.1 r.2 ∧ ∀ p, InRange r.1 r.2 p →
    ¬ scratchRet m S p ∧ ¬ σ.own p ∧ ¬ InRange (addrOf topologyLabel) 24 p ∧ ¬ InStatics (topoStatics tb) p

/-- The mount functions' table word `i`. -/
def topoMountWord (i : Nat) : Label := topoMountFns.getD i ""

/-- The jump table of `.LJTI1108_0`. -/
def jt1108 (i : Nat) : Label := [".LFsExists_3", ".LFsExists_4", ".LFsExists_2", ".LFsExists_5"].getD i ""

/-- The jump table of `.LJTI977_0`. -/
def jt977 (i : Nat) : Label := [".LPathComponentEq_3", ".LPathComponentEq_12", ".LPathComponentEq_11",
  ".LPathComponentEq_3", ".LPathComponentEq_12", ".LPathComponentEq_11"].getD i ""

/-- The byte at `a` is `v`. -/
def byteIsB (s : Stop) (a : BitVec 64) (v : UInt8) : Bool := fits s.dataRegions && byteAt s.dataRegions a.toNat == some v

def utf8WidthsLabel : Label := ".Lanon.0f363c1c2085502831f1e7e323c26323.199"
def digitsLabel : Label := ".Lanon.0f363c1c2085502831f1e7e323c26323.194"
def decodeKindLabel : Label := "_RNvNtNtNtNtCs8ZKwes1zzDd_3std3sys2io5error4unix17decode_error_kind"

/-- **`TopoImage` but its two parts on `KEYS`' `tls_index`**, as the check `topoImageRestB` decides it. -/
def TopoImageRest (S : Nat) (σ : RtState) (tb : BitVec 64) (m : MachineData) : Prop :=
  (∀ r ∈ topoImageReadsRest, ReadClause S σ tb m r) ∧ (∀ l ∈ topoLibcSyms, SlotBound m l) ∧ WeakSlot m "statx" ∧
    (∀ l ∈ topoAligned16, (addrOf l).toNat % 16 = 0) ∧ (addrOf ".LCPI584_9").toNat % 32 = 0 ∧
    (∀ l ∈ topoMessages, (addrOf l).toNat % 4 = 0) ∧
    (∀ l ∈ topoMountLabels, m.dmem.get? (addrOf l + 1#64) = some 115) ∧
    (∀ i (h : i < topoMountFns.length), WordAt m.dmem (addrOf topoMountTable + BitVec.ofNat 64 (8 * i)) 8 (addrOf topoMountFns[i]).toNat) ∧
    BytesAt m.dmem (addrOf topoTemplateLabel) topoTemplate ∧ BytesAt m.dmem (addrOf utf8WidthsLabel) topoUtf8Widths ∧
    BytesAt m.dmem (addrOf digitsLabel) topoDigits ∧ (∀ t ∈ topoStrings, BytesAt m.dmem (addrOf t.1) t.2) ∧
    (∀ v ∈ topoVectors, WordAt m.dmem (addrOf v.1) 8 v.2.1 ∧ WordAt m.dmem (addrOf v.1 + 8#64) 8 v.2.2) ∧
    WordAt m.dmem (addrOf topoStrWriteTable + 24#64) 8 (addrOf topoWriteStr).toNat ∧
    (∀ i < 3, WordAt m.dmem (addrOf topoEmptySet + BitVec.ofNat 64 (8 * (i + 1))) 8 0) ∧
    WordAt m.dmem (addrOf hrkOsTable + 8#64) 8 (addrOf decodeKindLabel).toNat ∧
    JumpTab m.dmem ".LJTI1108_0" 4 jt1108 ∧ JumpTab m.dmem ".LJTI977_0" 6 jt977

/-- `TopoImageRest` at the stop. -/
def topoImageRestB (R : Rec) (s : Stop) (tl : List (BitVec 64 × Nat)) (S : Nat) (tb : BitVec 64) : Bool :=
  topoImageReadsRest.all (fun r ↦ mappedAtB s r.1 r.2 && noWrapB r.1 r.2 && ownedOffTB R s tl S r.1 r.2 &&
      regionsApartB [r] ((addrOf topologyLabel, 24) :: topoStatics tb)) &&
    topoLibcSyms.all (slotBoundB s) && (slotBoundB s "statx" || wordAtB s (gotAddr "statx") 8 0) &&
    topoAligned16.all (fun l ↦ decide ((addrOf l).toNat % 16 = 0)) && decide ((addrOf ".LCPI584_9").toNat % 32 = 0) &&
    topoMessages.all (fun l ↦ decide ((addrOf l).toNat % 4 = 0)) && topoMountLabels.all (fun l ↦ byteIsB s (addrOf l + 1#64) 115) &&
    (List.range topoMountFns.length).all (fun i ↦
      wordAtB s (addrOf topoMountTable + BitVec.ofNat 64 (8 * i)) 8 (addrOf (topoMountWord i)).toNat) &&
    bytesB s (addrOf topoTemplateLabel) topoTemplate && bytesB s (addrOf utf8WidthsLabel) topoUtf8Widths &&
    bytesB s (addrOf digitsLabel) topoDigits && topoStrings.all (fun t ↦ bytesB s (addrOf t.1) t.2) &&
    topoVectors.all (fun v ↦ wordAtB s (addrOf v.1) 8 v.2.1 && wordAtB s (addrOf v.1 + 8#64) 8 v.2.2) &&
    wordAtB s (addrOf topoStrWriteTable + 24#64) 8 (addrOf topoWriteStr).toNat &&
    (List.range 3).all (fun i ↦ wordAtB s (addrOf topoEmptySet + BitVec.ofNat 64 (8 * (i + 1))) 8 0) &&
    wordAtB s (addrOf hrkOsTable + 8#64) 8 (addrOf decodeKindLabel).toNat &&
    jumpTabB s ".LJTI1108_0" 4 jt1108 && jumpTabB s ".LJTI977_0" 6 jt977

/-- `TopoImage` at the stop: `TopoImageRest`, the region of `KEYS`' `tls_index`, and its word at `8`. -/
def topoImageB (R : Rec) (s : Stop) (tl : List (BitVec 64 × Nat)) (S : Nat) (tb : BitVec 64) : Bool :=
  topoImageRestB R s tl S tb &&
    (let r := (addrOf keysTlsIndexLabel, 16)
     mappedAtB s r.1 r.2 && noWrapB r.1 r.2 && ownedOffTB R s tl S r.1 r.2 &&
       regionsApartB [r] ((addrOf topologyLabel, 24) :: topoStatics tb)) &&
    wordAtB s (addrOf keysTlsIndexLabel + 8#64) 8 0

end

end

public section

section
variable [Kraken.Labels]

theorem randomStatics_of {s : Stop} (h : randomStaticsB s = true) : RandomStatics s.data.dmem := by
  simp only [randomStaticsB, Bool.and_eq_true, Bool.or_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  exact ⟨h1.elim (fun h ↦ ⟨0, by omega, wordAt_of h⟩) (fun h ↦ ⟨1, by omega, wordAt_of h⟩),
    h2.elim (fun h ↦ ⟨0, by omega, wordAt_of h⟩) (fun h ↦ ⟨1, by omega, wordAt_of h⟩), h3.imp wordAt_of wordAt_of⟩

theorem jumpTab_of {s : Stop} {t : Label} {n : Nat} {target : Nat → Label} (h : jumpTabB s t n target = true) :
    JumpTab s.data.dmem t n target := by
  simp only [jumpTabB, List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at h
  intro i hi
  obtain ⟨⟨h1, h2⟩, h3⟩ := h i hi
  refine ⟨BitVec.ofNat 32 (wordVal s (addrOf t + BitVec.ofNat 64 (4 * i)) 4), ?_, h3⟩
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h2]
  exact wordAt_of h1

theorem hrkImage_of {s : Stop} (h : hrkImageB s = true) : HrkImage s.data := by
  simp only [hrkImageB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  exact ⟨by rw [Stop.rsp_data]; exact h1, fun w hw ↦ gotApart_of (h2 w hw), slotBound_of h3, jumpTab_of h4, jumpTab_of h5,
    mappedAt_of h6, mappedAt_of h7, h8⟩

theorem randomInit_of {R : Rec} {s : Stop} {tl : List (BitVec 64 × Nat)} {S : Nat} (h : randomInitB R s tl S = true) : RandomInit S (s.σT R tl) s.data := by
  simp only [randomInitB, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := h
  refine ⟨randomStatics_of h1, wordAt_of h2, wordAt_of h3,
    ⟨fun l hl ↦ slotBound_of (h4 l hl), h5.imp slotBound_of wordAt_of⟩, h6.imp fun h ↦ apart_of h,
    fun w hw r hr ↦ apart_of (h7 w hw r hr), fun r hr ↦ ?_, hrkImage_of h9⟩
  obtain ⟨⟨hn, hl⟩, ho⟩ := h8 r hr
  exact ⟨noWrap_of hn, fun i hi ↦ let t := ownedOffT_of ho _ (inRange_add hl hi); ⟨t.2, t.1⟩⟩

omit [Kraken.Labels] in
theorem byteIs_of {s : Stop} {a : BitVec 64} {v : UInt8} (h : byteIsB s a v = true) : s.data.dmem.get? a = some v := by
  simp only [byteIsB, Bool.and_eq_true, beq_iff_eq] at h
  rw [Stop.dmem_data, toMem_get? h.1, h.2]

theorem topoImageRest_of {R : Rec} {s : Stop} {tl : List (BitVec 64 × Nat)} {S : Nat} {tb : BitVec 64} (h : topoImageRestB R s tl S tb = true) :
    TopoImageRest S (s.σT R tl) tb s.data := by
  simp only [topoImageRestB, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, decide_eq_true_eq, List.mem_range, and_assoc] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩ := h
  refine ⟨fun r hr ↦ ?_, fun l hl ↦ slotBound_of (h2 l hl), h3.imp slotBound_of wordAt_of, h4, h5, h6,
    fun l hl ↦ byteIs_of (h7 l hl), fun i hi ↦ ?_, bytes_of h9, bytes_of h10, bytes_of h11, fun t ht ↦ bytes_of (h12 t ht),
    fun v hv ↦ ?_, wordAt_of h14, fun i hi ↦ wordAt_of (h15 i hi), wordAt_of h16, jumpTab_of h17, jumpTab_of h18⟩
  · obtain ⟨hm, hn, ho, hl⟩ := h1 r hr
    refine ⟨mappedAt_of hm, noWrap_of hn, fun p hp ↦ ?_⟩
    have := ownedOffT_of ho p hp
    have hq := regionsApart_of hl p ⟨_, List.mem_singleton_self _, hp⟩
    exact ⟨this.2, this.1, fun hin ↦ hq ⟨_, List.mem_cons_self .., hin⟩,
      fun ⟨r', hr', hin⟩ ↦ hq ⟨r', List.mem_cons_of_mem _ hr', hin⟩⟩
  · have := h8 i hi
    have e : topoMountFns[i] = topoMountWord i := by
      simp [topoMountWord, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    rw [e]
    exact wordAt_of this
  · have := h13 v hv
    exact ⟨wordAt_of this.1, wordAt_of this.2⟩

/-- **`TopoImage` from `TopoImageRest` and its two parts on `KEYS`' `tls_index`.** So the check leaves out exactly those two. -/
theorem topoImage_of_rest {S : Nat} {σ : RtState} {tb : BitVec 64} {m : MachineData} (h : TopoImageRest S σ tb m)
    (hr : ReadClause S σ tb m ((Kraken.label! keysTlsIndexLabel).toBitVec, 16))
    (hw : WordAt m.dmem ((Kraken.label! keysTlsIndexLabel).toBitVec + 8#64) 8 0) : TopoImage S σ tb m := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩ := h
  refine ⟨fun r hr' ↦ ?_, h2, h3, hw, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩
  simp only [topoImageReads, List.mem_append] at hr'
  rcases hr' with (hA | ht) | hB
  · exact h1 r (List.mem_append_left _ hA)
  · rw [List.mem_singleton.mp ht]; exact hr
  · exact h1 r (List.mem_append_right _ hB)

theorem topoImage_of {R : Rec} {s : Stop} {tl : List (BitVec 64 × Nat)} {S : Nat} {tb : BitVec 64}
    (h : topoImageB R s tl S tb = true) : TopoImage S (s.σT R tl) tb s.data := by
  simp only [topoImageB, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine topoImage_of_rest (topoImageRest_of h1) ?_ (wordAt_of h3)
  obtain ⟨⟨⟨hm, hn⟩, ho⟩, hl⟩ := h2
  refine ⟨mappedAt_of hm, noWrap_of hn, fun p hp ↦ ?_⟩
  have := ownedOffT_of ho p hp
  have hq := regionsApart_of hl p ⟨_, List.mem_singleton_self _, hp⟩
  exact ⟨this.2, this.1, fun hin ↦ hq ⟨_, List.mem_cons_self .., hin⟩,
    fun ⟨r', hr', hin⟩ ↦ hq ⟨r', List.mem_cons_of_mem _ hr', hin⟩⟩

end

end

end ProverX64V3Clmul.Runtime.RealRun
