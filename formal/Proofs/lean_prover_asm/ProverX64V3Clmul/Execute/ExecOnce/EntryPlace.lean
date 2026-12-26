module

public import Bridge.ProverAsm.StatementX64.Image
public import ProverAsm.Runtime.Ranges
public import ProverAsm.Runtime.Bytes
public import ProverX64V3Clmul.Execute.ExecOnce.EntryTables

/-!
# Where the image's read-only tables lie at an entry

`EntryCtx` is what the end statements give of an entry's state for this: the image at the call (`ImageApart`),
the live blocks (`LiveApart`), the stack, and objects `objs` inside the call's objects (`CallObjects`).
`ImgPlace` is what `ExecOnceStatics` asks of one region but its place against `bounded_dlog`'s `TABLE`:

- `EntryCtx.place`: a region inside one of the image's (`InImage`) is so placed;
- `offTable_of_ro`: a region inside a read-only or relocated table (`InRo`) is apart from `TABLE`, a static
  (`ImageSectionsApart`). That fact is not about the `tls_index` words, which are the image's regions too.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier ProverAsm.Statement.X64
open NativeRustcX64.BinaryBridge (RelroItem)
open ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.WalkMem

@[expose] public section

/-! ## Ranges -/

/-- Two ranges, neither empty nor wrapping around, that share no byte are apart. -/
theorem apart_of_disjoint {a b : BitVec 64} {n k : Nat} (ha : NoWrap a n) (hb : NoWrap b k)
    (hn : 0 < n) (hk : 0 < k) (h : ∀ i < n, ¬ InRange b k (a + BitVec.ofNat 64 i)) : Apart a n b k := by
  unfold NoWrap at ha hb
  unfold Apart
  rcases Nat.lt_or_ge b.toNat (a.toNat + n) with h1 | h1
  swap
  · exact .inl h1
  rcases Nat.lt_or_ge a.toNat (b.toNat + k) with h2 | h2
  swap
  · exact .inr h2
  rcases Nat.le_total b.toNat a.toNat with hle | hle
  · refine absurd ((NativeRustcX64.Sym.inRange_iff hb).mpr ?_) (h 0 hn)
    rw [NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)]
    omega
  · refine absurd ((NativeRustcX64.Sym.inRange_iff hb).mpr ?_) (h (b.toNat - a.toNat) (by omega))
    rw [NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)]
    omega

/-- A call's stack and return address do not wrap around. -/
theorem entryStack_noWrap {m : MachineData} {n : Nat} (h : StackOk m n) :
    NoWrap (rspOf m - BitVec.ofNat 64 n) (n + 8) := by
  have h1 := h.1
  have h2 := h.2.1
  have hn : n < 2 ^ 64 := by omega
  unfold NoWrap
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
  omega

/-! ## Regions of the image -/

/-- The region `r`, not empty, lies at an offset inside one of the regions `rs`. -/
def InOneOf (rs : List Region) (r : Region) : Prop :=
  0 < r.2 ∧ ∃ r' ∈ rs, ∃ o, o + r.2 ≤ r'.2 ∧ r.1 = r'.1 + BitVec.ofNat 64 o

/-- The region `r` lies inside one of the image's. -/
abbrev InImage [Kraken.Labels] (r : Region) : Prop := InOneOf imageRegions r

/-- The region `r` lies inside a read-only or a relocated table. -/
abbrev InRo [Kraken.Labels] (r : Region) : Prop :=
  InOneOf (ProverAsm.Statement.tableRegions proverRodata ++ relroRegions proverRelro) r

theorem ro_sub_image [Kraken.Labels] {r : Region}
    (h : r ∈ ProverAsm.Statement.tableRegions proverRodata ++ relroRegions proverRelro) :
    r ∈ imageRegions := by
  unfold imageRegions
  rcases List.mem_append.mp h with h | h
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h))
  · exact List.mem_append_left _ (List.mem_append_right _ h)

theorem InRo.image [Kraken.Labels] {r : Region} (h : InRo r) : InImage r := by
  obtain ⟨h0, r', hr', o, ho, e⟩ := h
  exact ⟨h0, r', ro_sub_image hr', o, ho, e⟩

/-- A table of `proverRodata`, whole. -/
theorem inRo_table [Kraken.Labels] {l : Label} {bs : List UInt8} {n : Nat}
    (h : (l, bs) ∈ proverRodata) (hn : bs.length = n) (h0 : 0 < n) : InRo (addrOf l, n) := by
  subst hn
  exact ⟨h0, (addrOf l, bs.length), List.mem_append_left _
    (List.mem_map_of_mem (f := fun t : Label × List UInt8 ↦
      ((Kraken.label! t.1).toBitVec, t.2.length)) h), 0, Nat.le_of_eq (Nat.zero_add _),
    (BitVec.add_zero _).symm⟩

/-- `w` bytes at offset `o` of a table of `proverRelro` of `N` bytes. -/
theorem inRo_relroAt [Kraken.Labels] {l : Label} {items : List RelroItem} {N o w : Nat}
    (h : (l, items) ∈ proverRelro) (hN : (items.map RelroItem.size).sum = N) (ho : o + w ≤ N)
    (hw : 0 < w) : InRo (addrOf l + BitVec.ofNat 64 o, w) := by
  subst hN
  exact ⟨hw, (addrOf l, (items.map RelroItem.size).sum), List.mem_append_right _
    (List.mem_map_of_mem (f := fun t : Label × List RelroItem ↦
      ((Kraken.label! t.1).toBitVec, (t.2.map RelroItem.size).sum)) h), o, ho, rfl⟩

/-- The first `w` bytes of a table of `proverRelro` of `N` bytes. -/
theorem inRo_relro [Kraken.Labels] {l : Label} {items : List RelroItem} {N w : Nat}
    (h : (l, items) ∈ proverRelro) (hN : (items.map RelroItem.size).sum = N) (hw : w ≤ N)
    (h0 : 0 < w) : InRo (addrOf l, w) := by
  have := inRo_relroAt (o := 0) h hN (by rw [Nat.zero_add]; exact hw) h0
  rwa [BitVec.add_zero] at this

/-- `IN_TASK`'s `tls_index` is one of the image's regions. -/
theorem inTask_image [Kraken.Labels] : InImage (addrOf inTaskTlsld, 16) := by
  refine ⟨Nat.succ_pos 15, (addrOf inTaskTlsld, 16), ?_, 0, Nat.le_of_eq (Nat.zero_add _),
    (BitVec.add_zero _).symm⟩
  unfold imageRegions ProverAsm.Statement.tlsIndexRegions
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
    (List.mem_map_of_mem (f := fun t : BitVec 64 ↦ (t, 16)) (List.mem_map_of_mem inTaskTlsld_mem)))))

/-! ## Their places -/

/-- **A region's place** for `ExecOnceStatics`, but against `TABLE`: data memory, not wrapping around, apart
from the GOT slots, none of the runtime's, apart from the stack `stk`, the objects `objs` and every live
block. -/
structure ImgPlace [Kraken.Labels] (σ : RtState) (d : DataMem) (stk : Region) (objs : List Region)
    (r : Region) : Prop where
  mapped : Mapped d r.1 r.2
  noWrap : NoWrap r.1 r.2
  got : GotApart r.1 r.2
  own : ∀ i < r.2, ¬ σ.own (r.1 + BitVec.ofNat 64 i)
  offStack : Apart r.1 r.2 stk.1 stk.2
  offObjs : ∀ q ∈ objs, Apart r.1 r.2 q.1 q.2
  offLive : ∀ b ∈ σ.live, Apart r.1 r.2 b.1 b.2

/-- **What an entry's state gives of the image's place** (both entries', `unit` `1` or `8`): the image at the
call (`EntryImg`'s first part), the live blocks (`RtPre`'s), the stack, and each of `objs` neither empty nor
wrapping around, inside the call's objects. -/
structure EntryCtx [Kraken.Labels] (σ : RtState) (m : MachineData) (stackSize unit : Nat)
    (R : BitVec 64 → Prop) (buf : BitVec 64) (cap : Nat) (objs : List Region) : Prop where
  img : ImageApart σ m stackSize unit R buf cap
  live : LiveApart σ m.dmem
  stack : StackOk m stackSize
  objs : ∀ q ∈ objs, 0 < q.2 ∧ NoWrap q.1 q.2 ∧
    ∀ p, InRange q.1 q.2 p → CallObjects m stackSize unit R buf cap p

/-- **A region of the image, placed at an entry.** -/
theorem EntryCtx.place [Kraken.Labels] {σ : RtState} {m : MachineData} {stackSize unit : Nat}
    {R : BitVec 64 → Prop} {buf : BitVec 64} {cap : Nat} {objs : List Region}
    (h : EntryCtx σ m stackSize unit R buf cap objs) {r : Region} (hr : InImage r) :
    ImgPlace σ m.dmem (stackRegion m stackSize) objs r := by
  obtain ⟨hpos, r', hr', o, ho, e⟩ := hr
  obtain ⟨hmap, hnw, hgot, hoff⟩ := h.img.1.1 r' hr'
  have hb : ∀ i, r.1 + BitVec.ofNat 64 i = r'.1 + BitVec.ofNat 64 (o + i) := fun i ↦ by
    rw [e, ProverAsm.Runtime.add_ofNat_add]
  have hnwr : NoWrap r.1 r.2 := by
    unfold NoWrap at hnw ⊢
    rw [e, NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)]
    omega
  have hcall : ∀ i < r.2, ¬ CallObjects m stackSize unit R buf cap (r.1 + BitVec.ofNat 64 i) :=
    fun i hi ↦ h.img.2.1 _ ⟨r', hr', by
      rw [hb i]
      exact ProverAsm.Runtime.inRange_add (by omega)⟩
  have hstk : Apart r.1 r.2 (rspOf m - BitVec.ofNat 64 stackSize) (stackSize + 8) :=
    apart_of_disjoint hnwr (entryStack_noWrap h.stack) hpos (by omega) fun i hi hs ↦
      hcall i hi (.inr (.inr (.inr hs)))
  refine
    { mapped := fun i hi ↦ ?_
      noWrap := hnwr
      got := fun l hl i hi hin ↦ ?_
      own := fun i hi ↦ ?_
      offStack := hstk
      offObjs := fun q hq ↦ ?_
      offLive := fun b hb' ↦ ?_ }
  · rw [hb i]
    exact hmap (o + i) (by omega)
  · rw [e] at hin
    exact hgot l hl i hi (ProverAsm.Runtime.InRange.of_off hnw ho hin)
  · rw [hb i]
    exact (hoff (o + i) (by omega)).1
  · obtain ⟨hp, hn, hc⟩ := h.objs q hq
    exact apart_of_disjoint hnwr hn hpos hp fun i hi hs ↦ hcall i hi (hc _ hs)
  · obtain ⟨-, hn, -, -, hp, -⟩ := h.live.2.2 b hb'
    refine apart_of_disjoint hnwr hn hpos hp fun i hi hs ↦ ?_
    rw [hb i] at hs
    exact (hoff (o + i) (by omega)).2 b hb' hs

/-- `TABLE` is one of the statics' regions. -/
theorem table_data [Kraken.Labels] : (addrOf tableLabel, tableBytes) ∈ relroRegions proverData := by
  obtain ⟨t, ht, hl, hn⟩ := table_mem
  rw [← hl, ← hn]
  exact List.mem_map_of_mem (f := fun t : Label × List RelroItem ↦
    ((Kraken.label! t.1).toBitVec, (t.2.map RelroItem.size).sum)) ht

/-- **A region of a read-only or relocated table is apart from `TABLE`** (`ImageSectionsApart`). -/
theorem offTable_of_ro [Kraken.Labels] {σ : RtState} {d : DataMem} (h : ImageSafe σ d) {r : Region}
    (hr : InRo r) : Apart r.1 r.2 (addrOf tableLabel) tableBytes := by
  obtain ⟨hpos, r', hr', o, ho, e⟩ := hr
  have hnw := (h.1 r' (ro_sub_image hr')).2.1
  have hT := table_data
  have hTnw : NoWrap (addrOf tableLabel) tableBytes := by
    refine (h.1 (addrOf tableLabel, tableBytes) ?_).2.1
    unfold imageRegions
    exact List.mem_append_right _ hT
  have hnwr : NoWrap r.1 r.2 := by
    unfold NoWrap at hnw ⊢
    rw [e, NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)]
    omega
  refine apart_of_disjoint hnwr hTnw hpos (by decide) fun i hi hs ↦ ?_
  have hin : InRange r'.1 r'.2 (r.1 + BitVec.ofNat 64 i) := by
    rw [e, ProverAsm.Runtime.add_ofNat_add]
    exact ProverAsm.Runtime.inRange_add (by omega)
  rcases List.mem_append.mp hr' with h0 | h0
  · exact h.2.1 _ ⟨r', h0, hin⟩ ⟨_, List.mem_append_right _ hT, hs⟩
  · exact h.2.2.1 _ ⟨r', List.mem_append_right _ h0, hin⟩ ⟨_, hT, hs⟩

end

end ProverX64V3Clmul.Execute.ExecOnce
