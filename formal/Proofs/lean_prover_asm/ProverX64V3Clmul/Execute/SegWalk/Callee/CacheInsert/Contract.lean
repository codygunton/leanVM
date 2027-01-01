module

public import ProverX64V3Clmul.Execute.SegWalk.Cache
public import ProverX64V3Clmul.Execute.SegWalk.Step
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# The cache insert on a segment's machine (x86-64)

`SegMem.gNote`'s covered branch inserts `g^k`'s exponent into the segment's cache
(`HashMap<u64, u32>` at `192`) by `HashMap::insert` (`CacheInsertSpec`,
`Execute/SegWalk/Held.lean`).
`cacheInsert_seg` states that call on the segment's machine: from `SegCallPre` with RDI the cache's
header, it returns with `SegCallPost` of the machine whose cache maps the key to the exponent
(`cacheNote`), or stops.

The argument: the insert's precondition (`SegOn.tablePre`) is the cache's part of `SegHeld`, with
the header in the segment and its table's block (or static group) apart from the stack. After the
insert, memory is unchanged on `SegHeld`'s footprint but in the header and the old block
(`SegOn.foot_same`: the footprint is neither the runtime's, nor on the stack, nor unmapped), the new
table is not empty, so it owns a block (`mask_ne_zero`), and `SegHeld.swap` with the old and new
cache blocks gives the machine.
-/

namespace ProverX64V3Clmul.Execute.SegWalk

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open LeanVM LeanVM.Parameters
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart' not_isNone_of_isSome toNat_add_of_lt)
open ProverAsm.Model.Segments (Segment SegMem)
open ProverAsm.Model.Hints (GPow babyTable)

@[expose] public section

/-- **The machine after the cache insert** of the key `k` and the exponent `e`: the cache maps
`k`'s word to `e` (`SegMem.gNote`'s covered branch, for `k` the power and `e` its exponent). -/
def cacheNote (s : SegMem GPow) (k : UInt64) (e : UInt32) : SegMem GPow :=
  { s with seg.cache := fun y ↦ if y = ⟨k⟩ then some e.toNat else s.seg.cache y }

/-! ## Lists and ranges -/

/-- A call's stack of `S` bytes and the return address does not wrap. -/
theorem stack_noWrap {m : MachineData} {S : Nat} (h : StackOk m S) :
    NoWrap (rspOf m - BitVec.ofNat 64 S) (S + 8) := by
  obtain ⟨hle, hnw, -⟩ := h
  have hlt := (rspOf m).isLt
  have hS : (BitVec.ofNat 64 S).toNat = S := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  unfold NoWrap
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hS]; exact hle), hS]
  omega

theorem scratchRet_of_scratch {m : MachineData} {S : Nat} {p : BitVec 64} (h : scratch m S p) :
    scratchRet m S p := by
  unfold scratch scratchRet InRange at *; omega

/-- A non-empty region of a list of pairwise apart regions occurs once: erasing it removes it. -/
theorem not_mem_erase_self {l : List Region} (hl : l.Pairwise fun a b ↦ Apart a.1 a.2 b.1 b.2)
    {a : Region} (ha : 0 < a.2) : a ∉ l.erase a := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.pairwise_cons] at hl
    by_cases hx : x = a
    · subst hx
      rw [List.erase_cons_head]
      intro hm
      have := apart_self_pos (hl.1 _ hm)
      omega
    · rw [List.erase_cons_tail (by simpa using hx)]
      rintro (_ | ⟨_, hm⟩)
      · exact hx rfl
      · exact ih hl.2 hm

/-- Erasing a non-empty region from a list of pairwise apart regions. -/
theorem mem_erase_iff {l : List Region} (hl : l.Pairwise fun a b ↦ Apart a.1 a.2 b.1 b.2)
    {a b : Region} (ha : 0 < a.2) : b ∈ l.erase a ↔ b ∈ l ∧ b ≠ a := by
  constructor
  · intro hb
    refine ⟨List.mem_of_mem_erase hb, ?_⟩
    rintro rfl
    exact not_mem_erase_self hl ha hb
  · rintro ⟨h1, h2⟩
    exact (List.mem_erase_of_ne h2).2 h1

/-- An allocated table's block is a non-empty region. -/
theorem block_pos {size : Nat} {ctrl : BitVec 64} {mask : Nat} {b : Region}
    (hb : b ∈ HashTable.block size ctrl mask) : 0 < b.2 := by
  unfold HashTable.block at hb
  split at hb
  · simp at hb
  · simp only [List.mem_singleton] at hb
    subst hb
    dsimp only
    omega

/-- An allocated table's block is one region or none. -/
theorem block_pairwise {size : Nat} {ctrl : BitVec 64} {mask : Nat} {R : Region → Region → Prop} :
    (HashTable.block size ctrl mask).Pairwise R := by
  unfold HashTable.block
  split <;> simp

/-- **A table that holds a key is not the empty one.** -/
theorem mask_ne_zero {K V : Type} [DecidableEq K] {hash : K → Nat} {t : HashTable.RawTable K V}
    {mp : K → Option V} (h : t.Rep hash mp) {k : K} {v : V} (hk : mp k = some v) : t.mask ≠ 0 := by
  intro hm
  obtain ⟨_, -, j, -, hfull, -⟩ := h.reach k v hk
  rw [hm, Nat.and_zero] at hfull
  unfold HashTable.RawTable.Full at hfull
  rw [(h.empty hm).2.2 0 (by decide)] at hfull
  exact absurd hfull (by decide)

/-! ## The footprint across a call -/

section foot

variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ σ' : RtState} {sa : BitVec 64} {h : SegHdrs}
  {s : SegMem GPow} {pg : Nat → BitVec 64} {pgt ga : BitVec 64} {n : Nat} {gh : GPowHdr}
  {tb : Option GPowHdr} {m m' : MachineData}

/-- **A byte of `SegHeld`'s footprint** is not the runtime's, not on the call's stack, and data
memory. -/
theorem SegOn.foot (O : SegOn rt S σ sa h s pg pgt ga n gh tb m) {p : BitVec 64}
    (hp : Foot sa h s pg pgt ga n gh tb p) :
    ¬ σ.own p ∧ ¬ scratchRet m S p ∧ (m.dmem.get? p).isSome := by
  have H := O.held
  have hst := stack_noWrap O.rt.1
  have offStack : ∀ {x : Region}, NoWrap x.1 x.2 →
      Apart x.1 x.2 (rspOf m - BitVec.ofNat 64 S) (S + 8) → InRange x.1 x.2 p →
        ¬ scratchRet m S p :=
    fun hnw hap hx ↦ not_inRange_of_apart' hnw hst hap hx
  rcases hp with ⟨x, hx, hpx⟩ | hT | ⟨c, hc, hpc⟩
  · refine ⟨H.notOwned p ⟨x, hx, hpx⟩, offStack (H.disj.1 x hx) (O.stack x hx) hpx, ?_⟩
    have hm : Mapped m.dmem x.1 x.2 := by
      by_cases hf : x ∈ (sa, segBytes) :: (ga, gpowBytes) :: (pgt, 8 * n) :: pageRegs pg n
      · exact H.mapped x hf
      · have : x ∈ h.blocks ∨ x ∈ gh.blocks s.mem.g := by
          simp only [segRegions, List.cons_append, List.mem_cons, List.mem_append] at hx hf
          tauto
        rcases this with hb | hb
        · exact (H.live x hb).2.1
        · exact (H.gLive x hb).2.1
    exact mapped_byte hm hpx
  · have hTa := H.table
    rcases hT with hpT | ⟨x, rfl, b, hb, hpb⟩
    · exact ⟨hTa.2.2.1 p ⟨_, List.mem_cons_self, hpT⟩,
        offStack (x := (addrOf tableLabel, tableBytes)) hTa.2.1 O.tableOff.1 hpT,
        mapped_byte hTa.1 hpT⟩
    · have hbl := hTa.2.2.2.2.2.2.2.1 b hb
      exact ⟨not_own_of_live O.rt.2.2.1 hbl.1 hpb, offStack hbl.2.2 (O.tableOff.2 x rfl b hb) hpb,
        mapped_byte hbl.2.1 hpb⟩
  · obtain ⟨hnw, hm, ho, -, -, -, -⟩ := H.empty c hc
    exact ⟨ho p ⟨_, List.mem_cons_self, hpc⟩,
      offStack (x := (c, 16)) hnw (O.emptyStack c hc) hpc, mapped_byte hm hpc⟩

/-- **A call keeps `SegHeld`'s footprint** but in what it is given. -/
theorem SegOn.foot_same (O : SegOn rt S σ sa h s pg pgt ga n gh tb m) {G Gr : BitVec 64 → Prop}
    (hr : RtPostRel rt S σ σ' G Gr m m') {p : BitVec 64} (hp : Foot sa h s pg pgt ga n gh tb p)
    (hG : ¬ G p) : m'.dmem.get? p = m.dmem.get? p := by
  obtain ⟨ho, hs, hm⟩ := O.foot hp
  refine hr.2.2.2.1 p fun hh ↦ ?_
  rcases hh with hh | hh | hh | hh
  · exact ho hh
  · exact hs (scratchRet_of_scratch hh)
  · exact hG hh
  · exact not_isNone_of_isSome hm hh

end foot

/-! ## The insert's precondition -/

section pre

variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ : RtState} {sa : BitVec 64} {h : SegHdrs}
  {s : SegMem GPow} {pg : Nat → BitVec 64} {pgt ga : BitVec 64} {n : Nat} {gh : GPowHdr}
  {tb : Option GPowHdr} {m : MachineData}

omit [Kraken.Labels] in
/-- The cache's header is in the segment. -/
theorem hdr_seg {p : BitVec 64} (hnwS : NoWrap sa segBytes) (hp : InRange (sa + 192#64) 32 p) :
    InRange sa segBytes p :=
  inRange_of_off (o := 192) (k := 32) hnwS (by decide) hp

omit [Kraken.Labels] in
/-- A region apart from the segment is apart from the cache's header. -/
theorem hdr_apart {y : Region} (hnwS : NoWrap sa segBytes) (hy : NoWrap y.1 y.2) (hpos : 0 < y.2)
    (hap : Apart sa segBytes y.1 y.2) : Apart (sa + 192#64) 32 y.1 y.2 := by
  have hnwH : NoWrap (sa + 192#64) 32 := by
    unfold NoWrap segBytes at hnwS; unfold NoWrap
    rw [toNat_add_of_lt (i := 192) (by omega)]; omega
  exact apart_of_bytes (x := (sa + 192#64, 32)) hnwH hy (Nat.succ_pos _) hpos fun p hp hpy ↦
    not_inRange_of_apart' hnwS hy hap (hdr_seg hnwS hp) hpy

omit [Kraken.Labels] in
/-- Two 16-byte regions at different 16-aligned addresses, neither wrapping, are apart. -/
theorem apart_aligned16 {a b : BitVec 64} (ha : a.toNat % 16 = 0) (hb : b.toNat % 16 = 0)
    (hne : a ≠ b) : Apart a 16 b 16 := by
  have : a.toNat ≠ b.toNat := fun e ↦ hne (BitVec.eq_of_toNat_eq e)
  unfold Apart; omega

omit [Kraken.Labels] in
/-- The cache insert's pools: 16 bytes each, their first byte not `EMPTY`. -/
theorem cachePools_bytes {q : Label × List UInt8} (hq : q ∈ cachePools) :
    q.2.length = 16 ∧ ∃ h0 : 0 < q.2.length, q.2[0] ≠ 0xFF := by
  simp only [cachePools, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl <;> exact ⟨by simp, by simp, by decide⟩

/-- **The cache insert's precondition** (`TablePre`) on the segment's machine, RDI the cache's
header, `mp` the map the cache's table holds. -/
theorem SegOn.tablePre (O : SegOn rt S σ sa h s pg pgt ga n gh tb m) (hr : CallRule m)
    (hrdi : reg m .rdi = sa + 192#64) {mp : UInt64 → Option UInt32}
    (hRep : h.cx.t.Rep foldHash64 mp) :
    HashTable.TablePre 16 (HashTable.bytesE enc64) foldHash64 SegWalk.cachePools (fun _ ↦ True) rt
      S σ h.cx.ctrl h.cx.t mp m := by
  have H := O.held
  have hnwS : NoWrap sa segBytes := H.disj.1 _ List.mem_cons_self
  have hst := stack_noWrap O.rt.1
  have hSst : Apart sa segBytes (rspOf m - BitVec.ofNat 64 S) (S + 8) :=
    O.stack _ List.mem_cons_self
  have hapS : ∀ r ∈ (ga, gpowBytes) :: (pgt, 8 * n) :: pageRegs pg n ++ h.blocks ++
      gh.blocks s.mem.g, Apart sa segBytes r.1 r.2 := (List.pairwise_cons.mp H.disj.2).1
  have hcb : ∀ b ∈ cacheBlock h, b ∈ h.blocks := fun b hb ↦ by rw [blocks_cache h]; simp [hb]
  have hRT := H.full.cache.1
  obtain ⟨hpa, hpd, hcp⟩ := O.cachePools
  -- A pool: not wrapping, 16 bytes, off the stack, not the runtime's, apart from the regions.
  have pool : ∀ r ∈ HashTable.poolRegions SegWalk.cachePools, NoWrap r.1 r.2 ∧ r.2 = 16 ∧
      Apart r.1 r.2 (rspOf m - BitVec.ofNat 64 S) (S + 8) ∧
      (∀ i < r.2, ¬ σ.own (r.1 + BitVec.ofNat 64 i)) ∧
      ∀ r' ∈ segRegions sa ga pgt n pg h gh s.mem.g, Apart r.1 r.2 r'.1 r'.2 := fun r hr ↦ by
    obtain ⟨⟨hnw, hst', hown⟩, hr'⟩ := hcp r hr
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hr
    exact ⟨hnw, (cachePools_bytes hq).1, hst', hown, hr'⟩
  -- What the table reads besides its header: one region, apart from the segment, the stack and
  -- the pools.
  obtain ⟨y, hy, hynw, hypos, hyS, hySt, hyP⟩ : ∃ y : Region,
      HashTable.regions 16 h.cx.ctrl h.cx.t.mask = [y] ∧ NoWrap y.1 y.2 ∧ 0 < y.2 ∧
        Apart sa segBytes y.1 y.2 ∧ Apart y.1 y.2 (rspOf m - BitVec.ofNat 64 S) (S + 8) ∧
        ∀ r ∈ HashTable.poolRegions SegWalk.cachePools, Apart y.1 y.2 r.1 r.2 := by
    by_cases hm : h.cx.t.mask = 0
    · have hc : h.cx.ctrl ∈ emptyCtrls h := by simp [emptyCtrls, hm]
      obtain ⟨hnw, -, -, -, hap, -, hff⟩ := H.empty _ hc
      refine ⟨(h.cx.ctrl, 16), by simp [HashTable.regions, hm], hnw, Nat.succ_pos _,
        Hints.apart_symm (hap _ List.mem_cons_self), O.emptyStack _ hc, fun r hr ↦ ?_⟩
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hr
      obtain ⟨hl, h0, hne⟩ := cachePools_bytes hq
      dsimp only
      rw [hl]
      refine apart_aligned16 hRT.align (hpa q hq).2 fun e ↦ hne ?_
      have h1 := hff 0 (by simp)
      have h2 := (hpa q hq).1 0 h0
      rw [← e] at h2
      rw [h1] at h2
      simpa using h2.symm
    · obtain ⟨y, hy⟩ : ∃ y : Region, cacheBlock h = [y] :=
        ⟨(h.cx.ctrl - BitVec.ofNat 64 (HashTable.ctrlOff 16 (h.cx.t.mask + 1)),
          HashTable.ctrlOff 16 (h.cx.t.mask + 1) + h.cx.t.mask + 1 + 16),
          by simp [cacheBlock, HashTable.block, hm]⟩
      have hyb : y ∈ h.blocks := hcb y (by simp [hy])
      have hyR : y ∈ segRegions sa ga pgt n pg h gh s.mem.g := mem_segRegions hyb
      exact ⟨y, by simpa [HashTable.regions, hm] using hy, H.disj.1 y hyR, H.pos y hyb,
        hapS y (by simp [hyb]), O.stack y hyR,
        fun r hr ↦ Hints.apart_symm ((pool r hr).2.2.2.2 y hyR)⟩
  have hnwH : NoWrap (sa + 192#64) 32 := by
    unfold NoWrap segBytes at hnwS; unfold NoWrap
    rw [toNat_add_of_lt (i := 192) (by omega)]; omega
  refine ⟨hr, O.rt, hrdi ▸ hRT.toBy, hRep, fun b hb ↦ H.live b (hcb b hb), hpa, ?_, ?_, ?_,
    trivial⟩
  · rw [hrdi, hy]
    refine ⟨fun r hr ↦ ?_, ?_⟩
    · simp only [List.mem_cons, List.cons_append] at hr
      rcases hr with rfl | rfl | rfl | hr
      · exact hnwH
      · exact hst
      · exact hynw
      · exact (pool r hr).1
    · simp only [List.cons_append]
      refine List.Pairwise.cons (fun r hr ↦ ?_) (List.Pairwise.cons (fun r hr ↦ ?_)
        (List.Pairwise.cons (fun r hr ↦ hyP r hr) hpd.2))
      · simp only [List.mem_cons] at hr
        rcases hr with rfl | rfl | hr
        · exact hdr_apart (y := stackRegion m S) hnwS hst (by unfold stackRegion; omega) hSst
        · exact hdr_apart hnwS hynw hypos hyS
        · obtain ⟨hnw, h16, -, -, hr'⟩ := pool r hr
          exact hdr_apart hnwS hnw (by omega) (Hints.apart_symm (hr' _ List.mem_cons_self))
      · simp only [List.mem_cons] at hr
        rcases hr with rfl | hr
        · exact Hints.apart_symm hySt
        · exact Hints.apart_symm (pool r hr).2.2.1
  · rw [hrdi]
    rintro p ⟨r, hr, hp⟩
    simp only [List.mem_cons] at hr
    rcases hr with rfl | hr
    · exact H.notOwned p ⟨_, List.mem_cons_self, hdr_seg hnwS hp⟩
    · have := (pool r hr).2.2.2.1 _ (show (p - r.1).toNat < r.2 from hp)
      rwa [base_off] at this
  · rw [hrdi]
    exact fun l hl i hi hp ↦ H.got _ List.mem_cons_self l hl i hi (hdr_seg hnwS hp)

end pre

/-! ## After the insert -/

section post

variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ : RtState} {sa : BitVec 64} {h : SegHdrs}
  {s : SegMem GPow} {pg : Nat → BitVec 64} {pgt ga : BitVec 64} {n : Nat} {gh : GPowHdr}
  {tb : Option GPowHdr} {m m' : MachineData}

/-- **The machine after the cache insert**: from the insert's `TablePost` (with `mp` the map the
old table held, the segment's cache), the call's `SegCallPost` of `cacheNote`. -/
theorem SegOn.cacheInsert_post (O : SegOn rt S σ sa h s pg pgt ga n gh tb m)
    (hrdi : reg m .rdi = sa + 192#64) {mp : UInt64 → Option UInt32}
    (hmp : ∀ k, (mp k).map UInt32.toNat = s.seg.cache ⟨k⟩)
    (hP : HashTable.TablePost 16 (HashTable.bytesE enc64) foldHash64 0 rt S σ h.cx.ctrl h.cx.t
      (fun k ↦ if k = (cacheArgs m).1 then some (cacheArgs m).2 else mp k) m m')
    (hhk : HoleKept m m') :
    SegCallPost rt S σ sa h s pg pgt ga n gh tb (cacheNote s (cacheArgs m).1 (cacheArgs m).2)
      (fun _ ↦ False) (fun _ _ ↦ True) m m' := by
  obtain ⟨hdf, σ', ctrl', t', hrt, hown, hat, hrep', -, hbl', hlive, hmv, -, -⟩ := hP
  have H := O.held
  have hnwS : NoWrap sa segBytes := H.disj.1 _ List.mem_cons_self
  have hb := blocks_cache h
  have hb' : (({ h with cx := ⟨ctrl', t'⟩ } : SegHdrs)).blocks =
      blocksBeforeCache h ++ HashTable.block 16 ctrl' t'.mask ++ h.lv := blocks_cache _
  have hm' : t'.mask ≠ 0 :=
    mask_ne_zero hrep' (k := (cacheArgs m).1) (v := (cacheArgs m).2) (by simp)
  have hrest := H.rest_apart hb
  have oNW : ∀ q ∈ cacheBlock h, NoWrap q.1 q.2 := fun q hq ↦
    H.disj.1 q (mem_segRegions (by rw [hb]; simp [hq]))
  have hapS : ∀ r ∈ (ga, gpowBytes) :: (pgt, 8 * n) :: pageRegs pg n ++ h.blocks ++
      gh.blocks s.mem.g, Apart sa segBytes r.1 r.2 := (List.pairwise_cons.mp H.disj.2).1
  -- Memory is kept on the footprint but in the header and the old block.
  have hag0 : ∀ p, Foot sa h s pg pgt ga n gh tb p → ¬ InRange (sa + 192#64) 32 p →
      ¬ InRegions (cacheBlock h) p → m'.dmem.get? p = m.dmem.get? p := fun p hp h1 h2 ↦
    O.foot_same hrt hp fun hG ↦ by
      rcases hG with hG | hG
      · rw [hrdi] at hG; exact h1 hG
      · exact h2 hG
  -- A region apart from the segment and the old block is kept.
  have agX : ∀ x ∈ segRegions sa ga pgt n pg h gh s.mem.g, Apart sa segBytes x.1 x.2 →
      (∀ q ∈ cacheBlock h, Apart x.1 x.2 q.1 q.2) → ∀ p, InRange x.1 x.2 p →
        m'.dmem.get? p = m.dmem.get? p := fun x hx hS hO p hp ↦
    hag0 p (.inl ⟨x, hx, hp⟩)
      (fun hh ↦ not_inRange_of_apart' hnwS (H.disj.1 x hx) hS (hdr_seg hnwS hh) hp)
      (not_inRegions_of_apart (H.disj.1 x hx) oNW hO hp)
  have agF : ∀ x ∈ (ga, gpowBytes) :: (pgt, 8 * n) :: pageRegs pg n ++ gh.blocks s.mem.g,
      ∀ p, InRange x.1 x.2 p → m'.dmem.get? p = m.dmem.get? p := fun x hx ↦ by
    simp only [List.cons_append, List.mem_cons, List.mem_append] at hx
    exact agX x (by simp only [segRegions, List.cons_append, List.mem_cons, List.mem_append]; tauto)
      (hapS x (by simp only [List.cons_append, List.mem_cons, List.mem_append]; tauto))
      (hrest x (by simp only [fixedRegs, List.cons_append, List.mem_cons, List.mem_append]; tauto))
  -- The new cache.
  have hcache : CacheAt m'.dmem (sa + 192#64) ⟨ctrl', t'⟩
      (cacheNote s (cacheArgs m).1 (cacheArgs m).2).seg.cache := by
    refine ⟨hrdi ▸ hat.toAt, _, hrep', fun k ↦ ?_⟩
    by_cases hk : k = (cacheArgs m).1
    · subst hk; simp [cacheNote]
    · simp [cacheNote, hk, hmp k]
  have full := SegFullAt.of_cacheInsert H hag0 hcache
  -- The cells the segment reads.
  have hcells : ∀ k < pageCells * n,
      segReads (cacheNote s (cacheArgs m).1 (cacheArgs m).2).seg k = true →
        CellAt m'.dmem (cellAddr pg k) (s.mem.cells k) := fun k hk' hr ↦ by
    have hpk : k / pageCells < n := by
      rw [Nat.div_lt_iff_lt_mul (by decide)]; rw [Nat.mul_comm]; exact hk'
    have hpr : (pg (k / pageCells), cellBytes * pageCells) ∈ pageRegs pg n :=
      List.mem_map.2 ⟨_, List.mem_range.2 hpk, rfl⟩
    have hag' : AgreeAt m.dmem m'.dmem (pg (k / pageCells)) (cellBytes * pageCells) :=
      AgreeAt.of_inRange (agF (pg (k / pageCells), cellBytes * pageCells) (by simp [hpr]))
    exact CellAt.agree (H.cells k hk' hr) (hag'.sub (o := cellBytes * (k % pageCells)) (k := 32) (by
        unfold cellBytes pageCells
        have := Nat.mod_lt k (show 0 < 65536 by decide); omega))
  -- `TABLE` and its blocks are kept.
  have agT : ∀ p, TableMem tb p → m'.dmem.get? p = m.dmem.get? p := fun p hp ↦ by
    have hT := H.table
    obtain ⟨x, hxnw, hxS, hpx⟩ : ∃ x : Region, NoWrap x.1 x.2 ∧
        (∀ r ∈ segRegions sa ga pgt n pg h gh s.mem.g, Apart r.1 r.2 x.1 x.2) ∧
          InRange x.1 x.2 p := by
      rcases hp with hp | ⟨y, rfl, b, hb, hpb⟩
      · exact ⟨(addrOf tableLabel, tableBytes), hT.2.1, fun r hr ↦ (H.offTable r hr).1, hp⟩
      · exact ⟨b, hT.2.2.2.2.2.2.2.2.1.1 b (List.mem_cons_of_mem _ hb),
          fun r hr ↦ (H.offTable r hr).2 y rfl b hb, hpb⟩
    exact hag0 p (.inr (.inl hp))
      (fun hh ↦ not_inRange_of_apart' hnwS hxnw (hxS _ List.mem_cons_self) (hdr_seg hnwS hh) hpx)
      (not_inRegions_of_apart hxnw oNW
        (fun q hq ↦ Hints.apart_symm (hxS q (mem_segRegions (by rw [hb]; simp [hq])))) hpx)
  -- The empty tables' static groups.
  have hemp : ∀ c ∈ emptyCtrls { h with cx := ⟨ctrl', t'⟩ }, c ∈ emptyCtrls h := fun c hc ↦ by
    unfold emptyCtrls at hc ⊢
    dsimp only at hc
    simp only [hm', ↓reduceIte, List.append_nil] at hc
    exact List.mem_append_left _ hc
  have agE : ∀ c ∈ emptyCtrls h, ∀ p, InRange c 16 p → m'.dmem.get? p = m.dmem.get? p :=
    fun c hc p hp ↦ by
      obtain ⟨hnw, -, -, -, hap, -⟩ := H.empty c hc
      exact hag0 p (.inr (.inr ⟨c, hc, hp⟩))
        (fun hh ↦ not_inRange_of_apart' hnw hnwS (hap _ List.mem_cons_self) hp (hdr_seg hnwS hh))
        (not_inRegions_of_apart (x := (c, 16)) hnw oNW
          (fun q hq ↦ hap q (mem_segRegions (by rw [hb]; simp [hq]))) hp)
  -- The live blocks.
  have hpw := O.rt.2.2.1.2.1
  have hlive' : ∀ b, b ∈ σ'.live ↔ (b ∈ σ.live ∧ b ∉ cacheBlock h) ∨
      b ∈ HashTable.block 16 ctrl' t'.mask := fun b ↦ by
    rw [hlive.mem_iff, List.mem_append, or_comm]
    refine or_congr_left ?_
    by_cases hm : h.cx.t.mask = 0
    · simp [cacheBlock, HashTable.block, hm]
    · simp only [cacheBlock, HashTable.block, hm, ↓reduceIte, List.foldl_cons, List.foldl_nil,
        List.mem_singleton]
      exact mem_erase_iff hpw (block_pos (size := 16) (ctrl := h.cx.ctrl) (mask := h.cx.t.mask)
        (by simp [HashTable.block, hm]))
  have notO : ∀ x ∈ blocksBeforeCache h ++ h.lv, x ∉ cacheBlock h := fun x hx hxo ↦ by
    have hxb : x ∈ h.blocks := by rw [hb]; simp only [List.mem_append] at hx ⊢; tauto
    have := apart_self_pos (hrest x (by simp only [List.mem_append] at hx ⊢; tauto) x hxo)
    have := H.pos x hxb
    omega
  have hfr : HashTable.block 16 ctrl' t'.mask = cacheBlock h ∨
      ∀ b ∈ HashTable.block 16 ctrl' t'.mask, FreshIn σ m.dmem (cacheBlock h) b :=
    hmv.imp id fun hh b hb p hp ↦ (handed_byte (hh b hb) hp).1
  have held := SegHeld.swap (h' := { h with cx := ⟨ctrl', t'⟩ })
    (s' := cacheNote s (cacheArgs m).1 (cacheArgs m).2) O O.held.caps hb hb'
    ⟨fun b hb ↦ (hbl' b hb).2.2, block_pairwise⟩ (fun b hb ↦ block_pos hb) hfr hlive' hown
    hrt.2.2.1 hrt.2.2.2.2.2.1 hrt.1.2 hemp rfl full hcells fun p hp ↦ by
      rcases hp with hp | hp | hp | hp | ⟨c, hc, hp⟩
      · exact agF (pgt, 8 * n) (by simp) p hp
      · exact agF (ga, gpowBytes) (by simp) p hp
      · obtain ⟨x, hx, hp⟩ := hp
        exact agF x (by simp [hx]) p hp
      · exact agT p hp
      · exact agE c (hemp c hc) p hp
  have htn : tableNew tb tb = [] := by cases tb <;> rfl
  -- What the call wrote, and what the runtime owns.
  have hG : ∀ p, InRange (reg m .rdi) 32 p ∨ InRegions (cacheBlock h) p →
      SegW sa h s.seg pg n p := fun p hp ↦ by
    rcases hp with hp | ⟨q, hq, hpq⟩
    · rw [hrdi] at hp; exact .inl (hdr_seg hnwS hp)
    · exact .inr (.inl ⟨q, by rw [hb]; simp [hq], hpq⟩)
  obtain ⟨⟨hs, hk⟩, hinv, hla, hso, ho, hgs⟩ := hrt
  refine ⟨hdf, hhk, σ', { h with cx := ⟨ctrl', t'⟩ }, tb,
    ⟨⟨hs, fun p hp ↦ hk p fun hh ↦ hp (hh.imp_right fun ⟨q, hq, hpq⟩ ↦ ⟨q, by rw [hb]; simp [hq], hpq⟩)⟩,
      hinv, hla, fun p hp ↦ hso p fun hh ↦ hp ?_, fun p hp ↦ ?_, hgs⟩, fun p hp ↦ ?_, held,
    rfl, fun _ ↦ rfl, fun b ↦ ?_, fun b hbm ↦ ?_, by simp [htn], hemp, trivial⟩
  · rcases hh with hh | hh | hh | hh
    · exact .inl hh
    · exact .inr (.inl hh)
    · exact .inr (.inr (.inl (.inl (hG p hh))))
    · exact .inr (.inr (.inr hh))
  · rcases ho p hp with hh | hh | hh
    · exact .inl hh
    · exact .inr (.inl hh)
    · exact .inr (.inr (.inl (hG p hh)))
  · rcases hown p hp with hh | hh | ⟨q, hq, hpq⟩
    · exact .inl hh
    · exact .inr (.inl hh)
    · exact .inr (.inr ⟨q, by rw [hb]; simp [hq], hpq⟩)
  · -- `LiveSwap`
    have hA : ∀ x ∈ blocksBeforeCache h ++ h.lv, x ∈ σ.live := fun x hx ↦
      (H.live x (by rw [hb]; simp only [List.mem_append] at hx ⊢; tauto)).1
    rw [htn, List.append_nil, hlive' b, hb', hb]
    simp only [List.mem_append]
    constructor
    · rintro (⟨hl, hno⟩ | hn)
      · by_cases hx : b ∈ blocksBeforeCache h ∨ b ∈ h.lv
        · exact .inr (hx.elim (fun h1 ↦ .inl (.inl h1)) .inr)
        · exact .inl ⟨hl, fun hh ↦ hh.elim (fun hh ↦ hh.elim (fun h1 ↦ hx (.inl h1)) hno)
            fun h1 ↦ hx (.inr h1)⟩
      · exact .inr (.inl (.inr hn))
    · rintro (⟨hl, hno⟩ | ((hA1 | hn) | hC))
      · exact .inl ⟨hl, fun ho ↦ hno (.inl (.inr ho))⟩
      · exact .inl ⟨hA b (List.mem_append_left _ hA1), notO b (List.mem_append_left _ hA1)⟩
      · exact .inr hn
      · exact .inl ⟨hA b (List.mem_append_right _ hC), notO b (List.mem_append_right _ hC)⟩
  · -- each new block the old cache's or handed out
    rw [hb'] at hbm
    simp only [List.mem_append] at hbm
    rcases hbm with (hA | hn) | hC
    · exact .inl (by rw [hb]; simp [hA])
    · rcases hmv with heq | hh
      · exact .inl (by rw [hb]; simp [cacheBlock, ← heq, hn])
      · obtain ⟨h1, h2, h3⟩ := hh b hn
        refine .inr ⟨h1, h2, fun i hi ↦ ⟨?_, (h3 i hi).2⟩⟩
        rcases (h3 i hi).1 with h' | h' | ⟨q, hq, hpq⟩
        · exact .inl h'
        · exact .inr (.inl h')
        · exact .inr (.inr ⟨q, by rw [hb]; simp [cacheBlock, hq], hpq⟩)
    · exact .inl (by rw [hb]; simp [hC])

end post

/-- **The cache insert on the segment's machine** (`HashMap<u64, u32>::insert`, RDI the cache's
header at `192`, RSI the key, EDX the exponent): it returns with the machine whose cache maps the
key's word to the exponent (`cacheNote`), memory changed only in what a call on the segment writes,
or it stops. -/
theorem cacheInsert_seg [Host] {rt : Runtime} {S : Nat} (hI : CacheInsertSpec rt S) :
    ∀ σ sa h (s : SegMem GPow) pg pgt ga n gh tb, SpecOrStop (Kraken.label! cacheInsertLabel)
      (fun m ↦ SegCallPre rt S σ sa h s pg pgt ga n gh tb m ∧ reg m .rdi = sa + 192#64)
      (fun m m' ↦ SegCallPost rt S σ sa h s pg pgt ga n gh tb
        (cacheNote s (cacheArgs m).1 (cacheArgs m).2) (fun _ ↦ False) (fun _ _ ↦ True) m m') := by
  intro σ sa h s pg pgt ga n gh tb m ⟨O, hrdi⟩
  obtain ⟨mp, hRep, hmp⟩ := O.held.full.cache.2
  refine (hI σ h.cx.ctrl h.cx.t mp m (O.tablePre (.of O.align O.df) hrdi hRep)).mono fun st hst ↦ ?_
  rcases hst with ⟨hpc, hrsp, hpost, hhk⟩ | hstop
  · exact .inl ⟨hpc, hrsp, O.cacheInsert_post hrdi hmp hpost hhk⟩
  · exact .inr hstop

end

end ProverX64V3Clmul.Execute.SegWalk
