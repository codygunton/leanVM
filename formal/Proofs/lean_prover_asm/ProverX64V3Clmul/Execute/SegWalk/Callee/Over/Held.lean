module

public import ProverX64V3Clmul.Execute.SegWalk.Callee.Over.Table
public import ProverX64V3Clmul.Execute.SegWalk.Callee.Over.Slot
public import ProverX64V3Clmul.Execute.SegWalk.Callee.Over.Rehash
public import ProverX64V3Clmul.Execute.SegWalk.Callee.Over.Arith
public import ProverX64V3Clmul.Execute.SegWalk.Swap
public import ProverX64V3Clmul.Execute.SegWalk.Step

/-!
# `Segment::over` (x86-64): the overlay held, and a run on it

`over` changes, of the segment, the overlay's table and the `abandoned` byte. `OCtx` is the run's
fixed part: the run `E`, the callee's stack `S`, the frame `F`, the segment at `a`, the other bytes `X`
the machine reads.

- `OCtx.Geo`: the fixed regions (the stack with the frame, the segment, the rehash's pool) apart, `X`
  not written.
- `OH c σ d ctrl g mp`: at `d`, the runtime at `σ`, the overlay's table (`OTab`) held in its block
  `ob`: live; the fixed bytes data memory, neither the runtime's nor the block's.
- `OStep c σ B σ' B' m m'`: a run from `m` to `m'` that takes the blocks `B` to `B'`, writing only them
  and `OCtx.Wr`: the callee's stack, the frame below the return address, the overlay's header, the
  `abandoned` byte. `OStep.trans`; `OH.writes`; `OH.next`: what of `OH` a step keeps.
- `OH.base`, `OH.off_grp`, `OH.off_bucket`, `OH.probeAt`, `OH.slotAt`: what the walks need.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Callee.Over

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Segments (foldHash)
open ProverX64V3Clmul.Execute.SegWalk (AgreeAt AgreeAt.of_inRange ctrlOff_of_dvd inRange_of_off
  sub_eq_base_add eq_base_add base_off apart_of_bytes)
open ProverX64V3Clmul.KeccakGkr (Frame apart_of_pairwise not_inRange_of_apart' isNone_of_kept
  not_isNone_of_isSome)
open ProverX64V3Clmul.Hints (inRange_off0)

@[expose] public section

/-- **The fixed part of a run of `over`.** -/
structure OCtx where
  E : RunCfg
  S : Nat
  F : BitVec 64
  a : BitVec 64
  X : BitVec 64 → Prop

namespace OCtx

variable (c : OCtx)

/-- The run's runtime. -/
abbrev rt : Runtime := c.E.rt

/-- The overlay's header. -/
def hdr : BitVec 64 := c.a + BitVec.ofNat 64 120

/-- The callee's stack and the frame. -/
def stk : Region := (c.F - BitVec.ofNat 64 c.S, c.S + 184)

variable [Kraken.Labels]

/-- A byte of the regions the rehash's contract names. -/
def Core (p : BitVec 64) : Prop :=
  InRange c.stk.1 c.stk.2 p ∨ InRange c.a 272 p ∨ InRange (addrOf overRehashPoolLabel) 16 p

/-- A fixed byte. -/
def Stat (p : BitVec 64) : Prop := c.Core p ∨ c.X p

omit [Kraken.Labels] in
/-- **A byte of `X` that the run may read**: in each memory, or in a block live in `σ` and none of `B`'s. -/
def XR (σ : RtState) (B : List Region) (p : BitVec 64) : Prop :=
  c.X p ∧ ((∀ d, c.E.Rd d p) ∨ ∃ b ∈ σ.live, b ∉ B ∧ InRange b.1 b.2 p)

omit [Kraken.Labels] in
/-- What a run writes besides the overlay's block: the callee's stack and the frame below the return
address, the overlay's header, the `abandoned` byte. -/
def Wr (p : BitVec 64) : Prop :=
  InRange c.stk.1 (c.S + 176) p ∨ InRange c.hdr 32 p ∨ InRange (c.a + BitVec.ofNat 64 264) 1 p

/-- **The fixed regions**: not wrapping, apart, off the runtime's GOT slots; the pool 16-aligned; `X`
not written; the run's: the stack, the segment, the pool, the live blocks. -/
structure Geo : Prop where
  S_le : c.S ≤ c.F.toNat
  top : c.F.toNat + 184 ≤ 2 ^ 64
  selfNw : NoWrap c.a 272
  stkSelf : Apart c.stk.1 c.stk.2 c.a 272
  pool : NoWrap (addrOf overRehashPoolLabel) 16 ∧ (addrOf overRehashPoolLabel).toNat % 16 = 0 ∧
    Apart c.stk.1 c.stk.2 (addrOf overRehashPoolLabel) 16 ∧ Apart c.a 272 (addrOf overRehashPoolLabel) 16
  gotSelf : GotApart c.a 272
  gotStk : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ InRange c.stk.1 c.stk.2 (gotAddr l + BitVec.ofNat 64 i)
  xoff : ∀ p, c.X p → ¬ c.Wr p
  live : ∀ σ d, c.rt.Inv σ d → LiveApart σ d → ∀ q, InWords σ.live q → c.E.Rd d q ∧ (¬ c.E.Frozen d q → c.E.Wr d q)
  stkE : ∀ q, InRange c.stk.1 c.stk.2 q → c.E.Stk q
  own : ∀ d q, InRange c.stk.1 c.stk.2 q ∨ InRange c.a 272 q → c.E.Rd d q ∧ c.E.Wr d q
  poolE : ∀ d q, InRange (addrOf overRehashPoolLabel) 16 q → c.E.Rd d q

omit [Kraken.Labels] in
/-- **What a run from `m`, with the blocks `B`, may change**: the runtime's bytes, `Wr`, the blocks, bytes not mapped. -/
def May (σ : RtState) (B : List Region) (m : MachineData) (p : BitVec 64) : Prop :=
  σ.own p ∨ c.Wr p ∨ InRegions B p ∨ (m.dmem.get? p).isNone

omit [Kraken.Labels] in
/-- **None of that becomes frozen** while only that changes. -/
def Thaws (σ : RtState) (B : List Region) (m : MachineData) : Prop :=
  ∀ d, SameOutside m.dmem d (c.May σ B m) → ∀ q, c.May σ B m q → ¬ c.E.Frozen d q

end OCtx

/-- **The overlay's block.** -/
def ob (ctrl : BitVec 64) (g : OverG) : List Region := HashTable.block 48 ctrl g.mask

/-- An allocated table's block: its buckets, then its control bytes. -/
def tblk (ctrl : BitVec 64) (mask : Nat) : Region :=
  (ctrl - BitVec.ofNat 64 (48 * (mask + 1)), 48 * (mask + 1) + mask + 1 + 16)

/-- A byte of data memory, neither the runtime's nor one of `B`'s. -/
def Clear (σ : RtState) (d : DataMem) (B : List Region) (p : BitVec 64) : Prop :=
  (d.get? p).isSome ∧ ¬ σ.own p ∧ ¬ InRegions B p

/-- **The overlay held**. -/
structure OH [Kraken.Labels] (c : OCtx) (σ : RtState) (d : DataMem) (ctrl : BitVec 64) (g : OverG)
    (mp : Nat → Option OverV) : Prop where
  tab : OTab d c.hdr ctrl g mp
  inv : c.rt.Inv σ d
  la : LiveApart σ d
  got : GotSlots σ d
  live : ∀ b ∈ ob ctrl g, b ∈ σ.live
  off : ∀ p, c.Stat p → Clear σ d (ob ctrl g) p
  rpool : BytesAt d (addrOf overRehashPoolLabel) (List.replicate 16 HashTable.ctrlDeleted)
  /-- The empty table's static group. -/
  emp : g.mask = 0 → NoWrap ctrl 16 ∧ (∀ p, InRange ctrl 16 p → ¬ c.Core p) ∧ ∀ d p, InRange ctrl 16 p → c.E.Rd d p

/-- **A run on the overlay's block**, from `B` to `B'`. -/
structure OStep [Kraken.Labels] (c : OCtx) (σ : RtState) (B : List Region) (σ' : RtState)
    (B' : List Region) (m m' : MachineData) : Prop where
  frame : Frame c.rt σ σ' c.Wr (InRegions B) m m'
  live : LiveSwap σ σ' B B'
  src : ∀ p, InRegions B' p → σ.own p ∨ (m.dmem.get? p).isNone ∨ InRegions B p
  hole : HoleKept m m'

end

public section

/-! ## Regions -/

theorem inRange_mono {b p : BitVec 64} {n k : Nat} (h : InRange b n p) (hk : n ≤ k) :
    InRange b k p := Nat.lt_of_lt_of_le h hk

theorem not_apart_self {b : Region} (h : 0 < b.2) : ¬ Apart b.1 b.2 b.1 b.2 := by
  unfold Apart; omega

/-- The blocks that a run of `erase`s of at most one block leaves. -/
theorem mem_foldl_erase' {l old : List Region}
    (hl : l.Pairwise fun a b ↦ Apart a.1 a.2 b.1 b.2) (h : old = [] ∨ ∃ r, old = [r] ∧ 0 < r.2)
    {b : Region} : b ∈ old.foldl List.erase l ↔ b ∈ l ∧ b ∉ old := by
  rcases h with rfl | ⟨r, rfl, hr⟩
  · simp
  · simp only [List.foldl_cons, List.foldl_nil, List.mem_singleton]
    exact ProverX64V3Clmul.Hints.mem_erase_iff hl (not_apart_self hr)

theorem tableBlock_eq {ctrl : BitVec 64} {mask : Nat} (h : mask ≠ 0) :
    HashTable.block 48 ctrl mask = [tblk ctrl mask] := by
  simp only [HashTable.block, h, ↓reduceIte, tblk,
    ctrlOff_of_dvd (show (48 : Nat) % 16 = 0 by decide)]

theorem tableBlock_form (ctrl : BitVec 64) (mask : Nat) :
    HashTable.block 48 ctrl mask = [] ∨ ∃ r, HashTable.block 48 ctrl mask = [r] ∧ 0 < r.2 := by
  by_cases h : mask = 0
  · exact .inl (by simp only [HashTable.block, h, ↓reduceIte])
  · exact .inr ⟨_, tableBlock_eq h, by simp only [tblk]; omega⟩

theorem ctrl_base (ctrl : BitVec 64) (mask : Nat) :
    ctrl = (tblk ctrl mask).1 + BitVec.ofNat 64 (48 * (mask + 1)) := eq_base_add _ _

theorem bucket_base (ctrl : BitVec 64) {mask i : Nat} (hi : i ≤ mask) : HashTable.bucketAt ctrl 48 i =
    (tblk ctrl mask).1 + BitVec.ofNat 64 (48 * (mask + 1) - 48 * (i + 1)) :=
  sub_eq_base_add ctrl (by omega)

section steps

variable [Kraken.Labels] {c : OCtx} {σ σ1 σ2 : RtState} {B B1 B2 : List Region}
  {m m1 m2 : MachineData}

/-- A byte a step's writes touch. -/
theorem OCtx.Geo.wr (G : c.Geo) {p : BitVec 64} (h : c.Wr p) : c.Stat p := by
  rcases h with h | h | h
  · exact .inl (.inl (inRange_mono h (by simp only [OCtx.stk]; omega)))
  · exact .inl (.inr (.inl (inRange_part G.selfNw (by decide) h)))
  · exact .inl (.inr (.inl (inRange_part G.selfNw (by decide) h)))

/-- **A clear byte stays clear.** -/
theorem OStep.clear (hs : OStep c σ B σ1 B1 m m1) {p : BitVec 64} (h : Clear σ m.dmem B p) :
    Clear σ1 m1.dmem B1 p := by
  obtain ⟨h1, h2, h3⟩ := h
  have hn : ¬ (σ.own p ∨ (m.dmem.get? p).isNone ∨ InRegions B p) := by
    rintro (h | h | h)
    · exact h2 h
    · exact not_isNone_of_isSome h1 h
    · exact h3 h
  exact ⟨hs.frame.kept_at h1 h2 h3, fun h ↦ hn (hs.frame.2.2.2.2.1 p h), fun h ↦ hn (hs.src p h)⟩

/-- **A clear byte outside the writes keeps its value.** -/
theorem OStep.get (hs : OStep c σ B σ1 B1 m m1) {p : BitVec 64} (h : Clear σ m.dmem B p)
    (hw : ¬ c.Wr p) : m1.dmem.get? p = m.dmem.get? p :=
  hs.frame.get_eq h.2.1 hw h.2.2 h.1

/-- **Two steps are one.** -/
theorem OStep.trans (hl : LiveApart σ m.dmem) (hB : ∀ b ∈ B, b ∈ σ.live)
    (hs1 : OStep c σ B σ1 B1 m m1) (hs2 : OStep c σ1 B1 σ2 B2 m1 m2) :
    OStep c σ B σ2 B2 m m2 := by
  have hsrc : ∀ p, σ1.own p ∨ (m1.dmem.get? p).isNone ∨ InRegions B1 p →
      σ.own p ∨ (m.dmem.get? p).isNone ∨ InRegions B p := by
    rintro p (h | h | h)
    · exact hs1.frame.2.2.2.2.1 p h
    · rcases hs1.frame.none_at h with (h | h) | h
      · exact .inl h
      · exact .inr (.inr h)
      · exact .inr (.inl h)
    · exact hs1.src p h
  refine ⟨⟨fun p hp hm ↦ hs2.frame.1 p (fun h ↦ (hsrc p (h.elim .inl fun h ↦ .inr (.inr h))).elim (fun h ↦ hp (.inl h))
      fun h ↦ h.elim (not_isNone_of_isSome hm) fun h ↦ hp (.inr h)) (hs1.frame.1 p hp hm), hs2.frame.2.1, hs2.frame.2.2.1,
    fun p hp ↦ ?_, fun p hp ↦ hsrc p (hs2.frame.2.2.2.2.1 p hp), hs2.frame.2.2.2.2.2.1,
      hs2.frame.2.2.2.2.2.2.1.trans hs1.frame.2.2.2.2.2.2.1, hs2.frame.2.2.2.2.2.2.2.trans hs1.frame.2.2.2.2.2.2.2⟩,
    fun b ↦ ?_, fun p hp ↦ hsrc p (hs2.src p hp), hs1.hole.trans hs2.hole⟩
  · have hn : ¬ (σ.own p ∨ (m.dmem.get? p).isNone ∨ InRegions B p) := by
      rintro (h | h | h)
      · exact hp (.inl h)
      · exact hp (.inr (.inr (.inr h)))
      · exact hp (.inr (.inr (.inl h)))
    have hw : ¬ c.Wr p := fun h ↦ hp (.inr (.inl h))
    rw [hs2.frame.2.2.2.1 p ?_, hs1.frame.2.2.2.1 p hp]
    rintro (h | h | h | h)
    · exact hn (hsrc p (.inl h))
    · exact hw h
    · exact hn (hsrc p (.inr (.inr h)))
    · exact hn (hsrc p (.inr (.inl h)))
  · rw [hs2.live b, hs1.live b]
    constructor
    · rintro (⟨⟨h1, h2⟩ | h1, h3⟩ | h)
      · exact .inl ⟨h1, h2⟩
      · exact absurd h1 h3
      · exact .inr h
    · rintro (⟨h1, h2⟩ | h)
      · refine .inl ⟨.inl ⟨h1, h2⟩, fun hb1 ↦ ?_⟩
        obtain ⟨hmap, hnw, -, -, hpos, -⟩ := hl.2.2 b h1
        have h0 : InRange b.1 b.2 b.1 := by
          show (b.1 - b.1).toNat < b.2
          rw [BitVec.sub_self]; exact hpos
        rcases hs1.src b.1 ⟨b, hb1, h0⟩ with h | h | ⟨r, hr, h⟩
        · have := hl.1 b h1 0 hpos
          rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
          exact this h
        · have := hmap 0 hpos
          rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
          exact not_isNone_of_isSome this h
        · have hne : b ≠ r := fun e ↦ h2 (e ▸ hr)
          exact not_inRange_of_apart' hnw (hl.2.2 r (hB r hr)).2.1
            (apart_of_pairwise hl.2.1 h1 (hB r hr) hne) h0 h
      · exact .inr h

/-- **A block's bytes are the run's** after a step. -/
theorem OStep.acc (hs : OStep c σ B σ1 B1 m m1) (G : c.Geo) (hT : c.Thaws σ B m) {b : Region} (hb : b ∈ B1) {q : BitVec 64}
    (hq : InRange b.1 b.2 q) : c.E.Rd m1.dmem q ∧ c.E.Wr m1.dmem q :=
  (G.live σ1 _ hs.frame.2.1 hs.frame.2.2.1 q ⟨b, (hs.live b).2 (.inr hb), hq⟩).imp_right fun h ↦
    h (hT _ hs.frame.2.2.2.1 q ((hs.src q ⟨b, hb, hq⟩).elim .inl fun h ↦ .inr (.inr h.symm)))

end steps

/-! ## The overlay held -/

namespace OH

variable [Kraken.Labels] {c : OCtx} {σ σ' : RtState} {d : DataMem} {ctrl ctrl' : BitVec 64}
  {g g' : OverG} {mp mp' : Nat → Option OverV} {m m' : MachineData}

/-- A block's bytes: data memory, not wrapping, not empty. -/
theorem blk (h : OH c σ d ctrl g mp) {b : Region} (hb : b ∈ ob ctrl g) :
    Mapped d b.1 b.2 ∧ NoWrap b.1 b.2 ∧ 0 < b.2 ∧ b.2 < 2 ^ 63 := by
  obtain ⟨h1, h2, -, h4, h5, -⟩ := h.la.2.2 b (h.live b hb)
  exact ⟨h1, h2, h5, Nat.lt_trans h4 (by decide)⟩

/-- A block is apart from a range of fixed bytes. -/
theorem apart_blk (h : OH c σ d ctrl g mp) {b : Region} (hb : b ∈ ob ctrl g)
    {p : BitVec 64} {n : Nat} (hnw : NoWrap p n) (hn : 0 < n)
    (hp : ∀ q, InRange p n q → c.Stat q) : Apart p n b.1 b.2 :=
  apart_of_bytes (x := (p, n)) (b := b) hnw (h.blk hb).2.1 hn (h.blk hb).2.2.1 fun q h1 h2 ↦
    (h.off q (hp q h1)).2.2 ⟨b, hb, h2⟩

theorem stkNw (G : c.Geo) : NoWrap c.stk.1 c.stk.2 := by
  have := G.top; have h0 := G.S_le
  simp only [OCtx.stk, NoWrap]
  rw [ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le h0]; omega

/-- The rehash's pool is not written. -/
theorem pool_wr (G : c.Geo) {p : BitVec 64} (hp : InRange (addrOf overRehashPoolLabel) 16 p) :
    ¬ c.Wr p := by
  obtain ⟨hnw, -, h1, h2⟩ := G.pool
  rintro (hw | hw | hw)
  · exact not_inRange_of_apart' (stkNw G) hnw h1
      (inRange_mono hw (by simp only [OCtx.stk]; omega)) hp
  · exact not_inRange_of_apart' G.selfNw hnw h2 (inRange_part G.selfNw (by decide) hw) hp
  · exact not_inRange_of_apart' G.selfNw hnw h2 (inRange_part G.selfNw (by decide) hw) hp

/-- **A step from the overlay held**: what stays, given the new table. -/
theorem next (h : OH c σ m.dmem ctrl g mp) (G : c.Geo)
    (hs : OStep c σ (ob ctrl g) σ' (ob ctrl' g') m m') (ht : OTab m'.dmem c.hdr ctrl' g' mp')
    (he : g'.mask = 0 → NoWrap ctrl' 16 ∧ (∀ p, InRange ctrl' 16 p → ¬ c.Core p) ∧ ∀ d p, InRange ctrl' 16 p → c.E.Rd d p) :
    OH c σ' m'.dmem ctrl' g' mp' := by
  refine ⟨ht, hs.frame.2.1, hs.frame.2.2.1, hs.frame.2.2.2.2.2.1, fun b hb ↦ (hs.live b).2 (.inr hb),
    fun p hp ↦ hs.clear (h.off p hp), fun i hi ↦ ?_, he⟩
  have hp := inRange_off0 (b := addrOf overRehashPoolLabel) (n := 16) (by simpa using hi)
  rw [hs.get (h.off _ (.inl (.inr (.inr hp)))) (pool_wr G hp)]
  exact h.rpool i hi

/-- **A run that only writes**: the blocks, the callees' stack and the header, the runtime idle. -/
theorem writes (h : OH c σ m.dmem ctrl g mp) (G : c.Geo) {B' : List Region}
    (hk : Kept m.dmem m'.dmem)
    (hw : SameOutside m.dmem m'.dmem fun p ↦ c.Wr p ∨ InRegions (ob ctrl g) p)
    (hB : ∀ b, b ∈ B' ↔ b ∈ ob ctrl g) : OStep c σ (ob ctrl g) σ B' m m' := by
  have hown : ∀ p, c.Wr p ∨ InRegions (ob ctrl g) p → ¬ σ.own p := by
    rintro p (hp | ⟨b, hb, hp⟩)
    · exact (h.off p (G.wr hp)).2.1
    · have := h.la.1 b (h.live b hb) _ hp
      rwa [base_off] at this
  have hmap : ∀ p, c.Wr p ∨ InRegions (ob ctrl g) p → (m.dmem.get? p).isSome := by
    rintro p (hp | ⟨b, hb, hp⟩)
    · exact (h.off p (G.wr hp)).1
    · exact SegWalk.mapped_byte (h.blk hb).1 hp
  refine ⟨⟨fun p _ ↦ hk p, c.rt.inv_frame σ _ _ h.inv fun p hp ↦ hw p fun h' ↦ hown p h' hp,
    ProverX64V3Clmul.Runtime.LiveApart.of_kept h.la hk, fun p hp ↦ hw p fun h' ↦ hp ?_,
    fun _ hp ↦ .inl hp, ProverX64V3Clmul.Runtime.GotSlots.of_sameOutside h.got hw ?_, rfl, rfl⟩, fun b ↦ ?_,
    ?_, fun p _ hp ↦ ?_⟩
  · rcases h' with h' | h'
    · exact .inr (.inl h')
    · exact .inr (.inr (.inl h'))
  · rintro l hl i hi ((hp | hp | hp) | ⟨b, hb, hp⟩)
    · exact G.gotStk l hl i hi (inRange_mono hp (by simp only [OCtx.stk]; omega))
    · exact G.gotSelf l hl i hi (inRange_part G.selfNw (by decide) hp)
    · exact G.gotSelf l hl i hi (inRange_part G.selfNw (by decide) hp)
    · exact h.got.2.1 b (h.live b hb) l hl i hi hp
  · rw [hB b]
    constructor
    · intro hb
      by_cases h' : b ∈ ob ctrl g
      · exact .inr h'
      · exact .inl ⟨hb, h'⟩
    · rintro (⟨hb, -⟩ | hb)
      · exact hb
      · exact h.live b hb
  · rintro p ⟨b, hb, hp⟩
    exact .inr (.inr ⟨b, (hB b).1 hb, hp⟩)
  · rw [hw p fun h' ↦ not_isNone_of_isSome (hmap p h') hp]
    exact hp

/-! ## What the walks need -/

theorem F_base (_G : c.Geo) : c.F = c.stk.1 + BitVec.ofNat 64 c.S := by
  simp only [OCtx.stk]
  rw [BitVec.sub_add_cancel]

/-- A byte of the frame is one of the stack's. -/
theorem frame_stat (G : c.Geo) {p : BitVec 64} (hp : InRange c.F 184 p) :
    InRange c.stk.1 c.stk.2 p := by
  rw [F_base G] at hp
  exact inRange_part (stkNw G) (by simp only [OCtx.stk]; omega) hp

/-- The frame and `self`. -/
theorem base (h : OH c σ d ctrl g mp) (G : c.Geo) : Base c.E c.F c.a d := by
  have hF : c.stk.1.toNat + c.S = c.F.toNat := by
    have := G.S_le
    simp only [OCtx.stk]
    rw [ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le this]; omega
  refine ⟨fun i hi ↦ (h.off _ (.inl (.inl (frame_stat G (inRange_off0 hi))))).1, G.top,
    fun i hi ↦ (h.off _ (.inl (.inr (.inl (inRange_off0 hi))))).1, G.selfNw, ?_,
    fun d q hq ↦ G.own d q (hq.imp_left (frame_stat G))⟩
  have := G.stkSelf
  unfold Apart at this ⊢
  simp only [OCtx.stk] at this hF
  omega

/-- A block is a further region of the walks. -/
theorem off_blk (h : OH c σ d ctrl g mp) (G : c.Geo) {b : Region} (hb : b ∈ ob ctrl g) :
    Off c.E c.F c.a d b.1 b.2 :=
  ⟨(h.blk hb).1, (h.blk hb).2.1,
    h.apart_blk hb G.top (by decide) fun _ hq ↦ .inl (.inl (frame_stat G hq)),
    h.apart_blk hb G.selfNw (by decide) fun _ hq ↦ .inl (.inr (.inl hq)),
    fun _ hi ↦ (G.live σ d h.inv h.la _ ⟨b, h.live b hb, inRange_off0 hi⟩).1⟩

omit [Kraken.Labels] in
/-- Part of a region apart from the frame and the segment. -/
theorem _root_.ProverX64V3Clmul.Execute.SegWalk.Callee.Over.Off.sub {E : RunCfg} {F sa b : BitVec 64} {n o k : Nat}
    (h : Off E F sa d b n) (hF : NoWrap F 184) (hS : NoWrap sa 272) (hk : o + k ≤ n) (hk0 : 0 < k) :
    Off E F sa d (b + BitVec.ofNat 64 o) k := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hnw : NoWrap (b + BitVec.ofNat 64 o) k := by
    unfold NoWrap at h2 ⊢
    rw [ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (by omega)]; omega
  refine ⟨fun i hi ↦ ?_, hnw, ?_, ?_, fun i hi ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact h5 (o + i) (by omega)⟩
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact h1 (o + i) (by omega)
  · exact apart_of_bytes (x := (F, 184)) (b := (b + BitVec.ofNat 64 o, k)) hF hnw (Nat.succ_pos 183) hk0
      fun q h5 h6 ↦ not_inRange_of_apart' hF h2 h3 h5 (inRange_part h2 hk h6)
  · exact apart_of_bytes (x := (sa, 272)) (b := (b + BitVec.ofNat 64 o, k)) hS hnw (Nat.succ_pos 271) hk0
      fun q h5 h6 ↦ not_inRange_of_apart' hS h2 h4 h5 (inRange_part h2 hk h6)

omit [Kraken.Labels] in
theorem mem_tblk (hm : g.mask ≠ 0) : tblk ctrl g.mask ∈ ob ctrl g := by
  rw [ob, tableBlock_eq hm]; exact List.mem_singleton_self _

/-- A full bucket's table is allocated. -/
theorem mask_ne (h : OH c σ d ctrl g mp) {i : Nat} (hi : i ≤ g.mask) (hf : g.Full i) :
    g.mask ≠ 0 := fun h0 ↦ by
  have := (h.tab.rep.empty h0).2.2 i (by omega)
  unfold HashTable.RawTable.Full at hf
  rw [this] at hf
  exact absurd hf (by decide)

/-- **A group**, 16 bytes at a bucket's control byte. -/
theorem off_grp (h : OH c σ d ctrl g mp) (G : c.Geo) {pos : Nat} (hp : pos ≤ g.mask) :
    Off c.E c.F c.a d (ctrl + BitVec.ofNat 64 pos) 16 := by
  by_cases hm : g.mask = 0
  · obtain ⟨hnw, he, hr⟩ := h.emp hm
    obtain rfl : pos = 0 := by omega
    have e0 : ctrl + BitVec.ofNat 64 0 = ctrl := BitVec.add_zero _
    rw [e0]
    have ap : ∀ {p : BitVec 64} {n : Nat}, NoWrap p n → 0 < n → (∀ q, InRange p n q → c.Core q) →
        Apart p n ctrl 16 := fun h1 h2 h3 ↦
      apart_of_bytes (x := (_, _)) (b := (ctrl, 16)) h1 hnw h2 (Nat.succ_pos 15) fun q hq hq' ↦
        he q hq' (h3 q hq)
    exact ⟨fun i hi ↦ by rw [h.tab.tab.ctrlBytes i (by unfold HashTable.ctrlLen; omega)]; rfl, hnw,
      ap G.top (by decide) fun _ hq ↦ .inl (frame_stat G hq),
      ap G.selfNw (by decide) fun _ hq ↦ .inr (.inl hq), fun i hi ↦ hr d _ (inRange_off0 hi)⟩
  · have hb := h.off_blk G (mem_tblk (ctrl := ctrl) (g := g) hm)
    have e : ctrl + BitVec.ofNat 64 pos = (tblk ctrl g.mask).1 +
        BitVec.ofNat 64 (48 * (g.mask + 1) + pos) := by
      rw [BitVec.ofNat_add, ← BitVec.add_assoc, ← ctrl_base]
    rw [e]
    exact hb.sub G.top G.selfNw (by simp only [tblk]; omega) (by decide)

/-- **A bucket** of an allocated table. -/
theorem off_bucket (h : OH c σ d ctrl g mp) (G : c.Geo) (hm : g.mask ≠ 0) {i : Nat}
    (hi : i ≤ g.mask) : Off c.E c.F c.a d (HashTable.bucketAt ctrl 48 i) 48 := by
  rw [bucket_base ctrl hi]
  exact (h.off_blk G (mem_tblk (ctrl := ctrl) (g := g) hm)).sub G.top G.selfNw
    (by simp only [tblk]; omega) (by decide)

theorem maskLt (h : OH c σ d ctrl g mp) : g.mask < 2 ^ 64 := by
  have := ProverX64V3Clmul.Pool.Fixups.wordAt_lt h.tab.tab.mask
  exact lt_of_lt_of_le this (by decide)

theorem growthLt (h : OH c σ d ctrl g mp) : g.growth < 2 ^ 64 := by
  have := ProverX64V3Clmul.Pool.Fixups.wordAt_lt h.tab.tab.growth
  exact lt_of_lt_of_le this (by decide)

/-- **The probe's facts.** -/
theorem probeAt (h : OH c σ m.dmem ctrl g mp) (G : c.Geo) {x : Nat}
    (hrsp : rspOf m = c.F + 8#64) (hdi : reg m .rdi = c.a) (hrax : reg m .rax = ctrl)
    (hrcx : reg m .rcx = BitVec.ofNat 64 g.mask) (hsi : (reg m .rsi).toNat % 2 ^ 32 = x)
    (h2 : ProverX64V3Clmul.Pool.Fixups.H2At (m.zmms.get512 .mm3)
      (ProverAsm.Model.Segments.h2 (foldHash x)).toNat)
    (h1 : ProverX64V3Clmul.Pool.Fixups.H2At (m.zmms.get512 .mm0) 0xFF) :
    ProbeAt c.E c.F c.a ctrl (segO g) x m := by
  refine ⟨h.base G, hrsp, hdi, hrax, hrcx, hsi, h2, h1, h.tab.tab.ctrlBytes,
    fun pos hp ↦ h.off_grp G hp, fun i hi hf ↦ ⟨?_, (h.tab.tab.elems i hi hf).1⟩, fun pos hp j hj hf ↦ ?_,
    h.maskLt⟩
  · have := (h.off_bucket G (h.mask_ne hi hf) hi).sub (o := 0) (k := 4) G.top G.selfNw (by decide) (by decide)
    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
  · have := h.tab.rep.shape.ctrl_full hp hj hf
    show (g.ctrl ((pos + j) &&& g.mask)).toNat < 0x80
    rw [← this]; exact hf

/-- **The slot search's facts.** -/
theorem slotAt (h : OH c σ m.dmem ctrl g mp) (G : c.Geo) (hrsp : rspOf m = c.F + 8#64)
    (hdi : reg m .rdi = c.a) (hrcx : reg m .rcx = ctrl)
    (hrax : reg m .rax = BitVec.ofNat 64 g.mask) : SlotAt c.E c.F c.a ctrl g m :=
  ⟨h.base G, hrsp, hdi, hrax, hrcx, h.tab.tab.ctrlBytes, fun _ hp ↦ h.off_grp G hp,
    h.tab.tab.align, h.tab.rep.shape, h.tab.rep.exists_not_full, h.maskLt⟩

end OH

end

end ProverX64V3Clmul.Execute.SegWalk.Callee.Over
