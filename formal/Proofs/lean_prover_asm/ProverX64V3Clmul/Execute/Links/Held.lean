module

public import ProverX64V3Clmul.Execute.Links.Slot
public import ProverX64V3Clmul.Execute.Links.TableMem
public import ProverX64V3Clmul.Execute.WalkMem.Callee.Held

/-!
# `link` (x86-64): the links held, and a run on them

`link` changes, of the machine it is called on, the links' table and their `Vec`s only while it
pushes. `LCtx` is the run's fixed part: the runtime, the callees' stack `S`, the frame `F`, `self` at
`a`, the copy `L`.

- `LCtx.Geo`: the fixed regions (the stack with the frame, `self`, the two constant pools) apart.
- `LH c σ d ctrl g mp lvh`: at `d`, the runtime at `σ`, the links' table (`LTab`) held in its blocks
  `lb`: live, apart from each other; the fixed regions data memory, neither the runtime's nor a
  block's; the pools' bytes.
- `LStep c σ B σ' B' m m'`: a run from `m` to `m'` that takes the blocks `B` to `B'`, writing only
  them, the callees' stack and the links' header. `LStep.trans`; `LStep.of_writes`; `LH.next`: what
  of `LH` a step keeps.
- `LH.base`, `LH.off_grp`, `LH.off_bucket`, `LH.probeAt`, `LH.slotAt`: what the walks need.
-/

namespace ProverX64V3Clmul.Execute.Links

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier

open ProverAsm.Runtime.HashTable (foldHash32 linksPoolLabel)

open ProverX64V3Clmul.Execute.SegRun (linkBucket)

open ProverX64V3Clmul.Execute.SegWalk (AgreeAt AgreeAt.of_inRange ctrlOff_of_dvd inRange_of_off
  sub_eq_base_add eq_base_add base_off apart_of_bytes poolBytes)

open ProverX64V3Clmul.KeccakGkr (Frame apart_of_pairwise not_inRange_of_apart' isNone_of_kept
  not_isNone_of_isSome)

open ProverX64V3Clmul.Hints (inRange_off0)

@[expose] public section

/-- **The fixed part of a run of `link`**: the runtime, the callees' stack, the frame, `self`, the
copy. -/
structure LCtx where
  rt : Runtime
  S : Nat
  F : BitVec 64
  a : BitVec 64
  L : Lay

namespace LCtx

variable (c : LCtx)

/-- The links' header. -/
def hdr : BitVec 64 := c.a + BitVec.ofNat 64 c.L.o

/-- The callees' stack and the frame. -/
def stk : Region := (c.F - BitVec.ofNat 64 c.S, c.S + frameBytes)

variable [Kraken.Labels]

/-- A byte of the fixed regions. -/
def Stat (p : BitVec 64) : Prop :=
  InRange c.stk.1 c.stk.2 p ∨ InRange c.a c.L.sz p ∨ InRange (addrOf c.L.pool) 16 p ∨
    InRange (addrOf linksPoolLabel) 16 p

omit [Kraken.Labels] in
/-- What a run writes besides the links' blocks: the callees' stack and the links' header. -/
def Wr (p : BitVec 64) : Prop := InRange c.stk.1 (c.S + 8) p ∨ InRange c.hdr 32 p

/-- **The fixed regions**: not wrapping, apart, off the runtime's GOT slots; the header in `self`;
the pools 16-aligned. -/
structure Geo : Prop where
  S_le : c.S ≤ c.F.toNat
  al : c.F.toNat % 16 = 8
  top : c.F.toNat + frameBytes ≤ 2 ^ 64
  selfNw : NoWrap c.a c.L.sz
  hdrIn : c.L.o + 32 ≤ c.L.sz
  stkSelf : Apart c.stk.1 c.stk.2 c.a c.L.sz
  pool : ∀ q, q = addrOf c.L.pool ∨ q = addrOf linksPoolLabel → NoWrap q 16 ∧ q.toNat % 16 = 0 ∧
    Apart c.stk.1 c.stk.2 q 16 ∧ Apart c.a c.L.sz q 16
  gotSelf : GotApart c.a c.L.sz
  gotStk : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ InRange c.stk.1 c.stk.2 (gotAddr l + BitVec.ofNat 64 i)

end LCtx

/-- **The links' blocks**: the table's and its `Vec`s'. -/
def lb (ctrl : BitVec 64) (g : LinkG) (lvh : Nat → VecHdr) : List Region :=
  HashTable.block 32 ctrl g.mask ++ gBlocks g lvh

/-- An allocated table's block: its buckets, then its control bytes. -/
def tblk (ctrl : BitVec 64) (mask : Nat) : Region :=
  (ctrl - BitVec.ofNat 64 (32 * (mask + 1)), 32 * (mask + 1) + mask + 1 + 16)

/-- A byte of data memory, neither the runtime's nor one of `B`'s. -/
def Clear (σ : RtState) (d : DataMem) (B : List Region) (p : BitVec 64) : Prop :=
  (d.get? p).isSome ∧ ¬ σ.own p ∧ ¬ InRegions B p

/-- **The links held**. -/
structure LH [Kraken.Labels] (c : LCtx) (σ : RtState) (d : DataMem) (ctrl : BitVec 64) (g : LinkG)
    (mp : UInt32 → Option (List Nat)) (lvh : Nat → VecHdr) : Prop where
  tab : LTab d c.hdr ctrl g mp lvh
  inv : c.rt.Inv σ d
  la : LiveApart σ d
  got : GotSlots σ d
  live : ∀ b ∈ lb ctrl g lvh, b ∈ σ.live
  disj : (lb ctrl g lvh).Pairwise fun a b ↦ Apart a.1 a.2 b.1 b.2
  off : ∀ p, c.Stat p → Clear σ d (lb ctrl g lvh) p
  pool : BytesAt d (addrOf c.L.pool) poolBytes
  lpool : BytesAt d (addrOf linksPoolLabel) (List.replicate 16 HashTable.ctrlDeleted)
  /-- The empty table's static group. -/
  emp : g.mask = 0 → NoWrap ctrl 16 ∧ ∀ p, InRange ctrl 16 p → ¬ c.Stat p

/-- **A run on the links' blocks**, from `B` to `B'`. -/
structure LStep [Kraken.Labels] (c : LCtx) (σ : RtState) (B : List Region) (σ' : RtState)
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

/-- Bytes in a range as bytes of a larger one. -/
theorem inRange_part {b p : BitVec 64} {N o k : Nat} (hnw : NoWrap b N) (hk : o + k ≤ N)
    (h : InRange (b + BitVec.ofNat 64 o) k p) : InRange b N p :=
  inRange_of_off hnw hk h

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

theorem vecBlock_form (v : VecHdr) : v.block 4 = [] ∨ ∃ r, v.block 4 = [r] ∧ 0 < r.2 := by
  unfold VecHdr.block
  split
  · exact .inl rfl
  · rename_i h
    refine .inr ⟨_, rfl, ?_⟩
    have : v.cap.toNat ≠ 0 := fun h0 ↦ h (BitVec.eq_of_toNat_eq (by rw [h0]; rfl))
    show 0 < 4 * v.cap.toNat
    omega

theorem tableBlock_eq {ctrl : BitVec 64} {mask : Nat} (h : mask ≠ 0) :
    HashTable.block 32 ctrl mask = [tblk ctrl mask] := by
  simp only [HashTable.block, h, ↓reduceIte, tblk,
    ctrlOff_of_dvd (show (32 : Nat) % 16 = 0 by decide)]

theorem tableBlock_form (ctrl : BitVec 64) (mask : Nat) :
    HashTable.block 32 ctrl mask = [] ∨ ∃ r, HashTable.block 32 ctrl mask = [r] ∧ 0 < r.2 := by
  by_cases h : mask = 0
  · exact .inl (by simp only [HashTable.block, h, ↓reduceIte])
  · exact .inr ⟨_, tableBlock_eq h, by simp only [tblk]; omega⟩

theorem ctrl_base (ctrl : BitVec 64) (mask : Nat) :
    ctrl = (tblk ctrl mask).1 + BitVec.ofNat 64 (32 * (mask + 1)) := eq_base_add _ _

theorem bucket_base (ctrl : BitVec 64) {mask i : Nat} (hi : i ≤ mask) : linkBucket ctrl i =
    (tblk ctrl mask).1 + BitVec.ofNat 64 (32 * (mask + 1) - 32 * (i + 1)) :=
  sub_eq_base_add ctrl (by omega)

section steps

variable [Kraken.Labels] {c : LCtx} {σ σ1 σ2 : RtState} {B B1 B2 : List Region}
  {m m1 m2 : MachineData}

/-- A byte a step's writes touch. -/
theorem LCtx.Geo.wr (G : c.Geo) {p : BitVec 64} (h : c.Wr p) : c.Stat p := by
  rcases h with h | h
  · exact .inl (inRange_mono h (by simp only [LCtx.stk, frameBytes]; omega))
  · exact .inr (.inl (inRange_part G.selfNw G.hdrIn h))

/-- **A clear byte stays clear.** -/
theorem LStep.clear (hs : LStep c σ B σ1 B1 m m1) {p : BitVec 64} (h : Clear σ m.dmem B p) :
    Clear σ1 m1.dmem B1 p := by
  obtain ⟨h1, h2, h3⟩ := h
  have hn : ¬ (σ.own p ∨ (m.dmem.get? p).isNone ∨ InRegions B p) := by
    rintro (h | h | h)
    · exact h2 h
    · exact not_isNone_of_isSome h1 h
    · exact h3 h
  exact ⟨hs.frame.kept_at h1 h2 h3, fun h ↦ hn (hs.frame.2.2.2.2.1 p h), fun h ↦ hn (hs.src p h)⟩

/-- **A clear byte outside the writes keeps its value.** -/
theorem LStep.get (hs : LStep c σ B σ1 B1 m m1) {p : BitVec 64} (h : Clear σ m.dmem B p)
    (hw : ¬ c.Wr p) : m1.dmem.get? p = m.dmem.get? p :=
  hs.frame.get_eq h.2.1 hw h.2.2 h.1

/-- **Two steps are one.** -/
theorem LStep.trans (hl : LiveApart σ m.dmem) (hB : ∀ b ∈ B, b ∈ σ.live)
    (hs1 : LStep c σ B σ1 B1 m m1) (hs2 : LStep c σ1 B1 σ2 B2 m1 m2) :
    LStep c σ B σ2 B2 m m2 := by
  have hsrc : ∀ p, σ1.own p ∨ (m1.dmem.get? p).isNone ∨ InRegions B1 p →
      σ.own p ∨ (m.dmem.get? p).isNone ∨ InRegions B p := by
    rintro p (h | h | h)
    · exact hs1.frame.2.2.2.2.1 p h
    · exact or_assoc.1 (or_right_comm.1 (hs1.frame.none_at h))
    · exact hs1.src p h
  refine ⟨⟨fun p hp hm ↦ hs2.frame.1 p (fun h ↦ (hsrc p (h.imp_right .inr)).elim (fun h ↦ hp (.inl h))
      fun h ↦ h.elim (not_isNone_of_isSome hm) fun h ↦ hp (.inr h)) (hs1.frame.1 p hp hm), hs2.frame.2.1, hs2.frame.2.2.1,
    fun p hp ↦ ?_, fun p hp ↦ hsrc p (hs2.frame.2.2.2.2.1 p hp), hs2.frame.2.2.2.2.2.1,
      hs1.frame.2.2.2.2.2.2.trans hs2.frame.2.2.2.2.2.2⟩,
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

end steps

/-! ## The links held -/

namespace LH

variable [Kraken.Labels] {c : LCtx} {σ σ' : RtState} {d : DataMem} {ctrl ctrl' : BitVec 64}
  {g g' : LinkG} {mp mp' : UInt32 → Option (List Nat)} {lvh lvh' : Nat → VecHdr}
  {m m' : MachineData}

/-- A block's bytes: data memory, not wrapping, not empty. -/
theorem blk (h : LH c σ d ctrl g mp lvh) {b : Region} (hb : b ∈ lb ctrl g lvh) :
    Mapped d b.1 b.2 ∧ NoWrap b.1 b.2 ∧ 0 < b.2 ∧ b.2 < 2 ^ 63 := by
  obtain ⟨h1, h2, -, h4, h5, -⟩ := h.la.2.2 b (h.live b hb)
  exact ⟨h1, h2, h5, Nat.lt_trans h4 (by decide)⟩

/-- A block is apart from a range of fixed bytes. -/
theorem apart_blk (h : LH c σ d ctrl g mp lvh) {b : Region} (hb : b ∈ lb ctrl g lvh)
    {p : BitVec 64} {n : Nat} (hnw : NoWrap p n) (hn : 0 < n)
    (hp : ∀ q, InRange p n q → c.Stat q) : Apart p n b.1 b.2 :=
  apart_of_bytes (x := (p, n)) (b := b) hnw (h.blk hb).2.1 hn (h.blk hb).2.2.1 fun q h1 h2 ↦
    (h.off q (hp q h1)).2.2 ⟨b, hb, h2⟩

/-- **A step from the links held**: what stays, given the new table and its blocks. -/
theorem next (h : LH c σ m.dmem ctrl g mp lvh) (G : c.Geo)
    (hs : LStep c σ (lb ctrl g lvh) σ' (lb ctrl' g' lvh') m m')
    (ht : LTab m'.dmem c.hdr ctrl' g' mp' lvh')
    (hd : (lb ctrl' g' lvh').Pairwise fun a b ↦ Apart a.1 a.2 b.1 b.2)
    (he : g'.mask = 0 → NoWrap ctrl' 16 ∧ ∀ p, InRange ctrl' 16 p → ¬ c.Stat p) :
    LH c σ' m'.dmem ctrl' g' mp' lvh' := by
  have hget : ∀ q, q = addrOf c.L.pool ∨ q = addrOf linksPoolLabel → ∀ p, InRange q 16 p →
      m'.dmem.get? p = m.dmem.get? p := by
    intro q hq p hp
    obtain ⟨hnw, -, h1, h2⟩ := G.pool q hq
    refine hs.get (h.off p ?_) ?_
    · rcases hq with rfl | rfl
      · exact .inr (.inr (.inl hp))
      · exact .inr (.inr (.inr hp))
    · have hstk : NoWrap c.stk.1 c.stk.2 := by
        have := G.top; have h0 := G.S_le
        simp only [LCtx.stk, NoWrap]
        rw [ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le h0]; omega
      rintro (hw | hw)
      · exact not_inRange_of_apart' hstk hnw h1
          (inRange_mono hw (by simp only [LCtx.stk, frameBytes]; omega)) hp
      · exact not_inRange_of_apart' G.selfNw hnw h2 (inRange_part G.selfNw G.hdrIn hw) hp
  refine ⟨ht, hs.frame.2.1, hs.frame.2.2.1, hs.frame.2.2.2.2.2.1, fun b hb ↦ (hs.live b).2 (.inr hb),
    hd, fun p hp ↦ hs.clear (h.off p hp), fun i hi ↦ ?_, fun i hi ↦ ?_, he⟩
  · rw [hget _ (.inl rfl) _ (inRange_off0 (by simpa [SegWalk.poolBytes] using hi))]
    exact h.pool i hi
  · rw [hget _ (.inr rfl) _ (inRange_off0 (by simpa using hi))]; exact h.lpool i hi

/-- **A run that only writes**: the blocks, the callees' stack and the header, the runtime idle. -/
theorem writes (h : LH c σ m.dmem ctrl g mp lvh) (G : c.Geo) {B' : List Region}
    (hk : Kept m.dmem m'.dmem)
    (hw : SameOutside m.dmem m'.dmem fun p ↦ c.Wr p ∨ InRegions (lb ctrl g lvh) p)
    (hB : ∀ b, b ∈ B' ↔ b ∈ lb ctrl g lvh) : LStep c σ (lb ctrl g lvh) σ B' m m' := by
  have hown : ∀ p, c.Wr p ∨ InRegions (lb ctrl g lvh) p → ¬ σ.own p := by
    rintro p (hp | ⟨b, hb, hp⟩)
    · exact (h.off p (G.wr hp)).2.1
    · have := h.la.1 b (h.live b hb) _ hp
      rwa [base_off] at this
  have hmap : ∀ p, c.Wr p ∨ InRegions (lb ctrl g lvh) p → (m.dmem.get? p).isSome := by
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
  · rintro l hl i hi ((hp | hp) | ⟨b, hb, hp⟩)
    · exact G.gotStk l hl i hi (inRange_mono hp (by simp only [LCtx.stk, frameBytes]; omega))
    · exact G.gotSelf l hl i hi (inRange_part G.selfNw G.hdrIn hp)
    · exact h.got.2.1 b (h.live b hb) l hl i hi hp
  · rw [hB b]
    constructor
    · intro hb
      by_cases h' : b ∈ lb ctrl g lvh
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

theorem stkNw (G : c.Geo) : NoWrap c.stk.1 c.stk.2 := by
  have := G.top; have h0 := G.S_le
  simp only [LCtx.stk, NoWrap]
  rw [ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le h0]; omega

theorem F_base (_G : c.Geo) : c.F = c.stk.1 + BitVec.ofNat 64 c.S := by
  simp only [LCtx.stk]
  rw [BitVec.sub_add_cancel]

/-- A byte of the frame is one of the stack's. -/
theorem frame_stat (G : c.Geo) {p : BitVec 64} (hp : InRange c.F frameBytes p) :
    InRange c.stk.1 c.stk.2 p := by
  rw [F_base G] at hp
  exact inRange_part (stkNw G) (by simp only [LCtx.stk]; omega) hp

/-- The frame and `self`. -/
theorem base (h : LH c σ d ctrl g mp lvh) (G : c.Geo) : Base c.F c.a c.L.sz d := by
  have hF : c.stk.1.toNat + c.S = c.F.toNat := by
    have := G.S_le
    simp only [LCtx.stk]
    rw [ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le this]; omega
  refine ⟨fun i hi ↦ (h.off _ (.inl (frame_stat G (inRange_off0 hi)))).1, G.top,
    fun i hi ↦ (h.off _ (.inr (.inl (inRange_off0 hi)))).1, G.selfNw, ?_⟩
  have := G.stkSelf
  unfold Apart at this ⊢
  simp only [LCtx.stk] at this hF
  omega

/-- A block is a further region of the walks. -/
theorem off_blk (h : LH c σ d ctrl g mp lvh) (G : c.Geo) {b : Region} (hb : b ∈ lb ctrl g lvh) :
    Off c.F c.a c.L.sz d b.1 b.2 :=
  ⟨(h.blk hb).1, (h.blk hb).2.1,
    h.apart_blk hb G.top (by decide) fun _ hq ↦ .inl (frame_stat G hq),
    h.apart_blk hb G.selfNw (by have := G.hdrIn; omega) fun _ hq ↦ .inr (.inl hq)⟩

omit [Kraken.Labels] in
theorem mem_tblk (hm : g.mask ≠ 0) : tblk ctrl g.mask ∈ lb ctrl g lvh := by
  rw [lb, tableBlock_eq hm]; exact List.mem_append_left _ (List.mem_singleton_self _)

/-- A full bucket's table is allocated. -/
theorem mask_ne (h : LH c σ d ctrl g mp lvh) {i : Nat} (hi : i ≤ g.mask) (hf : g.Full i) :
    g.mask ≠ 0 := fun h0 ↦ by
  have := (h.tab.rep.empty h0).2.2 i (by omega)
  unfold HashTable.RawTable.Full at hf
  rw [this] at hf
  exact absurd hf (by decide)

/-- **A group**, 16 bytes at a bucket's control byte. -/
theorem off_grp (h : LH c σ d ctrl g mp lvh) (G : c.Geo) {pos : Nat} (hp : pos ≤ g.mask) :
    Off c.F c.a c.L.sz d (ctrl + BitVec.ofNat 64 pos) 16 := by
  by_cases hm : g.mask = 0
  · obtain ⟨hnw, he⟩ := h.emp hm
    obtain rfl : pos = 0 := by omega
    have e0 : ctrl + BitVec.ofNat 64 0 = ctrl := BitVec.add_zero _
    rw [e0]
    have ap : ∀ {p : BitVec 64} {n : Nat}, NoWrap p n → 0 < n → (∀ q, InRange p n q → c.Stat q) →
        Apart p n ctrl 16 := fun h1 h2 h3 ↦
      apart_of_bytes (x := (_, _)) (b := (ctrl, 16)) h1 hnw h2 (Nat.succ_pos 15) fun q hq hq' ↦
        he q hq' (h3 q hq)
    exact ⟨fun i hi ↦ by rw [h.tab.tab.ctrlBytes i (by unfold HashTable.ctrlLen; omega)]; rfl, hnw,
      ap G.top (by decide) fun _ hq ↦ .inl (frame_stat G hq),
      ap G.selfNw (by have := G.hdrIn; omega) fun _ hq ↦ .inr (.inl hq)⟩
  · have hb := h.off_blk G (mem_tblk (ctrl := ctrl) (lvh := lvh) hm)
    have e : ctrl + BitVec.ofNat 64 pos = (tblk ctrl g.mask).1 +
        BitVec.ofNat 64 (32 * (g.mask + 1) + pos) := by
      rw [BitVec.ofNat_add, ← BitVec.add_assoc, ← ctrl_base]
    rw [e]
    exact hb.sub (by simp only [tblk]; omega) (by decide)

/-- **A bucket** of an allocated table. -/
theorem off_bucket (h : LH c σ d ctrl g mp lvh) (G : c.Geo) (hm : g.mask ≠ 0) {i : Nat}
    (hi : i ≤ g.mask) : Off c.F c.a c.L.sz d (linkBucket ctrl i) 32 := by
  rw [bucket_base ctrl hi]
  exact (h.off_blk G (mem_tblk (ctrl := ctrl) (lvh := lvh) hm)).sub
    (by simp only [tblk]; omega) (by decide)

theorem maskLt (h : LH c σ d ctrl g mp lvh) : g.mask < 2 ^ 64 := by
  have := ProverX64V3Clmul.Pool.Fixups.wordAt_lt h.tab.tab.mask
  exact lt_of_lt_of_le this (by decide)

theorem growthLt (h : LH c σ d ctrl g mp lvh) : g.growth < 2 ^ 64 := by
  have := ProverX64V3Clmul.Pool.Fixups.wordAt_lt h.tab.tab.growth
  exact lt_of_lt_of_le this (by decide)

/-- **The probe's facts.** -/
theorem probeAt (h : LH c σ m.dmem ctrl g mp lvh) (G : c.Geo) {x : UInt32}
    (hrsp : rspOf m = c.F + 8#64) (h14 : reg m .r14 = c.a) (hrax : reg m .rax = ctrl)
    (hrcx : reg m .rcx = BitVec.ofNat 64 g.mask) (hkR : (reg m c.L.kR).toNat % 2 ^ 32 = x.toNat)
    (h2 : ProverX64V3Clmul.Pool.Fixups.H2At (m.zmms.get512 .mm0)
      (ProverAsm.Model.Segments.h2 (ProverAsm.Model.Segments.foldHash x.toNat)).toNat)
    (h1 : ProverX64V3Clmul.Pool.Fixups.H2At (m.zmms.get512 .mm1) 0xFF) :
    ProbeAt c.L c.F c.a ctrl (segT g) x.toNat m := by
  refine ⟨h.base G, hrsp, h14, hrax, hrcx, hkR, h2, h1, h.tab.tab.ctrlBytes,
    fun pos hp ↦ h.off_grp G hp, fun i hi hf ↦ ⟨h.off_bucket G (h.mask_ne hi hf) hi,
      (h.tab.tab.elems i hi hf).1⟩, fun pos hp j hj hf ↦ ?_, h.maskLt⟩
  have := h.tab.rep.shape.ctrl_full hp hj hf
  show (g.ctrl ((pos + j) &&& g.mask)).toNat < 0x80
  rw [← this]; exact hf

/-- **The slot search's facts.** -/
theorem slotAt (h : LH c σ m.dmem ctrl g mp lvh) (G : c.Geo) (hrsp : rspOf m = c.F + 8#64)
    (h14 : reg m .r14 = c.a) (hrax : reg m .rax = ctrl)
    (hrcx : reg m .rcx = BitVec.ofNat 64 g.mask) : SlotAt c.L c.F c.a ctrl g m :=
  ⟨h.base G, hrsp, h14, hrax, hrcx, h.tab.tab.ctrlBytes, fun _ hp ↦ h.off_grp G hp,
    h.tab.tab.align, h.tab.rep.shape, h.tab.rep.exists_not_full, h.maskLt⟩

end LH

end

end ProverX64V3Clmul.Execute.Links
