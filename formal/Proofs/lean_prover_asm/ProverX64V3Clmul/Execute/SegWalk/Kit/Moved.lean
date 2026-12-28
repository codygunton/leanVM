module

public import ProverX64V3Clmul.Execute.SegWalk.HeldAgree
public import ProverX64V3Clmul.Execute.SegWalk.Kit.Loop
public import ProverX64V3Clmul.Execute.SegRun.WordMove

/-!
# The objects' representations where their bytes moved (x86-64)

`MovedAt d d' a a' n`: the `n` bytes at `a'` of `d'` are those at `a` of `d` (`AgreeAt` is the
case `a' = a`). The run, the segment, a table of rows and the steps' `Vec` sit at an address the
worker copies them from (its frame to an out's bytes) and own heap blocks that stay where they are.
Each predicate holds of the moved header, given memory that agrees on the blocks:

- `vecHdr_mv`, `tableHdr_mv`, `cellTable_mv`, `overTable_mv`, `links_mv`, `rawTable_mv`,
  `genTable_mv`, `cache_mv`, `rowTable_mv`, `lanesAt_mv`;
- `runAt_mv`, `segAt_mv`: the run and the segment, the segment's tables' bytes as `TabsAgree`
  says; `TabsAgree.of_same`: a second segment at the same address reads no other bytes.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Kit

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec
open LeanVM.Semantics (KeccakState)
open ProverX64V3Clmul.Execute.SegRun
open ProverAsm.Model.Execute (Cell)
open ProverAsm.Model.Segments (Over)

@[expose] public section

/-- The `n` bytes at `a'` of `d'` are those at `a` of `d`. -/
def MovedAt (d d' : DataMem) (a a' : BitVec 64) (n : Nat) : Prop :=
  ∀ i < n, d'.get? (a' + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)

variable {d d' : DataMem}

theorem MovedAt.sub {a a' : BitVec 64} {N o k : Nat} (h : MovedAt d d' a a' N) (hk : o + k ≤ N) :
    MovedAt d d' (a + BitVec.ofNat 64 o) (a' + BitVec.ofNat 64 o) k := fun i hi ↦ by
  rw [add_ofNat_add, add_ofNat_add]
  exact h (o + i) (by omega)

theorem MovedAt.sub0 {a a' : BitVec 64} {N k : Nat} (h : MovedAt d d' a a' N) (hk : k ≤ N) :
    MovedAt d d' a a' k := fun i hi ↦ h i (by omega)

/-- Memory that agrees on a range moved it nowhere. -/
theorem AgreeAt.moved {a : BitVec 64} {n : Nat} (h : AgreeAt d d' a n) : MovedAt d d' a a n := h

/-- A word at offset `o` of a moved range. -/
theorem wordMv {a a' : BitVec 64} {N : Nat} (o : Nat) {n v : Nat}
    (h : WordAt d (a + BitVec.ofNat 64 o) n v) (hm : MovedAt d d' a a' N) (hk : o + n ≤ N) :
    WordAt d' (a' + BitVec.ofNat 64 o) n v :=
  h.move (hm.sub hk)

/-- A word at the start of a moved range. -/
theorem wordMv0 {a a' : BitVec 64} {N n v : Nat} (h : WordAt d a n v) (hm : MovedAt d d' a a' N)
    (hk : n ≤ N) : WordAt d' a' n v :=
  h.move (hm.sub0 hk)

/-! ## Headers and tables -/

theorem vecHdr_mv {a a' : BitVec 64} {v : VecHdr} {len : Nat} (h : VecHdrAt d a v len)
    (hm : MovedAt d d' a a' 24) : VecHdrAt d' a' v len :=
  ⟨wordMv0 h.1 hm (by decide), wordMv 8 h.2.1 hm (by decide), wordMv 16 h.2.2.1 hm (by decide),
    h.2.2.2⟩

theorem tableHdr_mv {V : Type} {a a' ctrl : BitVec 64} {t : ProverAsm.Model.Segments.RawTable V}
    (h : TableHdrAt d a ctrl t) (hm : MovedAt d d' a a' 32) (hc : AgreeAt d d' ctrl (t.mask + 16)) :
    TableHdrAt d' a' ctrl t :=
  ⟨wordMv0 h.ptr hm (by decide), wordMv 8 h.mask hm (by decide), wordMv 24 h.items hm (by decide),
    fun j hj ↦ by rw [hc j hj]; exact h.ctrlBytes j hj⟩

theorem cellTable_mv {a a' ctrl : BitVec 64} {t : ProverAsm.Model.Segments.RawTable Cell}
    {mp : Nat → Option Cell} (h : CellTableAt d a ctrl t mp) (hm : MovedAt d d' a a' 32)
    (hc : AgreeAt d d' ctrl (t.mask + 16))
    (hb : FullAgree d d' t (fun i ↦ ctrl - BitVec.ofNat 64 (40 * (i + 1))) 40) :
    CellTableAt d' a' ctrl t mp :=
  ⟨tableHdr_mv h.hdr hm hc, fun i hi hf ↦ ⟨wAgree0 (h.full i hi hf).1 (hb i hi hf) (by decide),
    CellAt.agree (h.full i hi hf).2 ((hb i hi hf).sub (o := 8) (by decide))⟩, h.rep⟩

theorem overTable_mv {a a' ctrl : BitVec 64} {t : ProverAsm.Model.Segments.RawTable Over}
    {mp : Nat → Option Over} (h : OverTableAt d a ctrl t mp) (hm : MovedAt d d' a a' 32)
    (hc : AgreeAt d d' ctrl (t.mask + 16))
    (hb : FullAgree d d' t (fun i ↦ ctrl - BitVec.ofNat 64 (48 * (i + 1))) 48) :
    OverTableAt d' a' ctrl t mp :=
  ⟨tableHdr_mv h.hdr hm hc, fun i hi hf ↦ ⟨wAgree0 (h.full i hi hf).1 (hb i hi hf) (by decide),
    CellAt.agree (h.full i hi hf).2.1 ((hb i hi hf).sub (o := 8) (by decide)),
    wAgreeLit 40 (h.full i hi hf).2.2.1 (hb i hi hf) (by decide),
    wAgreeLit 44 (h.full i hi hf).2.2.2 (hb i hi hf) (by decide)⟩, h.rep⟩

theorem links_mv {a a' ctrl : BitVec 64} {t : ProverAsm.Model.Segments.RawTable (List Nat)}
    {links : Nat → List Nat} (h : LinksAt d a ctrl t links) (hm : MovedAt d d' a a' 32)
    (hc : AgreeAt d d' ctrl (t.mask + 16)) (hb : FullAgree d d' t (linkBucket ctrl) 32)
    (hv : VecsAgree d d' ctrl t) : LinksAt d' a' ctrl t links := by
  refine ⟨tableHdr_mv h.hdr hm hc, fun i hi hf ↦ ?_, h.rep, h.nonempty⟩
  obtain ⟨hk, v, hvh, hel⟩ := h.full i hi hf
  refine ⟨wAgree0 hk (hb i hi hf) (by decide), v,
    VecHdrAt.agree hvh ((hb i hi hf).sub (o := 8) (by decide)), fun j hj ↦ ?_⟩
  exact wAgreeOff (o := 4 * j) (hel j hj) (hv i hi hf v hvh) (by omega)

/-- **A generic table whose header moved**, its control bytes and full buckets' entries (at most
`size` bytes each) where memory agrees. -/
theorem rawTable_mv {K V : Type} {size : Nat} {enc : K → V → List UInt8} {a a' ctrl : BitVec 64}
    {t : HashTable.RawTable K V} (h : HashTable.RawTableAt size enc d a ctrl t)
    (henc : ∀ k v, (enc k v).length ≤ size) (hm : MovedAt d d' a a' 32)
    (hc : AgreeAt d d' ctrl (HashTable.ctrlLen t.mask))
    (hb : ∀ i ≤ t.mask, t.Full i → AgreeAt d d' (HashTable.bucketAt ctrl size i) size) :
    HashTable.RawTableAt size enc d' a' ctrl t :=
  ⟨wordMv0 h.ptr hm (by decide), wordMv 8 h.mask hm (by decide), wordMv 16 h.growth hm (by decide),
    wordMv 24 h.items hm (by decide), h.align, fun j hj ↦ by rw [hc j hj]; exact h.ctrlBytes j hj,
    fun i hi hf ↦ BytesAt.agree (h.elems i hi hf) ((hb i hi hf).sub0 (henc _ _))⟩

theorem genTable_mv {K V W : Type} [DecidableEq K] {size : Nat} {enc : K → V → List UInt8}
    {hash : K → Nat} {key : K → Nat} {a a' ctrl : BitVec 64}
    {t : ProverAsm.Model.Segments.RawTable W} {val : V → W → Prop}
    (h : GenTableAt size enc hash key d a ctrl t val) (henc : ∀ k v, (enc k v).length ≤ size)
    (hm : MovedAt d d' a a' 32) (hc : AgreeAt d d' ctrl (t.mask + 16))
    (hb : FullAgree d d' t (HashTable.bucketAt ctrl size) size) :
    GenTableAt size enc hash key d' a' ctrl t val := by
  obtain ⟨g, hg, hmk, hi, hcj, hk, hv, hrep⟩ := h
  refine ⟨g, rawTable_mv hg henc hm (by simpa [HashTable.ctrlLen, hmk] using hc) fun i hi' hf ↦ ?_,
    hmk, hi, hcj, hk, hv, hrep⟩
  exact hb i (hmk ▸ hi') (by rw [← hcj]; exact hf)

theorem cache_mv {a a' : BitVec 64} {cx : CacheHdr} {c} (h : CacheAt d a cx c) (hm : MovedAt d d' a a' 32)
    (hc : AgreeAt d d' cx.ctrl (HashTable.ctrlLen cx.t.mask))
    (hb : ∀ i ≤ cx.t.mask, cx.t.Full i → AgreeAt d d' (HashTable.bucketAt cx.ctrl 16 i) 16) :
    CacheAt d' a' cx c :=
  ⟨rawTable_mv h.1 (fun _ _ ↦ by simp [enc64, u64Bytes, HashTable.u32Bytes]) hm hc hb, h.2⟩

/-- **A table of rows whose header moved**: its chunks' headers lie in its chunks' `Vec`'s
block. -/
theorem rowTable_mv {a a' : BitVec 64} {x : RowTable} (h : RowTableAt d a x)
    (hm : MovedAt d d' a a' 32) (hb : ∀ b ∈ x.outer.block 24, AgreeAt d d' b.1 b.2) :
    RowTableAt d' a' x where
  outer := vecHdr_mv h.outer (hm.sub0 (by decide))
  chunks i hi := VecHdrAt.agree (h.chunks i hi) (vec_elem_agree hb h.outer.2.2.2 hi)
  count := wordMv 24 h.count hm (by decide)
  caps := h.caps
  lens := h.lens
  nChunks := h.nChunks
  cap := h.cap
  align := h.align

/-- **The steps' `Vec<Lanes>` whose header moved**, its elements in its block. -/
theorem lanesAt_mv {la la' : BitVec 64} {ks : Array KeccakState} {bl : List Region}
    (h : LanesAt d la ks bl) (hm : MovedAt d d' la la' 24) (hb : ∀ b ∈ bl, AgreeAt d d' b.1 b.2) :
    LanesAt d' la' ks bl := by
  obtain ⟨hv, hh, rfl, hw, hc⟩ := h
  have hall := vec_agree hb hh.2.2.2
  refine ⟨hv, vecHdr_mv hh hm, rfl, fun j hj i hi ↦ ?_, hc⟩
  refine wAgreeOff (hw j hj i hi) hall ?_
  have := Nat.mul_le_mul_left WalkMem.lanesBytes (show j + 1 ≤ ks.size by omega)
  simp only [WalkMem.lanesBytes] at *
  omega

/-! ## The run -/

theorem streamAt_agree {a : BitVec 64} {e : BitVec 64 × Nat} {st : ProverAsm.Model.Execute.Stream}
    (h : StreamAt d a e st) (ha : AgreeAt d d' a 40) : StreamAt d' a e st :=
  ⟨wAgreeLit 16 h.entries ha (by decide), wAgreeLit 24 h.len ha (by decide), h.present, h.size,
    wAgreeLit 32 h.next ha (by decide)⟩

/-- **The run whose 288 bytes moved**, its streams and counts in their blocks. -/
theorem runAt_mv {ra ra' : BitVec 64} {hs : VecHdr} {es : Nat → BitVec 64 × Nat} {hc : VecHdr}
    {pcs : Nat} {r : ProverAsm.Model.Execute.Run} (h : RunAt d ra hs es hc pcs r)
    (hm : MovedAt d d' ra ra' runBytes) (hsb : ∀ b ∈ hs.block 40, AgreeAt d d' b.1 b.2)
    (hcb : ∀ b ∈ hc.block 4, AgreeAt d d' b.1 b.2) : RunAt d' ra' hs es hc pcs r where
  pc := wordMv 272 h.pc hm (by decide)
  fp := wordMv 276 h.fp hm (by decide)
  nextFree := wordMv 280 h.nextFree hm (by decide)
  steps := wordMv 264 h.steps hm (by decide)
  streams := vecHdr_mv h.streams (hm.sub0 (by decide))
  stream i hi := streamAt_agree (h.stream i hi) (vec_elem_agree hsb h.streams.2.2.2 hi)
  counts := vecHdr_mv h.counts (hm.sub (o := 24) (by decide))
  count i hi := wAgree0 (h.count i hi) (vec_elem_agree hcb h.counts.2.2.2 hi) (by decide)

/-! ## The segment -/

/-- **What a segment's `SegAt` reads off its 272 bytes agrees**: its events' and fixups' blocks,
its three tables' control bytes and full buckets, the links' `Vec<u32>`s. -/
structure TabsAgree (d d' : DataMem) (x : SegTables) : Prop where
  events : ∀ b ∈ x.events.block 32, AgreeAt d d' b.1 b.2
  fixups : ∀ b ∈ x.fixups.block 12, AgreeAt d d' b.1 b.2
  seedsC : AgreeAt d d' x.seedCtrl (x.seeds.mask + 16)
  seedsB : FullAgree d d' x.seeds (fun i ↦ x.seedCtrl - BitVec.ofNat 64 (40 * (i + 1))) 40
  overC : AgreeAt d d' x.overCtrl (x.over.mask + 16)
  overB : FullAgree d d' x.over (fun i ↦ x.overCtrl - BitVec.ofNat 64 (48 * (i + 1))) 48
  linksC : AgreeAt d d' x.linkCtrl (x.links.mask + 16)
  linksB : FullAgree d d' x.links (fun i ↦ x.linkCtrl - BitVec.ofNat 64 (32 * (i + 1))) 32
  vecs : VecsAgree d d' x.linkCtrl x.links

/-- **The segment whose 272 bytes moved**, what it reads off them agreeing. -/
theorem segAt_mv {sa sa' : BitVec 64} {x : SegTables} {g : ProverAsm.Model.Segments.Segment}
    (h : SegAt d sa x g) (hm : MovedAt d d' sa sa' segBytes) (ht : TabsAgree d d' x) :
    SegAt d' sa' x g where
  events := vecHdr_mv h.events (hm.sub0 (by decide))
  event i hi := EventAt.agree (h.event i hi) (vec_elem_agree ht.events h.events.2.2.2 hi)
  fixups := vecHdr_mv h.fixups (hm.sub (o := 24) (by decide))
  fixup i hi := FixupAt.agree (h.fixup i hi) (vec_elem_agree ht.fixups h.fixups.2.2.2 hi)
  pending := vecHdr_mv h.pending (hm.sub (o := 48) (by decide))
  seeds := cellTable_mv h.seeds (hm.sub (o := 88) (by decide)) ht.seedsC ht.seedsB
  overlay := overTable_mv h.overlay (hm.sub (o := 120) (by decide)) ht.overC ht.overB
  links := links_mv h.links (hm.sub (o := 152) (by decide)) ht.linksC ht.linksB ht.vecs
  own := ⟨wordMv 224 h.own.1 hm (by decide), wordMv 228 h.own.2.1 hm (by decide),
    wordMv 232 h.own.2.2.1 hm (by decide), wordMv 236 h.own.2.2.2 hm (by decide)⟩
  next := ⟨wordMv 240 h.next.1 hm (by decide), wordMv 244 h.next.2 hm (by decide)⟩
  used := wordMv 248 h.used hm (by decide)
  parLo := wordMv 256 h.parLo hm (by decide)
  counts := wordMv 260 h.counts hm (by decide)
  abandoned := wordMv 264 h.abandoned hm (by decide)

/-- Two tables' headers at one address: one control pointer and bucket mask; the control bytes
and full buckets of the second agree where the first's do. -/
theorem tableHdr_same {V V' : Type} {a ctrl ctrl0 : BitVec 64}
    {t : ProverAsm.Model.Segments.RawTable V} {t0 : ProverAsm.Model.Segments.RawTable V'}
    (h : TableHdrAt d a ctrl t) (h0 : TableHdrAt d a ctrl0 t0) {size : Nat}
    (hc : AgreeAt d d' ctrl0 (t0.mask + 16))
    (hb : FullAgree d d' t0 (fun i ↦ ctrl0 - BitVec.ofNat 64 (size * (i + 1))) size) :
    ctrl = ctrl0 ∧ t.mask = t0.mask ∧ (∀ i ≤ t.mask, t.ctrl i = t0.ctrl i) ∧
      AgreeAt d d' ctrl (t.mask + 16) ∧
      FullAgree d d' t (fun i ↦ ctrl - BitVec.ofNat 64 (size * (i + 1))) size := by
  have e1 : ctrl = ctrl0 := BitVec.eq_of_toNat_eq (h.ptr.2.symm.trans h0.ptr.2)
  have e2 : t.mask = t0.mask := h.mask.2.symm.trans h0.mask.2
  subst e1
  have e3 : ∀ i ≤ t.mask, t.ctrl i = t0.ctrl i := fun i hi ↦ by
    have h1 := h.ctrlBytes i (by omega)
    rw [h0.ctrlBytes i (by omega)] at h1
    exact (Option.some.inj h1).symm
  refine ⟨rfl, e2, e3, by rw [e2]; exact hc, fun i hi hf ↦ hb i (by rw [← e2]; exact hi) ?_⟩
  rw [← e3 i hi]; exact hf

/-- **A second segment at the same address reads the same bytes** off its 272: what `SegAt` reads
agrees for it where it does for the first. -/
theorem TabsAgree.of_same {sa : BitVec 64} {x x0 : SegTables} {g g0 : ProverAsm.Model.Segments.Segment}
    (h : SegAt d sa x g) (h0 : SegAt d sa x0 g0) (ht : TabsAgree d d' x0) : TabsAgree d d' x := by
  obtain ⟨-, -, -, sC, sB⟩ := tableHdr_same h.seeds.hdr h0.seeds.hdr ht.seedsC ht.seedsB
  obtain ⟨-, -, -, oC, oB⟩ := tableHdr_same h.overlay.hdr h0.overlay.hdr ht.overC ht.overB
  obtain ⟨lc, lm, lx, lC, lB⟩ := tableHdr_same h.links.hdr h0.links.hdr ht.linksC ht.linksB
  refine ⟨by rw [vecHdr_unique h.events h0.events]; exact ht.events,
    by rw [vecHdr_unique h.fixups h0.fixups]; exact ht.fixups, sC, sB, oC, oB, lC, lB,
    fun i hi hf v hv ↦ ?_⟩
  -- the bucket's `Vec<u32>` is the first segment's, of the same length
  have hf0 : (x0.links.ctrl i).toNat < 0x80 := by rw [← lx i hi]; exact hf
  have hi0 : i ≤ x0.links.mask := lm ▸ hi
  obtain ⟨-, v0, hv0, -⟩ := h0.links.full i hi0 hf0
  rw [← lc] at hv0
  have hlen : (x.links.val i).length = (x0.links.val i).length := hv.2.2.1.2.symm.trans hv0.2.2.1.2
  have hv' : VecHdrAt d (linkBucket x0.linkCtrl i + 8#64) v (x0.links.val i).length := by
    rw [← lc, ← vecHdr_unique hv0 hv]; exact hv0
  rw [hlen]
  exact ht.vecs i hi0 hf0 v hv'

end

end ProverX64V3Clmul.Execute.SegWalk.Kit
