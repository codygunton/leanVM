module

public import ProverX64V3Clmul.Execute.SegWalk.Callee.ReadK.SetOver
public import ProverX64V3Clmul.Execute.SegWalk.Callee.CacheInsert.Contract
public import ProverX64V3Clmul.Execute.SegWalk.Put.Held
public import ProverX64V3Clmul.Execute.SegWalk.Glue
public import ProverX64V3Clmul.Execute.SegWalk.RunCallees
public import Bridge.ProverAsm.Statement.RawVec
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Heavy
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# `walk::<Segment>`'s inlined `bump` (x86-64): the machine after each write

`Machine::bump` for `Segment` (`segments.rs:659`), as `walk::<Segment>` inlines it in the reads
(`Xor`/`Mul`'s `read a`, `read b`, directives 8935 to 9001 and 9040 to 9159) and in
`put_counted`'s count (`row`'s first part):

| write | code (`read a`) | lemma |
|---|---|---|
| an own cell's count, `+1` (`u32` at the cell's `24`) | `incl %edx; movl %edx, 24(%rax,%rcx)` (8971) | `SegHeld.countOwn` |
| `counts = max(counts, count + 1)` (`260`) | `cmoval; movl %eax, 260(%rdi)` (8975) | (with `countOwn`) |
| another cell's count, `+1`, in its overlay bucket | `incl %ecx; movl %ecx, 24(%rax)` (8984) | `SegHeld.countOver` |
| the pending count `(nbump, c)` pushed (`u8` at `8 len`, `u32` at `8 len + 4`; `len + 1` at `64`) | 8996 to 8999 | `SegHeld.pendPush` |
| `nbump + 1` (`u8` at `265`) | `incb 265(%rdi)` (9001) | `SegHeld.nbumpInc` |
| a full `Vec` of the segment grown (`grow_one`, RDI the `Vec`'s `RawVecInner`) | `callq …grow_one…` (8992) | `growVec_seg`, `growVec_step` |

The `Vec`s of the segment `growVec_seg` takes (`SegVec`), by their offset and element size
(`SegAt`): the events (`0`, `32`), the fixups (`24`, `12`), the pending counts (`48`, `8`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart' apart_of_pairwise)
open ProverAsm.Model.Segments (Segment SegMem)
open ProverAsm.Model.Execute (Cell)
open ProverAsm.Model.Hints (GPow)

/-! ## The segment's `Vec`s -/

@[expose] public section

/-- **A `Vec` of the segment** (`SegAt`): the events, the fixups, the pending counts. -/
inductive SegVec
  | events
  | fixups
  | pending
  deriving DecidableEq

namespace SegVec

/-- The `Vec`'s offset in the segment. -/
def off : SegVec → Nat
  | events => 0
  | fixups => 24
  | pending => 48

/-- The `Vec`'s element size: `Event`, `Fixup`, `(u8, u32)`. -/
def size : SegVec → Nat
  | events => 32
  | fixups => 12
  | pending => 8

/-- The `Vec`'s header in the tables. -/
def hdr : SegVec → SegTables → VecHdr
  | events, x => x.events
  | fixups, x => x.fixups
  | pending, x => x.pending

/-- The tables with the `Vec`'s header `y`. -/
def setHdr : SegVec → SegHdrs → VecHdr → SegHdrs
  | events, h, y => { h with x.events := y }
  | fixups, h, y => { h with x.fixups := y }
  | pending, h, y => { h with x.pending := y }

/-- The `Vec`'s length in the model. -/
def len : SegVec → Segment → Nat
  | events, g => g.events.size
  | fixups, g => g.fixups.size
  | pending, g => g.pending.size

/-- **The `Vec`'s elements at `p`** in memory `d` are the segment `g`'s (`SegAt`, `PendingAt`). -/
def ElemsAt : SegVec → DataMem → BitVec 64 → Segment → Prop
  | events, d, p, g => ∀ i (hi : i < g.events.size),
      EventAt d (p + BitVec.ofNat 64 (32 * i)) g.events[i]
  | fixups, d, p, g => ∀ i (hi : i < g.fixups.size),
      FixupAt d (p + BitVec.ofNat 64 (12 * i)) g.fixups[i]
  | pending, d, p, g => PendingAt d p g.pending

/-- The segment's blocks before the `Vec`'s (`SegHdrs.blocks`). -/
def before : SegVec → SegHdrs → List Region
  | events, _ => []
  | fixups, h => h.x.events.block 32
  | pending, h => h.x.events.block 32 ++ h.x.fixups.block 12

/-- The segment's tables' blocks and the links' `Vec`s', after its `Vec`s'. -/
def tableBlocks (h : SegHdrs) : List Region :=
  seedBlock h.x ++ HashTable.block 48 h.x.overCtrl h.x.over.mask ++
    HashTable.block 32 h.x.linkCtrl h.x.links.mask ++ HashTable.block 16 h.cx.ctrl h.cx.t.mask ++ h.lv

/-- The segment's blocks after the `Vec`'s. -/
def after : SegVec → SegHdrs → List Region
  | events, h => h.x.fixups.block 12 ++ h.x.pending.block 8 ++ tableBlocks h
  | fixups, h => h.x.pending.block 8 ++ tableBlocks h
  | pending, h => tableBlocks h

/-- **Two segments alike but for the `Vec` `v`'s elements** (and what memory does not hold). -/
structure Rest (v : SegVec) (g g' : Segment) : Prop where
  own : g'.own = g.own
  next : g'.next = g.next
  parLo : g'.parLo = g.parLo
  seeds : g'.seeds = g.seeds
  overlay : g'.overlay = g.overlay
  links : g'.links = g.links
  used : g'.used = g.used
  counts : g'.counts = g.counts
  abandoned : g'.abandoned = g.abandoned
  nbump : g'.nbump = g.nbump
  cache : g'.cache = g.cache
  vecs : ∀ w, w ≠ v → w.len g' = w.len g ∧ ∀ d p, w.ElemsAt d p g → w.ElemsAt d p g'

end SegVec

/-- The `n` bytes from `a'` in `d'` are the `n` bytes from `a` in `d`. -/
def MovedAt (d d' : DataMem) (a a' : BitVec 64) (n : Nat) : Prop :=
  ∀ i < n, d'.get? (a' + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)

/-- `d'` with the `k` bytes from `a` set back to `d`'s. -/
def patch (d d' : DataMem) (a : BitVec 64) : Nat → DataMem
  | 0 => d'
  | k + 1 =>
    match d.get? (a + BitVec.ofNat 64 k) with
    | some b => (patch d d' a k).insert (a + BitVec.ofNat 64 k) b
    | none => (patch d d' a k).erase (a + BitVec.ofNat 64 k)

/-- **`grow_one`'s tables**: `h` with the `Vec` `v`'s header a new `y`, of capacity
`max (2 · cap) 4`, with room for one more of the segment `g`'s elements. -/
def GrownVec (v : SegVec) (h : SegHdrs) (g : Segment) (h' : SegHdrs) : Prop :=
  ∃ y : VecHdr, h' = v.setHdr h y ∧ y.cap.toNat = max (2 * (v.hdr h.x).cap.toNat) 4 ∧
    v.len g < y.cap.toNat

end

/-! ## Memory: moved bytes, patched bytes -/

public section

variable {d d' : DataMem}

theorem MovedAt.sub {a a' : BitVec 64} {N o k : Nat} (h : MovedAt d d' a a' N) (hk : o + k ≤ N) :
    MovedAt d d' (a + BitVec.ofNat 64 o) (a' + BitVec.ofNat 64 o) k := fun i hi ↦ by
  rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact h (o + i) (by omega)

/-- A word moved with its bytes. -/
theorem wMove {a a' : BitVec 64} {n v : Nat} (h : WordAt d a n v) (hm : MovedAt d d' a a' n) :
    WordAt d' a' n v := by
  refine ⟨fun i hi ↦ by rw [hm i hi]; exact h.1 i hi, ?_⟩
  rw [← h.2]
  unfold wordOf
  congr 1
  exact List.map_congr_left fun i hi ↦ by rw [hm i (List.mem_range.1 hi)]

theorem wMove0 {a a' : BitVec 64} {N n v : Nat} (h : WordAt d a n v) (hm : MovedAt d d' a a' N)
    (hk : n ≤ N) : WordAt d' a' n v :=
  wMove h fun i hi ↦ hm i (by omega)

theorem wMoveLit {a a' : BitVec 64} {N n v : Nat} (k : Nat) (h : WordAt d (a + BitVec.ofNat 64 k) n v)
    (hm : MovedAt d d' a a' N) (hk : k + n ≤ N) : WordAt d' (a' + BitVec.ofNat 64 k) n v :=
  wMove h (hm.sub hk)

theorem EventAt.move {a a' : BitVec 64} {e : ProverAsm.Model.Segments.Event} (h : EventAt d a e)
    (hm : MovedAt d d' a a' 32) : EventAt d' a' e := by
  cases e with
  | put c v =>
    obtain ⟨h0, h4, h8, h16, h24⟩ := h
    exact ⟨wMove0 h0 hm (by decide), wMoveLit 4 h4 hm (by decide), wMoveLit 8 h8 hm (by decide),
      wMoveLit 16 h16 hm (by decide), wMoveLit 24 h24 hm (by decide)⟩
  | link a2 a3 =>
    obtain ⟨h0, h4, h8⟩ := h
    exact ⟨wMove0 h0 hm (by decide), wMoveLit 4 h4 hm (by decide), wMoveLit 8 h8 hm (by decide)⟩
  | unwritten c =>
    obtain ⟨h0, h4⟩ := h
    exact ⟨wMove0 h0 hm (by decide), wMoveLit 4 h4 hm (by decide)⟩

theorem FixupAt.move {a a' : BitVec 64} {f : ProverAsm.Model.Segments.Fixup} (h : FixupAt d a f)
    (hm : MovedAt d d' a a' 12) : FixupAt d' a' f :=
  ⟨wMove0 h.row hm (by decide), wMoveLit 4 h.cell hm (by decide), wMoveLit 8 h.field hm (by decide),
    wMoveLit 9 h.table hm (by decide), h.tableLt⟩

theorem PendingAt.move {a a' : BitVec 64} {p : Array (Nat × Nat)} (h : PendingAt d a p)
    (hm : MovedAt d d' a a' (8 * p.size)) : PendingAt d' a' p := fun i hi ↦
  ⟨wMoveLit (8 * i) (h i hi).1 hm (by omega), wMoveLit (8 * i + 4) (h i hi).2 hm (by omega)⟩

open Classical in
/-- **The patched memory**: `d`'s bytes in the `k` bytes from `a`, `d'`'s elsewhere. -/
theorem patch_get (d d' : DataMem) (a : BitVec 64) (k : Nat) (p : BitVec 64) :
    (patch d d' a k).get? p = if InRange a k p then d.get? p else d'.get? p := by
  have hex : ∀ k, (∃ j < k, p = a + BitVec.ofNat 64 j) ↔ InRange a k p := fun k ↦
    ⟨fun ⟨j, hj, e⟩ ↦ e ▸ inRange_of_lt a hj, fun hp ↦ ⟨(p - a).toNat, hp, (base_off a p).symm⟩⟩
  rw [← if_congr (hex k) rfl rfl]
  induction k with
  | zero => simp [patch]
  | succ k ih =>
    have hiff : (∃ j < k + 1, p = a + BitVec.ofNat 64 j) ↔
        p = a + BitVec.ofNat 64 k ∨ ∃ j < k, p = a + BitVec.ofNat 64 j :=
      ⟨fun ⟨j, hj, e⟩ ↦ if h : j < k then .inr ⟨j, h, e⟩ else .inl (by rw [e, show j = k by omega]),
        fun h ↦ h.elim (fun e ↦ ⟨k, by omega, e⟩) fun ⟨j, hj, e⟩ ↦ ⟨j, by omega, e⟩⟩
    simp only [hiff]
    by_cases hp : p = a + BitVec.ofNat 64 k
    · subst hp
      simp only [true_or, ↓reduceIte]
      cases hd : d.get? (a + BitVec.ofNat 64 k) <;> rw [Std.ExtHashMap.get?_eq_getElem?] at hd
      · simp [patch, hd, Std.ExtHashMap.get?_eq_getElem?]
      · simp [patch, hd, Std.ExtHashMap.get?_eq_getElem?]
    · simp only [hp, false_or]
      rw [← ih]
      cases hd : d.get? (a + BitVec.ofNat 64 k) <;> rw [Std.ExtHashMap.get?_eq_getElem?] at hd <;>
        simp [patch, hd, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert,
          Std.ExtHashMap.getElem?_erase, Ne.symm hp]

theorem patch_off {d d' : DataMem} {a : BitVec 64} {k : Nat} {p : BitVec 64} (hp : ¬ InRange a k p) :
    (patch d d' a k).get? p = d'.get? p := by
  rw [patch_get]; simp [hp]

end

/-! ## The segment's `Vec`s -/

public section

namespace SegVec

variable {d d' : DataMem}

theorem blocks_split (v : SegVec) (h : SegHdrs) :
    h.blocks = v.before h ++ (v.hdr h.x).block v.size ++ v.after h := by
  cases v <;> simp [SegHdrs.blocks, before, after, hdr, size, tableBlocks, seedBlock, List.append_assoc]

theorem setHdr_blocks (v : SegVec) (h : SegHdrs) (y : VecHdr) :
    (v.setHdr h y).blocks = v.before h ++ y.block v.size ++ v.after h := by
  cases v <;> simp only [SegHdrs.blocks, setHdr, before, after, size, tableBlocks, List.append_assoc] <;>
    rfl

theorem emptyCtrls_setHdr (v : SegVec) (h : SegHdrs) (y : VecHdr) :
    emptyCtrls (v.setHdr h y) = emptyCtrls h := by
  cases v <;> rfl

theorem hdr_setHdr (v : SegVec) (h : SegHdrs) (y : VecHdr) : v.hdr (v.setHdr h y).x = y := by
  cases v <;> rfl

theorem hdr_setHdr_ne {v w : SegVec} (hw : w ≠ v) (h : SegHdrs) (y : VecHdr) :
    w.hdr (v.setHdr h y).x = w.hdr h.x := by
  cases v <;> cases w <;> first | rfl | exact absurd rfl hw

theorem setHdr_self (v : SegVec) (h : SegHdrs) : v.setHdr h (v.hdr h.x) = h := by
  cases v <;> rfl

theorem off_sep {v w : SegVec} (hw : w ≠ v) : w.off + 24 ≤ v.off ∨ v.off + 24 ≤ w.off := by
  cases v <;> cases w <;> first | exact absurd rfl hw | decide

theorem off_le (v : SegVec) : v.off ≤ 48 := by cases v <;> decide

theorem size_pos (v : SegVec) : 0 < v.size := by cases v <;> decide

theorem block_mem_rest {v w : SegVec} (hw : w ≠ v) {h : SegHdrs} {b : Region}
    (hb : b ∈ (w.hdr h.x).block w.size) : b ∈ v.before h ++ v.after h := by
  cases v <;> cases w <;> first | exact absurd rfl hw | simp_all [before, after, hdr, size]

theorem table_mem_rest (v : SegVec) {h : SegHdrs} {b : Region} (hb : b ∈ tableBlocks h) :
    b ∈ v.before h ++ v.after h := by
  cases v <;> simp [before, after, hb]

theorem caps_setHdr (v : SegVec) {h : SegHdrs} {y : VecHdr} (hc : h.x.CapsOk)
    (hy : v.size * y.cap.toNat < 2 ^ 63) : (v.setHdr h y).x.CapsOk := by
  obtain ⟨h1, h2, h3⟩ := hc
  cases v
  exacts [⟨hy, h2, h3⟩, ⟨h1, hy, h3⟩, ⟨h1, h2, hy⟩]

theorem caps (v : SegVec) {h : SegHdrs} (hc : h.x.CapsOk) :
    v.size * (v.hdr h.x).cap.toNat < 2 ^ 63 := by
  obtain ⟨h1, h2, h3⟩ := hc
  cases v
  exacts [h1, h2, h3]

/-- The `Vec`'s header and elements, from the segment in full. -/
theorem of_full (w : SegVec) {sa : BitVec 64} {h : SegHdrs} {g : Segment} {pgt ga : BitVec 64}
    {n : Nat} (hF : SegFullAt d sa h g pgt ga n) :
    VecHdrAt d (sa + BitVec.ofNat 64 w.off) (w.hdr h.x) (w.len g) ∧
      w.ElemsAt d (w.hdr h.x).ptr g := by
  cases w
  · rw [show sa + BitVec.ofNat 64 SegVec.events.off = sa by simp [off]]
    exact ⟨hF.seg.events, hF.seg.event⟩
  · exact ⟨hF.seg.fixups, hF.seg.fixup⟩
  · exact ⟨hF.seg.pending, hF.pending⟩

theorem ElemsAt.agree (w : SegVec) {p : BitVec 64} {g : Segment} (he : w.ElemsAt d p g)
    (ha : AgreeAt d d' p (w.size * w.len g)) : w.ElemsAt d' p g := by
  cases w
  · exact fun i hi ↦ EventAt.agree (he i hi) (ha.sub (by show 32 * i + 32 ≤ 32 * g.events.size; omega))
  · exact fun i hi ↦ FixupAt.agree (he i hi) (ha.sub (by show 12 * i + 12 ≤ 12 * g.fixups.size; omega))
  · exact PendingAt.agree he ha

theorem ElemsAt.move (w : SegVec) {p p' : BitVec 64} {g : Segment} (he : w.ElemsAt d p g)
    (hm : MovedAt d d' p p' (w.size * w.len g)) : w.ElemsAt d' p' g := by
  cases w
  · exact fun i hi ↦ EventAt.move (he i hi) (hm.sub (by show 32 * i + 32 ≤ 32 * g.events.size; omega))
  · exact fun i hi ↦ FixupAt.move (he i hi) (hm.sub (by show 12 * i + 12 ≤ 12 * g.fixups.size; omega))
  · exact PendingAt.move he hm

end SegVec

variable [Kraken.Labels] {σ : RtState} {d d' : DataMem} {sa : BitVec 64} {h : SegHdrs}
  {s : SegMem GPow} {pg : Nat → BitVec 64} {pgt ga : BitVec 64} {n : Nat} {gh : GPowHdr}
  {tb : Option GPowHdr}

/-- **The segment in full after a write to a `Vec`'s header and elements**: memory that agrees on
the segment's bytes but the `Vec`'s header, on the segment's other blocks and on the empty tables'
static groups, holding the `Vec`'s new header `y` and the new segment's elements. -/
theorem SegFullAt.of_vec (v : SegVec) (H : SegHeld σ d sa h s pg pgt ga n gh tb) {y : VecHdr}
    {g' : Segment} (hR : v.Rest s.seg g')
    (hS : ∀ o k, o + k ≤ segBytes → (o + k ≤ v.off ∨ v.off + 24 ≤ o) →
      AgreeAt d d' (sa + BitVec.ofNat 64 o) k)
    (hB : ∀ b ∈ v.before h ++ v.after h, AgreeAt d d' b.1 b.2)
    (hE : ∀ c ∈ emptyCtrls h, AgreeAt d d' c 16)
    (hhdr : VecHdrAt d' (sa + BitVec.ofNat 64 v.off) y (v.len g'))
    (hel : v.ElemsAt d' y.ptr g') :
    SegFullAt d' sa (v.setHdr h y) g' pgt ga n := by
  have hF := H.full
  have hA := hF.seg
  have agS : ∀ o k, o + k ≤ segBytes → 72 ≤ o → AgreeAt d d' (sa + BitVec.ofNat 64 o) k :=
    fun o k hok ho ↦ hS o k hok (.inr (by have := v.off_le; omega))
  -- Each `Vec`: `v` as given, the others as they were.
  have vecs : ∀ w : SegVec,
      VecHdrAt d' (sa + BitVec.ofNat 64 w.off) (w.hdr (v.setHdr h y).x) (w.len g') ∧
        w.ElemsAt d' (w.hdr (v.setHdr h y).x).ptr g' := by
    intro w
    by_cases hw : w = v
    · subst hw
      rw [SegVec.hdr_setHdr]
      exact ⟨hhdr, hel⟩
    · rw [SegVec.hdr_setHdr_ne hw]
      obtain ⟨hl, ht⟩ := hR.vecs w hw
      obtain ⟨hh, he⟩ := SegVec.of_full w hF
      have hwo : w.off + 24 ≤ segBytes := by have := w.off_le; unfold segBytes; omega
      rw [hl]
      exact ⟨VecHdrAt.agree hh (hS w.off 24 hwo (SegVec.off_sep hw)),
        ht _ _ (SegVec.ElemsAt.agree w he
          (vec_agree (fun b hb ↦ hB b (SegVec.block_mem_rest hw hb)) hh.2.2.2))⟩
  obtain ⟨evH, evE⟩ := vecs .events
  obtain ⟨fxH, fxE⟩ := vecs .fixups
  obtain ⟨pnH, pnE⟩ := vecs .pending
  rw [show sa + BitVec.ofNat 64 SegVec.events.off = sa by simp [SegVec.off]] at evH
  -- The tables, from their blocks or static groups.
  have hEb := fun c hc ↦ (H.empty c hc).2.2.2.2.2.2
  have inT : ∀ {b : Region}, b ∈ SegVec.tableBlocks h → AgreeAt d d' b.1 b.2 := fun hb ↦
    hB _ (SegVec.table_mem_rest v hb)
  have tab : ∀ {V : Type} (size : Nat) (ctrl : BitVec 64) (t : ProverAsm.Model.Segments.RawTable V),
      (t.mask ≠ 0 → (ctrl - BitVec.ofNat 64 (size * (t.mask + 1)),
        size * (t.mask + 1) + t.mask + 1 + 16) ∈ SegVec.tableBlocks h) →
      (t.mask = 0 → ctrl ∈ emptyCtrls h) →
      (∀ j < t.mask + 16, d.get? (ctrl + BitVec.ofNat 64 j) = some (t.ctrl j)) →
      AgreeAt d d' ctrl (t.mask + 16) ∧
        ∀ i ≤ t.mask, (t.ctrl i).toNat < 0x80 →
          AgreeAt d d' (ctrl - BitVec.ofNat 64 (size * (i + 1))) size :=
    fun size ctrl t hb he hc ↦ table_agree (fun hm ↦ inT (hb hm)) fun hm ↦
      ⟨hE ctrl (he hm), static_ctrl (hEb ctrl (he hm)) hc⟩
  have tSeeds := tab 40 h.x.seedCtrl h.x.seeds
    (fun hm ↦ by simp [SegVec.tableBlocks, seedBlock, hm, Args.cellTableBlock])
    (fun hm ↦ by simp [emptyCtrls, hm]) hA.seeds.hdr.ctrlBytes
  have tOver := tab 48 h.x.overCtrl h.x.over
    (fun hm ↦ by simp [SegVec.tableBlocks, block_of_dvd (show 48 % 16 = 0 by decide) hm])
    (fun hm ↦ by simp [emptyCtrls, hm]) hA.overlay.hdr.ctrlBytes
  have tLinks := tab 32 h.x.linkCtrl h.x.links
    (fun hm ↦ by simp [SegVec.tableBlocks, block_of_dvd (show 32 % 16 = 0 by decide) hm])
    (fun hm ↦ by simp [emptyCtrls, hm]) hA.links.hdr.ctrlBytes
  obtain ⟨hcg, -⟩ := hF.cache
  have tCache := tab 16 h.cx.ctrl (⟨h.cx.t.mask, h.cx.t.items, h.cx.t.ctrl, fun _ ↦ 0, fun _ ↦ ()⟩ :
      ProverAsm.Model.Segments.RawTable Unit)
    (fun hm ↦ by simp [SegVec.tableBlocks, block_of_dvd (show 16 % 16 = 0 by decide) hm])
    (fun hm ↦ by dsimp only at hm; simp [emptyCtrls, hm]) hcg.ctrlBytes
  have hvecs : VecsAgree d d' h.x.linkCtrl h.x.links := fun i hi hf w hw ↦ by
    obtain ⟨w', hw', hin⟩ := hF.linkVecs.mem i hi hf
    rw [vecHdr_unique hw' hw] at hin
    exact vec_agree (fun b hb ↦ inT (by simp [SegVec.tableBlocks, hin b hb])) hw.2.2.2
  have hSc := Scalars.of_full hF
  cases v <;> exact {
    seg := {
      events := evH
      event := evE
      fixups := fxH
      fixup := fxE
      pending := pnH
      seeds := by
        rw [hR.seeds]; exact CellTableAt.agree hA.seeds (agS 88 32 (by decide) (by decide)) tSeeds.1 tSeeds.2
      overlay := by
        rw [hR.overlay]
        exact OverTableAt.agree hA.overlay (agS 120 32 (by decide) (by decide)) tOver.1 tOver.2
      links := by
        rw [hR.links]
        exact LinksAt.agree hA.links (agS 152 32 (by decide) (by decide)) tLinks.1 tLinks.2 hvecs
      own := by
        rw [hR.own]
        exact ⟨wAgree hA.own.1 (agS 224 4 (by decide) (by decide)),
          wAgree hA.own.2.1 (agS 228 4 (by decide) (by decide)),
          wAgree hA.own.2.2.1 (agS 232 4 (by decide) (by decide)),
          wAgree hA.own.2.2.2 (agS 236 4 (by decide) (by decide))⟩
      next := by
        rw [hR.next]
        exact ⟨wAgree hA.next.1 (agS 240 4 (by decide) (by decide)),
          wAgree hA.next.2 (agS 244 4 (by decide) (by decide))⟩
      used := by rw [hR.used]; exact wAgree hSc.used (agS 248 8 (by decide) (by decide))
      parLo := by rw [hR.parLo]; exact wAgree hSc.parLo (agS 256 4 (by decide) (by decide))
      counts := by rw [hR.counts]; exact wAgree hSc.counts (agS 260 4 (by decide) (by decide))
      abandoned := by
        rw [hR.abandoned]; exact wAgree hSc.abandoned (agS 264 1 (by decide) (by decide)) }
    seedsGen := GenTableAt.agree hF.seedsGen (fun _ _ ↦ by simp [encSeed, HashTable.u32Bytes])
      (agS 88 32 (by decide) (by decide)) tSeeds.1 tSeeds.2
    overGen := GenTableAt.agree hF.overGen (fun _ _ ↦ by simp [encOver, HashTable.u32Bytes])
      (agS 120 32 (by decide) (by decide)) tOver.1 tOver.2
    linksGen := GenTableAt.agree hF.linksGen
      (fun _ _ ↦ by simp [HashTable.enc32, HashTable.u32Bytes]) (agS 152 32 (by decide) (by decide))
      tLinks.1 tLinks.2
    cache := by
      rw [hR.cache]; exact CacheAt.agree hF.cache (agS 192 32 (by decide) (by decide)) tCache.1 tCache.2
    pending := pnE
    nbump := by rw [hR.nbump]; exact wAgree hSc.nbump (agS 265 1 (by decide) (by decide))
    linkVecs := LinkVecsIn.agree hF.linkVecs fun i hi hf ↦ (tLinks.2 i hi hf).sub (o := 8) (by decide)
    pages := ⟨wAgree hF.pages.1 (agS 72 8 (by decide) (by decide)),
      wAgree hF.pages.2 (agS 80 8 (by decide) (by decide))⟩
    g := wAgree hF.g (agS 184 8 (by decide) (by decide)) }

end

public section

variable [Kraken.Labels] {σ : RtState} {d d' : DataMem} {sa : BitVec 64} {h : SegHdrs}
  {s : SegMem GPow} {pg : Nat → BitVec 64} {pgt ga : BitVec 64} {n : Nat} {gh : GPowHdr}
  {tb : Option GPowHdr}

/-! ## The writes -/

omit [Kraken.Labels] in
/-- A byte of `k` bytes at offset `o` from `a`, `o + k ≤ N`, is one of the `N` bytes from `a`. -/
theorem inRange_widen {a p : BitVec 64} {o k N : Nat} (hk : o + k ≤ N) (hN : N < 2 ^ 64)
    (hp : InRange (a + BitVec.ofNat 64 o) k p) : InRange a N p := by
  unfold InRange at hp ⊢
  have h1 : p - a = (p - (a + BitVec.ofNat 64 o)) + BitVec.ofNat 64 o := by ring
  rw [h1, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show o < 2 ^ 64 by omega)]
  exact lt_of_le_of_lt (Nat.mod_le _ _) (by omega)

/-- **An own cell's count raised** (`count + 1` at the cell's `24`, `counts = max(counts, count +
1)` at `260`): memory changed on the footprint only in those 8 bytes, which hold the new values; the
machine with the cell's count raised in its page and `counts` raised, as `bump` leaves an own cell
but for `nbump`. -/
theorem SegHeld.countOwn (H : SegHeld σ d sa h s pg pgt ga n gh tb) (hk : Kept d d') {c : Nat}
    (hc : s.own c = true) (hcn : c < pageCells * n)
    (hag : ∀ p, Foot sa h s pg pgt ga n gh tb p → ¬ InRange (cellAddr pg c + 24#64) 4 p →
      ¬ InRange (sa + 260#64) 4 p → d'.get? p = d.get? p)
    (hcnt : WordAt d' (cellAddr pg c + 24#64) 4 ((s.mem.cells c).count + 1))
    (hcts : WordAt d' (sa + 260#64) 4 (max s.seg.counts ((s.mem.cells c).count + 1))) :
    SegHeld σ d' sa h
      { s with
        mem := s.mem.setCell c { s.mem.cells c with count := (s.mem.cells c).count + 1 }
        seg.counts := max s.seg.counts ((s.mem.cells c).count + 1) } pg pgt ga n gh tb := by
  -- The cell's page and the segment: regions of the machine, apart.
  obtain ⟨ec, nc, hj⟩ := cellAddr_toNat H hcn
  have hpm := page_mem (sa := sa) (ga := ga) (pgt := pgt) (pg := pg) (h := h) (gh := gh) hj s.mem.g
  have hnwP := H.disj.1 _ hpm
  have hnwS : NoWrap sa segBytes := H.disj.1 _ List.mem_cons_self
  have hSP : Apart sa segBytes (pg (c / pageCells)) (cellBytes * pageCells) :=
    (List.pairwise_cons.mp H.disj.2).1 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_map.2 ⟨_, List.mem_range.2 hj, rfl⟩)))))
  have hm := Nat.mod_lt c (show 0 < pageCells by decide)
  have hnwc : NoWrap (cellAddr pg c) cellBytes := by
    unfold NoWrap; rw [ec]; unfold cellBytes at *; omega
  have hcellP : ∀ {o k : Nat} {p : BitVec 64}, o + k ≤ cellBytes →
      InRange (cellAddr pg c + BitVec.ofNat 64 o) k p →
      InRange (pg (c / pageCells)) (cellBytes * pageCells) p := fun hok hp ↦ by
    rw [cellAddr, BitVec.add_assoc, ← BitVec.ofNat_add] at hp
    exact inRange_of_off hnwP (by unfold cellBytes at *; omega) hp
  have hcntS : ∀ p, InRange (sa + 260#64) 4 p → InRange sa segBytes p := fun p hp ↦
    inRange_of_off (o := 260) (k := 4) hnwS (by decide) hp
  -- A cell's byte is not a `counts` byte.
  have notCnt : ∀ {o k : Nat} {p : BitVec 64}, o + k ≤ cellBytes →
      InRange (cellAddr pg c + BitVec.ofNat 64 o) k p → ¬ InRange (sa + 260#64) 4 p :=
    fun hok hp hq ↦ not_inRange_of_apart' hnwP hnwS (Hints.apart_symm hSP) (hcellP hok hp)
      (hcntS _ hq)
  -- The intermediate memory: `d'` with `counts` as in `d`.
  have hg := patch_get d d' (sa + 260#64) 4
  -- First the cell's count, in the page.
  have hk1 : Kept d (patch d d' (sa + 260#64) 4) := fun p hp ↦ by
    rw [hg]; split
    · exact hp
    · exact hk p hp
  have hr : segReads s.seg c = true := by simp only [segReads, Bool.or_eq_true]; exact .inl hc
  have hC := H.cells c hcn hr
  have agC : ∀ o k, o + k ≤ cellBytes → (o + k ≤ 24 ∨ 28 ≤ o) →
      AgreeAt d (patch d d' (sa + 260#64) 4) (cellAddr pg c + BitVec.ofNat 64 o) k :=
    fun o k hok hsep ↦ AgreeAt.of_inRange fun p hp ↦ by
      rw [patch_off (notCnt hok hp)]
      exact hag p (.inl ⟨_, hpm, hcellP hok hp⟩)
        (not_both_off hnwc (o' := 24) (k' := 4) hok (by decide) hsep hp) (notCnt hok hp)
  have ag0 : AgreeAt d (patch d d' (sa + 260#64) 4) (cellAddr pg c) 8 := by
    have := agC 0 8 (by decide) (.inl (by decide))
    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
  have hx1 : CellAt (patch d d' (sa + 260#64) 4) (cellAddr pg c)
      { s.mem.cells c with count := (s.mem.cells c).count + 1 } :=
    ⟨wAgree hC.c0 ag0, wAgree hC.c1 (agC 8 8 (by decide) (.inl (by decide))),
      wAgree hC.c2 (agC 16 8 (by decide) (.inl (by decide))),
      WordAt.of_agree hcnt fun i hi ↦ by
        rw [patch_off (notCnt (o := 24) (k := 4) (by decide) (inRange_of_lt _ hi))],
      wAgree hC.state (agC 28 1 (by decide) (.inr (by decide)))⟩
  have H1 := H.setOwn hk1 hc hcn (fun p hp hn ↦ by
      rw [hg]; split
      · rfl
      · next hq =>
        exact hag p hp (fun h' ↦ hn (inRange_widen (o := 24) (k := 4) (by decide) (by decide) h'))
          hq) hx1
  rw [show s.setSlot c { s.mem.cells c with count := (s.mem.cells c).count + 1 } =
      { s with mem := s.mem.setCell c { s.mem.cells c with count := (s.mem.cells c).count + 1 } }
    by simp [SegMem.setSlot, hc]] at H1
  -- Then `counts`, a scalar.
  have agS : ∀ o k, o + k ≤ segBytes → (o + k ≤ 260 ∨ 264 ≤ o) →
      AgreeAt d d' (sa + BitVec.ofNat 64 o) k := fun o k hok hsep ↦ AgreeAt.of_inRange fun p hp ↦
    hag p (.inl ⟨(sa, segBytes), List.mem_cons_self, inRange_of_off hnwS hok hp⟩)
      (fun hq ↦ not_inRange_of_apart' hnwS hnwP hSP (inRange_of_off hnwS hok hp)
        (hcellP (o := 24) (k := 4) (by decide) hq))
      (not_both_off hnwS (o' := 260) (k' := 4) hok (by decide) (by omega) hp)
  have sc := Scalars.of_full H.full
  refine H1.scalars (fun p hp ↦ ?_) (fun p _ hp ↦ ?_) rfl
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    ⟨wAgree sc.used (agS 248 8 (by decide) (by decide)),
      wAgree sc.parLo (agS 256 4 (by decide) (by decide)), hcts,
      wAgree sc.abandoned (agS 264 1 (by decide) (by decide)),
      wAgree sc.nbump (agS 265 1 (by decide) (by decide))⟩
  · rw [hg] at hp; split at hp
    · exact hk p hp
    · exact hp
  · have e : sa + 260#64 = (sa + 248#64) + BitVec.ofNat 64 12 := by rw [BitVec.add_assoc]; rfl
    have hns : ¬ InRange (sa + 260#64) 4 p := fun hq ↦ hp (by
      rw [e] at hq
      exact inRange_widen (o := 12) (k := 4) (N := 18) (by decide) (by decide) hq)
    rw [patch_off hns]

/-- **A full overlay bucket lies in the overlay's block**: bucket `i` (full, `i ≤ mask`) is the 48
bytes at offset `o` of a block `(ob, L)` of the segment, which does not wrap. -/
theorem SegHeld.overBucket (H : SegHeld σ d sa h s pg pgt ga n gh tb) {i : Nat}
    (hi : i ≤ h.x.over.mask) (hf : (h.x.over.ctrl i).toNat < 0x80) :
    ∃ ob L o, (ob, L) ∈ h.blocks ∧ (ob, L) ∈ segRegions sa ga pgt n pg h gh s.mem.g ∧
      NoWrap ob L ∧ o + 48 ≤ L ∧
      ∀ k, bucketAt h.x.overCtrl i + BitVec.ofNat 64 k = ob + BitVec.ofNat 64 (o + k) := by
  -- The overlay is allocated (bucket `i` is full).
  obtain ⟨g, -, hgm, -, hgc, -, -, mp, hrep, -⟩ := H.full.overGen
  have hm0 : h.x.over.mask ≠ 0 := fun h0 ↦ by
    have e := (hrep.empty (by rw [hgm]; exact h0)).2.2 i (by omega)
    rw [hgc] at e
    rw [e] at hf
    exact absurd hf (by decide)
  have hB : (h.x.overCtrl - BitVec.ofNat 64 (48 * (h.x.over.mask + 1)),
      48 * (h.x.over.mask + 1) + h.x.over.mask + 1 + 16) ∈ h.blocks := by
    rw [blocks_over h, overBlock, block_of_dvd (show 48 % 16 = 0 by decide) hm0]
    simp
  have hR : (h.x.overCtrl - BitVec.ofNat 64 (48 * (h.x.over.mask + 1)),
      48 * (h.x.over.mask + 1) + h.x.over.mask + 1 + 16) ∈
        segRegions sa ga pgt n pg h gh s.mem.g := by
    rw [segRegions_split (blocks_over h), overBlock,
      block_of_dvd (show 48 % 16 = 0 by decide) hm0]
    simp
  refine ⟨_, _, 48 * (h.x.over.mask - i), hB, hR, H.disj.1 _ hR, ?_, fun k ↦ bucket_off hi k⟩
  have := Nat.sub_le h.x.over.mask i
  omega

/-- **An overlay cell's count raised** (`count + 1` at the cell's `24`), the cell `c` not the
segment's own, in the overlay's full bucket `i` (the cell at the bucket's `8`): memory changed on
the footprint only in those 4 bytes; the machine `s.setSlot c` of the cell with its count raised, in
the tables with that bucket's cell so. -/
theorem SegHeld.countOver (H : SegHeld σ d sa h s pg pgt ga n gh tb) (hk : Kept d d') {c i : Nat}
    {x : Cell} (hc : s.own c = false) (hi : i ≤ h.x.over.mask)
    (hf : (h.x.over.ctrl i).toNat < 0x80) (hkey : h.x.over.key i = c)
    (hx : CellAt d (bucketAt h.x.overCtrl i + 8#64) x)
    (hag : ∀ p, Foot sa h s pg pgt ga n gh tb p →
      ¬ InRange (bucketAt h.x.overCtrl i + 32#64) 4 p → d'.get? p = d.get? p)
    (hcnt : WordAt d' (bucketAt h.x.overCtrl i + 32#64) 4 (x.count + 1)) :
    SegHeld σ d' sa (h.setOver i { x with count := x.count + 1 })
      (s.setSlot c { x with count := x.count + 1 }) pg pgt ga n gh tb := by
  -- The overlay's block `(ob, L)` holds the bucket.
  obtain ⟨ob, L, o, -, hqR, hnwq, hoL, hoff⟩ := H.overBucket hi hf
  -- The bucket's bytes but the count agree.
  have agB : ∀ k j, k + j ≤ 48 → (k + j ≤ 32 ∨ 36 ≤ k) →
      AgreeAt d d' (bucketAt h.x.overCtrl i + BitVec.ofNat 64 k) j := fun k j hkj hsep ↦ by
    rw [hoff]
    exact AgreeAt.of_inRange fun p hp ↦
      hag p (.inl ⟨(ob, L), hqR, inRange_of_off hnwq (by omega) hp⟩) fun hq ↦
        not_both_off hnwq (o := o + k) (k := j) (o' := o + 32) (k' := 4) (by omega) (by omega)
          (by omega) hp (by rwa [hoff] at hq)
  have e8 : ∀ k, bucketAt h.x.overCtrl i + 8#64 + BitVec.ofNat 64 k =
      bucketAt h.x.overCtrl i + BitVec.ofNat 64 (8 + k) := fun k ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hx' : CellAt d' (bucketAt h.x.overCtrl i + 8#64) { x with count := x.count + 1 } := by
    have c1 := hx.c1
    have c2 := hx.c2
    have cs := hx.state
    rw [e8] at c1 c2 cs
    refine ⟨wAgree hx.c0 (agB 8 8 (by omega) (.inl (by omega))), ?_, ?_, ?_, ?_⟩
    · rw [e8]; exact wAgree c1 (agB 16 8 (by omega) (.inl (by omega)))
    · rw [e8]; exact wAgree c2 (agB 24 8 (by omega) (.inl (by omega)))
    · rw [e8]; exact hcnt
    · rw [e8]; exact wAgree cs (agB 36 1 (by omega) (.inr (by omega)))
  refine H.setOver hk hc hi hf hkey (fun p hp hn ↦ hag p hp fun hq ↦ hn ?_) hx'
  refine inRange_widen (o := 24) (k := 4) (N := 32) (by omega) (by omega) ?_
  rwa [e8]

/-- **The pending count `(nbump, c)` pushed** (`Vec<(u8, u32)>`, its room there): memory changed
on the footprint only in the length's 8 bytes (`64` of the segment) and the new element's 8
bytes, which hold the length plus one, `nbump` (`u8` at `0`) and `c` (`u32` at `4`). -/
theorem SegHeld.pendPush (H : SegHeld σ d sa h s pg pgt ga n gh tb) (hk : Kept d d') {c : Nat}
    (hlt : s.seg.pending.size < h.x.pending.cap.toNat)
    (hag : ∀ p, Foot sa h s pg pgt ga n gh tb p → ¬ InRange (sa + 64#64) 8 p →
      ¬ InRange (h.x.pending.ptr + BitVec.ofNat 64 (8 * s.seg.pending.size)) 8 p →
      d'.get? p = d.get? p)
    (hlen : WordAt d' (sa + 64#64) 8 (s.seg.pending.size + 1))
    (hnb : WordAt d' (h.x.pending.ptr + BitVec.ofNat 64 (8 * s.seg.pending.size)) 1 s.seg.nbump)
    (hcell : WordAt d' (h.x.pending.ptr + BitVec.ofNat 64 (8 * s.seg.pending.size + 4)) 4 c) :
    SegHeld σ d' sa h { s with seg.pending := s.seg.pending.push (s.seg.nbump, c) } pg pgt ga n gh
      tb := by
  -- The pending counts' block, `A ++ [it] ++ C` among the segment's blocks.
  have hcap : h.x.pending.cap ≠ 0 := fun e0 ↦ by rw [e0] at hlt; simp at hlt
  have hb := SegVec.blocks_split .pending h
  rw [show (SegVec.pending.hdr h.x).block SegVec.pending.size =
      [(h.x.pending.ptr, 8 * h.x.pending.cap.toNat)] by
    simp only [SegVec.hdr, SegVec.size, VecHdr.block, hcap, ↓reduceIte]] at hb
  have hR := segRegions_split (sa := sa) (ga := ga) (pgt := pgt) (n := n) (pg := pg) (gh := gh) hb
    s.mem.g
  have hrest := H.rest_apart hb
  have hdisj := H.disj
  have hnwS : NoWrap sa segBytes := hdisj.1 _ List.mem_cons_self
  have hqR : (h.x.pending.ptr, 8 * h.x.pending.cap.toNat) ∈ segRegions sa ga pgt n pg h gh s.mem.g := by
    rw [hR]; simp
  have hnwq : NoWrap h.x.pending.ptr (8 * h.x.pending.cap.toNat) := hdisj.1 _ hqR
  have hapS : ∀ r ∈ (ga, gpowBytes) :: (pgt, 8 * n) :: pageRegs pg n ++ h.blocks ++
      gh.blocks s.mem.g, Apart sa segBytes r.1 r.2 := (List.pairwise_cons.mp hdisj.2).1
  have hSq : Apart sa segBytes h.x.pending.ptr (8 * h.x.pending.cap.toNat) :=
    hrest (sa, segBytes) (by simp [fixedRegs]) (h.x.pending.ptr, 8 * h.x.pending.cap.toNat) (by simp)
  -- The bytes that changed: the length, in the segment; the new element, in the block.
  have hlenS : ∀ p, InRange (sa + 64#64) 8 p → InRange sa segBytes p := fun p hp ↦
    inRange_of_off (o := 64) (k := 8) hnwS (by decide) hp
  have hslot : ∀ p, InRange (h.x.pending.ptr + BitVec.ofNat 64 (8 * s.seg.pending.size)) 8 p →
      InRange h.x.pending.ptr (8 * h.x.pending.cap.toNat) p := fun p hp ↦
    inRange_of_off (o := 8 * s.seg.pending.size) (k := 8) hnwq (by omega) hp
  -- A region of the machine apart from the segment and the block agrees.
  have agX : ∀ x ∈ segRegions sa ga pgt n pg h gh s.mem.g, Apart sa segBytes x.1 x.2 →
      Apart h.x.pending.ptr (8 * h.x.pending.cap.toNat) x.1 x.2 → AgreeAt d d' x.1 x.2 :=
    fun x hx h1 h2 ↦ AgreeAt.of_inRange fun p hp ↦ hag p (.inl ⟨x, hx, hp⟩)
      (fun hs ↦ not_inRange_of_apart' hnwS (hdisj.1 x hx) h1 (hlenS p hs) hp)
      (fun hs ↦ not_inRange_of_apart' hnwq (hdisj.1 x hx) h2 (hslot p hs) hp)
  have agO : ∀ x, x ∈ (ga, gpowBytes) :: (pgt, 8 * n) :: pageRegs pg n ++ h.blocks ++
      gh.blocks s.mem.g → x ∈ (fixedRegs sa ga pgt n pg ++ SegVec.before .pending h) ++
      (SegVec.after .pending h ++ gh.blocks s.mem.g) → AgreeAt d d' x.1 x.2 := fun x h1 h2 ↦
    agX x (by rw [hR]; simp only [List.mem_append] at h2 ⊢; tauto) (hapS x h1)
      (Hints.apart_symm (hrest x h2 (h.x.pending.ptr, 8 * h.x.pending.cap.toNat) (by simp)))
  -- The segment's bytes but the length.
  have agS : ∀ o k, o + k ≤ segBytes → (o + k ≤ 64 ∨ 72 ≤ o) →
      AgreeAt d d' (sa + BitVec.ofNat 64 o) k := fun o k hok hsep ↦ AgreeAt.of_inRange fun p hp ↦
    hag p (.inl ⟨(sa, segBytes), List.mem_cons_self, inRange_of_off hnwS hok hp⟩)
      (not_both_off hnwS (o' := 64) (k' := 8) hok (by decide) (by omega) hp)
      (fun hs ↦ not_inRange_of_apart' hnwS hnwq hSq (inRange_of_off hnwS hok hp) (hslot p hs))
  -- The old elements.
  have agEl : AgreeAt d d' h.x.pending.ptr (8 * s.seg.pending.size) :=
    AgreeAt.of_inRange fun p hp ↦ by
      have hin : InRange h.x.pending.ptr (8 * h.x.pending.cap.toNat) p := by
        unfold InRange at hp ⊢; omega
      have hp0 : InRange (h.x.pending.ptr + BitVec.ofNat 64 0) (8 * s.seg.pending.size) p := by
        rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
      exact hag p (.inl ⟨_, hqR, hin⟩)
        (fun hs ↦ not_inRange_of_apart' hnwq hnwS (Hints.apart_symm hSq) hin (hlenS p hs))
        (not_both_off hnwq (o := 0) (o' := 8 * s.seg.pending.size) (k' := 8) (by omega) (by omega)
          (.inl (by omega)) hp0)
  -- The static groups.
  have agE : ∀ e ∈ emptyCtrls h, AgreeAt d d' e 16 := fun e he ↦ AgreeAt.of_inRange fun p hp ↦ by
    obtain ⟨hnw, -, -, -, hap, -⟩ := H.empty e he
    exact hag p (.inr (.inr ⟨e, he, hp⟩))
      (fun hs ↦ not_inRange_of_apart' hnw hnwS (hap _ List.mem_cons_self) hp (hlenS p hs))
      (fun hs ↦ not_inRange_of_apart' hnw hnwq (hap _ hqR) hp (hslot p hs))
  -- The new header and elements.
  have hF := H.full
  have hA := hF.seg
  have hhdr : VecHdrAt d' (sa + 48#64) h.x.pending (s.seg.pending.push (s.seg.nbump, c)).size := by
    rw [Array.size_push]
    exact ⟨wAgree hA.pending.1 (agS 48 8 (by decide) (.inl (by decide))),
      wAgreeLit 8 hA.pending.2.1 (agS 48 16 (by decide) (.inl (by decide))) (by decide),
      by rw [show sa + 48#64 + 16#64 = sa + 64#64 by rw [BitVec.add_assoc]; rfl]; exact hlen,
      by omega⟩
  have hel : PendingAt d' h.x.pending.ptr (s.seg.pending.push (s.seg.nbump, c)) := fun i hi ↦ by
    rw [Array.size_push] at hi
    simp only [Array.getElem_push]
    split
    · next hi' =>
      exact ⟨wAgreeOff (o := 8 * i) (hF.pending i hi').1 agEl (by omega),
        wAgreeOff (o := 8 * i + 4) (hF.pending i hi').2 agEl (by omega)⟩
    · obtain rfl : i = s.seg.pending.size := by omega
      exact ⟨hnb, hcell⟩
  have full : SegFullAt d' sa h { s.seg with pending := s.seg.pending.push (s.seg.nbump, c) } pgt
      ga n := by
    have := SegFullAt.of_vec .pending H (y := SegVec.pending.hdr h.x)
      (g' := { s.seg with pending := s.seg.pending.push (s.seg.nbump, c) })
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun w hw ↦ by
        cases w <;> first | exact absurd rfl hw | exact ⟨rfl, fun _ _ h ↦ h⟩⟩
      (fun o k h1 h2 ↦ agS o k h1 (by have : o + k ≤ 48 ∨ 72 ≤ o := h2; omega))
      (fun b hb' ↦ agO b
        (by rw [hb]; simp only [List.mem_append, List.cons_append, List.mem_cons] at hb' ⊢; tauto)
        (by simp only [List.mem_append] at hb' ⊢; tauto))
      agE hhdr hel
    rwa [SegVec.setHdr_self] at this
  -- The machine.
  refine H.of_full H.caps hk rfl rfl (fun p hp ↦ ?_) full rfl rfl fun k hk' hr ↦ ?_
  · rcases hp with hp | hp | ⟨r, hr, hp⟩ | hp | ⟨e, he, hp⟩
    · exact (agO (pgt, 8 * n) (by simp) (by simp [fixedRegs])).get hp
    · exact (agO (ga, gpowBytes) (by simp) (by simp [fixedRegs])).get hp
    · exact (agO r (by simp [hr]) (by simp [hr])).get hp
    · obtain ⟨x, hxnw, hxS, hpx⟩ : ∃ x : Region, NoWrap x.1 x.2 ∧
          (∀ r ∈ segRegions sa ga pgt n pg h gh s.mem.g, Apart r.1 r.2 x.1 x.2) ∧
            InRange x.1 x.2 p := by
        have hT := H.table
        rcases hp with hp | ⟨z, rfl, b, hb, hpb⟩
        · exact ⟨(addrOf tableLabel, tableBytes), hT.2.1, fun r hr ↦ (H.offTable r hr).1, hp⟩
        · exact ⟨b, hT.2.2.2.2.2.2.2.2.1.1 b (List.mem_cons_of_mem _ hb),
            fun r hr ↦ (H.offTable r hr).2 z rfl b hb, hpb⟩
      exact hag p (.inr (.inl hp))
        (fun hs ↦ not_inRange_of_apart' hnwS hxnw (hxS _ List.mem_cons_self) (hlenS p hs) hpx)
        (fun hs ↦ not_inRange_of_apart' hnwq hxnw (hxS _ hqR) (hslot p hs) hpx)
    · exact (agE e he).get hp
  · obtain ⟨-, -, hj⟩ := cellAddr_toNat H hk'
    have hpr : (pg (k / pageCells), cellBytes * pageCells) ∈ pageRegs pg n :=
      List.mem_map.2 ⟨_, List.mem_range.2 hj, rfl⟩
    have hag' : AgreeAt d d' (pg (k / pageCells)) (cellBytes * pageCells) :=
      agO (pg (k / pageCells), cellBytes * pageCells) (by simp [hpr])
        (by simp [fixedRegs, hpr])
    exact CellAt.agree (H.cells k hk' hr)
      (hag'.sub (o := cellBytes * (k % pageCells)) (k := 32) (by
          unfold cellBytes pageCells
          have := Nat.mod_lt k (show 0 < 65536 by decide); omega))

/-- **`nbump + 1`** (`incb 265(sa)`): memory changed on the footprint only in that byte. -/
theorem SegHeld.nbumpInc (H : SegHeld σ d sa h s pg pgt ga n gh tb) (hk : Kept d d')
    (hs : SameOutside d d' (InRange (sa + 265#64) 1))
    (h1 : WordAt d' (sa + 265#64) 1 (s.seg.nbump + 1)) :
    SegHeld σ d' sa h { s with seg.nbump := s.seg.nbump + 1 } pg pgt ga n gh tb := by
  have hnwS : NoWrap sa segBytes := H.disj.1 _ List.mem_cons_self
  have hout : ∀ o k, o + k ≤ segBytes → (o + k ≤ 265 ∨ 266 ≤ o) →
      AgreeAt d d' (sa + BitVec.ofNat 64 o) k := fun o k hk' hsep ↦ AgreeAt.of_inRange fun p hp ↦
    hs p (not_both_off hnwS (o := o) (o' := 265) (k' := 1) hk' (by decide) (by omega) hp)
  have sc := Scalars.of_full H.full
  refine H.scalars hk (fun p _ hp ↦ hs p fun h' ↦ hp ?_) rfl
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    ⟨WordAt.of_agree sc.used (hout 248 8 (by decide) (by decide)),
      WordAt.of_agree sc.parLo (hout 256 4 (by decide) (by decide)),
      WordAt.of_agree sc.counts (hout 260 4 (by decide) (by decide)),
      WordAt.of_agree sc.abandoned (hout 264 1 (by decide) (by decide)), h1⟩
  have hb : sa + 265#64 = (sa + 248#64) + BitVec.ofNat 64 17 := by
    rw [BitVec.add_assoc]; rfl
  have hnw : NoWrap (sa + 248#64) 18 := by
    unfold NoWrap segBytes at hnwS; unfold NoWrap
    rw [ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (i := 248) (by omega)]; omega
  rw [hb] at h'
  exact inRange_of_off hnw (by decide) h'

end

/-! ## `grow_one` on a `Vec` of the segment -/

public section

variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ : RtState} {sa : BitVec 64} {h : SegHdrs}
  {s : SegMem GPow} {pg : Nat → BitVec 64} {pgt ga : BitVec 64} {n : Nat} {gh : GPowHdr}
  {tb : Option GPowHdr} {m m' : MachineData}

/-- **`grow_one`'s precondition on the segment's machine**, RDI the `Vec` `v`'s `RawVecInner`
(its header, at `v.off` of the segment). -/
theorem SegOn.growOnePre (v : SegVec) (O : SegOn rt S σ sa h s pg pgt ga n gh tb m) (hr : CallRule m)
    (hrdi : reg m .rdi = sa + BitVec.ofNat 64 v.off) :
    GrowOnePreFor v.size rt S σ (v.hdr h.x) m := by
  have H := O.held
  have hnwS : NoWrap sa segBytes := H.disj.1 _ List.mem_cons_self
  have hvo := v.off_le
  have hin : ∀ p, InRange (reg m .rdi) 16 p → InRange sa segBytes p := fun p hp ↦ by
    rw [hrdi] at hp; exact inRange_of_off hnwS (by unfold segBytes; omega) hp
  have hnwA : NoWrap (reg m .rdi) 16 := by
    rw [hrdi]; unfold NoWrap segBytes at *
    rw [ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (i := v.off) (by omega)]; omega
  have hst := stack_noWrap O.rt.1
  have hapS : ∀ r ∈ (ga, gpowBytes) :: (pgt, 8 * n) :: pageRegs pg n ++ h.blocks ++
      gh.blocks s.mem.g, Apart sa segBytes r.1 r.2 := (List.pairwise_cons.mp H.disj.2).1
  have hbl : ∀ b ∈ (v.hdr h.x).block v.size, b ∈ h.blocks := fun b hb ↦ by
    rw [SegVec.blocks_split v h]; simp [hb]
  -- The `RawVecInner`, inside the segment, is apart from what the segment is apart from.
  have apartA : ∀ y : Region, NoWrap y.1 y.2 → 0 < y.2 → Apart sa segBytes y.1 y.2 →
      Apart (reg m .rdi) 16 y.1 y.2 := fun y hy hpos hap ↦
    apart_of_bytes (x := (reg m .rdi, 16)) hnwA hy (Nat.succ_pos 15) hpos fun p h1 h2 ↦
      not_inRange_of_apart' hnwS hy hap (hin p h1) h2
  have hv := (SegVec.of_full v H.full).1
  refine ⟨hr, O.rt, by rw [hrdi]; exact ⟨hv.1, hv.2.1⟩, SegVec.caps v H.caps,
    fun b hb ↦ H.live b (hbl b hb), ⟨fun r hr ↦ ?_, ?_⟩, fun p ⟨r, hr, hp⟩ ↦ ?_,
    fun l hl i hi hp ↦ H.got _ List.mem_cons_self l hl i hi (hin _ hp)⟩
  · simp only [List.mem_cons] at hr
    rcases hr with rfl | rfl | hr
    · exact hnwA
    · exact hst
    · exact H.disj.1 r (mem_segRegions (hbl r hr))
  · refine List.Pairwise.cons (fun r hr ↦ ?_) (List.Pairwise.cons (fun r hr ↦ ?_) ?_)
    · simp only [List.mem_cons] at hr
      rcases hr with rfl | hr
      · exact apartA _ hst (by unfold stackRegion; omega) (O.stack _ List.mem_cons_self)
      · have hrb := hbl r hr
        exact apartA r (H.disj.1 r (mem_segRegions hrb)) (H.pos r hrb) (hapS r (by simp [hrb]))
    · exact Hints.apart_symm (O.stack r (mem_segRegions (hbl r hr)))
    · unfold VecHdr.block; split <;> simp
  · simp only [List.mem_singleton] at hr
    subst hr
    exact H.notOwned p ⟨_, List.mem_cons_self, hin p hp⟩

/-- **The machine after `grow_one`** on the `Vec` `v`, for elements aligned to `align`: from
`grow_one`'s post, the call's `SegCallPost` of the same machine in the tables with `v`'s new
header (`GrownVec`). -/
theorem SegOn.growOne_post (v : SegVec) {align : Nat} (O : SegOn rt S σ sa h s pg pgt ga n gh tb m)
    (hrdi : reg m .rdi = sa + BitVec.ofNat 64 v.off)
    (hP : GrowOnePostFor v.size align rt S σ (v.hdr h.x) m m') :
    SegCallPost rt S σ sa h s pg pgt ga n gh tb s (fun _ ↦ False)
      (fun h' _ ↦ GrownVec v h s.seg h') m m' := by
  obtain ⟨σ', y, hrt, hraw, hcap', hsz, -, hbl', hbytes, hlive, hmv, hno', -, hdf⟩ := hP
  have H := O.held
  set x := v.hdr h.x with hx
  set o := x.block v.size with ho
  set nw := y.block v.size with hnw
  have hnwS : NoWrap sa segBytes := H.disj.1 _ List.mem_cons_self
  have hvo := v.off_le
  have hpos := v.size_pos
  have hdisj := H.disj
  have hb := SegVec.blocks_split v h
  have hb' := SegVec.setHdr_blocks v h y
  have hR := segRegions_split (sa := sa) (ga := ga) (pgt := pgt) (n := n) (pg := pg) (gh := gh) hb
    s.mem.g
  have hrest := H.rest_apart hb
  have oNW : ∀ q ∈ o, NoWrap q.1 q.2 := fun q hq ↦ hdisj.1 q
    (by rw [hR]; exact List.mem_append_left _ (List.mem_append_right _ hq))
  have oR : ∀ q ∈ o, q ∈ h.blocks := fun q hq ↦ by
    rw [hb]; exact List.mem_append_left _ (List.mem_append_right _ hq)
  -- The `RawVecInner`'s 16 bytes are the segment's.
  have hhdrS : ∀ {k : Nat} {p : BitVec 64}, k ≤ 24 → InRange (sa + BitVec.ofNat 64 v.off) k p →
      InRange sa segBytes p := fun hk hp ↦ inRange_of_off hnwS (by unfold segBytes; omega) hp
  -- Memory is kept on the footprint but in the `RawVecInner` and the old block.
  have hag0 : ∀ p, Foot sa h s pg pgt ga n gh tb p → ¬ InRange (sa + BitVec.ofNat 64 v.off) 16 p →
      ¬ InRegions o p → m'.dmem.get? p = m.dmem.get? p := fun p hp h1 h2 ↦
    O.foot_same hrt hp fun hG ↦ hG.elim (fun hG ↦ h1 (by rwa [hrdi] at hG)) h2
  -- A region of the rest, apart from the segment, agrees.
  have hapS : ∀ r ∈ (ga, gpowBytes) :: (pgt, 8 * n) :: pageRegs pg n ++ h.blocks ++
      gh.blocks s.mem.g, Apart sa segBytes r.1 r.2 := (List.pairwise_cons.mp hdisj.2).1
  have agX : ∀ r, r ∈ (ga, gpowBytes) :: (pgt, 8 * n) :: pageRegs pg n ++ h.blocks ++
      gh.blocks s.mem.g → r ∈ (fixedRegs sa ga pgt n pg ++ v.before h) ++ (v.after h ++
      gh.blocks s.mem.g) → ∀ p, InRange r.1 r.2 p → m'.dmem.get? p = m.dmem.get? p :=
    fun r h1 h2 p hp ↦ by
      have hrR : r ∈ segRegions sa ga pgt n pg h gh s.mem.g := by
        rw [hR]; simp only [List.mem_append] at h2 ⊢; tauto
      exact hag0 p (.inl ⟨r, hrR, hp⟩)
        (fun hh ↦ not_inRange_of_apart' hnwS (hdisj.1 r hrR) (hapS r h1) (hhdrS (by omega) hh) hp)
        (not_inRegions_of_apart (hdisj.1 r hrR) oNW (hrest r h2) hp)
  have agB : ∀ b ∈ v.before h ++ v.after h, AgreeAt m.dmem m'.dmem b.1 b.2 := fun b hbm ↦
    AgreeAt.of_inRange (agX b (by
        have : b ∈ h.blocks := by rw [hb]; simp only [List.mem_append] at hbm ⊢; tauto
        simp [this])
      (by simp only [List.mem_append] at hbm ⊢; tauto))
  have agS : ∀ o' k, o' + k ≤ segBytes → (o' + k ≤ v.off ∨ v.off + 16 ≤ o') →
      AgreeAt m.dmem m'.dmem (sa + BitVec.ofNat 64 o') k := fun o' k hok hsep ↦
    AgreeAt.of_inRange fun p hp ↦ hag0 p (.inl ⟨(sa, segBytes), List.mem_cons_self,
        inRange_of_off hnwS hok hp⟩)
      (not_both_off hnwS (o' := v.off) (k' := 16) hok (by unfold segBytes; omega) (by omega) hp)
      (not_inRegions_of_apart (x := (sa, segBytes)) hnwS oNW
        (fun q hq ↦ hrest (sa, segBytes) (by simp [fixedRegs]) q hq) (inRange_of_off hnwS hok hp))
  have agE : ∀ c ∈ emptyCtrls h, ∀ p, InRange c 16 p → m'.dmem.get? p = m.dmem.get? p :=
    fun c hc p hp ↦ by
      obtain ⟨hnwc, -, -, -, hap, -⟩ := H.empty c hc
      exact hag0 p (.inr (.inr ⟨c, hc, hp⟩))
        (fun hh ↦ not_inRange_of_apart' hnwc hnwS (hap _ List.mem_cons_self) hp
          (hhdrS (by omega) hh))
        (not_inRegions_of_apart (x := (c, 16)) hnwc oNW
          (fun q hq ↦ hap q (mem_segRegions (oR q hq))) hp)
  have agT : ∀ p, TableMem tb p → m'.dmem.get? p = m.dmem.get? p := fun p hp ↦ by
    have hT := H.table
    obtain ⟨z, hznw, hzS, hpz⟩ : ∃ z : Region, NoWrap z.1 z.2 ∧
        (∀ r ∈ segRegions sa ga pgt n pg h gh s.mem.g, Apart r.1 r.2 z.1 z.2) ∧
          InRange z.1 z.2 p := by
      rcases hp with hp | ⟨w, rfl, b, hbm, hpb⟩
      · exact ⟨(addrOf tableLabel, tableBytes), hT.2.1, fun r hr ↦ (H.offTable r hr).1, hp⟩
      · exact ⟨b, hT.2.2.2.2.2.2.2.2.1.1 b (List.mem_cons_of_mem _ hbm),
          fun r hr ↦ (H.offTable r hr).2 w rfl b hbm, hpb⟩
    exact hag0 p (.inr (.inl hp))
      (fun hh ↦ not_inRange_of_apart' hnwS hznw (hzS _ List.mem_cons_self) (hhdrS (by omega) hh) hpz)
      (not_inRegions_of_apart hznw oNW
        (fun q hq ↦ Hints.apart_symm (hzS q (mem_segRegions (oR q hq)))) hpz)
  -- The new header and the moved elements.
  obtain ⟨hv, hel⟩ := SegVec.of_full v H.full
  have hlenle : v.len s.seg ≤ x.cap.toNat := hv.2.2.2
  have hgrow : x.cap.toNat < y.cap.toNat := by rw [hcap']; omega
  have hhdr : VecHdrAt m'.dmem (sa + BitVec.ofNat 64 v.off) y (v.len s.seg) := by
    rw [hrdi] at hraw
    refine ⟨hraw.1, hraw.2, ?_, by omega⟩
    have e : sa + BitVec.ofNat 64 v.off + 16#64 = sa + BitVec.ofNat 64 (v.off + 16) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [e]
    exact wAgree (by rw [← e]; exact hv.2.2.1) (agS (v.off + 16) 8 (by unfold segBytes; omega)
      (.inr (by omega)))
  have hmoved : MovedAt m.dmem m'.dmem x.ptr y.ptr (v.size * v.len s.seg) := fun i hi ↦ by
    have hix : i < v.size * x.cap.toNat := lt_of_lt_of_le hi (Nat.mul_le_mul_left _ hlenle)
    have hx0 : x.cap ≠ 0 := fun e ↦ by rw [e] at hix; simp at hix
    have ho1 : o = [(x.ptr, v.size * x.cap.toNat)] := by
      simp only [ho, VecHdr.block, hx0, ↓reduceIte]
    have hmap : (m.dmem.get? (x.ptr + BitVec.ofNat 64 i)).isSome :=
      (H.live _ (oR _ (by rw [ho1]; exact List.mem_singleton_self _))).2.1 i hix
    obtain ⟨byte, hbyte⟩ := Option.isSome_iff_exists.1 hmap
    rw [hbytes i (by simpa [bytesOf] using hix), hbyte]
    simp only [bytesOf, List.getElem_map, List.getElem_range, hbyte, Option.getD_some]
  have full := SegFullAt.of_vec v H
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ ↦ ⟨rfl, fun _ _ h ↦ h⟩⟩
    (fun o' k h1 h2 ↦ agS o' k h1 (h2.imp_right fun h ↦ by omega)) agB
    (fun c hc ↦ AgreeAt.of_inRange (agE c hc)) hhdr (SegVec.ElemsAt.move v hel hmoved)
  -- The cells the segment reads.
  have hcells : ∀ k < pageCells * n, segReads s.seg k = true →
      CellAt m'.dmem (cellAddr pg k) (s.mem.cells k) := fun k hk' hr ↦ by
    obtain ⟨-, -, hj⟩ := cellAddr_toNat H hk'
    have hpr : (pg (k / pageCells), cellBytes * pageCells) ∈ pageRegs pg n :=
      List.mem_map.2 ⟨_, List.mem_range.2 hj, rfl⟩
    have hag' : AgreeAt m.dmem m'.dmem (pg (k / pageCells)) (cellBytes * pageCells) :=
      AgreeAt.of_inRange (agX (pg (k / pageCells), cellBytes * pageCells) (by simp [hpr])
        (by simp [fixedRegs, hpr]))
    exact CellAt.agree (H.cells k hk' hr) (hag'.sub (o := cellBytes * (k % pageCells)) (k := 32) (by
      unfold cellBytes pageCells
      have := Nat.mod_lt k (show 0 < 65536 by decide); omega))
  -- The live blocks: the old block swapped for the new.
  have hpw := O.rt.2.2.1.2.1
  have hlive' : ∀ b, b ∈ σ'.live ↔ (b ∈ σ.live ∧ b ∉ o) ∨ b ∈ nw := fun b ↦ by
    rw [hlive, List.mem_append, or_comm]
    refine or_congr_left ?_
    by_cases hx0 : x.cap = 0
    · have ho0 : o = [] := by simp only [ho, VecHdr.block, hx0, ↓reduceIte]
      rw [ho0]; simp
    · simp only [ho, VecHdr.block, hx0, ↓reduceIte, List.foldl_cons, List.foldl_nil,
        List.mem_singleton]
      have hc0 : 0 < x.cap.toNat :=
        Nat.pos_of_ne_zero fun e ↦ hx0 (BitVec.eq_of_toNat_eq (by simpa using e))
      exact mem_erase_iff hpw (Nat.mul_pos hpos hc0)
  have nwPos : ∀ b ∈ nw, 0 < b.2 := fun b hbm ↦ by
    simp only [hnw, VecHdr.block] at hbm
    split at hbm
    · cases hbm
    · simp only [List.mem_singleton] at hbm; subst hbm; dsimp only
      exact Nat.mul_pos hpos (by omega)
  have nwD : Disjoint nw := ⟨fun b hbm ↦ (hbl' b hbm).2.2, by
    simp only [hnw, VecHdr.block]; split <;> simp⟩
  have hfr : nw = o ∨ ∀ b ∈ nw, FreshIn σ m.dmem o b :=
    hmv.imp id fun hh b hbm p hp ↦ (handed_byte (hh b hbm) hp).1
  obtain ⟨hs, hinv, hla, hso, hown, hgs⟩ := hrt
  have hown' : ∀ p, σ'.own p → σ.own p ∨ (m.dmem.get? p).isNone ∨ InRegions o p := fun p hp ↦ by
    rcases hown p hp with h1 | h1 | h1 | h1
    · exact .inl h1
    · exact .inr (.inl h1)
    · exact absurd hp (hno' p ⟨_, List.mem_singleton_self _, h1⟩)
    · exact .inr (.inr h1)
  have held := SegHeld.swap (h' := v.setHdr h y) (s' := s) O
    (SegVec.caps_setHdr v H.caps hsz) hb hb' nwD nwPos hfr hlive' hown' hla hgs.1 hs.2
    (fun c hc ↦ by rwa [SegVec.emptyCtrls_setHdr] at hc) rfl full hcells fun p hp ↦ by
      rcases hp with hp | hp | hp | hp | ⟨c, hc, hp⟩
      · exact agX (pgt, 8 * n) (by simp) (by simp [fixedRegs]) p hp
      · exact agX (ga, gpowBytes) (by simp) (by simp [fixedRegs]) p hp
      · obtain ⟨r, hr, hp⟩ := hp
        exact agX r (by simp [hr]) (by simp [hr]) p hp
      · exact agT p hp
      · rw [SegVec.emptyCtrls_setHdr] at hc
        exact agE c hc p hp
  have htn : tableNew tb tb = [] := by cases tb <;> rfl
  -- What the call wrote.
  have hG : ∀ p, InRange (reg m .rdi) 16 p ∨ InRegions o p → SegW sa h s.seg pg n p :=
    fun p hp ↦ by
      rcases hp with hp | ⟨q, hq, hpq⟩
      · rw [hrdi] at hp; exact .inl (hhdrS (by omega) hp)
      · exact .inr (.inl ⟨q, oR q hq, hpq⟩)
  refine ⟨hdf.2, hdf.1, σ', v.setHdr h y, tb,
    ⟨⟨hs.1, fun p hp ↦ hs.2 p fun h' ↦ hp (h'.imp_right fun ⟨q, hq, hpq⟩ ↦ ⟨q, oR q hq, hpq⟩)⟩, hinv, hla,
      fun p hp ↦ hso p fun hh ↦ hp ?_, fun p hp ↦ ?_, hgs⟩, fun p hp ↦ ?_, held,
    rfl, fun _ ↦ rfl, fun b ↦ ?_, fun b hbm ↦ ?_, by simp [htn],
    fun c hc ↦ by rwa [SegVec.emptyCtrls_setHdr] at hc,
    ⟨y, rfl, hcap', by omega⟩⟩
  · rcases hh with hh | hh | hh | hh
    · exact .inl hh
    · exact .inr (.inl hh)
    · exact .inr (.inr (.inl (.inl (hG p hh))))
    · exact .inr (.inr (.inr hh))
  · rcases hown p hp with hh | hh | hh
    · exact .inl hh
    · exact .inr (.inl hh)
    · exact .inr (.inr (.inl (hG p hh)))
  · rcases hown' p hp with hh | hh | ⟨q, hq, hpq⟩
    · exact .inl hh
    · exact .inr (.inl hh)
    · exact .inr (.inr ⟨q, oR q hq, hpq⟩)
  · -- `LiveSwap`
    have notO : ∀ z ∈ v.before h ++ v.after h, z ∉ o := fun z hz hzo ↦ by
      have hzb : z ∈ h.blocks := by rw [hb]; simp only [List.mem_append] at hz ⊢; tauto
      have := apart_self_pos (hrest z (by simp only [List.mem_append] at hz ⊢; tauto) z hzo)
      have := H.pos z hzb
      omega
    have hA : ∀ z ∈ v.before h ++ v.after h, z ∈ σ.live := fun z hz ↦
      (H.live z (by rw [hb]; simp only [List.mem_append] at hz ⊢; tauto)).1
    rw [htn, List.append_nil, hlive' b, hb', hb]
    simp only [List.mem_append]
    constructor
    · rintro (⟨hl, hno⟩ | hn)
      · by_cases hz : b ∈ v.before h ∨ b ∈ v.after h
        · exact .inr (hz.elim (fun h1 ↦ .inl (.inl h1)) .inr)
        · exact .inl ⟨hl, fun hh ↦ hh.elim (fun hh ↦ hh.elim (fun h1 ↦ hz (.inl h1)) hno)
            fun h1 ↦ hz (.inr h1)⟩
      · exact .inr (.inl (.inr hn))
    · rintro (⟨hl, hno⟩ | ((hA1 | hn) | hC))
      · exact .inl ⟨hl, fun ho' ↦ hno (.inl (.inr ho'))⟩
      · exact .inl ⟨hA b (List.mem_append_left _ hA1), notO b (List.mem_append_left _ hA1)⟩
      · exact .inr hn
      · exact .inl ⟨hA b (List.mem_append_right _ hC), notO b (List.mem_append_right _ hC)⟩
  · -- each new block an old one or handed out
    rw [hb'] at hbm
    simp only [List.mem_append] at hbm
    rcases hbm with (hA | hn) | hC
    · exact .inl (by rw [hb]; simp [hA])
    · rcases hmv with heq | hh
      · exact .inl (oR b (by rw [← heq]; exact hn))
      · obtain ⟨h1, h2, h3⟩ := hh b hn
        refine .inr ⟨h1, h2, fun i hi ↦ ⟨?_, (h3 i hi).2⟩⟩
        rcases (h3 i hi).1 with h' | h' | ⟨q, hq, hpq⟩
        · exact .inl h'
        · exact .inr (.inl h')
        · exact .inr (.inr ⟨q, oR q hq, hpq⟩)
    · exact .inl (by rw [hb]; simp [hC])

/-- **`grow_one` on a `Vec` of the segment, as a step**: `growVec_seg`'s returned post is a step to
the same machine in the tables with the `Vec`'s new header (`GrownVec`). -/
theorem growVec_step (v : SegVec)
    (hp : SegCallPost rt S σ sa h s pg pgt ga n gh tb s (fun _ ↦ False)
      (fun h' _ ↦ GrownVec v h s.seg h') m m') :
    ∃ σ' h' tb', (∀ r, calleeSaved r = true → m'.regs.get64 r = m.regs.get64 r) ∧ m'.df = false ∧
      SegStep rt S σ sa h s pg pgt ga n gh tb (scratch m S) σ' h' s tb' m m' ∧
      GrownVec v h s.seg h' := by
  obtain ⟨σ', h', tb', hsv, hdf, hs, hret⟩ := SegStep.of_post hp
  exact ⟨σ', h', tb', hsv, hdf, hs.mono fun p hp ↦ hp.elim id False.elim, hret⟩

end

public section

/-- **The growth of the list of events is valid**: its block is live, and the system hands out no block of `2 ^ 61` bytes (`LiveMapped`). -/
theorem SegOn.eventsGrow [Kraken.Labels] {rt : Runtime} {S : Nat} {σ : RtState} {sa : BitVec 64} {h : SegHdrs} {s : SegMem GPow} {pg : Nat → BitVec 64}
    {pgt ga : BitVec 64} {n : Nat} {gh : GPowHdr} {tb : Option GPowHdr} {m : MachineData} (O : SegOn rt S σ sa h s pg pgt ga n gh tb m) :
    ProverX64V3Clmul.Runtime.GrowFits 32 h.x.events :=
  .of_live O.rt.2.2.1.2.2 (fun b hb ↦ (O.held.live b (by rw [SegVec.blocks_split .events h]; exact List.mem_append_left _ (List.mem_append_right _ hb))).1) (by decide)

/-- **What `grow_one` on a `Vec` of the segment takes at a handler's call**, its new layout valid (`hfit`). -/
theorem HIn.growIn [Kraken.Labels] {E : RunCfg} {z : HCtx} (h : HIn E z) (hnw : NoWrap z.sa segBytes) {m : MachineData} (hr : rspOf m = z.R - 8#64)
    (v : SegVec) (hrdi : reg m .rdi = z.sa + BitVec.ofNat 64 v.off) {rt : Runtime} {σ : RtState} {hd : SegHdrs} {s : SegMem GPow}
    {tb : Option GPowHdr} (O : SegOn rt z.S σ z.sa hd s z.pg z.pgt z.ga z.n z.gh tb m) (hg : s.mem.g = z.s.mem.g)
    (hfit : AnyStop E ∨ ProverX64V3Clmul.Runtime.GrowFits v.size (v.hdr hd.x)) : GrowIn E σ z.S v.size (v.hdr hd.x) m :=
  have hw : ∀ q, InRange (reg m .rdi) 16 q → InRange z.sa segBytes q := fun q hq ↦
    inRange_of_off hnw (o := v.off) (k := 16) (by have := v.off_le; unfold segBytes; omega) (by rwa [hrdi] at hq)
  ⟨h.onStk hr, fun d q hq ↦ h.seg d q (hw q hq), SegOn.thaw (hg ▸ h.frozen) O fun q hq ↦ hq.elim (fun hq ↦ .inl (hw q hq))
    fun ⟨b, hb, hin⟩ ↦ .inr ⟨b, by rw [SegVec.blocks_split v hd]; exact List.mem_append_left _ (List.mem_append_right _ hb), hin⟩, hfit⟩

/-- **`grow_one` on a `Vec` of the segment** (`RawVec<T>::grow_one`'s copy `sym` for `v`'s
elements, aligned to `align`, RDI the `Vec`'s `RawVecInner` at `v.off` of the segment): it returns
with the same machine in the tables with the `Vec`'s new header (`GrownVec`), memory changed only
in what a call on the segment writes, or it stops. -/
theorem growVec_seg [Host] {E : RunCfg} {rt : Runtime} {S : Nat} {sym : Label} (v : SegVec) {align : Nat}
    (hgrow : GrowOneE E sym v.size align rt S) :
    ∀ σ sa h (s : SegMem GPow) pg pgt ga n gh tb, E.SpecStop (Kraken.label! sym)
      (fun m ↦ (SegCallPre rt S σ sa h s pg pgt ga n gh tb m ∧
        reg m .rdi = sa + BitVec.ofNat 64 v.off) ∧ GrowIn E σ S v.size (v.hdr h.x) m)
      (fun m m' ↦ SegCallPost rt S σ sa h s pg pgt ga n gh tb s (fun _ ↦ False)
        (fun h' _ ↦ GrownVec v h s.seg h') m m') := by
  intro σ sa h s pg pgt ga n gh tb m ⟨⟨O, hrdi⟩, hin⟩
  refine (hgrow σ (v.hdr h.x) m ⟨O.growOnePre v (.of O.align O.df) hrdi, hin⟩).monoR fun st hst ↦ ?_
  rcases hst with ⟨hpc, hrsp, hpost⟩ | hstop
  · exact .inl ⟨hpc, hrsp, O.growOne_post v hrdi hpost⟩
  · exact .inr hstop

end

#guard_axioms SegHeld.countOwn
#guard_axioms SegHeld.overBucket
#guard_axioms SegHeld.countOver
#guard_axioms SegHeld.pendPush
#guard_axioms SegHeld.nbumpInc
#guard_axioms SegOn.growOnePre
#guard_axioms SegOn.growOne_post
#guard_axioms growVec_seg
#guard_axioms growVec_step

end ProverX64V3Clmul.Execute.SegWalk
