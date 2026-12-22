module

public import ProverX64V3Clmul.Execute.SegWalk.Callee.ReadK.SetOver
public import ProverX64V3Clmul.Execute.SegWalk.Callee.CacheInsert.Contract
public import ProverX64V3Clmul.Execute.SegWalk.Put.Held
public import ProverX64V3Clmul.Execute.SegWalk.Glue
public import Bridge.ProverAsm.Statement.RawVec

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

end SegVec

/-- **`grow_one`'s tables**: `h` with the `Vec` `v`'s header a new `y`, of capacity
`max (2 · cap) 4`, with room for one more of the segment `g`'s elements. -/
def GrownVec (v : SegVec) (h : SegHdrs) (g : Segment) (h' : SegHdrs) : Prop :=
  ∃ y : VecHdr, h' = v.setHdr h y ∧ y.cap.toNat = max (2 * (v.hdr h.x).cap.toNat) 4 ∧
    v.len g < y.cap.toNat

end

public section

variable [Kraken.Labels] {σ : RtState} {d d' : DataMem} {sa : BitVec 64} {h : SegHdrs}
  {s : SegMem GPow} {pg : Nat → BitVec 64} {pgt ga : BitVec 64} {n : Nat} {gh : GPowHdr}
  {tb : Option GPowHdr}

/-! ## The writes -/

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
  sorry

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
  sorry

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
  sorry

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
theorem SegOn.growOnePre (v : SegVec) (O : SegOn rt S σ sa h s pg pgt ga n gh tb m)
    (hrdi : reg m .rdi = sa + BitVec.ofNat 64 v.off) :
    GrowOnePreFor v.size rt S σ (v.hdr h.x) m := by
  sorry

/-- **The machine after `grow_one`** on the `Vec` `v`, for elements aligned to `align`: from
`grow_one`'s post, the call's `SegCallPost` of the same machine in the tables with `v`'s new
header (`GrownVec`). -/
theorem SegOn.growOne_post (v : SegVec) {align : Nat} (O : SegOn rt S σ sa h s pg pgt ga n gh tb m)
    (hrdi : reg m .rdi = sa + BitVec.ofNat 64 v.off)
    (hP : GrowOnePostFor v.size align rt S σ (v.hdr h.x) m m') :
    SegCallPost rt S σ sa h s pg pgt ga n gh tb s (fun _ ↦ False)
      (fun h' _ ↦ GrownVec v h s.seg h') m m' := by
  sorry

/-- **`grow_one` on a `Vec` of the segment, as a step**: `growVec_seg`'s returned post is a step to
the same machine in the tables with the `Vec`'s new header (`GrownVec`). -/
theorem growVec_step (v : SegVec)
    (hp : SegCallPost rt S σ sa h s pg pgt ga n gh tb s (fun _ ↦ False)
      (fun h' _ ↦ GrownVec v h s.seg h') m m') :
    ∃ σ' h' tb', Saved m m' ∧ m'.df = false ∧
      SegStep rt S σ sa h s pg pgt ga n gh tb (scratch m S) σ' h' s tb' m m' ∧
      GrownVec v h s.seg h' := by
  obtain ⟨σ', h', tb', hsv, hdf, hs, hret⟩ := SegStep.of_post hp
  exact ⟨σ', h', tb', hsv, hdf, hs.mono fun p hp ↦ hp.elim id False.elim, hret⟩

end

public section

/-- **`grow_one` on a `Vec` of the segment** (`RawVec<T>::grow_one`'s copy `sym` for `v`'s
elements, aligned to `align`, RDI the `Vec`'s `RawVecInner` at `v.off` of the segment): it returns
with the same machine in the tables with the `Vec`'s new header (`GrownVec`), memory changed only
in what a call on the segment writes, or it stops. -/
theorem growVec_seg [Host] {rt : Runtime} {S : Nat} {sym : Label} (v : SegVec) {align : Nat}
    (hgrow : GrowOneSpecFor sym v.size align rt S) :
    ∀ σ sa h (s : SegMem GPow) pg pgt ga n gh tb, SpecOrStop (Kraken.label! sym)
      (fun m ↦ SegCallPre rt S σ sa h s pg pgt ga n gh tb m ∧
        reg m .rdi = sa + BitVec.ofNat 64 v.off)
      (fun m m' ↦ SegCallPost rt S σ sa h s pg pgt ga n gh tb s (fun _ ↦ False)
        (fun h' _ ↦ GrownVec v h s.seg h') m m') := by
  intro σ sa h s pg pgt ga n gh tb m ⟨O, hrdi⟩
  refine (hgrow σ (v.hdr h.x) m (O.growOnePre v hrdi)).mono fun st hst ↦ ?_
  rcases hst with ⟨hpc, hrsp, hpost⟩ | hstop
  · exact .inl ⟨hpc, hrsp, O.growOne_post v hrdi hpost⟩
  · exact .inr hstop

end

end ProverX64V3Clmul.Execute.SegWalk
