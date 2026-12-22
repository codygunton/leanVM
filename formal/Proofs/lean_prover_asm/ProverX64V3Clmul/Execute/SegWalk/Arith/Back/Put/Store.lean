module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Put.StepsO
public import Common.KBits
public import Common.FieldLaws

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), a `put`'s store

What any inlined `put`'s store needs, over a piece's frame ranges `fr`:

- `wordAt_of_bytes`: a walk's write of a value as a word in memory;
- `cellAt_written`: the cell `store` writes, from the old cell's count and the walk's writes;
- `stepped_setSlot`: the slot's cell rewritten in place (an own cell in its page, any other in
  its overlay bucket), a step to `s.setSlot t x`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Put

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegWalk.Arith.Put (PCtx PPre Stepped SlotPlace)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Execute (Cell)
open ProverAsm.Model.Hints (GPow)
open LeanVM.Parameters (E)

public section

/-- **A walk's write of a value as a word**: its `n` bytes, the value's number below `256^n`. -/
theorem wordAt_of_bytes {d : DataMem} {a x : BitVec 64} {n w : Nat}
    (hb : BytesAt d a ((List.range n).map (Sym.byteOf x))) (hx : x.toNat = w) (hw : w < 256 ^ n) :
    WordAt d a n w :=
  ProverAsm.Runtime.wordAt_of_digits hw fun i hi ↦ by
    rw [hb i (by simpa using hi), List.getElem_map, List.getElem_range, Sym.byteOf, hx, Nat.pow_mul]

/-- A lane as a 64-bit number. -/
theorem toBitVec_eq_ofNat (u : UInt64) : u.toBitVec = BitVec.ofNat 64 u.toNat := by
  apply BitVec.eq_of_toNat_eq
  simp

/-- **Two words with the same lanes are equal.** -/
theorem word_eq {x y : E} (h0 : x.c0.lane.toNat = y.c0.lane.toNat)
    (h1 : x.c1.lane.toNat = y.c1.lane.toNat) (h2 : x.c2.lane.toNat = y.c2.lane.toNat) : x = y :=
  LeanVM.Parameters.E.ext_c (LeanVM.Parameters.K.lane_injective (UInt64.toNat_inj.mp h0))
    (LeanVM.Parameters.K.lane_injective (UInt64.toNat_inj.mp h1))
    (LeanVM.Parameters.K.lane_injective (UInt64.toNat_inj.mp h2))

/-- **A load of a word the cut's memory holds.** -/
theorem load_word [Kraken.Labels] {E : Env} {r o n w : Nat} {b : BitVec 64} (hb : E.base r = b)
    (h : WordAt E.mem0 (b + BitVec.ofNat 64 o) n w) :
    (Sym.load r o n).eval E = BitVec.ofNat 64 w := by
  show E.load r o n = _
  rw [ProverX64V3Clmul.Pool.load_eq_wordOf, hb, h.2]

/-- **The cell `store` writes**: the word's lanes and the state `written` stored, the count's
bytes kept from the old cell `y`. -/
theorem cellAt_written {d d' : DataMem} {a : BitVec 64} {y : Cell} {v : E} (hy : CellAt d a y)
    (h0 : WordAt d' a 8 v.c0.lane.toNat) (h1 : WordAt d' (a + 8#64) 8 v.c1.lane.toNat)
    (h2 : WordAt d' (a + 16#64) 8 v.c2.lane.toNat) (hc : AgreeAt d d' (a + 24#64) 4)
    (hs : WordAt d' (a + 28#64) 1 2) :
    CellAt d' a { y with word := v, state := .written } :=
  ⟨h0, h1, h2, wAgree hy.count hc, hs⟩

variable [Host] {X : PCtx}

omit [Host] in
theorem setSlot_g (s : SegMem GPow) (c : Nat) (x : Cell) : (s.setSlot c x).mem.g = s.mem.g := by
  unfold SegMem.setSlot; split <;> rfl

omit [Host] in
theorem setSlot_ownR (s : SegMem GPow) (c : Nat) (x : Cell) :
    (s.setSlot c x).seg.own = s.seg.own := by
  unfold SegMem.setSlot; split <;> rfl

/-- **The slot's cell rewritten in place**: the machine at `d1` stepped to `s'` in tables where
the slot's cell lies at `a`, memory changed only in its 32 bytes, which hold `x`: a step to
`s'.setSlot t x`. -/
theorem stepped_setSlot (H : PPre X) {fr : List (Nat × Nat)} {s' : SegMem GPow}
    {Q : SegHdrs → Prop} {d1 d2 : MachineData} {a : BitVec 64} {x : Cell}
    (hst : Stepped X fr s' Q d1) (hr : rspOf d1 = X.c.R) (hk : Kept d1.dmem d2.dmem)
    (hw : SameOutside d1.dmem d2.dmem (InRange a 32)) (hx : CellAt d2.dmem a x)
    (hQ : ∀ h2, Q h2 → SlotPlace X h2 a) (ho : s'.seg.own = X.s.seg.own) :
    Stepped X fr (s'.setSlot X.t x) (fun _ ↦ True) d2 := by
  obtain ⟨σ2, h2, tb2, hs, hq⟩ := hst
  have hH := hs.held
  have hown' : ∀ b, X.s.own X.t = b → s'.own X.t = b := fun b h ↦ by
    rw [← h]; unfold SegMem.own; rw [ho]
  have hr' : rspOf d1 = rspOf X.m := by rw [hr, H.mid.rsp]
  rcases hQ h2 hq with ⟨hown, rfl, hcn⟩ | ⟨hown, i, hi, hf, hkey, rfl⟩
  · -- an own cell, in its page
    obtain ⟨-, -, hj⟩ := cellAddr_toNat hH hcn
    have hpm : (X.c.pg (X.t / pageCells), cellBytes * pageCells) ∈
        segRegions X.c.sa X.c.ga X.c.pgt X.c.n X.c.pg h2 X.c.gh s'.mem.g := page_mem hj _
    have hin : ∀ p, InRange (cellAddr X.c.pg X.t) 32 p →
        InRegions (segRegions X.c.sa X.c.ga X.c.pgt X.c.n X.c.pg h2 X.c.gh s'.mem.g) p :=
      fun p hp ↦ ⟨_, hpm, inRange_of_off (hH.disj.1 _ hpm) (o := cellBytes * (X.t % pageCells))
        (k := cellBytes) (by
          have := Nat.mod_lt X.t (show 0 < pageCells by decide); unfold cellBytes; omega) hp⟩
    refine ⟨σ2, h2, tb2, hs.then_writes H.on.rt.2.2.1 H.on.held.live hr' hk hw
      (fun p hp ↦ .inl (.inr (.inr ⟨X.t, hcn, hown' _ hown, hp⟩)))
      (fun p hp ↦ hH.notOwned p (hin p hp))
      (fun l hl i hi hp ↦ by
        obtain ⟨r, hr, hpr⟩ := hin _ hp
        exact hH.got r hr l hl i hi hpr)
      (hH.setOwn hk (hown' _ hown) hcn (fun p _ hn ↦ hw p hn) hx) (setSlot_g _ _ _) ho, trivial⟩
  · -- any other, in its overlay bucket
    obtain ⟨blk, hblk, o, hoB, hb8⟩ := hH.overCell_at hi hf
    have hnwB : NoWrap blk.1 blk.2 := hH.disj.1 _ (mem_segRegions hblk)
    have hin : ∀ p, InRange (bucketAt h2.x.overCtrl i + 8#64) 32 p → InRegions h2.blocks p :=
      fun p hp ↦ ⟨blk, hblk, inRange_of_off hnwB hoB (hb8 ▸ hp)⟩
    refine ⟨σ2, h2.setOver i x, tb2, SegWalk.SegStep.then_writes_hdrs hs H.on.rt.2.2.1
      H.on.held.live hr' hk hw (fun p hp ↦ .inl (.inr (.inl (hin p hp))))
      (fun p hp ↦ hH.notOwned p (by
        obtain ⟨b, hb, hpb⟩ := hin p hp; exact ⟨b, mem_segRegions hb, hpb⟩))
      (fun l hl j hj hp ↦ by
        obtain ⟨b, hb, hpb⟩ := hin _ hp
        exact hH.got b (mem_segRegions hb) l hl j hj hpb)
      rfl (fun c hc ↦ hc) (hH.setOver hk (hown' _ hown) hi hf hkey (fun p _ hn ↦ hw p hn) hx)
      (setSlot_g _ _ _) ho, trivial⟩

end

end ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Put
