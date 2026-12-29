module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Put.Glue
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Put.Keeps
public import ProverX64V3Clmul.Execute.SegWalk.Callee.ReadK.SetOver
public import ProverX64V3Clmul.Execute.SegWalk.Put.Held
public import ProverAsm.Runtime.LibcWitness.Pool

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64): what both inlined `put`s share

The handler inlines `Machine::put` twice: `put_counted`'s (`Arith/Put/`, 9167) and `MUL`'s
back-solve's (`Arith/Back/Put/`, 8805). Their cuts and registers differ; the machine's steps do
not. This module holds those, over the shared `PCtx`, `PPre`, `Stepped`:

- the machine's own writes: `SegStep.then_writes_hdrs` (into tables of the same blocks),
  `stepped_setSlot` (the slot's cell rewritten in place, own or overlay), `stepped_withQ`,
  `stepped_same`;
- where things lie: `SegHeld.overCell_at` (an overlay bucket's cell in its block),
  `events_block`, `blocks_out`, `out_pgt`;
- the model: `own_false`, `own_true1`, `own_true2`, `s1_slot`, `s1_seg_own`, `setSlot_g`,
  `setSlot_ownR`, `put_s3`;
- the code's values: `load_word`, `wordAt_of_bytes`, `word_eq`, `cellAt_written`, `linked_eval`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

public section

variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ σ' : RtState} {sa : BitVec 64}
  {h h' h'' : SegHdrs} {s s' s'' : SegMem GPow} {pg : Nat → BitVec 64} {pgt ga : BitVec 64}
  {n : Nat} {gh : GPowHdr} {tb tb' : Option GPowHdr} {W : BitVec 64 → Prop}
  {m m1 m2 : MachineData} {d : DataMem}

/-- **A step, then the machine's own writes into tables of the same blocks**: as
`SegStep.then_writes`, the tables `h''` after the writes of `h'`'s blocks and static groups. -/
theorem SegStep.then_writes_hdrs {Y : BitVec 64 → Prop}
    (hs : SegStep rt S σ sa h s pg pgt ga n gh tb W σ' h' s' tb' m m1)
    (hl : LiveApart σ m.dmem) (hb : BlocksLive σ m.dmem h.blocks) (hr : rspOf m1 = rspOf m)
    (hk : Kept m1.dmem m2.dmem) (hw : SameOutside m1.dmem m2.dmem Y)
    (hY : ∀ p, Y p → SegW sa h' s'.seg pg n p ∨ W p) (hown : ∀ p, Y p → ¬ σ'.own p)
    (hgot : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ Y (gotAddr l + BitVec.ofNat 64 i))
    (hbl : h''.blocks = h'.blocks) (he : ∀ c ∈ emptyCtrls h'', c ∈ emptyCtrls h')
    (hh : SegHeld σ' m2.dmem sa h'' s'' pg pgt ga n gh tb') (hg : s''.mem.g = s'.mem.g)
    (ho : s'.seg.own = s.seg.own) (hYm : ∀ p, Y p → (m1.dmem.get? p).isSome) :
    SegStep rt S σ sa h s pg pgt ga n gh tb W σ' h'' s'' tb' m m2 := by
  have h2 : SegStep rt S σ' sa h' s' pg pgt ga n gh tb' W σ' h'' s'' tb' m1 m2 :=
    SegStep.of_writes_hdrs hs.frame.2.1 hs.frame.2.2.1 hs.frame.2.2.2.2.2.1 hs.held.live hk hw hY
      hown hgot hbl he hh hg hYm
  refine (SegStep.trans hl hb hs h2 ho fun p h1 h2 ↦ absurd ?_ h2).mono fun p hp ↦ hp.elim id id
  unfold scratchRet at h1 ⊢
  rwa [hr]

/-- **A full overlay bucket's cell lies in the overlay's block**: bucket `i`'s cell (its `8` to
`40`) at `o` of a block of the tables. -/
theorem SegHeld.overCell_at (H : SegHeld σ d sa h s pg pgt ga n gh tb) {i : Nat}
    (hi : i ≤ h.x.over.mask) (hf : (h.x.over.ctrl i).toNat < 0x80) :
    ∃ b ∈ h.blocks, ∃ o, o + 32 ≤ b.2 ∧ bucketAt h.x.overCtrl i + 8#64 = b.1 + BitVec.ofNat 64 o := by
  obtain ⟨g, -, hgm, -, hgc, -, -, mp, hrep, -⟩ := H.full.overGen
  have hm0 : h.x.over.mask ≠ 0 := fun h0 ↦ by
    have e := (hrep.empty (by rw [hgm]; exact h0)).2.2 i (by omega)
    rw [hgc] at e
    rw [e] at hf
    exact absurd hf (by decide)
  have hblk := block_of_dvd (ctrl := h.x.overCtrl) (show 48 % 16 = 0 by decide) hm0
  have hqB : (h.x.overCtrl - BitVec.ofNat 64 (48 * (h.x.over.mask + 1)),
      48 * (h.x.over.mask + 1) + h.x.over.mask + 1 + 16) ∈ h.blocks := by
    rw [blocks_over h]
    show _ ∈ overBefore h ++ HashTable.block 48 h.x.overCtrl h.x.over.mask ++ overAfter h
    rw [hblk]
    simp
  exact ⟨_, hqB, 48 * (h.x.over.mask - i) + 8, by dsimp only; omega, bucket_off hi 8⟩

end

end ProverX64V3Clmul.Execute.SegWalk

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Put

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out not_out below_of_window)
open ProverAsm.Model.Segments (SegMem inRange)
open ProverAsm.Model.Execute (Cell CellState)
open ProverAsm.Model.Hints (GPow)
open LeanVM.Parameters (E)

public section

/-! ## The model -/

theorem own_false {s : SegMem GPow} {t : Nat}
    (h1 : t < s.seg.own.1.1 ∨ s.seg.own.1.2 ≤ t) (h2 : ¬ (s.seg.own.2.1 ≤ t ∧ t < s.seg.own.2.2)) :
    s.own t = false := by
  cases h : s.own t
  · rfl
  · simp only [SegMem.own, inRange, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq,
      Nat.blt_eq] at h
    omega

theorem own_true1 {s : SegMem GPow} {t : Nat} (h : s.seg.own.1.1 ≤ t ∧ t < s.seg.own.1.2) :
    s.own t = true := by
  simp only [SegMem.own, inRange, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq]
  exact .inl h

theorem own_true2 {s : SegMem GPow} {t : Nat} (h : s.seg.own.2.1 ≤ t ∧ t < s.seg.own.2.2) :
    s.own t = true := by
  simp only [SegMem.own, inRange, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq]
  exact .inr h

theorem setSlot_g (s : SegMem GPow) (c : Nat) (x : Cell) : (s.setSlot c x).mem.g = s.mem.g := by
  unfold SegMem.setSlot; split <;> rfl

theorem setSlot_ownR (s : SegMem GPow) (c : Nat) (x : Cell) :
    (s.setSlot c x).seg.own = s.seg.own := by
  unfold SegMem.setSlot; split <;> rfl

variable {X : PCtx}

theorem s1_slot : (s0 X).slot X.t = (cx X, s1 X) := rfl

theorem s1_seg_own : (s1 X).seg.own = X.s.seg.own :=
  (ProverAsm.Model.Segments.SegMem.keeps_slot (s0 X) X.t).1

/-- **A cell not written**: `put` is `s3`, then `spread` if the cell was linked. -/
theorem put_s3 (h : (cx X).state ≠ .written) :
    X.s.put X.t X.v = if (cx X).state = .linked then (s3 X).spread X.t X.v else s3 X := by
  rw [ProverAsm.Model.Segments.SegMem.put_new X.s X.t X.v s1_slot h]
  rfl

/-! ## The code's values -/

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

/-- The old state's test (`cmpb $1, %r13b`): linked. -/
theorem linked_eval [Kraken.Labels] {E : Env} {cs : CellState} (h : E.vars 48 = BitVec.ofNat 64 (stateCode cs)) :
    (SBool.cmp .eq .W8 (.var 48) (.lit 1)).eval E = decide (cs = .linked) := by
  show CmpOp.apply .eq .W8 (E.vars 48) (BitVec.ofNat 64 1) = _
  rw [h]
  cases cs <;> decide

section

variable {σ : RtState} {h : SegHdrs} {s : SegMem GPow}

/-- **The events' block**, of a `Vec` with room. -/
theorem events_block (hlt : s.seg.events.size < h.x.events.cap.toNat) :
    (h.x.events.ptr, 32 * h.x.events.cap.toNat) ∈ h.blocks := by
  have hcap : h.x.events.cap ≠ 0 := fun e0 ↦ by rw [e0] at hlt; simp at hlt
  rw [SegWalk.blocks_eq]
  refine List.mem_append_left _ ?_
  simp only [VecHdr.block, hcap, ↓reduceIte, List.mem_singleton]

end

/-! ## The machine's steps -/

variable [Host] {k : Nat}

/-- `Stepped` with other facts of the tables. -/
theorem stepped_withQ {fr : List (Nat × Nat)} {s' : SegMem GPow} {Q Q' : SegHdrs → Prop}
    {d : MachineData} (h : Stepped X fr s' Q d) (hq : ∀ h, Q h → Q' h) : Stepped X fr s' Q' d := by
  obtain ⟨σ2, h2, tb2, hs, q⟩ := h
  exact ⟨σ2, h2, tb2, hs, hq _ q⟩

/-- `Stepped` at memory that reads the same. -/
theorem stepped_same {fr : List (Nat × Nat)} {s' : SegMem GPow} {Q : SegHdrs → Prop}
    {d1 d2 : MachineData} (h : Stepped X fr s' Q d1) (he : ∀ p, d2.dmem.get? p = d1.dmem.get? p) :
    Stepped X fr s' Q d2 := by
  obtain ⟨σ2, h2, tb2, hs, q⟩ := h
  exact ⟨σ2, h2, tb2, hs.of_same he, q⟩

/-- **A block of the tables after a step from the entry** is outer memory or was not data memory
at the entry. -/
theorem blocks_out {σ2 : RtState} {h2 : SegHdrs} {s' : SegMem GPow} {tb2 : Option GPowHdr}
    {W : BitVec 64 → Prop} {d : MachineData}
    (hs : SegStep X.c.rt (X.c.S + 8) X.σ1 X.c.sa X.h1 X.s X.c.pg X.c.pgt X.c.ga X.c.n X.c.gh X.tb1
      W σ2 h2 s' tb2 X.m d) {p : BitVec 64} (hp : InRegions h2.blocks p) :
    Out (pctx X) p ∨ Unm X.m p := by
  obtain ⟨b, hb, hpb⟩ := hp
  rcases hs.handed b hb with h | hd
  · exact .inl (.inr (.inr (.inl ⟨b, h, hpb⟩)))
  · rcases (handed_byte hd hpb).1 with h | h | h
    · exact .inl (.inl h)
    · exact .inr h
    · exact .inl (.inr (.inr (.inl h)))

/-- **The page table's bytes are no outer memory.** -/
theorem out_pgt (H : PPre X) : ∀ i < 8 * X.c.n, ¬ Out (pctx X) (X.c.pgt + BitVec.ofNat 64 i) := by
  have HF := hframe H
  have hm : (X.c.pgt, 8 * X.c.n) ∈ segRegions X.c.sa X.c.ga X.c.pgt X.c.n X.c.pg X.h1 X.c.gh
      X.s.mem.g := by simp [segRegions]
  exact not_out HF (H.on.held.disj.1 _ hm)
    (fun i hi ho ↦ H.on.held.notOwned _ ⟨_, hm, ProverX64V3Clmul.Hints.inRange_off0 hi⟩ ho)
    (below_of_window HF (H.on.stack _ hm))
    (fun r hr ↦ (List.pairwise_cons.1 (List.pairwise_cons.1 (List.pairwise_cons.1
      H.on.held.disj.2).2).2).1 r (by
        rcases List.mem_append.1 hr with h | h
        · exact List.mem_append_left _ (List.mem_append_left _ h)
        · exact List.mem_append_left _ (List.mem_append_right _ h)))
    (fun r hr ↦ H.on.held.offTable r (by rw [List.mem_singleton.1 hr]; exact hm))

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
      (hH.setOwn hk (hown' _ hown) hcn (fun p _ hn ↦ hw p hn) hx) (setSlot_g _ _ _) ho
      (fun p hp ↦ hH.isSome_of_regions (hin p hp)), trivial⟩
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
      (setSlot_g _ _ _) ho (fun p hp ↦ by
        obtain ⟨b, hb, hpb⟩ := hin p hp
        exact mapped_byte (hH.live b hb).2.1 hpb), trivial⟩

end

end ProverX64V3Clmul.Execute.SegWalk.Arith.Put
