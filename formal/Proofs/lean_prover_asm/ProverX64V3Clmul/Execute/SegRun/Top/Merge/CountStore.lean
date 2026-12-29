module

public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.EvStore

/-!
# A count stored in the `Mem` from `segments::run`'s merge (x86-64)

The merge stores one cell's count and the counts' maximum (`Mem`'s bytes `760` to `764`):

- `MemFullAt.setCount`: the `Mem` in memory with that count (`withCount`);
- `MemHeld.recount`: the `Mem` held after a write of its pages and its maximum, its cells given;
- `MemBack.recount`, `MemBack.ofCount`: such a write as what a call on the `Mem` leaves, for `EvAt.split`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (Mem Cell)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Hints
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart')
open ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.WalkMem.Spread
open ProverX64V3Clmul.Execute.ExecOnce (segRunFrame)
open ProverX64V3Clmul.Execute.SegRun (CellAt cellAddr cellBytes pageCells)
open ProverX64V3Clmul.Execute.SegWalk (AgreeAt AgreeAt.of_inRange wAgree0 wAgreeLit)

@[expose] public section

/-- `x` with cell `c`'s count `n` and the counts' maximum `k`. -/
def withCount (x : Mem GPow) (c n k : Nat) : Mem GPow :=
  { x with
    cells := fun i ↦ if i = c then { x.cells c with count := n } else x.cells i
    counts := k }

end

public section

section
variable {d d' : DataMem} {ma : BitVec 64} {h : MemHdrs} {x : Mem GPow}

/-- **One cell's count stored**: memory changed, in the `Mem`'s footprint, only in cell `c`'s count and the counts'
maximum, which hold the new values (as `MemFullAt.bump`). -/
theorem MemFullAt.setCount (H : MemFullAt d ma h x) (hD : Disjoint ((ma, memBytes) :: h.blocks x))
    (hE : h.t.mask = 0 → NoWrap h.ctrl 16 ∧ BytesAt d h.ctrl (List.replicate 16 0xFF))
    (hEp : h.t.mask = 0 → ∀ q ∈ (ma, memBytes) :: pageRegs h.pg x.pages, Apart h.ctrl 16 q.1 q.2)
    {c n k : Nat} (hc : c < pageCells * x.pages)
    (hag : ∀ p, memFoot ma h x p → ¬ InRange (cellAddr h.pg c + 24#64) 4 p →
      ¬ InRange (ma + 760#64) 4 p → d'.get? p = d.get? p)
    (hw : WordAt d' (cellAddr h.pg c + 24#64) 4 n) (hmax : WordAt d' (ma + 760#64) 4 k) :
    MemFullAt d' ma h (withCount x c n k) := by
  have hcp := hc
  have hnwP : ∀ k < pageCells * x.pages, NoWrap (h.pg (k / pageCells)) pageBytes := fun k hk ↦
    hD.1 _ (List.mem_cons_of_mem _ ((h.blocks_perm x).mem_iff.mpr
      (List.mem_append_left _ (page_mem hk))))
  -- The count's bytes are cell `c`'s; the largest count's are the `Mem`'s.
  have hcntIn : ∀ p, InRange (cellAddr h.pg c + 24#64) 4 p → InRange (cellAddr h.pg c) 32 p :=
    fun p hp ↦ inRange_sub (o := 24) (by decide) hp
  have hmaxIn : ∀ p, InRange (ma + 760#64) 4 p → InRange ma memBytes p :=
    fun p hp ↦ inRange_sub (o := 760) (by decide) hp
  -- A byte of a cell other than `c`, or of `c` off its count, kept.
  have hcell : ∀ k < pageCells * x.pages, ∀ p, InRange (cellAddr h.pg k) 32 p →
      (k = c → ¬ InRange (cellAddr h.pg c + 24#64) 4 p) → d'.get? p = d.get? p := by
    intro k hk p hp hkc
    have hpg := cell_inPages hD hk hp
    obtain ⟨q, hq, hpq⟩ := hpg
    refine hag p (.inl ⟨q, List.mem_cons_of_mem _ ((h.blocks_perm x).mem_iff.mpr
      (List.mem_append_left _ hq)), hpq⟩) (fun h1 ↦ ?_)
      (fun h2 ↦ page_not_mem hD ⟨q, hq, hpq⟩ (hmaxIn p h2))
    by_cases he : k = c
    · exact hkc he h1
    · have hap := cells_apart (h := h) (x := x) (pages_disjoint hD) hk hcp he
      exact KeccakGkr.not_inRange_of_apart' (cellAddr_noWrap (hnwP k hk) hk)
        (cellAddr_noWrap (hnwP c hcp) hcp) hap hp (hcntIn p h1)
  refine H.agree_cells hD hE hEp (fun p hf hp h2 ↦ hag p hf (fun h1 ↦ hp (cell_inPages hD hcp
    (hcntIn p h1))) h2) (fun k hk ↦ ?_) (fun k hk ↦ ?_) hmax
  · by_cases he : k = c
    · subst he
      have hy := H.mem.pages.cell k hk
      have ha : AgreeAt d d' (cellAddr h.pg k) 24 := AgreeAt.of_inRange fun p hp ↦
        hcell k hk p (inRange_mono (by decide) hp) fun _ h1 ↦ by
          have hnw := cellAddr_noWrap (hnwP k hk) hk
          rw [inRange_off_iff (M := 32) hnw (by decide)] at h1
          have hnw24 : NoWrap (cellAddr h.pg k) 24 := by unfold NoWrap at hnw ⊢; omega
          have := (inRange_nw_iff hnw24).mp hp
          omega
      have hs : AgreeAt d d' (cellAddr h.pg k + 28#64) 1 := AgreeAt.of_inRange fun p hp ↦
        hcell k hk p (inRange_sub (o := 28) (by decide) hp) fun _ h1 ↦ by
          have hnw := cellAddr_noWrap (hnwP k hk) hk
          rw [inRange_off_iff (M := 32) hnw (by decide)] at h1 hp
          omega
      simp only [↓reduceIte]
      exact ⟨wAgree0 hy.c0 ha (by decide), wAgreeLit 8 hy.c1 ha (by decide),
        wAgreeLit 16 hy.c2 ha (by decide), hw, by
          have := hy.state
          rw [show (28#64 : BitVec 64) = BitVec.ofNat 64 28 from rfl] at this ⊢
          exact ProverAsm.Runtime.WordAt.of_agree this (hs.sub0 le_rfl)⟩
    · simp only [he, ↓reduceIte]
      exact SegWalk.CellAt.agree (H.mem.pages.cell k hk)
        (AgreeAt.of_inRange fun p hp ↦ hcell k hk p hp fun h' ↦ absurd h' he)
  · have := H.fresh k hk
    have hkc : k ≠ c := by omega
    simp only [hkc, ↓reduceIte, this]

end

section
variable [Kraken.Labels] {σ : RtState} {d d' : DataMem} {ma : BitVec 64} {hm : MemHdrs}
  {x : Mem GPow} {tb : Option GPowHdr}

/-- **The `Mem` held after a write of its pages and its maximum** (`hag`, of the bytes it reads), its cells `y` and
maximum `k` there. -/
theorem _root_.ProverX64V3Clmul.Execute.WalkMem.MemHeld.recount (H : MemHeld σ d ma hm x tb) (hk : Kept d d')
    (hag : ∀ p, memFoot ma hm x p ∨ TableMem tb p → ¬ InRegions (pageRegs hm.pg x.pages) p →
      ¬ InRange (ma + 760#64) 4 p → d'.get? p = d.get? p)
    {y : Nat → Cell} {k : Nat} (hf : MemFullAt d' ma hm { x with cells := y, counts := k }) :
    MemHeld σ d' ma hm { x with cells := y, counts := k } tb := by
  have hreg : ∀ q ∈ (ma, memBytes) :: pageRegs hm.pg x.pages, q ∈ memRegions ma hm x := fun q hq ↦ by
    rcases List.mem_cons.mp hq with rfl | hq
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ ((hm.blocks_perm x).mem_iff.mpr (List.mem_append_left _ hq))
  have hnwM : NoWrap ma memBytes := H.disj.1 _ List.mem_cons_self
  -- a range apart from the `Mem`'s bytes and its pages is kept
  have off : ∀ {a : BitVec 64} {n : Nat}, NoWrap a n → (∀ q ∈ memRegions ma hm x, Apart a n q.1 q.2) →
      (∀ p, InRange a n p → memFoot ma hm x p ∨ TableMem tb p) →
      ∀ p, InRange a n p → d'.get? p = d.get? p := fun hnw hap hF p hp ↦
    hag p (hF p hp) (fun ⟨q, hq, hpq⟩ ↦ not_inRange_of_apart' hnw (H.disj.1 _ (hreg q (List.mem_cons_of_mem _ hq)))
        (hap q (hreg q (List.mem_cons_of_mem _ hq))) hp hpq)
      fun hpm ↦ not_inRange_of_apart' hnw hnwM (hap _ List.mem_cons_self) hp
        (inRange_sub (o := 760) (by decide) hpm)
  -- the `Mem`'s first 760 bytes
  have hagM : AgreeAt d d' ma 760 := AgreeAt.of_inRange fun p hp ↦ by
    have hp' : InRange ma memBytes p := inRange_mono (by decide) hp
    refine hag p (.inl (.inl ⟨_, List.mem_cons_self, hp'⟩)) (fun ⟨q, hq, hpq⟩ ↦ not_inRange_of_apart' hnwM
      (H.disj.1 _ (hreg q (List.mem_cons_of_mem _ hq)))
      ((List.pairwise_cons.mp H.disj.2).1 q ((hm.blocks_perm x).mem_iff.mpr (List.mem_append_left _ hq))) hp' hpq)
      fun hpm ↦ ?_
    have hnw : NoWrap ma 760 := by unfold NoWrap at hnwM ⊢; unfold memBytes at hnwM; omega
    rw [inRange_off_iff (M := 768) hnwM (by decide)] at hpm
    have := (inRange_nw_iff hnw).mp hp
    omega
  have hEmpty : hm.t.mask = 0 → NoWrap hm.ctrl 16 ∧ BytesAt d hm.ctrl (List.replicate 16 0xFF) ∧
      NotOwned σ [(hm.ctrl, 16)] ∧ (GotApart hm.ctrl 16 ∧ hm.ctrl = addrOf SegRun.Args.emptyGroupLabel) ∧
      ∀ r ∈ memRegions ma hm x, Apart hm.ctrl 16 r.1 r.2 := fun h0 ↦ by
    obtain ⟨hw1, hw2⟩ := links_words H.full
    exact H.empty.1 hm.ctrl hw1 (by rw [← h0]; exact hw2)
  have hsym : ∀ {a b : BitVec 64} {n m : Nat}, Apart a n b m → Apart b m a n := fun h ↦ by
    unfold Apart at h ⊢
    omega
  refine {
    full := hf
    mapped := fun i hi ↦ hk _ (H.mapped i hi)
    live := fun b hb ↦ ⟨(H.live b hb).1, fun i hi ↦ hk _ ((H.live b hb).2.1 i hi), (H.live b hb).2.2⟩
    table := Hints.DlogTableAt.of_agree H.table fun p hp ↦ by
      rcases hp with hp | ⟨g, hg, b, hb, hpb⟩
      · exact off H.table.2.1 (fun q hq ↦ hsym (H.offTable q hq).1) (fun _ h ↦ .inr (.inl h)) p hp
      · have ht := H.table
        rw [hg] at ht
        exact off (ht.2.2.2.2.2.2.2.1 b hb).2.2 (fun q hq ↦ hsym ((H.offTable q hq).2 g hg b hb))
          (fun _ h ↦ .inr (.inr ⟨g, hg, b, hb, h⟩)) p hpb
    disj := H.disj
    notOwned := H.notOwned
    got := H.got
    offTable := H.offTable
    consts := H.consts
    vtable := H.vtable
    pos := H.pos
    liveOff := H.liveOff
    empty := ⟨fun ctrl hc' h0 ↦ ?_, H.empty.2⟩ }
  have hc'' : WordAt d (ma + 696#64) 8 ctrl.toNat :=
    wAgreeLit 696 hc' (fun i hi ↦ (hagM i hi).symm) (by decide)
  have h0' : WordAt d (ma + 704#64) 8 0 := wAgreeLit 704 h0 (fun i hi ↦ (hagM i hi).symm) (by decide)
  obtain ⟨hw1, hw2⟩ := links_words H.full
  have hmask : hm.t.mask = 0 := wordAt_eq hw2 h0'
  obtain rfl : ctrl = hm.ctrl := (BitVec.eq_of_toNat_eq (wordAt_eq hw1 hc'')).symm
  obtain ⟨hnw, hby, hno0, hgot, hap⟩ := hEmpty hmask
  exact ⟨hnw, SegWalk.BytesAt.agree hby (AgreeAt.of_inRange (off hnw hap fun _ h ↦ .inl (.inr ⟨hmask, h⟩))), hno0, hgot, hap⟩

/-- What a write of the pages and the maximum asks of the links' empty group. -/
theorem _root_.ProverX64V3Clmul.Execute.WalkMem.MemHeld.group (H : MemHeld σ d ma hm x tb) (h0 : hm.t.mask = 0) :
    (NoWrap hm.ctrl 16 ∧ BytesAt d hm.ctrl (List.replicate 16 0xFF)) ∧
      ∀ q ∈ (ma, memBytes) :: pageRegs hm.pg x.pages, Apart hm.ctrl 16 q.1 q.2 := by
  obtain ⟨hw1, hw2⟩ := links_words H.full
  obtain ⟨h1, h2, -, -, h5⟩ := H.empty.1 hm.ctrl hw1 (by rw [← h0]; exact hw2)
  refine ⟨⟨h1, h2⟩, fun q hq ↦ h5 q ?_⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ ((hm.blocks_perm x).mem_iff.mpr (List.mem_append_left _ hq))

end

variable [Host] {c : Ctx} {σ : RtState} {tb : Option GPowHdr} {hm : MemHdrs} {x : Mem GPow} {rest : List Region}
  {d d' : DataMem}

/-- **A write of the pages and the maximum, as what a call on the `Mem` leaves**: the blocks and the runtime are the
same. -/
theorem MemBack.recount (hL : Layout c) (hso : Sofar c σ (hm.blocks x ++ rest) tb d) (hM : MemHeld σ d c.ma hm x tb)
    (hk : Kept d d')
    (hag : ∀ p, ¬ InRegions (pageRegs hm.pg x.pages) p → ¬ InRange (c.ma + 760#64) 4 p → d'.get? p = d.get? p)
    {y : Nat → Cell} {k : Nat} (hf : MemFullAt d' c.ma hm { x with cells := y, counts := k }) :
    MemBack c σ σ hm hm x { x with cells := y, counts := k } tb tb rest d d' := by
  have hpb : ∀ q ∈ pageRegs hm.pg x.pages, q ∈ hm.blocks x := fun q hq ↦
    (hm.blocks_perm x).mem_iff.mpr (List.mem_append_left _ hq)
  have hmx : ∀ {p}, InRange (c.ma + 760#64) 4 p → InRange c.ma memBytes p := fun hp ↦
    inRange_sub (o := 760) (by decide) hp
  have hnwM : NoWrap c.ma memBytes := hM.disj.1 _ List.mem_cons_self
  have hW : ∀ p, InRegions (pageRegs hm.pg x.pages) p ∨ InRange (c.ma + 760#64) 4 p →
      Wable c (hm.blocks x ++ rest) p := fun p hp ↦ hp.elim
    (fun ⟨q, hq, hpq⟩ ↦ .inr ⟨q, List.mem_append_right _ (List.mem_append_left _ (hpb q hq)), hpq⟩)
    fun hp ↦ .inr ⟨(c.ma, memBytes), List.mem_append_left _ (by simp [objRegions]), hmx hp⟩
  have hsame : SameOutside d d' fun p ↦ InRegions (pageRegs hm.pg x.pages) p ∨ InRange (c.ma + 760#64) 4 p :=
    fun p hp ↦ hag p (fun h ↦ hp (.inl h)) fun h ↦ hp (.inr h)
  have hso' : Sofar c σ (hm.blocks x ++ rest) tb d' := hso.write hW hsame hk
  -- `IN_TASK`'s address is in the frame
  have h64 : ∀ i < 8, d'.get? (c.R + 64#64 + BitVec.ofNat 64 i) = d.get? (c.R + 64#64 + BitVec.ofNat 64 i) :=
    fun i hi ↦ by
      have hin : InRange c.R 2448 (c.R + 64#64 + BitVec.ofNat 64 i) := inRange_off (show 64 + i < 2448 by omega)
      refine hag _ (fun ⟨r, hr, h⟩ ↦ hso.frame_off (List.mem_append_left _ (hpb r hr)) hin h) fun h ↦ ?_
      exact not_inRange_both (hso.objsOff (c.ma, memBytes) (by simp [objRegions])) hnwM hso.stack_noWrap (hmx h)
        (hso.frame_stack (hso.frame_hi hin))
  refine ⟨Sofar.congr hso' fun b ↦ ?_, hM.recount hk (fun p _ ↦ hag p) hf, fun _ hs ↦ (hs.write hL hso hW hsame hk h64).sub
      fun b hb ↦ List.mem_append.mpr (List.mem_append.mp hb).symm, fun q _ ↦ hk q, fun q h ↦ ?_, fun i h1 h2 ↦ ?_,
    fun h ↦ ⟨h, rfl⟩, fun _ h _ ↦ h, fun b hb q h hin' ↦ ?_⟩
  · show b ∈ rest ++ hm.blocks x ↔ _
    rw [List.mem_append, List.mem_append, or_comm]
  · obtain ⟨⟨h1, h2⟩, -, h4, h5⟩ := h
    refine ⟨hag q (fun ⟨r, hr, hq⟩ ↦ h4 ⟨r, List.mem_cons_of_mem _ (hpb r hr), hq⟩)
      (fun hq ↦ h4 ⟨_, List.mem_cons_self, hmx hq⟩), ⟨h1, hk q h2⟩, h5, fun b hb hin' ↦
      ⟨hb, fun hbx ↦ h4 ⟨b, List.mem_cons_of_mem _ hbx, hin'⟩⟩⟩
  · have hin : InRange c.ma memBytes (c.ma + BitVec.ofNat 64 i) :=
      inRange_off0 (show i < memBytes from Nat.lt_of_lt_of_le h2 (by decide))
    refine hag _ (fun ⟨r, hr, hq⟩ ↦ not_inRange_of_apart' hnwM (hM.disj.1 _ (List.mem_cons_of_mem _ (hpb r hr)))
      ((List.pairwise_cons.mp hM.disj.2).1 r (hpb r hr)) hin hq) fun hq ↦ ?_
    rw [inRange_off_iff (M := 768) hnwM (by decide)] at hq
    have e : (c.ma + BitVec.ofNat 64 i).toNat = c.ma.toNat + i := by
      have hnw : c.ma.toNat + 768 ≤ 2 ^ 64 := hnwM
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    omega
  · exact h.2.2.1 ⟨b, List.mem_cons_of_mem _ hb, hin'⟩

/-- **A cell's count and the maximum stored**: memory changed only in cell `a`'s count (`n`) and in the maximum (`k`). -/
theorem MemBack.ofCount (hL : Layout c) (hso : Sofar c σ (hm.blocks x ++ rest) tb d) (hM : MemHeld σ d c.ma hm x tb)
    (hk : Kept d d') {a n k : Nat} (ha : a < pageCells * x.pages)
    (hag : ∀ p, ¬ InRange (cellAddr hm.pg a + 24#64) 4 p → ¬ InRange (c.ma + 760#64) 4 p → d'.get? p = d.get? p)
    (hw : WordAt d' (cellAddr hm.pg a + 24#64) 4 n) (hmax : WordAt d' (c.ma + 760#64) 4 k) :
    MemBack c σ σ hm hm x (withCount x a n k) tb tb rest d d' :=
  MemBack.recount hL hso hM hk
    (fun p hp h2 ↦ hag p (fun h1 ↦ hp (cell_inPages hM.disj ha (inRange_sub (o := 24) (by decide) h1))) h2)
    (MemFullAt.setCount hM.full hM.disj (fun h0 ↦ (hM.group h0).1) (fun h0 ↦ (hM.group h0).2) ha
      (fun p _ ↦ hag p) hw hmax)

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
