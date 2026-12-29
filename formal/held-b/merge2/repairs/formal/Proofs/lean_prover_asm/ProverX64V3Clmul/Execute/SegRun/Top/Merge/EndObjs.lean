module

public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.CountStore
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.CountsModel

/-!
# The run at the merge's end in `segments::run` (x86-64): the model and the objects

After the counts the merge stores the counts' maximum, the run's `fp` and `next_free`, and each stream's cursor
(`segments.rs:438-446`):

- `movedTo r S k`: the run at the start `S`, its first `k` cursors moved; `mergeEnd_run`: with all of `S`'s cursors it is
  the merge's;
- `RunEndW`: the words the end writes;
- `ObjsHeld.streams`: the streams' `Vec` and their cursors;
- `ObjsHeld.putEnd`: the objects after a write of those words.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (Mem Run Stream WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Start)
open ProverX64V3Clmul.Hints
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart')
open ProverX64V3Clmul.Execute.WalkMem hiding Start
open ProverX64V3Clmul.Execute.WalkMem.Spread
open ProverX64V3Clmul.Execute.ExecOnce (segRunFrame)
open ProverX64V3Clmul.Execute.SegRun (RunAt runBytes)
open ProverX64V3Clmul.Execute.SegWalk (AgreeAt AgreeAt.of_inRange wAgree)
open ProverAsm.Commit.X64 (InRange.exists)

@[expose] public section

/-- **The run at the start `S`**, its first `k` streams' cursors moved there. -/
def movedTo (r : Run) (S : Start) (k : Nat) : Run :=
  { r with
    fp := S.fp
    nextFree := S.nextFree
    streams := r.streams.mapIdx fun i st ↦ if i < k then { st with next := S.cursors.getD i 0 } else st }

/-- Stream `i`'s cursor, in the streams' `Vec` `h`. -/
def nextAt (h : VecHdr) (i : Nat) : BitVec 64 := h.ptr + BitVec.ofNat 64 (40 * i) + 32#64

/-- **The words the merge's end writes**: the counts' maximum, the run's `fp` and `next_free`, the cursors of the `n`
streams in `h`. -/
def RunEndW [Kraken.Labels] (c : Ctx) (h : VecHdr) (n : Nat) (p : BitVec 64) : Prop :=
  InRange (c.ma + 760#64) 4 p ∨ InRange (c.ra + 276#64) 8 p ∨ ∃ i < n, InRange (nextAt h i) 8 p

end

public section

/-! ## The model -/

theorem movedTo_size (r : Run) (S : Start) (k : Nat) : (movedTo r S k).streams.size = r.streams.size :=
  Array.size_mapIdx

theorem movedTo_get {r : Run} {S : Start} {k i : Nat} (h : i < r.streams.size)
    (h' : i < (movedTo r S k).streams.size) : (movedTo r S k).streams[i] =
      if i < k then { r.streams[i] with next := S.cursors.getD i 0 } else r.streams[i] :=
  Array.getElem_mapIdx ..

/-- The streams with every cursor of `S` moved, `k` of them being all there are. -/
theorem movedTo_all {r : Run} {S : Start} {k : Nat} (hk : k = min S.cursors.length r.streams.size) :
    movedTo r S k = { r with
      fp := S.fp
      nextFree := S.nextFree
      streams := r.streams.mapIdx fun i st ↦
        match S.cursors[i]? with
        | some n => { st with next := n }
        | none => st } := by
  unfold movedTo
  congr 1
  refine Array.ext (by rw [Array.size_mapIdx, Array.size_mapIdx]) fun i h1 h2 ↦ ?_
  rw [Array.size_mapIdx] at h1
  rw [Array.getElem_mapIdx, Array.getElem_mapIdx]
  by_cases hi : i < S.cursors.length
  · rw [ite_eq_left (show i < k by omega), List.getD_eq_getElem _ _ hi, List.getElem?_eq_getElem hi]
  · rw [ite_eq_right (show ¬ i < k by omega), List.getElem?_eq_none (Nat.le_of_not_lt hi)]

/-! ## Addresses -/

theorem vecHdrAt_inj {d : DataMem} {a : BitVec 64} {h h' : VecHdr} {n n' : Nat} (H : VecHdrAt d a h n)
    (H' : VecHdrAt d a h' n') : h = h' := by
  obtain ⟨cap, ptr⟩ := h
  obtain ⟨cap', ptr'⟩ := h'
  obtain rfl : cap = cap' := BitVec.eq_of_toNat_eq (H.1.2.symm.trans H'.1.2)
  obtain rfl : ptr = ptr' := BitVec.eq_of_toNat_eq (H.2.1.2.symm.trans H'.2.1.2)
  rfl

/-- A byte of a range off one of its words. -/
theorem off_word {a : BitVec 64} {N o k i : Nat} (hnw : NoWrap a N) (hi : i < N) (ho : o + k ≤ N)
    (h : i < o ∨ o + k ≤ i) : ¬ InRange (a + BitVec.ofNat 64 o) k (a + BitVec.ofNat 64 i) := by
  unfold NoWrap at hnw
  have e : ∀ {x : Nat}, x < N → (a + BitVec.ofNat 64 x).toNat = a.toNat + x := fun hx ↦ by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact fun h ↦ absurd h (Nat.not_lt_zero _)
  · rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e (by omega)]; omega), e (by omega), e hi]
    omega

/-- **A cursor's bytes are its stream's.** -/
theorem nextAt_in {d : DataMem} {a p : BitVec 64} {h : VecHdr} {n i : Nat} (hv : VecHdrAt d a h n) (hi : i < n)
    (hp : InRange (nextAt h i) 8 p) : InRegions (h.block 40) p := by
  obtain ⟨j, hj, rfl⟩ := InRange.exists hp
  rw [nextAt, BitVec.add_assoc _ (32#64), show (32#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl, ← BitVec.ofNat_add]
  exact vec_elem_in hv hi (by omega)

/-! ## The `Run` -/

variable {d d' : DataMem}

/-- **The `Run` after a write of its registers and its cursors.** -/
theorem RunAt.putEnd {a : BitVec 64} {hs : VecHdr} {es : Nat → BitVec 64 × Nat} {hc : VecHdr} {pcs : Nat} {r r' : Run}
    (h : RunAt d a hs es hc pcs r)
    (ha : ∀ i < 288, (i < 276 ∨ 284 ≤ i) →
      d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i))
    (hst : ∀ i < r.streams.size, ∀ j < 32, d'.get? (hs.ptr + BitVec.ofNat 64 (40 * i) + BitVec.ofNat 64 j) =
      d.get? (hs.ptr + BitVec.ofNat 64 (40 * i) + BitVec.ofNat 64 j))
    (hcn : ∀ i < pcs, AgreeAt d d' (hc.ptr + BitVec.ofNat 64 (4 * i)) 4)
    (hfp : WordAt d' (a + 276#64) 4 r'.fp) (hnf : WordAt d' (a + 280#64) 4 r'.nextFree)
    (hnx : ∀ i (hi : i < r'.streams.size), WordAt d' (nextAt hs i) 8 r'.streams[i].next)
    (he : r' = { r with fp := r'.fp, nextFree := r'.nextFree, streams := r'.streams })
    (hsz : r'.streams.size = r.streams.size)
    (hen : ∀ i (hi : i < r.streams.size) (hi' : i < r'.streams.size),
      r'.streams[i].entries = r.streams[i].entries) : RunAt d' a hs es hc pcs r' := by
  have sub : ∀ o k, o + k ≤ 288 → (o + k ≤ 276 ∨ 284 ≤ o) →
      AgreeAt d d' (a + BitVec.ofNat 64 o) k := fun o k h1 h2 i hi ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact ha (o + i) (by omega) (by omega)
  have epc : r'.pc = r.pc := by rw [he]
  have est : r'.steps = r.steps := by rw [he]
  have ebc : r'.bytecodeCount = r.bytecodeCount := by rw [he]
  refine ⟨?_, hfp, hnf, ?_, ?_, fun i hi ↦ ?_,
    SegWalk.VecHdrAt.agree h.counts (sub 24 24 (by decide) (by decide)), fun i hi ↦ ?_⟩
  · rw [epc]
    exact wAgree h.pc (sub 272 4 (by decide) (by decide))
  · rw [est]
    exact wAgree h.steps (sub 264 8 (by decide) (by decide))
  · rw [hsz]
    exact SegWalk.VecHdrAt.agree h.streams fun i hi ↦ ha i (by omega) (by omega)
  · have hi0 : i < r.streams.size := hsz ▸ hi
    have hS := h.stream i hi0
    have w : ∀ o, o + 8 ≤ 32 → AgreeAt d d' (hs.ptr + BitVec.ofNat 64 (40 * i) + BitVec.ofNat 64 o) 8 := fun o ho k hk ↦ by
      rw [BitVec.add_assoc _ (BitVec.ofNat 64 o), ← BitVec.ofNat_add]
      exact hst i hi0 (o + k) (by omega)
    refine ⟨wAgree hS.entries (w 16 (by decide)), wAgree hS.len (w 24 (by decide)), ?_, fun l hl ↦ ?_, hnx i hi⟩
    · rw [hen i hi0 hi]
      exact hS.present
    · rw [hen i hi0 hi] at hl
      exact hS.size l hl
  · rw [ebc]
    exact wAgree (h.count i hi) (hcn i hi)

/-! ## The objects -/

variable [Host] {c : Ctx} {σ : RtState} {tb : Option GPowHdr} {w : WalkState GPow}
  {es : List ProverAsm.Model.Trace.Emit} {bl ex : List Region} {hs : VecHdr}

/-- **The streams' `Vec`**, a block of the objects', and the cursors. -/
theorem ObjsHeld.streams (h : ObjsHeld c σ tb d w es bl) : ∃ hs : VecHdr, VecHdrAt d c.ra hs w.2.1.streams.size ∧
    hs.block 40 ⊆ bl ∧ ∀ i (hi : i < w.2.1.streams.size), WordAt d (nextAt hs i) 8 w.2.1.streams[i].next := by
  obtain ⟨hm, hs, ent, hc, pcs, rh, hk, -, hR, -, -, -, -, -, hbl, -⟩ := h
  refine ⟨hs, hR.streams, fun r hr ↦ ?_, fun i hi ↦ (hR.stream i hi).next⟩
  rw [hbl]
  simp [hr]

/-- The run's registers and the counts' maximum. -/
theorem ObjsHeld.regs (h : ObjsHeld c σ tb d w es bl) : WordAt d (c.ma + 760#64) 4 w.1.counts ∧
    WordAt d (c.ra + 276#64) 4 w.2.1.fp ∧ WordAt d (c.ra + 280#64) 4 w.2.1.nextFree := by
  obtain ⟨hm, hs, ent, hc, pcs, rh, hk, hM, hR, -⟩ := h
  exact ⟨hM.full.mem.counts, hR.fp, hR.nextFree⟩

/-- **What the end writes is the call's to write.** -/
theorem runEndW_wable {n : Nat} (hv : VecHdrAt d c.ra hs n) {lv : List Region} (hb : hs.block 40 ⊆ lv) {p : BitVec 64}
    (hp : RunEndW c hs n p) : InRange c.ma memBytes p ∨ InRange c.ra runBytes p ∨ InRegions (hs.block 40) p ∧
      InRegions lv p := by
  rcases hp with hp | hp | ⟨i, hi, hp⟩
  · exact .inl (inRange_sub (o := 760) (by decide) hp)
  · exact .inr (.inl (inRange_sub (o := 276) (by decide) hp))
  · obtain ⟨r, hr, hin⟩ := nextAt_in hv hi hp
    exact .inr (.inr ⟨⟨r, hr, hin⟩, r, hb hr, hin⟩)

theorem runEndW_wable' {n : Nat} (hv : VecHdrAt d c.ra hs n) {lv : List Region} (hb : hs.block 40 ⊆ lv) {p : BitVec 64}
    (hp : RunEndW c hs n p) : Wable c lv p := by
  rcases runEndW_wable hv hb hp with h | h | ⟨-, r, hr, h⟩
  · exact .inr ⟨(c.ma, memBytes), List.mem_append_left _ (by simp [objRegions]), h⟩
  · exact .inr ⟨(c.ra, runBytes), List.mem_append_left _ (by simp [objRegions]), h⟩
  · exact .inr ⟨r, List.mem_append_right _ hr, h⟩

/-- **The objects after a write of the end's words** (`RunEndW`): the counts' maximum `k`, the run `r'`, the same but its
registers and its cursors. -/
theorem ObjsHeld.putEnd (hso : Sofar c σ (bl ++ ex) tb d)
    (hobj : Disjoint ([(c.ma, memBytes), (c.ra, runBytes), (c.la, 24)] ++ bl)) (h : ObjsHeld c σ tb d w es bl)
    (hv : VecHdrAt d c.ra hs w.2.1.streams.size) (hk : Kept d d')
    (hag : ∀ p, ¬ RunEndW c hs w.2.1.streams.size p → d'.get? p = d.get? p) {k : Nat} {r' : Run}
    (hmax : WordAt d' (c.ma + 760#64) 4 k) (hfp : WordAt d' (c.ra + 276#64) 4 r'.fp)
    (hnf : WordAt d' (c.ra + 280#64) 4 r'.nextFree)
    (hnx : ∀ i (hi : i < r'.streams.size), WordAt d' (nextAt hs i) 8 r'.streams[i].next)
    (he : r' = { w.2.1 with fp := r'.fp, nextFree := r'.nextFree, streams := r'.streams })
    (hsz : r'.streams.size = w.2.1.streams.size)
    (hen : ∀ i (hi : i < w.2.1.streams.size) (hi' : i < r'.streams.size),
      r'.streams[i].entries = w.2.1.streams[i].entries) :
    ObjsHeld c σ tb d' ({ w.1 with counts := k }, r', w.2.2) es bl := by
  obtain ⟨hm, hs0, ent, hc, pcs, rh, hk', hM, hR, hE, h240, hRS, hV, hH, hbl, ⟨hEG, hAl⟩⟩ := h
  obtain rfl : hs0 = hs := vecHdrAt_inj hR.streams hv
  subst hbl
  obtain ⟨hnwL, hpw⟩ := hobj
  have hsub : hs0.block 40 ⊆ hm.blocks (gless w.1) ++ hs0.block 40 ++ hc.block 4 ++ rowSetBlocks rh ++
      hk'.block lanesBytes := fun r hr ↦ by simp [hr]
  -- the regions, apart
  simp only [List.cons_append, List.nil_append, List.pairwise_cons] at hpw
  obtain ⟨pma, pra, -, pbl⟩ := hpw
  have nwma : NoWrap c.ma memBytes := hnwL (c.ma, memBytes) (by simp)
  have nwra : NoWrap c.ra runBytes := hnwL (c.ra, runBytes) (by simp)
  have nwla : NoWrap c.la 24 := hnwL (c.la, 24) (by simp)
  have nwb : ∀ r ∈ hm.blocks (gless w.1) ++ hs0.block 40 ++ hc.block 4 ++ rowSetBlocks rh ++ hk'.block lanesBytes,
      NoWrap r.1 r.2 := fun r hr ↦ hnwL r (List.mem_append_right _ hr)
  have hmara : Apart c.ma memBytes c.ra runBytes := pma (c.ra, runBytes) (by simp)
  have hmala : Apart c.ma memBytes c.la 24 := pma (c.la, 24) (by simp)
  have hrala : Apart c.ra runBytes c.la 24 := pra (c.la, 24) (by simp)
  have hmab : ∀ r ∈ hm.blocks (gless w.1) ++ hs0.block 40 ++ hc.block 4 ++ rowSetBlocks rh ++ hk'.block lanesBytes,
      Apart c.ma memBytes r.1 r.2 := fun r hr ↦ pma r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))
  have hrab : ∀ r ∈ hm.blocks (gless w.1) ++ hs0.block 40 ++ hc.block 4 ++ rowSetBlocks rh ++ hk'.block lanesBytes,
      Apart c.ra runBytes r.1 r.2 := fun r hr ↦ pra r (List.mem_cons_of_mem _ hr)
  have hlab : ∀ r ∈ hm.blocks (gless w.1) ++ hs0.block 40 ++ hc.block 4 ++ rowSetBlocks rh ++ hk'.block lanesBytes,
      Apart r.1 r.2 c.la 24 := fun r hr ↦ apart_swap (hso.objsLive (c.la, 24) (by simp [objRegions]) r
        (hso.live_of_lv (List.mem_append_left _ hr)))
  have p1 := List.pairwise_append.mp pbl
  have p2 := List.pairwise_append.mp p1.1
  have p3 := List.pairwise_append.mp p2.1
  have p4 := List.pairwise_append.mp p3.1
  -- what the end writes, and what it does not
  have hin : ∀ p, RunEndW c hs0 w.2.1.streams.size p →
      InRange c.ma memBytes p ∨ InRange c.ra runBytes p ∨ InRegions (hs0.block 40) p := fun p hp ↦
    (runEndW_wable hR.streams hsub hp).imp_right (Or.imp_right And.left)
  have hq : ∀ p, RoByte c p ∨ TableMem tb p → d'.get? p = d.get? p := fun p hp ↦ hag p fun hw ↦ by
    have hWb : Wable c _ p := runEndW_wable' hR.streams (List.Subset.trans hsub (List.subset_append_left _ ex)) hw
    exact hp.elim (fun h ↦ (hso.ro_quiet h).2.2.2 hWb) (hso.wOk p hWb).2.1
  have off : ∀ {a : BitVec 64} {n : Nat}, NoWrap a n → Apart c.ma memBytes a n → Apart c.ra runBytes a n →
      (∀ s ∈ hs0.block 40, Apart s.1 s.2 a n) → ∀ p, InRange a n p → d'.get? p = d.get? p :=
    fun hnw h1 h2 h3 p hp ↦ hag p fun hw ↦ by
      rcases hin p hw with h | h | ⟨s, hs, h⟩
      · exact not_inRange_of_apart' nwma hnw h1 h hp
      · exact not_inRange_of_apart' nwra hnw h2 h hp
      · exact not_inRange_of_apart' (nwb s (hsub hs)) hnw (h3 s hs) h hp
  have offB : ∀ r ∈ hm.blocks (gless w.1) ++ hs0.block 40 ++ hc.block 4 ++ rowSetBlocks rh ++ hk'.block lanesBytes,
      (∀ s ∈ hs0.block 40, Apart s.1 s.2 r.1 r.2) → ∀ p, InRange r.1 r.2 p → d'.get? p = d.get? p :=
    fun r hr h ↦ off (nwb r hr) (hmab r hr) (hrab r hr) h
  have offM : ∀ p, InRegions (hm.blocks (gless w.1)) p → d'.get? p = d.get? p := fun p ⟨r, hr, hp⟩ ↦
    offB r (by simp [hr]) (fun s hs ↦ apart_swap (p4.2.2 r hr s hs)) p hp
  have offC : ∀ p, InRegions (hc.block 4) p → d'.get? p = d.get? p := fun p ⟨r, hr, hp⟩ ↦
    offB r (by simp [hr]) (fun s hs ↦ p3.2.2 s (List.mem_append_right _ hs) r hr) p hp
  have offR : ∀ p, InRegions (rowSetBlocks rh) p → d'.get? p = d.get? p := fun p ⟨r, hr, hp⟩ ↦
    offB r (by simp [hr]) (fun s hs ↦ p2.2.2 s (List.mem_append_left _ (List.mem_append_right _ hs)) r hr) p hp
  have offK : ∀ p, InRegions (hk'.block lanesBytes) p → d'.get? p = d.get? p := fun p ⟨r, hr, hp⟩ ↦
    offB r (by simp [hr]) (fun s hs ↦
      p1.2.2 s (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hs))) r hr) p hp
  have offL : ∀ p, InRange c.la 24 p → d'.get? p = d.get? p :=
    off nwla hmala hrala fun s hs ↦ hlab s (hsub hs)
  -- the `Mem`'s bytes but the maximum, the `Run`'s but its registers
  have offMa : ∀ p, InRange c.ma memBytes p → ¬ InRange (c.ma + 760#64) 4 p → d'.get? p = d.get? p := fun p hp hn ↦
    hag p fun hw ↦ by
      rcases hw with h | h | ⟨i, hi, h⟩
      · exact hn h
      · exact not_inRange_of_apart' nwma nwra hmara hp (inRange_sub (o := 276) (by decide) h)
      · obtain ⟨s, hs, h⟩ := nextAt_in hR.streams hi h
        exact not_inRange_of_apart' nwma (nwb s (hsub hs)) (hmab s (hsub hs)) hp h
  have offRa : ∀ i < 288, (i < 276 ∨ 284 ≤ i) →
      d'.get? (c.ra + BitVec.ofNat 64 i) = d.get? (c.ra + BitVec.ofNat 64 i) := fun i hi hn ↦ hag _ fun hw ↦ by
    have hp : InRange c.ra runBytes (c.ra + BitVec.ofNat 64 i) := inRange_off0 hi
    rcases hw with h | h | ⟨i', hi', h⟩
    · exact not_inRange_of_apart' nwma nwra hmara (inRange_sub (o := 760) (by decide) h) hp
    · exact off_word (o := 276) nwra hi (by decide) hn h
    · obtain ⟨s, hs, h⟩ := nextAt_in hR.streams hi' h
      exact not_inRange_of_apart' nwra (nwb s (hsub hs)) (hrab s (hsub hs)) hp h
  have offRa' : ∀ o i, o + i < 264 → d'.get? (c.ra + BitVec.ofNat 64 o + BitVec.ofNat 64 i) =
      d.get? (c.ra + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun o i h ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact offRa (o + i) (by omega) (.inl (by omega))
  have offMa' : ∀ o i, o + i < 760 → d'.get? (c.ma + BitVec.ofNat 64 o + BitVec.ofNat 64 i) =
      d.get? (c.ma + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun o i h ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact offMa _ (inRange_off0 (show o + i < 768 by omega)) (off_word (o := 760) nwma (show o + i < 768 by omega)
      (by decide) (.inl h))
  -- the links' static empty group
  have offG : ∀ ctrl : BitVec 64, WordAt d (c.ma + 696#64) 8 ctrl.toNat → WordAt d (c.ma + 704#64) 8 0 →
      ∀ p, InRange ctrl 16 p → d'.get? p = d.get? p := fun ctrl h1 h2 ↦ by
    obtain ⟨a1, -, -, -, a5⟩ := hEG ctrl h1 h2
    exact off a1 (apart_swap (a5 (c.ma, memBytes) (List.mem_append_right _ (by simp [objRegions]))))
      (apart_swap (a5 (c.ra, runBytes) (List.mem_append_right _ (by simp [objRegions])))) fun s hs ↦
      apart_swap (a5 s (List.mem_append_left _ (List.mem_cons_of_mem _
        (hso.live_of_lv (List.mem_append_left _ (hsub hs))))))
  refine ⟨hm, hs0, ent, hc, pcs, rh, hk', ?_, ?_, fun i hi ↦ ?_, ?_, ?_, ?_, ?_, rfl, ⟨?_, hAl⟩⟩
  · -- the `Mem`
    obtain ⟨hl1, hl2⟩ := links_words hM.full
    have hfoot : ∀ p, memFoot c.ma hm (gless w.1) p ∨ TableMem tb p → ¬ InRange (c.ma + 760#64) 4 p →
        d'.get? p = d.get? p := fun p hp hn ↦ by
      rcases hp with (⟨r, hr, hp⟩ | ⟨hz, hp⟩) | hp
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact offMa p hp hn
        · exact offM p ⟨r, hr, hp⟩
      · exact offG hm.ctrl hl1 (by rw [← hz]; exact hl2) p hp
      · exact hq p (.inr hp)
    refine hM.recount (y := (gless w.1).cells) (k := k) hk (fun p hp _ ↦ hfoot p hp)
      (hM.full.agree_cells hM.disj (fun h0 ↦ (hM.group h0).1) (fun h0 ↦ (hM.group h0).2)
        (fun p hp _ ↦ hfoot p (.inl hp)) (fun a ha ↦ SegWalk.CellAt.agree (hM.full.mem.pages.cell a ha)
          (AgreeAt.of_inRange fun p hp ↦ ?_)) hM.full.fresh hmax)
    obtain ⟨r, hr, hp⟩ := cell_inPages hM.disj ha hp
    exact offM p ⟨r, (hm.blocks_perm (gless w.1)).mem_iff.mpr (List.mem_append_left _ hr), hp⟩
  · -- the `Run`
    refine RunAt.putEnd hR offRa (fun i hi j hj ↦ hag _ fun hw ↦ ?_)
      (fun i hi j hj ↦ offC _ (vec_elem_in hR.counts hi hj)) hfp hnf hnx he hsz hen
    obtain ⟨s, hs, hp⟩ := vec_elem_in (j := j) hR.streams hi (show j < 40 by omega)
    rcases hw with h | h | ⟨i', hi', h⟩
    · exact not_inRange_of_apart' nwma (nwb s (hsub hs)) (hmab s (hsub hs)) (inRange_sub (o := 760) (by decide) h) hp
    · exact not_inRange_of_apart' nwra (nwb s (hsub hs)) (hrab s (hsub hs)) (inRange_sub (o := 276) (by decide) h) hp
    · have hle : w.2.1.streams.size ≤ hs0.cap.toNat := hR.streams.2.2.2
      have hne : hs0.cap ≠ 0 := fun e ↦ by
        rw [e] at hle
        exact absurd (Nat.lt_of_lt_of_le hi hle) (Nat.not_lt_zero _)
      have nwS : NoWrap hs0.ptr (40 * hs0.cap.toNat) := nwb (hs0.ptr, 40 * hs0.cap.toNat) (hsub (by
        unfold VecHdr.block
        rw [ite_eq_right hne]
        exact List.mem_singleton_self _))
      rw [nextAt, BitVec.add_assoc, BitVec.add_assoc, show (32#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl,
        ← BitVec.ofNat_add, ← BitVec.ofNat_add] at h
      exact off_word nwS (by omega) (by omega) (by omega) h
  · -- the streams' entries and names
    have hi0 : i < w.2.1.streams.size := hsz ▸ hi
    obtain ⟨h1, h2⟩ := hE i hi0
    have e : r'.streams[i] = { w.2.1.streams[i] with next := r'.streams[i].next } := by
      have h := hen i hi0 hi
      revert h
      generalize r'.streams[i] = x
      generalize w.2.1.streams[i] = y
      intro h
      cases x
      cases y
      cases h
      rfl
    refine ⟨?_, h2.transfer (fun _ h ↦ h) fun j hj ↦ ?_⟩
    · rw [e]
      exact c.K.entries_next _ _ _ _ (c.K.entries_frame d d' _ _ h1 fun p hp ↦ hq p (.inl (.inr (.inl hp))))
    · -- the name's bytes are the stream's first
      refine hag _ fun hw ↦ ?_
      obtain ⟨s, hs, hp⟩ := vec_elem_in (j := j) hR.streams hi0 (show j < 40 by omega)
      rcases hw with h | h | ⟨i', hi', h⟩
      · exact not_inRange_of_apart' nwma (nwb s (hsub hs)) (hmab s (hsub hs)) (inRange_sub (o := 760) (by decide) h) hp
      · exact not_inRange_of_apart' nwra (nwb s (hsub hs)) (hrab s (hsub hs)) (inRange_sub (o := 276) (by decide) h) hp
      · have hle : w.2.1.streams.size ≤ hs0.cap.toNat := hR.streams.2.2.2
        have hne : hs0.cap ≠ 0 := fun e ↦ by
          rw [e] at hle
          exact absurd (Nat.lt_of_lt_of_le hi0 hle) (Nat.not_lt_zero _)
        have nwS : NoWrap hs0.ptr (40 * hs0.cap.toNat) := nwb (hs0.ptr, 40 * hs0.cap.toNat) (hsub (by
          unfold VecHdr.block
          rw [ite_eq_right hne]
          exact List.mem_singleton_self _))
        rw [nextAt, BitVec.add_assoc, BitVec.add_assoc, show (32#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl,
          ← BitVec.ofNat_add, ← BitVec.ofNat_add] at h
        exact off_word nwS (by omega) (by omega) (by omega) h
  · -- the profile's `None`
    exact WordAt.of_agree h240 fun i hi ↦ offRa' 240 i (by omega)
  · -- the `RowSet`
    refine hRS.agree (fun i hi ↦ offRa' 48 i (by omega)) fun j hj i hi k hk ↦ ?_
    obtain ⟨n, hn⟩ := hRS.2 j hj
    have h6 : j < 6 := hRS.1 ▸ hj
    have hjz : j < (rh.zip rowBytes).length := by simp [hRS.1, rowBytes]; omega
    obtain ⟨r, hr, hp⟩ := vec_elem_in hn.1 hi hk
    refine offR _ ⟨r, List.mem_flatMap.mpr ⟨_, List.getElem_mem hjz, ?_⟩, hp⟩
    rw [List.getElem_zip]
    exact List.mem_append_left _ hr
  · -- the steps' `Vec`
    exact SegWalk.VecHdrAt.agree hV (AgreeAt.of_inRange offL)
  · -- the steps
    refine c.K.held_move d d' _ _ _ _ _ _ hH (fun i hi ↦ offRa' 48 i (by omega)) fun p hp ↦ ?_
    rcases hp with hp | ⟨r, hr, hp⟩
    · exact offL p hp
    · exact (List.mem_append.mp hr).elim (fun hr ↦ offR p ⟨r, hr, hp⟩) fun hr ↦ offK p ⟨r, hr, hp⟩
  · -- the links' static empty group
    intro ctrl h1 h2
    have h1' : WordAt d (c.ma + 696#64) 8 ctrl.toNat :=
      WordAt.of_agree h1 fun i hi ↦ (offMa' 696 i (by omega)).symm
    have h2' : WordAt d (c.ma + 704#64) 8 0 :=
      WordAt.of_agree h2 fun i hi ↦ (offMa' 704 i (by omega)).symm
    obtain ⟨a1, a2, a3, a4, a5⟩ := hEG ctrl h1' h2'
    refine ⟨a1, fun i hi ↦ ?_, a3, a4, a5⟩
    have hi16 : i < 16 := by simpa using hi
    rw [offG ctrl h1' h2' _ (inRange_off0 hi16)]
    exact a2 i hi

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
