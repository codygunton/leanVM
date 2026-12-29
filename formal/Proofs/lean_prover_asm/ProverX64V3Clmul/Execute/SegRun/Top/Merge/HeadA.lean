module

public import ProverX64V3Clmul.Execute.SegRun.Top.SiteKeep
public import Elf.X64.Sym.LoadBytes
public import ProverX64V3Clmul.Execute.SegRun.Launch.Done
public import ProverX64V3Clmul.Execute.SegRun.Top.HeldMore
public import ProverX64V3Clmul.Execute.SegRun.Top.LinesOff
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.HeadKeep
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.HeadRo
public import ProverX64V3Clmul.Execute.LoopEntryDef
public import ProverX64V3Clmul.Execute.SegRun.Top.HeldDef
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.HeadKeepDef

/-!
# `merge`'s head in `segments::run` (x86-64): the facts at `cAllocA`

`HeadA`: `MergeHead`'s facts but its pc, after the head's leaf and `__rust_alloc(8 nn, 8)`: the
frame's word `240` now `j + 1`, the runtime at `σ'`, `Sofar` with the call's live blocks and `end`'s
block `xb` (none if the allocation failed), the frame's saved words.

`HeadA.of_head`: from `MergeHead` (memory `d`), the leaf (memory `d1`: kept, changed only in
`limH`, `j + 1` at `240`) and the call (`Allocated`, from RSP `R - 8`). The leaf and the call are
steps (`Step.leaf`, `Step.alloc`, composed by `Step.trans`): the environments and the objects
carry over (`RunEnv.step`, `ArgsEnv.step`, `ObjsHeld.step`); the frame's words off `limH` by
`FrameKeep`; the bytes of the function's own blocks, the outputs' and the kit's data by `Safe`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime

open ProverAsm.Statement.TranscriptTier

open ProverAsm.Model.Execute (WalkState)

open ProverAsm.Model.Hints (GPow)

open ProverAsm.Model.Segments (Prediction Arg SegOut RunSegs mergeAll segmentCount reach execDriver
  segMachine)

open ProverX64V3Clmul.Hints (GPowHdr DlogTableAt gpowBytes inRange_off inRange_off0)

open ProverX64V3Clmul.Execute.ExecOnce (segRunFrame)

open ProverX64V3Clmul.Execute.SegRun (slot outBytes OutAt OutHdrs mergedSeg mergeMems PredAt ArgsAt)

open ProverAsm.Runtime (SegFixupsAt SegFixupsReads)

open ProverX64V3Clmul.Execute.WalkMem (memBytes)

open ProverX64V3Clmul.Trace (add_ofNat_apply)

open ProverAsm.Commit.X64 (inRange_sub not_inRange_of_apart')

public section

variable [Host] {c : Ctx}

/-- **Steps compose.** -/
theorem Step.trans {σ σ1 σ2 : RtState} {d d1 d2 : DataMem} (h1 : Step c σ d σ1 d1)
    (h2 : Step c σ1 d1 σ2 d2) : Step c σ d σ2 d2 := by
  have own1 : ∀ p, σ1.own p ∨ (d1.get? p).isNone → σ.own p ∨ (d.get? p).isNone := fun p h ↦
    h.elim (h1.own p) (ProverX64V3Clmul.Runtime.isNone_of_keptOff h1.kept)
  refine ⟨fun p h hm ↦ h2.kept p (fun ho ↦ (h1.own p ho).elim h (isSome_isNone hm)) (h1.kept p h hm),
    fun p hp ↦ (h2.safe p (Safe.step h1 hp)).trans (h1.safe p hp),
    fun p ho ↦ own1 p (h2.own p ho), fun x hx ↦ h2.live x (h1.live x hx), fun x hx hnx ↦ ?_,
    h2.threads.1.trans h1.threads.1, h2.threads.2.trans h1.threads.2⟩
  by_cases hx1 : x ∈ σ1.live
  · exact h1.fresh x hx1 hnx
  · obtain ⟨hpos, hb⟩ := h2.fresh x hx hx1
    exact ⟨hpos, fun p hp ↦ own1 p (hb p hp)⟩

/-! The frame's words the merge's head keeps, moved by `fw`: a word of the frame off the words
the head and the copy loops change (at `88`, `128`, `168` and `240`) moves from `d` to `d'`. -/

/-- **The frame's saved words move** (`fw`). -/
theorem saved_of_frame {d d' : DataMem}
    (fw : ∀ {o k v : Nat}, WordAt d (c.R + BitVec.ofNat 64 o) k v → o + k ≤ 2448 →
      (o + k ≤ 88 ∨ 96 ≤ o) ∧ (o + k ≤ 128 ∨ 136 ≤ o) ∧ (o + k ≤ 168 ∨ 176 ≤ o) ∧
        (o + k ≤ 240 ∨ 248 ≤ o) ∧ (o + k ≤ 1024 ∨ 1056 ≤ o) →
      WordAt d' (c.R + BitVec.ofNat 64 o) k v)
    (h : Saved c d) : Saved c d' := by
  obtain ⟨hsv, hret⟩ := h
  have hlen : savedRegs.length = 6 := rfl
  exact ⟨fun i hi ↦ fw (hsv i hi) (by omega) (by omega), fw hret (by decide) (by decide)⟩

/-- **The loop head's frame slots move** (`fw`). -/
theorem slots_of_frame {d d' : DataMem}
    (fw : ∀ {o k v : Nat}, WordAt d (c.R + BitVec.ofNat 64 o) k v → o + k ≤ 2448 →
      (o + k ≤ 88 ∨ 96 ≤ o) ∧ (o + k ≤ 128 ∨ 136 ≤ o) ∧ (o + k ≤ 168 ∨ 176 ≤ o) ∧
        (o + k ≤ 240 ∨ 248 ≤ o) ∧ (o + k ≤ 1024 ∨ 1056 ≤ o) →
      WordAt d' (c.R + BitVec.ofNat 64 o) k v)
    {it : BitVec 64} (h : HeadSlots c it d) : HeadSlots c it d' :=
  ⟨fw h.ma (by decide) (by decide), fw h.ra (by decide) (by decide),
    fw h.la (by decide) (by decide), fw h.res (by decide) (by decide),
    fw h.pl (by decide) (by decide), fw h.plan8 (by decide) (by decide),
    fw h.plan16 (by decide) (by decide), fw h.plan40 (by decide) (by decide),
    fw h.plan32 (by decide) (by decide), fw h.links (by decide) (by decide),
    fw h.g (by decide) (by decide), fw h.prog (by decide) (by decide),
    fw h.counts (by decide) (by decide), fw h.rows (by decide) (by decide),
    fw h.inTask (by decide) (by decide), fw h.zero (by decide) (by decide),
    fw h.mask (by decide) (by decide), fw h.anon (by decide) (by decide)⟩

/-- **The merge's setup words move** (the prediction's copies, `nn` and its masks; `fw`). -/
theorem setup_of_frame {d d' : DataMem}
    (fw : ∀ {o k v : Nat}, WordAt d (c.R + BitVec.ofNat 64 o) k v → o + k ≤ 2448 →
      (o + k ≤ 88 ∨ 96 ≤ o) ∧ (o + k ≤ 128 ∨ 136 ≤ o) ∧ (o + k ≤ 168 ∨ 176 ≤ o) ∧
        (o + k ≤ 240 ∨ 248 ≤ o) ∧ (o + k ≤ 1024 ∨ 1056 ≤ o) →
      WordAt d' (c.R + BitVec.ofNat 64 o) k v)
    {p : Prediction Arg}
    (h : let nn := min p.at2.cursors.length p.dcur.length
      nn < 2 ^ 60 ∧ WordAt d (c.R + 224#64) 8 nn ∧ WordAt d (c.R + 312#64) 8 (8 * nn) ∧
      WordAt d (c.R + 952#64) 8 (nn &&& 1152921504606846968) ∧
      WordAt d (c.R + 248#64) 8 ((8 * nn) &&& 9223372036854775744) ∧
      WordAt d (c.R + 896#64) 4 p.at2.fp ∧ WordAt d (c.R + 696#64) 4 p.at2.nextFree ∧
      WordAt d (c.R + 700#64) 4 p.stride ∧ WordAt d (c.R + 692#64) 4 p.dnf) :
    let nn := min p.at2.cursors.length p.dcur.length
    nn < 2 ^ 60 ∧ WordAt d' (c.R + 224#64) 8 nn ∧ WordAt d' (c.R + 312#64) 8 (8 * nn) ∧
      WordAt d' (c.R + 952#64) 8 (nn &&& 1152921504606846968) ∧
      WordAt d' (c.R + 248#64) 8 ((8 * nn) &&& 9223372036854775744) ∧
      WordAt d' (c.R + 896#64) 4 p.at2.fp ∧ WordAt d' (c.R + 696#64) 4 p.at2.nextFree ∧
      WordAt d' (c.R + 700#64) 4 p.stride ∧ WordAt d' (c.R + 692#64) 4 p.dnf := by
  obtain ⟨hnn, h224, h312, h952, h248, h896, h696, h700, h692⟩ := h
  exact ⟨hnn, fw h224 (by decide) (by decide), fw h312 (by decide) (by decide),
    fw h952 (by decide) (by decide), fw h248 (by decide) (by decide),
    fw h896 (by decide) (by decide), fw h696 (by decide) (by decide),
    fw h700 (by decide) (by decide), fw h692 (by decide) (by decide)⟩

/-- **The bounds' words move** (`fw`), memory agreeing on the bounds' block (`hag`). -/
theorem bounds_of_frame {d d' : DataMem}
    (fw : ∀ {o k v : Nat}, WordAt d (c.R + BitVec.ofNat 64 o) k v → o + k ≤ 2448 →
      (o + k ≤ 88 ∨ 96 ≤ o) ∧ (o + k ≤ 128 ∨ 136 ≤ o) ∧ (o + k ≤ 168 ∨ 176 ≤ o) ∧
        (o + k ≤ 240 ∨ 248 ≤ o) ∧ (o + k ≤ 1024 ∨ 1056 ≤ o) →
      WordAt d' (c.R + BitVec.ofNat 64 o) k v)
    {n : Nat} {own : List Region}
    (hag : ∀ bp : BitVec 64, (bp, 8 * (segmentCount n c.threads + 1)) ∈ own →
      ∀ x, InRange bp (8 * (segmentCount n c.threads + 1)) x → d'.get? x = d.get? x)
    (h : ∃ bp : BitVec 64,
      WordAt d (c.R + 112#64) 8 bp.toNat ∧
      WordAt d (c.R + 80#64) 8 (segmentCount n c.threads + 1) ∧
      (∀ i < segmentCount n c.threads + 1, WordAt d (bp + BitVec.ofNat 64 (8 * i)) 8
        ((Pass.bs n c.threads).getD i 0)) ∧
      (bp, 8 * (segmentCount n c.threads + 1)) ∈ own ∧
      WordAt d (c.R + 424#64) 8 (segmentCount n c.threads) ∧
      WordAt d (c.R + 72#64) 8 (segmentCount n c.threads)) :
    ∃ bp : BitVec 64,
      WordAt d' (c.R + 112#64) 8 bp.toNat ∧
      WordAt d' (c.R + 80#64) 8 (segmentCount n c.threads + 1) ∧
      (∀ i < segmentCount n c.threads + 1, WordAt d' (bp + BitVec.ofNat 64 (8 * i)) 8
        ((Pass.bs n c.threads).getD i 0)) ∧
      (bp, 8 * (segmentCount n c.threads + 1)) ∈ own ∧
      WordAt d' (c.R + 424#64) 8 (segmentCount n c.threads) ∧
      WordAt d' (c.R + 72#64) 8 (segmentCount n c.threads) := by
  obtain ⟨bp, h112, h80, hbs, hbo, h424, h72⟩ := h
  exact ⟨bp, fw h112 (by decide) (by decide), fw h80 (by decide) (by decide),
    fun i hi ↦ WordAt.of_agree (hbs i hi) fun k hk ↦ hag bp hbo _ (inRange_off (by omega)),
    hbo, fw h424 (by decide) (by decide), fw h72 (by decide) (by decide)⟩

/-- **`TabOff` where memory agrees** (`d` to `d'`) on the frame's words `24` and `16` and on the
outputs' block, the table's header in the slot (`o + 16 ≤ 584`). -/
theorem TabOff.agree {j o size : Nat} {d d' : DataMem} (h : TabOff c j o size d) (ho : o + 16 ≤ 584)
    (h24 : SegWalk.AgreeAt d d' (c.R + 24#64) 8) (h16 : SegWalk.AgreeAt d d' (c.R + 16#64) 8)
    {ob : BitVec 64} {L : Nat} (hob : WordAt d (c.R + 24#64) 8 ob.toNat) (hj : j < L)
    (hag : ∀ x, InRange ob (outBytes * L) x → d'.get? x = d.get? x) : TabOff c j o size d' := by
  intro ob' L' ctrl mask h24' h16' hc hm hm0
  have h24d : WordAt d (c.R + 24#64) 8 ob'.toNat :=
    WordAt.of_agree h24' fun i hi ↦ (h24 i hi).symm
  have e : ob' = ob := BitVec.eq_of_toNat_eq (h24d.2.symm.trans hob.2)
  subst e
  have hw : ∀ {u v : Nat}, u + 8 ≤ 584 → WordAt d' (slot ob' j + BitVec.ofNat 64 u) 8 v →
      WordAt d (slot ob' j + BitVec.ofNat 64 u) 8 v := fun hu h ↦ WordAt.of_agree h fun k hk ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact (hag _ (slot_in hj (by unfold outBytes; omega))).symm
  exact h ob' L' ctrl mask h24d (WordAt.of_agree h16' fun i hi ↦ (h16 i hi).symm)
    (hw (by omega) hc) (hw (by omega) hm) hm0

/-- **`StreamsOff` where memory agrees** (`d` to `d'`) on the frame's words `24` and `16` and on
the outputs' block (base `ob` at the frame's word `24`, `L` outputs, `j < L`): the base in `d'`
is `ob`, so output `j`'s streams' `Vec` and its tables' headers (in its slot, `slot_in`) are the
same in `d`. -/
theorem StreamsOff.agree {j : Nat} {d d' : DataMem} (h : StreamsOff c j d)
    (h24 : SegWalk.AgreeAt d d' (c.R + 24#64) 8) (h16 : SegWalk.AgreeAt d d' (c.R + 16#64) 8)
    {ob : BitVec 64} {L : Nat} (hob : WordAt d (c.R + 24#64) 8 ob.toNat) (hj : j < L)
    (hag : ∀ x, InRange ob (outBytes * L) x → d'.get? x = d.get? x) : StreamsOff c j d' := by
  refine ⟨?_, TabOff.agree h.2.1 (by decide) h24 h16 hob hj hag,
    TabOff.agree h.2.2 (by decide) h24 h16 hob hj hag⟩
  intro ob' L' hs len h24' h16' hv
  have h24d : WordAt d (c.R + 24#64) 8 ob'.toNat :=
    WordAt.of_agree h24' fun i hi ↦ (h24 i hi).symm
  have e : ob' = ob := BitVec.eq_of_toNat_eq (h24d.2.symm.trans hob.2)
  subst e
  exact h.1 ob' L' hs len h24d (WordAt.of_agree h16' fun i hi ↦ (h16 i hi).symm)
    (SegWalk.VecHdrAt.agree hv fun k hk ↦
      (hag _ (slot_in hj (show k < outBytes by unfold outBytes; omega))).symm)

/-- The outputs' block is the function's. -/
theorem OutsHeld.out {yp : WalkState GPow} {own : List Region} {ob : BitVec 64} {obl : Nat → List Region}
    {L : Nat} {d : DataMem} (h : OutsHeld c yp own ob obl L d) : [(ob, outBytes * L)] ⊆ own := by
  obtain ⟨hh, buf, hH, rfl, rfl⟩ := h.held
  exact fun b hb ↦ (hH.mem b).mpr (.inl (by rw [List.mem_singleton.mp hb]; simp [Hdrs.all, Hdrs.vecs]))

/-- **`OutsHeld` where memory agrees** (`d` to `d'`) on the g-power table's bytes, the capacity and the
words of `OwnHeld` in the frame, the `Run`'s counts' length and the function's blocks. -/
theorem OutsHeld.agree {yp : WalkState GPow} {own : List Region} {ob : BitVec 64}
    {obl : Nat → List Region} {L : Nat} {d d' : DataMem} (h : OutsHeld c yp own ob obl L d)
    (ht : SegWalk.AgreeAt d d' (c.R + 1744#64) gpowBytes)
    (hc : SegWalk.AgreeAt d d' (c.R + 192#64) 8)
    (hf : ∀ r ∈ heldW, SegWalk.AgreeAt d d' (c.R + BitVec.ofNat 64 r.1) r.2)
    (hr : SegWalk.AgreeAt d d' (c.ra + 40#64) 8)
    (ho : ∀ l : List Region, l ⊆ own → ∀ x, InRegions l x → d'.get? x = d.get? x) :
    OutsHeld c yp own ob obl L d' := by
  obtain ⟨hg, hgA, hgs, hgo⟩ := h.table
  refine ⟨h.sub, h.fresh, h.apart, h.kitOff, ⟨hg, hgA.of_agree fun q hq ↦ ?_, hgs, hgo⟩,
    h.cap.of_agree hc, h.held.imp fun _ ⟨buf, hH, e⟩ ↦
      ⟨buf, hH.agree hf hr (ho _ hH.table_sub), e⟩, ?_⟩
  swap
  · obtain ⟨m, h1, h2⟩ := h.counts
    refine ⟨m, h1.of_agree hr, fun i hi ↦ (h2 i hi).of_agree fun k hk ↦
      ho _ (OutsHeld.out h) _ ⟨_, List.mem_singleton_self _, ?_⟩⟩
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact slot_in hi (show 40 + k < 584 by omega)
  rcases hq with hq | hq
  · obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hq
    exact ht i hi
  · exact ho _ hgs q hq

/-- **`OutsRan` where memory agrees**, as `OutsHeld.agree`: the rows are in the outputs' block and their blocks. -/
theorem OutsRan.agree {yp : WalkState GPow} {p : Prediction Arg} {n : Nat} {own : List Region} {ob : BitVec 64}
    {obl : Nat → List Region} {L : Nat} {d d' : DataMem} (h : OutsRan c yp p n own ob obl L d)
    (ht : SegWalk.AgreeAt d d' (c.R + 1744#64) gpowBytes)
    (hc : SegWalk.AgreeAt d d' (c.R + 192#64) 8)
    (hf : ∀ r ∈ heldW, SegWalk.AgreeAt d d' (c.R + BitVec.ofNat 64 r.1) r.2)
    (hr : SegWalk.AgreeAt d d' (c.ra + 40#64) 8)
    (ho : ∀ l : List Region, l ⊆ own → ∀ x, InRegions l x → d'.get? x = d.get? x) :
    OutsRan c yp p n own ob obl L d' :=
  ⟨OutsHeld.agree h.toOutsHeld ht hc hf hr ho, fun i hi ↦ (h.rows i hi).keep fun q hq ↦ hq.elim
    (fun hq ↦ ho _ (OutsHeld.out h.toOutsHeld) q ⟨_, List.mem_singleton_self _, slot_sub hi hq⟩)
    fun hq ↦ ho _ (h.sub i hi) q hq⟩

/-- **`OutsPin` where memory agrees**, as `OutsRan.agree`; `hl`: the links' table, where empty, is the one of before. -/
theorem OutsPin.agree [ObPin] {yp : WalkState GPow} {p : Prediction Arg} {n : Nat} {own : List Region} {ob : BitVec 64}
    {obl : Nat → List Region} {L : Nat} {d d' : DataMem} (h : OutsPin c yp p n own ob obl L d)
    (ht : SegWalk.AgreeAt d d' (c.R + 1744#64) gpowBytes)
    (hc : SegWalk.AgreeAt d d' (c.R + 192#64) 8)
    (hf : ∀ r ∈ heldW, SegWalk.AgreeAt d d' (c.R + BitVec.ofNat 64 r.1) r.2)
    (hr : SegWalk.AgreeAt d d' (c.ra + 40#64) 8)
    (ho : ∀ l : List Region, l ⊆ own → ∀ x, InRegions l x → d'.get? x = d.get? x)
    (hl : WalkMem.LinksKept c.ma d d') :
    OutsPin c yp p n own ob obl L d' :=
  ⟨OutsRan.agree h.toOutsRan ht hc hf hr ho, h.pin, fun hk ↦ (h.links hk).kept hl⟩

/-- **`HeadA` (`cAllocA`, 2259)**: `MergeHead`'s facts but its pc, the frame's word `240` at
`j + 1`, the runtime at `σ`, memory `d`; `Sofar` with `end`'s block `xb` beside the function's
blocks; the frame's saved words; the prediction's blocks not the outputs' (`MergeHead.pred`'s,
from parts (d) and (e)). -/
structure HeadA [ObPin] (c : Ctx) (s t yp : WalkState GPow) (p : Prediction Arg) (n j : Nat)
    (es' : List ProverAsm.Model.Trace.Emit) (bl own xb : List Region) (σ : RtState)
    (tb : Option GPowHdr) (d : DataMem) : Prop where
  sofar : Sofar c σ (xb ++ (bl ++ own)) tb d
  saved : Saved c d
  pass : ∃ v, Pass c s t p n v ∧ yp = (execDriver c.plan).prepare v (reach p n)
  passE : PassE c p n yp es'
  site : SiteIn c σ tb (xb ++ (bl ++ own)) d
  slots : ∃ it, HeadSlots c it d
  env : RunEnv c σ tb d ∧ ArgsEnv c σ d
  fit : StartsFit p (Pass.bs n c.threads) ∧ ArgsFit p (Pass.bs n c.threads)
  pred : ∃ hc hd ha, PredAt d (c.R + 328#64) hc hd p ∧ ArgsAt d (c.R + 384#64) ha p.args ∧
    hc.block 8 ⊆ own ∧ hd.block 8 ⊆ own ∧ ha.block 48 ⊆ own ∧
    WordAt d (c.R + 480#64) 8 hc.ptr.toNat ∧ WordAt d (c.R + 256#64) 8 hd.ptr.toNat ∧
    ∀ (ob : BitVec 64) (L : Nat), WordAt d (c.R + 24#64) 8 ob.toNat →
      WordAt d (c.R + 16#64) 8 L → ∀ x ∈ hc.block 8 ++ hd.block 8, x ≠ (ob, outBytes * L)
  setup : let nn := min p.at2.cursors.length p.dcur.length
    nn < 2 ^ 60 ∧ WordAt d (c.R + 224#64) 8 nn ∧ WordAt d (c.R + 312#64) 8 (8 * nn) ∧
    WordAt d (c.R + 952#64) 8 (nn &&& 1152921504606846968) ∧
    WordAt d (c.R + 248#64) 8 ((8 * nn) &&& 9223372036854775744) ∧
    WordAt d (c.R + 896#64) 4 p.at2.fp ∧ WordAt d (c.R + 696#64) 4 p.at2.nextFree ∧
    WordAt d (c.R + 700#64) 4 p.stride ∧ WordAt d (c.R + 692#64) 4 p.dnf
  bounds : ∃ bp : BitVec 64,
    WordAt d (c.R + 112#64) 8 bp.toNat ∧
    WordAt d (c.R + 80#64) 8 (segmentCount n c.threads + 1) ∧
    (∀ i < segmentCount n c.threads + 1, WordAt d (bp + BitVec.ofNat 64 (8 * i)) 8
      ((Pass.bs n c.threads).getD i 0)) ∧
    (bp, 8 * (segmentCount n c.threads + 1)) ∈ own ∧
    WordAt d (c.R + 424#64) 8 (segmentCount n c.threads) ∧
    WordAt d (c.R + 72#64) 8 (segmentCount n c.threads)
  model : ∃ (s' : WalkState GPow) (gs : List SegOut) (w : WalkState GPow) (ob : BitVec 64)
      (obl : Nat → List Region),
    RunSegs (segMachine c.plan) p (Pass.bs n c.threads) 0 yp (some (s', gs)) ∧
    gs.length = segmentCount n c.threads ∧ j < gs.length ∧
    mergeAll (segMachine c.plan) p (Pass.bs n c.threads) ((Pass.bs n c.threads).length - 1) 0 s'
      (gs.take j) = some w ∧
    Fits w.1 w.2.1 (gs.drop j) ∧
    ObjsHeld c σ tb d w (c.es0 ++ es') bl ∧
    (∀ i (g : SegOut), gs[i]? = some g →
      let g' : SegOut := if i < j then (g.1, mergedSeg ((mergeMems c.plan p (Pass.bs n c.threads)
        ((Pass.bs n c.threads).length - 1) 0 s' gs).getD i s'.1) g
        (Nat.beq (i + 1) gs.length), g.2.2) else g
      (∃ x : OutHdrs, OutAt d (slot ob i) x g' ∧ x.seg.seedCtrl.toNat % 16 = 0 ∧
        x.seg.overCtrl.toNat % 16 = 0 ∧ (j ≤ i → x.seg.linkCtrl.toNat % 16 = 0)) ∧
      c.KS.Heap d (slot ob i) (slot ob i + 288#64) (slot ob i + 560#64) g'.1 g'.2.1 g'.2.2
        (obl i) ∧
      ∃ fx fp ctrl tt cp nch addr, SegFixupsAt d (slot ob i) g'.2.1 fp ctrl tt cp nch addr fx ∧
        ∀ q, SegFixupsReads (slot ob i) fp ctrl g'.2.1.fixups.size tt.mask cp nch q →
          InRange (slot ob i) outBytes q ∨ InRegions (obl i) q) ∧
    (ob, outBytes * gs.length) ∈ own ∧ OutsPin c yp p n own ob obl gs.length d ∧
    WordAt d (c.R + 24#64) 8 ob.toNat ∧
    WordAt d (c.R + 104#64) 8 (ob + BitVec.ofNat 64 (outBytes * gs.length)).toNat ∧
    WordAt d (c.R + 16#64) 8 gs.length ∧
    WordAt d (c.R + 240#64) 8 (j + 1) ∧
    WordAt d (c.R + 176#64) 8 (slot ob j).toNat
  ownLive : ∀ b ∈ own ++ xb, b ∈ σ.live ∧ 0 < b.2
  disj : Disjoint (bl ++ own ++ xb)
  objs : Disjoint ([(c.R - 8#64, 2456), (c.res, walkResBytes), (c.ma, memBytes), (c.ra, runBytes),
      (c.la, 24)] ++ bl ++ own ++ xb) ∧ Mapped d (c.R - 8#64) 2456 ∧
    Mapped d c.ma memBytes ∧ Mapped d c.ra runBytes
  /-- Output `j`'s streams' block is not the outputs' block (`MergeHead.strOff`). -/
  strOff : StreamsOff c j d

/-- **A byte none of the callees' environment (`RunFoot`), `Prediction::args`' (`ArgsFoot`) and
the workers' kit read.** `end`'s block is such: before `__rust_alloc` its bytes were the runtime's
or unmapped, and what those read is safe (`HeadA.of_head`). -/
@[expose] def XbOff (c : Ctx) (tb : Option GPowHdr) (q : BitVec 64) : Prop :=
  ¬ RunFoot c tb q ∧ ¬ ArgsFoot q ∧ ¬ InRegions c.KS.ro q ∧ ¬ c.KS.reads q

/-- **`HeadA` from `MergeHead` across a step** (memory `st`'s to `m2`'s, runtime `σ` to `σ'`):
the head's leaf (memory `m1`'s: changed only in `limH` of the template's environment `E`, region
`0` the frame; `j + 1` at `240`, `h240`), then a step that keeps the frame (`hfr12`); `Sofar` at
`m2` with `end`'s block `xb` (`hsoX`), its blocks live, disjoint and new (their bytes were the
runtime's or unmapped, `hxbA`). The frame's words off `limH` by `FrameKeep`; the bytes of the
function's own blocks, the outputs' and the kit's data by `Safe`. -/
theorem HeadA.of_step [ObPin] (hL : Layout c) {s t yp : WalkState GPow} {p : Prediction Arg} {n j : Nat}
    {es' : List ProverAsm.Model.Trace.Emit} {bl own : List Region} {σ : RtState}
    {tb : Option GPowHdr} {st : MachineState} (hM : MergeHead c s t yp p n j es' bl own σ tb st)
    {E : Env} (h0 : E.regions[0]? = some (c.R - 8#64, 2456)) {m1 m2 : MachineData}
    (hsoL : SameOutside st.data.dmem m1.dmem (InLim E limH))
    (h240 : WordAt m1.dmem (c.R + 240#64) 8 (j + 1)) {σ' : RtState}
    (hS : Step c σ st.data.dmem σ' m2.dmem)
    (hfr12 : ∀ x, InRange (c.R - 8#64) 2456 x → m2.dmem.get? x = m1.dmem.get? x)
    {xb : List Region} (hsoX : Sofar c σ' (xb ++ (bl ++ own)) tb m2.dmem)
    (hxb : ∀ b ∈ xb, b ∈ σ'.live ∧ 0 < b.2) (hxbD : Disjoint xb)
    (hxbA : ∀ b ∈ xb, 0 < b.2 ∧ ∀ x, InRange b.1 b.2 x → σ.own x ∨ (st.data.dmem.get? x).isNone) :
    HeadA c s t yp p n j es' bl own xb σ' tb m2.dmem := by
  set d := st.data.dmem
  have hso := hM.base.sofar
  have hfr : FrameKeep c d m2.dmem := frameKeep_head hso h0 hsoL hfr12
  have fw : ∀ {o k v : Nat}, WordAt d (c.R + BitVec.ofNat 64 o) k v → o + k ≤ 2448 →
      (o + k ≤ 128 ∨ 136 ≤ o) ∧ (o + k ≤ 168 ∨ 176 ≤ o) ∧ (o + k ≤ 240 ∨ 248 ≤ o) →
      WordAt m2.dmem (c.R + BitVec.ofNat 64 o) k v := fun hw hon hav ↦
    frame_word hfr hw hon fun i hi ↦ by unfold AvH; omega
  have fa : ∀ {o k : Nat}, o + k ≤ 2448 →
      (o + k ≤ 128 ∨ 136 ≤ o) ∧ (o + k ≤ 168 ∨ 176 ≤ o) ∧ (o + k ≤ 240 ∨ 248 ≤ o) →
      SegWalk.AgreeAt d m2.dmem (c.R + BitVec.ofNat 64 o) k := fun hon hav ↦
    frame_agree hfr hon fun i hi ↦ by unfold AvH; omega
  have hlive : ∀ x ∈ own, x ∈ σ.live := fun x hx ↦ (hM.ownLive x hx).1
  have inOwn : ∀ L : List Region, L ⊆ own → ∀ x, InRegions L x → m2.dmem.get? x = d.get? x :=
    fun L hL x ⟨r, hr, hin⟩ ↦ hS.safe x (hso.live_safe (hlive r (hL hr)) hin)
  have hbl : ∀ r ∈ bl, r ∈ σ.live := fun r hr ↦ hso.live_of_lv (List.mem_append_left _ hr)
  -- the frame's, the objects' and the function's blocks' bytes: good, none empty
  have goodL : ∀ r ∈ [(c.R - 8#64, 2456), (c.res, walkResBytes), (c.ma, memBytes),
      (c.ra, runBytes), (c.la, 24)] ++ bl ++ own,
      0 < r.2 ∧ ∀ x, InRange r.1 r.2 x → Good σ d x := by
    have hobj : ∀ r ∈ objRegions c, ∀ x, InRange r.1 r.2 x → Good σ d x := fun r hr x hx ↦ by
      have hw := hso.wOk x (.inr ⟨r, List.mem_append_left _ hr, hx⟩)
      exact ⟨hw.1, hw.2.2.2.2⟩
    have hlv : ∀ r ∈ bl ++ own, 0 < r.2 ∧ ∀ x, InRange r.1 r.2 x → Good σ d x := fun r hr ↦
      ⟨(hso.apart.2.2 r (hso.live_of_lv hr)).2.2.2.2.1,
        fun x hx ↦ live_good hso.apart (hso.live_of_lv hr) hx⟩
    intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · rcases List.mem_append.mp hr with hr | hr
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl
        · exact ⟨Nat.succ_pos _, fun x hx ↦ hso.stack_good (hso.frame_stack hx)⟩
        · exact ⟨Nat.succ_pos _, hobj _ (by simp [objRegions])⟩
        · exact ⟨Nat.succ_pos _, hobj _ (by simp [objRegions])⟩
        · exact ⟨Nat.succ_pos _, hobj _ (by simp [objRegions])⟩
        · exact ⟨Nat.succ_pos _, hobj _ (by simp [objRegions])⟩
      · exact hlv r (List.mem_append_left _ hr)
    · exact hlv r (List.mem_append_right _ hr)
  -- the facts but `Sofar` and `end`'s block
  have hcore : ∀ xb, Sofar c σ' (xb ++ (bl ++ own)) tb m2.dmem →
      (∀ b ∈ xb, b ∈ σ'.live ∧ 0 < b.2) → Disjoint xb →
      (∀ b ∈ xb, 0 < b.2 ∧ ∀ x, InRange b.1 b.2 x → σ.own x ∨ (d.get? x).isNone) →
      HeadA c s t yp p n j es' bl own xb σ' tb m2.dmem := by
    intro xb hsoX hxb hxbD hxbA
    have apN : ∀ r ∈ [(c.R - 8#64, 2456), (c.res, walkResBytes), (c.ma, memBytes),
        (c.ra, runBytes), (c.la, 24)] ++ bl ++ own, ∀ b ∈ xb, Apart r.1 r.2 b.1 b.2 :=
      fun r hr b hb ↦ apart_of_inRange (goodL r hr).1 (hxbA b hb).1 fun x h1 h2 ↦ by
        have hg := (goodL r hr).2 x h1
        rcases (hxbA b hb).2 x h2 with ho | hn
        · exact hg.1 ho
        · exact isSome_isNone hg.2 hn
    have hsubL : ∀ r ∈ bl ++ own, r ∈ [(c.R - 8#64, 2456), (c.res, walkResBytes),
        (c.ma, memBytes), (c.ra, runBytes), (c.la, 24)] ++ bl ++ own := fun r hr ↦ by
      rcases List.mem_append.mp hr with h | h <;> simp [h]
    refine ⟨hsoX, ?_, hM.pass, hM.passE,
      hM.site.step hL hso hS hsoX (fun b hb ↦ (List.mem_append.mp hb).elim (fun h ↦ .inr (hxbA b h).2) .inl)
        (fa (o := 64) (k := 8) (by omega) (by omega)), ?_, ⟨hM.env.1.step hL hso hS, hM.env.2.step hS⟩, hM.fit,
      ?_, ?_, ?_, ?_, fun b hb ↦ ?_,
      LoopEntry.disjoint_append_iff.mpr ⟨hM.disj, hxbD, fun r hr ↦ apN r (hsubL r hr)⟩, ?_, ?_⟩
    · -- the saved words
      exact saved_of_frame (fun hw hon hav ↦ fw hw hon ⟨hav.2.1, hav.2.2.1, hav.2.2.2.1⟩) hM.base.saved
    · -- the slots
      obtain ⟨it, h⟩ := hM.slots
      exact ⟨it, slots_of_frame (fun hw hon hav ↦ fw hw hon ⟨hav.2.1, hav.2.2.1, hav.2.2.2.1⟩) h⟩
    · -- the prediction
      obtain ⟨hc, hd, ha, hP, hA, hcs, hds, has, h480, h256, hpo⟩ := hM.pred
      refine ⟨hc, hd, ha, hP.agree (fa (by omega) (by omega)) (fun i hi k hk ↦ ?_)
        (fun i hi k hk ↦ ?_), hA.agree (fa (by omega) (by omega)) (fun i hi k hk ↦ ?_), hcs,
        hds, has, fw h480 (by omega) (by omega), fw h256 (by omega) (by omega),
        fun ob L h24 h16 ↦ hpo ob L
          (WordAt.of_agree h24 fun i hi ↦ (fa (o := 24) (k := 8) (by omega) (by omega) i hi).symm)
          (WordAt.of_agree h16 fun i hi ↦ (fa (o := 16) (k := 8) (by omega) (by omega) i hi).symm)⟩
      · exact inOwn _ hcs _ (vec_elem_in hP.cursors hi hk)
      · exact inOwn _ hds _ (vec_elem_in hP.dcurs hi hk)
      · exact inOwn _ has _ (vec_elem_in hA.hdr hi hk)
    · -- the setup's words
      exact setup_of_frame (fun hw hon hav ↦ fw hw hon ⟨hav.2.1, hav.2.2.1, hav.2.2.2.1⟩) hM.setup
    · -- the bounds
      exact bounds_of_frame (fun hw hon hav ↦ fw hw hon ⟨hav.2.1, hav.2.2.1, hav.2.2.2.1⟩)
        (fun _ hbo x hx ↦ hS.safe x (hso.live_safe (hlive _ hbo) hx)) hM.bounds
    · -- the model
      obtain ⟨s', gs, w, ob, obl, hrs, hlen, hj, hmg, hfits, hobj, hoth, hob, hobl, h24, h104,
        h16, -, h176⟩ := hM.model
      have hagO : ∀ i < gs.length, ∀ x, InRange ob (outBytes * gs.length) x ∨
          InRegions (obl i) x ∨ InRegions c.KS.ro x ∨ c.KS.reads x →
          m2.dmem.get? x = d.get? x := fun i hi x hx ↦ by
        rcases hx with hx | hx | hx | hx
        · exact hS.safe x (hso.live_safe (hlive _ hob) hx)
        · exact inOwn _ (hobl.sub i hi) x hx
        · exact hS.safe x (hM.env.1.kit_safe (.inl hx))
        · exact hS.safe x (hM.env.1.kit_safe (.inr hx))
      refine ⟨s', gs, w, ob, obl, hrs, hlen, hj, hmg, hfits,
        hobj.step hL hso hM.env.1 hbl hS, fun i g hg ↦ ?_, hob,
        OutsPin.agree hobl (fa (by decide) (by decide)) (fa (by decide) (by decide))
          (fun r hr ↦ fa (heldW_le r hr) ((by decide : ∀ r ∈ heldW, (r.1 + r.2 ≤ 128 ∨ 136 ≤ r.1) ∧
            (r.1 + r.2 ≤ 168 ∨ 176 ≤ r.1) ∧ (r.1 + r.2 ≤ 240 ∨ 248 ≤ r.1)) r hr))
          (fun i hi ↦ hS.safe _ (hso.obj_safe hL (r := (c.ra, runBytes))
            (by simp [objRegions]) (countsLen_in hi))) inOwn
          (linksKept_of fun i hi ↦ hS.safe _ (hso.obj_safe hL (r := (c.ma, memBytes)) (by simp [objRegions]) (linksW_in hi))),
        fw h24 (by omega) (by omega),
        fw h104 (by omega) (by omega), fw h16 (by omega) (by omega), ?_,
        fw h176 (by omega) (by omega)⟩
      · have hi : i < gs.length := by
          by_contra hn
          rw [List.getElem?_eq_none (by omega)] at hg
          cases hg
        have ho := hoth i g hg
        dsimp only at ho ⊢
        obtain ⟨⟨x, hO, hx⟩, hH, fx, fp, ctrl, tt, cp, nch, addr, hF, hin⟩ := ho
        exact ⟨⟨x, outAt_keep hi hH hO (hagO i hi), hx⟩, heap_keep hi hH (hagO i hi), fx, fp,
          ctrl, tt, cp, nch, addr,
          fixups_keep hi hF hin fun x hx ↦ hagO i hi x
            (hx.imp_right .inl), hin⟩
      · -- `240`: the leaf's `j + 1`, kept by the call
        exact WordAt.of_agree h240 fun i hi ↦ hfr12 _ (hso.frame_hi (by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add]
          exact inRange_off0 (by omega)))
    · -- the function's blocks and `end`'s
      rcases List.mem_append.mp hb with hb | hb
      · exact ⟨hS.live b (hlive b hb), (hM.ownLive b hb).2⟩
      · exact hxb b hb
    · obtain ⟨hdj, hm1, hm2, hm3⟩ := hM.objs
      exact ⟨LoopEntry.disjoint_append_iff.mpr ⟨hdj, hxbD, apN⟩, fun i hi ↦ hS.kept _ (fun ho ↦ hM.base.sofar.out_of_own ho
        ⟨(c.R - 8#64, 2456), by simp [wrs], inRange_off0 hi⟩) (hm1 i hi),
        fun i hi ↦ hS.kept _ (fun ho ↦ hM.base.sofar.out_of_own ho
        ⟨(c.ma, memBytes), by simp [wrs, memBytes], inRange_off0 hi⟩) (hm2 i hi), fun i hi ↦ hS.kept _ (fun ho ↦ hM.base.sofar.out_of_own ho
        ⟨(c.ra, runBytes), by simp [wrs, runBytes], inRange_off0 hi⟩) (hm3 i hi)⟩
    · -- output `j`'s streams' block: the frame's words `24`, `16` and the outputs' block kept
      obtain ⟨_, _, _, _, _, -, -, hj, -, -, -, -, hob, -, h24, -, -, -, -⟩ := hM.model
      exact StreamsOff.agree hM.strOff (fa (o := 24) (k := 8) (by omega) (by omega))
        (fa (o := 16) (k := 8) (by omega) (by omega)) h24 hj
        fun x hx ↦ hS.safe x (hso.live_safe (hlive _ hob) hx)
  exact hcore xb hsoX hxb hxbD hxbA

/-- **`HeadA` from `MergeHead`** (memory `st`'s), the head's leaf (memory `m1`'s: kept, changed
only in `limH` of the template's environment `E`, region `0` the frame; `j + 1` at `240`,
`h240`) and `__rust_alloc(8 nn, 8)` from RSP `R - 8` (`hal`): `end`'s block `xb` the result's
`8 nn` bytes, none if it is `0`, apart from the frame, the objects and the function's blocks (its
bytes were the runtime's or unmapped), none of its bytes read by the environments or the kit
(`XbOff`). The leaf and the call are steps (`Step.leaf`, `Step.alloc`, composed by `Step.trans`;
`HeadA.of_step`). The workers' lines stay off the blocks (`LinesOffLv.of_handed`, the lines live:
`hlive`). -/
theorem HeadA.of_head [ObPin] (hL : Layout c) {s t yp : WalkState GPow} {p : Prediction Arg} {n j : Nat}
    {es' : List ProverAsm.Model.Trace.Emit} {bl own : List Region} {σ : RtState}
    {tb : Option GPowHdr} {st : MachineState} (hM : MergeHead c s t yp p n j es' bl own σ tb st)
    {E : Env} (h0 : E.regions[0]? = some (c.R - 8#64, 2456)) {m1 m2 : MachineData}
    (hk1 : Kept st.data.dmem m1.dmem) (hsoL : SameOutside st.data.dmem m1.dmem (InLim E limH))
    (h240 : WordAt m1.dmem (c.R + 240#64) 8 (j + 1)) (hrsp : rspOf m1 = c.R - 8#64)
    {σ' : RtState} {q : BitVec 64} {al : BitVec 64 → Prop}
    (hal : Allocated c.rt (c.S + WalkMem.walkFrame) σ σ' m1 m2 q
      (8 * min p.at2.cursors.length p.dcur.length) al)
    {lines : Nat → BitVec 64 × Nat} (hlo : LinesOffLv c.threads lines (bl ++ own))
    (hlines : ∀ i < c.threads, 0 < (lines i).2 → lineBlock (lines i) ∈ σ.live) :
    ∃ xb, (q = 0 ∧ xb = [] ∨ q ≠ 0 ∧ xb = [(q, 8 * min p.at2.cursors.length p.dcur.length)]) ∧
      HeadA c s t yp p n j es' bl own xb σ' tb m2.dmem ∧
      LinesOffLv c.threads lines (xb ++ (bl ++ own)) ∧
      (∀ b ∈ xb, ∀ x, InRange b.1 b.2 x → XbOff c tb x) := by
  set d := st.data.dmem
  have hso := hM.base.sofar
  have hW : ∀ x, InLim E limH x → scratch c.m0 (c.S + segRunFrame) x := fun x hx ↦
    frameLim_scratch hso h0 (by decide) hx
  have hS1 : Step c σ d σ m1.dmem :=
    Step.leaf hk1 hsoL fun x hx ↦ scratchRet_of_scratch (hW x hx)
  have hso1 : Sofar c σ (bl ++ own) tb m1.dmem := hso.write (fun x hx ↦ .inl (hW x hx)) hsoL hk1
  have henv1 := hM.env.1.step hL hso hS1
  have hS : Step c σ d σ' m2.dmem := Step.trans hS1 (Step.alloc hrsp hal)
  have hfr12 : ∀ x, InRange (c.R - 8#64) 2456 x → m2.dmem.get? x = m1.dmem.get? x :=
    fun x hx ↦ alloc_frame hL hso1 hrsp hal.1 hx
  have hcore : ∀ xb, Sofar c σ' (xb ++ (bl ++ own)) tb m2.dmem →
      (∀ b ∈ xb, b ∈ σ'.live ∧ 0 < b.2) → Disjoint xb →
      (∀ b ∈ xb, 0 < b.2 ∧ ∀ x, InRange b.1 b.2 x → σ.own x ∨ (d.get? x).isNone) →
      HeadA c s t yp p n j es' bl own xb σ' tb m2.dmem :=
    fun _ hsoX hxb hxbD hxbA ↦ HeadA.of_step hL hM h0 hsoL h240 hS hfr12 hsoX hxb hxbD hxbA
  rcases hso1.alloc hrsp henv1.table.1 hal with ⟨hq, hs2⟩ | ⟨hq, hs2⟩
  · exact ⟨[], .inl ⟨hq, rfl⟩,
      hcore [] hs2 (fun b hb ↦ absurd hb List.not_mem_nil)
        ⟨fun r hr ↦ absurd hr List.not_mem_nil, List.Pairwise.nil⟩
        (fun b hb ↦ absurd hb List.not_mem_nil), hlo, fun b hb ↦ absurd hb List.not_mem_nil⟩
  · obtain ⟨hpost, hcase, -⟩ := hal
    rcases hcase with ⟨hq0, -⟩ | ⟨-, hH, -, hl⟩
    · exact absurd hq0 hq
    · have hmem : (q, 8 * min p.at2.cursors.length p.dcur.length) ∈ σ'.live := by
        rw [hl]; exact List.mem_cons_self
      have hnx : (q, 8 * min p.at2.cursors.length p.dcur.length) ∉ σ.live := by
        have hnd := nodup_live hpost.2.2.1
        rw [hl] at hnd
        exact (List.nodup_cons.mp hnd).1
      have hfr' := hS.fresh _ hmem hnx
      refine ⟨_, .inr ⟨hq, rfl⟩,
        hcore _ hs2 (fun b hb ↦ ?_) ⟨fun r hr ↦ ?_, List.pairwise_singleton _ _⟩ (fun b hb ↦ ?_),
        LinesOffLv.of_handed (S := c.S + WalkMem.walkFrame) (σ' := σ') (m' := m2)
          (G := fun _ ↦ False) hlo hso1.apart hlines (fun _ h ↦ False.elim h) fun b hb ↦ ?_,
        fun b hb x hx ↦ ?_⟩
      · rw [List.mem_singleton] at hb
        subst hb
        exact ⟨hmem, hfr'.1⟩
      · rw [List.mem_singleton] at hr
        subst hr
        exact (hpost.2.2.1.2.2 _ hmem).2.1
      · rw [List.mem_singleton] at hb
        subst hb
        exact hfr'
      · rw [List.mem_singleton] at hb
        subst hb
        exact hH
      · -- `end`'s bytes were the runtime's or unmapped: none is safe, so none is read
        rw [List.mem_singleton] at hb
        subst hb
        have bad : Safe c σ d x → False := fun hs ↦
          (hfr'.2 x hx).elim hs.1.1 fun hn ↦ isSome_isNone hs.1.2 hn
        exact ⟨fun h ↦ bad (RunFoot.safe hL hso hM.env.1 h), fun h ↦ bad (ArgsFoot.safe hM.env.2 h),
          fun h ↦ bad (hM.env.1.kit_safe (.inl h)), fun h ↦ bad (hM.env.1.kit_safe (.inr h))⟩

omit [Host] in
/-- A word of `8` bytes a symbolic load reads. -/
theorem wordAt_of_loadInt {d : DataMem} {a x : BitVec 64}
    (h : Mem.loadInt d a 8 = some (x.toNat : Int)) : WordAt d a 8 x.toNat := by
  have hb := bytesAt_of_loadInt h
  refine wordAt_of_digits x.isLt fun i hi ↦ ?_
  have := hb i (by simpa using hi)
  rw [this, List.getElem_map, List.getElem_range, NativeRustcX64.Sym.byteOf, Nat.pow_mul]

/-- **A leaf's `j + 1` at the frame's word `240`** (a leaf of `wHead` whose load there is `j1`'s
bytes: `wHead_load248`, `wHead_load248_0`), from `j` there at `cHead`, `j + 1` below `2 ^ 64`. -/
theorem head_240 {g : Nat → BitVec 64} {P : (Nat → BitVec 64) → MachineData → Prop}
    {st : MachineState} (hA : At2 c.k c.m0 Serial.frameSize (Out c) NoH cHead P g st c.rel) {j : Nat}
    (h240 : WordAt st.data.dmem (c.R + 240#64) 8 j) (hj : j + 1 < 2 ^ 64)
    (h0 : (cHead.envAt c.k g st.data).regions[0]? = some (c.R - 8#64, 2456)) {S : SState}
    {st1 : MachineState} (hm : Match (cHead.envAt c.k g st.data) S st1.data)
    (hl248 : loadSym S.mem 0 248 8 = mkBytes j1 0 8) :
    WordAt st1.data.dmem (c.R + 240#64) 8 (j + 1) := by
  have hb0 : (cHead.envAt c.k g st.data).base 0 = c.R - 8#64 := (sc_at hA rfl).2
  obtain ⟨hl, -⟩ := hm.loadSym_ro hA.wf h0 (o := 248) (n := 8) (by omega) (by omega)
  rw [hl248, eval_mkBytes] at hl
  have hv : Sym.bytesOf (j1.eval (cHead.envAt c.k g st.data)) 0 8 = BitVec.ofNat 64 (j + 1) := by
    unfold Sym.bytesOf
    show BitVec.ofNat 64 ((BinOp.apply .add .W64 ((cHead.envAt c.k g st.data).load 0 (240 + 8) 8)
      (BitVec.ofNat 64 1)).toNat / 2 ^ (8 * 0) % 2 ^ (8 * 8)) = _
    rw [frame_load hb0 h240, add_ofNat_apply, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hj,
      Nat.mul_zero, Nat.pow_zero, Nat.div_one, Nat.mod_eq_of_lt (show j + 1 < 2 ^ (8 * 8) from hj)]
  rw [hv] at hl
  have hw := wordAt_of_loadInt hl
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hj] at hw
  rw [← frame_add c 240]
  exact hw

/-- **`HeadA` at `wHead`'s leaf with no block** (`nn = 0`, no call): the leaf is a step
(`Step.leaf`, memory changed only in `limH`, the call's stack), `Sofar` by `Sofar.write`; `end`'s
block none (`HeadA.of_step`). -/
theorem HeadA.of_leaf [ObPin] (hL : Layout c) {s t yp : WalkState GPow} {p : Prediction Arg} {n j : Nat}
    {es' : List ProverAsm.Model.Trace.Emit} {bl own : List Region} {σ : RtState}
    {tb : Option GPowHdr} {st : MachineState} (hM : MergeHead c s t yp p n j es' bl own σ tb st)
    {E : Env} (h0 : E.regions[0]? = some (c.R - 8#64, 2456)) {m1 : MachineData}
    (hk1 : Kept st.data.dmem m1.dmem) (hsoL : SameOutside st.data.dmem m1.dmem (InLim E limH))
    (h240 : WordAt m1.dmem (c.R + 240#64) 8 (j + 1)) :
    HeadA c s t yp p n j es' bl own [] σ tb m1.dmem := by
  have hso := hM.base.sofar
  have hW : ∀ x, InLim E limH x → scratch c.m0 (c.S + segRunFrame) x := fun x hx ↦
    frameLim_scratch hso h0 (by decide) hx
  exact HeadA.of_step hL hM h0 hsoL h240
    (Step.leaf hk1 hsoL fun x hx ↦ scratchRet_of_scratch (hW x hx)) (fun _ _ ↦ rfl)
    (hso.write (fun x hx ↦ .inl (hW x hx)) hsoL hk1) (fun b hb ↦ absurd hb List.not_mem_nil)
    ⟨fun r hr ↦ absurd hr List.not_mem_nil, List.Pairwise.nil⟩
    (fun b hb ↦ absurd hb List.not_mem_nil)

/-- **`b = bounds[j + 1]`** at `cHead` (`headP`): the load of the bounds' window (region `14`, at
`bp + 8 (j + 1)`, `j < L`). -/
theorem head_b [ObPin] {s t yp : WalkState GPow} {p : Prediction Arg} {n j : Nat}
    {es' : List ProverAsm.Model.Trace.Emit} {bl own : List Region} {σ : RtState}
    {tb : Option GPowHdr} {st : MachineState} (hM : MergeHead c s t yp p n j es' bl own σ tb st)
    {g : Nat → BitVec 64} (hA : At2 c.k c.m0 Serial.frameSize (Out c) NoH cHead (headP c j) g st c.rel) :
    (cHead.envAt c.k g st.data).load 14 0 8 =
      BitVec.ofNat 64 ((Pass.bs n c.threads).getD (j + 1) 0) := by
  obtain ⟨⟨it, hg⟩, -, bp, h112, hg46⟩ := hA.p
  have hRH : cHead.regions g = Top.baseRegions c ++ [(g 45, 584), (g 46, 8)] :=
    hg.regions 2241 [] mw [outR, (46, 8)] [outAl, (boundAddr, 14, 0)] [14] [] [] 2259 [] [] []
  obtain ⟨L, -, h424, hjL, -⟩ := mergeHead_words hM
  have hb14 : (cHead.envAt c.k g st.data).base 14 = g 46 :=
    Env.base_eq (n := 8) (show (cHead.regions g)[14]? = _ by rw [hRH]; rfl)
  obtain ⟨bp', h112', -, hbs, -, h424', -⟩ := hM.bounds
  have hbp : bp = bp' := BitVec.eq_of_toNat_eq (h112.2.symm.trans h112'.2)
  have hLs : L = segmentCount n c.threads := h424.2.symm.trans h424'.2
  exact ProverX64V3Clmul.Trace.eval_load (by
    rw [hb14, hg46, BitVec.add_zero, hbp]
    exact hbs (j + 1) (by omega))

/-- **The facts at `cAllocA`**: `b = bounds[j + 1]` (ghost `50`); `0 < nn` (`wHead` calls
`__rust_alloc` only then); the direction flag clear; `HeadA` for some runtime and
`end`'s block the result's (RAX's) `8 nn` bytes, none if it is `0`; the workers' lines off the
blocks; `end`'s bytes read by neither environment nor the kit (`XbOff`). -/
@[expose] def HeadAP [ObPin] (c : Ctx) (s t yp : WalkState GPow) (p : Prediction Arg) (n j : Nat)
    (es' : List ProverAsm.Model.Trace.Emit) (bl own : List Region) (tb : Option GPowHdr)
    (lines : Nat → BitVec 64 × Nat) : (Nat → BitVec 64) → MachineData → Prop := fun g m ↦
  g 50 = BitVec.ofNat 64 ((Pass.bs n c.threads).getD (j + 1) 0) ∧
    0 < min p.at2.cursors.length p.dcur.length ∧ m.df = false ∧
    ∃ σ' xb, (reg m .rax = 0 ∧ xb = [] ∨
      reg m .rax ≠ 0 ∧ xb = [(reg m .rax, 8 * min p.at2.cursors.length p.dcur.length)]) ∧
    HeadA c s t yp p n j es' bl own xb σ' tb m.dmem ∧
    LinesOffLv c.threads lines (xb ++ (bl ++ own)) ∧
    (∀ b ∈ xb, ∀ x, InRange b.1 b.2 x → XbOff c tb x)

/-- **From `MergeHead` to `cAllocA`**: `wHead`'s call leaf (`head_step`'s `k2`, `0 < nn`) calls
`__rust_alloc(8 nn, 8)` and returns to `cAllocA` with `HeadAP`; the leaf writes `j + 1` at the
frame's word `240` (`head_240`). The workers' lines off the function's blocks (`hlo`) and live
(`hlines`): from `MergeHead`'s caller. -/
theorem mergeHead_toA [ObPin] (hL : Layout c) (hRA : RustAllocSpec c.rt (c.S + WalkMem.walkFrame))
    {s t yp : WalkState GPow} {p : Prediction Arg} {n j : Nat}
    {es' : List ProverAsm.Model.Trace.Emit} {bl own : List Region} {σ : RtState}
    {tb : Option GPowHdr} {st : MachineState} (hM : MergeHead c s t yp p n j es' bl own σ tb st)
    {g : Nat → BitVec 64} (hA : At2 c.k c.m0 Serial.frameSize (Out c) NoH cHead (headP c j) g st c.rel)
    (hpos : 0 < min p.at2.cursors.length p.dcur.length)
    {st1 : MachineState} (hm : Match (cHead.envAt c.k g st.data) wHead.S2 st1.data)
    (hsoL : SameOutside st.data.dmem st1.data.dmem (InLim (cHead.envAt c.k g st.data) limH))
    (hpc : Stop.Ok (cHead.envAt c.k g st.data) c.k st1 (.call rustAllocLabel 2259))
    {lines : Nat → BitVec 64 × Nat} (hlo : LinesOffLv c.threads lines (bl ++ own))
    (hlines : ∀ i < c.threads, 0 < (lines i).2 → lineBlock (lines i) ∈ σ.live) :
    Eventually (step1 Host.exe) (fun st2 ↦ At2 c.k c.m0 Serial.frameSize (Out c) NoH cAllocA
      (HeadAP c s t yp p n j es' bl own tb lines)
      (gC [(50, .load 14 0 8)] [(.rax, 70)] [] (cHead.envAt c.k g st.data) st2.data) st2 c.rel) st1 := by
  set E := cHead.envAt c.k g st.data
  obtain ⟨⟨it, hg⟩, -⟩ := hA.p
  have hb0 : E.base 0 = c.R - 8#64 := (sc_at hA rfl).2
  have hRH : cHead.regions g = Top.baseRegions c ++ [(g 45, 584), (g 46, 8)] :=
    hg.regions 2241 [] mw [outR, (46, 8)] [outAl, (boundAddr, 14, 0)] [14] [] [] 2259 [] [] []
  have h0 : E.regions[0]? = some (c.R - 8#64, 2456) :=
    show (cHead.regions g)[0]? = _ by rw [hRH]; rfl
  have hrsp1 : rspOf st1.data = c.R - 8#64 := by
    show st1.data.regs.get64 .rsp = _
    rw [hm.regs .rsp _ wHead_callRegs.1]
    show E.base 0 + BitVec.ofInt 64 0 = _
    rw [hb0, show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero]
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  obtain ⟨L, h240, h424, hjL, -⟩ := mergeHead_words hM
  have h240' := head_240 hA h240 (by have := wordAt8_lt h424; omega) h0 hm wHead_load248
  have hb : E.load 14 0 8 = BitVec.ofNat 64 ((Pass.bs n c.threads).getD (j + 1) 0) := head_b hM hA
  refine mergeHead_allocA hL hRA hM hA hpos hm hsoL hpc fun st2 σ' al hal _ hdf2 ↦ ?_
  obtain ⟨xb, hxb, hH, hlo', hoff⟩ := HeadA.of_head hL hM h0 hk1 hsoL h240' hrsp1 hal hlo hlines
  exact ⟨hb, hpos, hdf2, σ', xb, hxb, hH, hlo', hoff⟩

/-- **The bytes the copy loops change** since `cAllocA`: `end`'s block `A` (`8 nn` bytes) and the
frame's word `128` (which then holds `A`). -/
@[expose] def AWrites (c : Ctx) (a : BitVec 64) (nn : Nat) (q : BitVec 64) : Prop :=
  InRange a (8 * nn) q ∨ ∃ i < 8, q = c.R + BitVec.ofNat 64 (128 + i)

/-- **`HeadA` across writes to `end`'s block and the frame's word `128`** (`AWrites`), the runtime
unchanged: `Sofar` by `Sofar.write` (`A` is the function's, the word the call's stack); the frame's
other words; the function's blocks, the objects and the environments' and the kit's bytes, which
are off `A` (apart from it, or `XbOff`) and off the call's stack (safe). -/
theorem HeadA.keep [ObPin] (hL : Layout c) {s t yp : WalkState GPow} {p : Prediction Arg} {n j : Nat}
    {es' : List ProverAsm.Model.Trace.Emit} {bl own : List Region} {σ : RtState}
    {tb : Option GPowHdr} {a : BitVec 64} {d0 d : DataMem}
    (hH : HeadA c s t yp p n j es' bl own [(a, 8 * min p.at2.cursors.length p.dcur.length)] σ tb
      d0)
    (hoff : ∀ x, InRange a (8 * min p.at2.cursors.length p.dcur.length) x → XbOff c tb x)
    (hk : Kept d0 d) (hso : SameOutside d0 d (AWrites c a (min p.at2.cursors.length p.dcur.length))) :
    HeadA c s t yp p n j es' bl own [(a, 8 * min p.at2.cursors.length p.dcur.length)] σ tb d := by
  set nn := min p.at2.cursors.length p.dcur.length
  have hso0 := hH.sofar
  -- `A` is apart from the frame, the objects and the function's blocks
  have hpwO := (List.pairwise_append.mp hH.objs.1.2).2.2
  have hnwO := hH.objs.1.1
  have notA : ∀ r ∈ [(c.R - 8#64, 2456), (c.res, walkResBytes), (c.ma, memBytes),
      (c.ra, runBytes), (c.la, 24)] ++ bl ++ own, ∀ x, InRange r.1 r.2 x →
      ¬ InRange a (8 * nn) x := fun r hr x hx ↦
    not_inRange_of_apart' (hpwO r hr _ (List.mem_singleton_self _))
      (hnwO r (List.mem_append_left _ hr)) (hnwO _ (List.mem_append_right _
        (List.mem_singleton_self _))) hx
  -- memory agrees off `A` and the call's stack
  have ag : ∀ x, ¬ InRange a (8 * nn) x → ¬ scratchRet c.m0 (c.S + segRunFrame) x →
      d.get? x = d0.get? x := fun x h1 h2 ↦ hso x fun h ↦ h.elim h1 fun ⟨i, hi, he⟩ ↦ h2 (by
        rw [he]
        exact hso0.frame_stack (hso0.frame_hi (inRange_off0 (by omega))))
  -- the frame's bytes but the word `128`
  have agFr : ∀ t, t < 2448 → (t < 128 ∨ 136 ≤ t) →
      d.get? (c.R + BitVec.ofNat 64 t) = d0.get? (c.R + BitVec.ofNat 64 t) := fun t ht hav ↦
    hso _ fun h ↦ h.elim
      (notA (c.R - 8#64, 2456) (by simp) _ (hso0.frame_hi (inRange_off0 ht))) fun ⟨i, hi, he⟩ ↦ by
        have e := ofNat_inj64 (Nat.lt_trans ht (by norm_num))
          (Nat.lt_trans (show 128 + i < 2448 by omega) (by norm_num)) (add_left_cancel he)
        omega
  have fw : ∀ {o k v : Nat}, WordAt d0 (c.R + BitVec.ofNat 64 o) k v → o + k ≤ 2448 →
      (o + k ≤ 128 ∨ 136 ≤ o) → WordAt d (c.R + BitVec.ofNat 64 o) k v := fun hw hon hav ↦
    WordAt.of_agree hw fun i hi ↦ by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact agFr _ (by omega) (by omega)
  have fa : ∀ {o k : Nat}, o + k ≤ 2448 → (o + k ≤ 128 ∨ 136 ≤ o) →
      SegWalk.AgreeAt d0 d (c.R + BitVec.ofNat 64 o) k := fun hon hav i hi ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact agFr _ (by omega) (by omega)
  -- the function's blocks, the objects, the environments' and the kit's bytes
  have agLive : ∀ r ∈ bl ++ own, ∀ x, InRange r.1 r.2 x → d.get? x = d0.get? x := fun r hr x hx ↦
    ag x (notA r (by rcases List.mem_append.mp hr with h | h <;> simp [h]) x hx)
      (hso0.live_safe (hso0.live_of_lv (List.mem_append_right _ hr)) hx).2
  have inOwn : ∀ L : List Region, L ⊆ own → ∀ x, InRegions L x → d.get? x = d0.get? x :=
    fun L hL x ⟨r, hr, hin⟩ ↦ agLive r (List.mem_append_right _ (hL hr)) x hin
  have agR : ∀ x, RunFoot c tb x → d.get? x = d0.get? x := fun x hx ↦
    ag x (fun hin ↦ (hoff x hin).1 hx) (RunFoot.safe hL hso0 hH.env.1 hx).2
  have agA : ∀ x, ArgsFoot x → d.get? x = d0.get? x := fun x hx ↦
    ag x (fun hin ↦ (hoff x hin).2.1 hx) (ArgsFoot.safe hH.env.2 hx).2
  have agK : ∀ x, InRegions c.KS.ro x ∨ c.KS.reads x → d.get? x = d0.get? x := fun x hx ↦
    ag x (fun hin ↦ hx.elim (hoff x hin).2.2.1 (hoff x hin).2.2.2) (hH.env.1.kit_safe hx).2
  have hAlive : (a, 8 * nn) ∈ σ.live :=
    (hH.ownLive _ (List.mem_append_right _ (List.mem_singleton_self _))).1
  have hbl : ∀ r ∈ bl, r ∈ σ.live := fun r hr ↦
    hso0.live_of_lv (List.mem_append_right _ (List.mem_append_left _ hr))
  have hWb : ∀ x, AWrites c a nn x → Wable c ([(a, 8 * nn)] ++ (bl ++ own)) x := fun x hx ↦ by
    -- what the loops write: `A` is the function's, the word `128` the call's stack
    rcases hx with hin | ⟨i, hi, rfl⟩
    · exact .inr ⟨(a, 8 * nn), List.mem_append_right _ (List.mem_append_left _
        (List.mem_singleton_self _)), hin⟩
    · refine .inl ?_
      show InRange c.sb (c.S + segRunFrame) _
      obtain ⟨hsb, -, hR, h1, -⟩ := hso0.toNats
      have hn := segRunFrame_eq
      exact inRange_sub (b := c.sb) (inRange_off0 (show 128 + i < 2440 by omega) :
        InRange c.R 2440 _) (by rw [hsb, hR]; omega) (by rw [hsb, hR]; omega)
  refine ⟨hso0.write (W := AWrites c a nn) hWb hso hk, ?_, hH.pass, hH.passE,
    hH.site.write hL hso0 hWb hso hk (fa (o := 64) (k := 8) (by omega) (by omega)), ?_,
    ⟨hH.env.1.agree (fun p hp ↦ hk p (hH.env.1.mapped hp)) agR, hH.env.2.agree agA⟩, hH.fit, ?_, ?_, ?_, ?_, hH.ownLive, hH.disj,
    ?_, ?_⟩
  · -- the saved words
    exact saved_of_frame (fun hw hon hav ↦ fw hw hon hav.2.1) hH.saved
  · -- the slots
    obtain ⟨it, h⟩ := hH.slots
    exact ⟨it, slots_of_frame (fun hw hon hav ↦ fw hw hon hav.2.1) h⟩
  · -- the prediction
    obtain ⟨hc, hd, ha, hP, hA, hcs, hds, has, h480, h256, hpo⟩ := hH.pred
    refine ⟨hc, hd, ha, hP.agree (fa (by omega) (by omega)) (fun i hi k hk ↦ ?_)
      (fun i hi k hk ↦ ?_), hA.agree (fa (by omega) (by omega)) (fun i hi k hk ↦ ?_), hcs,
      hds, has, fw h480 (by omega) (by omega), fw h256 (by omega) (by omega),
      fun ob L h24 h16 ↦ hpo ob L
        (WordAt.of_agree h24 fun i hi ↦ (fa (o := 24) (k := 8) (by omega) (by omega) i hi).symm)
        (WordAt.of_agree h16 fun i hi ↦ (fa (o := 16) (k := 8) (by omega) (by omega) i hi).symm)⟩
    · exact inOwn _ hcs _ (vec_elem_in hP.cursors hi hk)
    · exact inOwn _ hds _ (vec_elem_in hP.dcurs hi hk)
    · exact inOwn _ has _ (vec_elem_in hA.hdr hi hk)
  · -- the setup's words
    exact setup_of_frame (fun hw hon hav ↦ fw hw hon hav.2.1) hH.setup
  · -- the bounds
    exact bounds_of_frame (fun hw hon hav ↦ fw hw hon hav.2.1)
      (fun _ hbo x hx ↦ agLive _ (List.mem_append_right _ hbo) x hx) hH.bounds
  · -- the model
    obtain ⟨s', gs, w, ob, obl, hrs, hlen, hj, hmg, hfits, hobj, hoth, hob, hobl, h24, h104,
      h16, h240, h176⟩ := hH.model
    have hagO : ∀ i < gs.length, ∀ x, InRange ob (outBytes * gs.length) x ∨
        InRegions (obl i) x ∨ InRegions c.KS.ro x ∨ c.KS.reads x →
        d.get? x = d0.get? x := fun i hi x hx ↦ by
      rcases hx with hx | hx | hx | hx
      · exact agLive _ (List.mem_append_right _ hob) x hx
      · exact inOwn _ (hobl.sub i hi) x hx
      · exact agK x (.inl hx)
      · exact agK x (.inr hx)
    have agO : ∀ x, ObjsFoot c tb d0 bl x → d.get? x = d0.get? x := fun x hx ↦ by
      have hs := ObjsFoot.safe hL hso0 hH.env.1 hobj hbl hx
      rcases hx with hx | hx | hx | ⟨r, hr, hx⟩ | hx | hx | ⟨ctrl, h1, h2, hx⟩
      · exact ag x (notA (c.ma, memBytes) (by simp) x hx) hs.2
      · exact ag x (notA (c.ra, runBytes) (by simp) x hx) hs.2
      · exact ag x (notA (c.la, 24) (by simp) x hx) hs.2
      · exact agLive r (List.mem_append_left _ hr) x hx
      · exact agR x (.inl hx)
      · exact agR x (.inr (.inl hx))
      · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ⟨hEG, -⟩⟩ := hobj
        obtain ⟨a1, -, -, -, a5⟩ := hEG ctrl h1 h2
        exact ag x (fun hin ↦ not_inRange_of_apart'
          (a5 _ (List.mem_append_left _ (List.mem_cons_of_mem _ hAlive))) a1
          (hnwO _ (List.mem_append_right _ (List.mem_singleton_self _))) hx hin) hs.2
    refine ⟨s', gs, w, ob, obl, hrs, hlen, hj, hmg, hfits, hobj.agree agO, fun i g hg ↦ ?_, hob,
      OutsPin.agree hobl (fa (by decide) (by decide)) (fa (by decide) (by decide))
        (fun r hr ↦ fa (heldW_le r hr) ((by decide : ∀ r ∈ heldW, r.1 + r.2 ≤ 128 ∨ 136 ≤ r.1) r hr))
        (fun i hi ↦ ag _ (notA (c.ra, runBytes) (by simp) _ (countsLen_in hi))
          (hso0.obj_safe hL (r := (c.ra, runBytes)) (by simp [objRegions]) (countsLen_in hi)).2) inOwn
        (linksKept_of fun i hi ↦ ag _ (notA (c.ma, memBytes) (by simp) _ (linksW_in hi))
          (hso0.obj_safe hL (r := (c.ma, memBytes)) (by simp [objRegions]) (linksW_in hi)).2),
      fw h24 (by omega) (by omega), fw h104 (by omega) (by omega),
      fw h16 (by omega) (by omega), fw h240 (by omega) (by omega), fw h176 (by omega) (by omega)⟩
    have hi : i < gs.length := by
      by_contra hn
      rw [List.getElem?_eq_none (by omega)] at hg
      cases hg
    have ho := hoth i g hg
    dsimp only at ho ⊢
    obtain ⟨⟨x, hO, hx⟩, hHp, fx, fp, ctrl, tt, cp, nch, addr, hF, hin⟩ := ho
    exact ⟨⟨x, outAt_keep hi hHp hO (hagO i hi), hx⟩, heap_keep hi hHp (hagO i hi), fx, fp,
      ctrl, tt, cp, nch, addr,
      fixups_keep hi hF hin fun x hx ↦ hagO i hi x
        (hx.imp_right .inl), hin⟩
  · obtain ⟨hdj, hm1, hm2, hm3⟩ := hH.objs
    exact ⟨hdj, fun i hi ↦ hk _ (hm1 i hi), fun i hi ↦ hk _ (hm2 i hi), fun i hi ↦ hk _ (hm3 i hi)⟩
  · -- output `j`'s streams' block: the frame's words `24`, `16` and the outputs' block kept
    obtain ⟨_, _, _, _, _, -, -, hj, -, -, -, -, hob, -, h24, -, -, -, -⟩ := hH.model
    exact StreamsOff.agree hH.strOff (fa (o := 24) (k := 8) (by omega) (by omega))
      (fa (o := 16) (k := 8) (by omega) (by omega)) h24 hj
      fun x hx ↦ agLive _ (List.mem_append_right _ hob) x hx

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
