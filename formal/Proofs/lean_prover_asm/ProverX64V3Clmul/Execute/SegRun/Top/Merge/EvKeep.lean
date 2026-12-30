module

public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.EvAt
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.HeldFree
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.MemStep

/-!
# The merge's events in `segments::run` (x86-64): their state across writes

The events' code writes scratch words of the frame (`OffE`: the words the events' state reads are off them), cells of
memory, and what its callees write. The events' state (`EvAt`; `EvStore`) moves over each from what it reads:

- `MergeEnv.move`, `MergeOuts.move`: from agreement on the frame off the scratch words, on the function's blocks and on
  the kit's data, the callees' environments and the blocks given at the new memory.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (WalkState Mem)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Prediction Arg SegOut Event segmentCount segMerge mergeAll)
open ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegRun (slot outBytes)
open ProverX64V3Clmul.Execute.SegWalk (AgreeAt)

@[expose] public section

/-- **The frame's bytes `o` to `o + k` are off the events' and the counts' scratch words**: `88` (the
counts' spill) and `284` (`u32`), `448` and `704` (24 bytes, `Put`'s word), `496` (24, an error's parts), `528` (104,
an error or a word), `800` (96, the same), `1024` (104, the calls' result). -/
def OffE (o k : Nat) : Prop :=
  o + k ≤ 2448 ∧ (o + k ≤ 88 ∨ 92 ≤ o) ∧ (o + k ≤ 284 ∨ 288 ≤ o) ∧ (o + k ≤ 448 ∨ 472 ≤ o) ∧ (o + k ≤ 496 ∨ 520 ≤ o) ∧
    (o + k ≤ 528 ∨ 632 ≤ o) ∧ (o + k ≤ 704 ∨ 728 ≤ o) ∧ (o + k ≤ 800 ∨ 896 ≤ o) ∧ (o + k ≤ 1024 ∨ 1128 ≤ o)

instance (o k : Nat) : Decidable (OffE o k) := inferInstanceAs (Decidable (_ ∧ _))

/-- **The frame agrees off the events' scratch words.** -/
def FrameE [Host] (c : Ctx) (d d' : DataMem) : Prop :=
  ∀ o k, OffE o k → AgreeAt d d' (c.R + BitVec.ofNat 64 o) k

end

public section

theorem heldW_offE : ∀ r ∈ heldW, OffE r.1 r.2 := by decide

variable [Host] {c : Ctx} {i i' : Nat} {s t yp : WalkState GPow} {p : Prediction Arg} {n j : Nat}
  {es' : List ProverAsm.Model.Trace.Emit} {bl bl' own ab : List Region} {σ σ' : RtState}
  {tb tb' : Option GPowHdr} {l l' : List Event} {m m' : Mem GPow} {st st' : MachineState} {d d' : DataMem}

theorem FrameE.word (h : FrameE c d d') {o k v : Nat} (hw : WordAt d (c.R + BitVec.ofNat 64 o) k v) (ho : OffE o k) :
    WordAt d' (c.R + BitVec.ofNat 64 o) k v := WordAt.of_agree hw (h o k ho)

theorem FrameE.refl : FrameE c d d := fun _ _ _ _ _ ↦ rfl

theorem FrameE.trans {d2 : DataMem} (h : FrameE c d d') (h' : FrameE c d' d2) : FrameE c d d2 := fun o k ho x hx ↦
  (h' o k ho x hx).trans (h o k ho x hx)

/-- The loop's slots. -/
theorem slots_frameE (h : FrameE c d d') {it : BitVec 64} (H : HeadSlots c it d) : HeadSlots c it d' :=
  ⟨h.word H.ma (by decide), h.word H.ra (by decide), h.word H.la (by decide), h.word H.res (by decide),
    h.word H.pl (by decide), h.word H.plan8 (by decide), h.word H.plan16 (by decide), h.word H.plan40 (by decide),
    h.word H.plan32 (by decide), h.word H.links (by decide), h.word H.g (by decide), h.word H.prog (by decide),
    h.word H.counts (by decide), h.word H.rows (by decide), h.word H.inTask (by decide), h.word H.zero (by decide),
    h.word H.mask (by decide), h.word H.anon (by decide)⟩

/-- **`MergeEnv` at new memory**: the frame agrees off the scratch words, the function's own blocks agree, the
callees' environments, the blocks, `Base` and the pool's site given. -/
theorem MergeEnv.move {ab' : List Region} (hE : MergeEnv c i s t yp p n bl own ab σ tb st)
    (hb : Base c i' σ' (bl' ++ own ++ ab') tb' st') (hsite : SiteIn c σ' tb' (bl' ++ own ++ ab') st'.data.dmem)
    (henv : RunEnv c σ' tb' st'.data.dmem ∧ ArgsEnv c σ' st'.data.dmem)
    (hf : FrameE c st.data.dmem st'.data.dmem)
    (ho : ∀ l : List Region, l ⊆ own → ∀ q, InRegions l q → st'.data.dmem.get? q = st.data.dmem.get? q)
    (hlive : ∀ b ∈ own ++ ab', b ∈ σ'.live ∧ 0 < b.2)
    (hdj : Disjoint (bl' ++ own ++ ab')) (hobj : Disjoint ([(c.R - 8#64, 2456), (c.res, walkResBytes),
      (c.ma, WalkMem.memBytes), (c.ra, SegRun.runBytes), (c.la, 24)] ++ bl' ++ own ++ ab')) :
    MergeEnv c i' s t yp p n bl' own ab' σ' tb' st' := by
  have hso' := hb.sofar
  refine ⟨hb, hE.pass, hsite, ?_, henv, hE.fit, ?_, ?_, ?_, hlive, hdj, hobj,
    fun i hi ↦ hso'.wrs_mapped ⟨(c.R - 8#64, 2456), by simp [wrs], inRange_off0 hi⟩,
    fun i hi ↦ hso'.wrs_mapped ⟨(c.ma, WalkMem.memBytes), by simp [wrs, WalkMem.memBytes], inRange_off0 hi⟩,
    fun i hi ↦ hso'.wrs_mapped ⟨(c.ra, SegRun.runBytes), by simp [wrs, SegRun.runBytes], inRange_off0 hi⟩⟩
  · obtain ⟨it, h⟩ := hE.slots
    exact ⟨it, slots_frameE hf h⟩
  · obtain ⟨hc, hd', ha, hP, hA, hcs, hds, has, h480, h256⟩ := hE.pred
    exact ⟨hc, hd', ha, hP.agree (hf 328 _ (by decide))
        (fun i hi k hk ↦ ho _ hcs _ (vec_elem_in hP.cursors hi hk))
        (fun i hi k hk ↦ ho _ hds _ (vec_elem_in hP.dcurs hi hk)),
      hA.agree (hf 384 _ (by decide)) (fun i hi k hk ↦ ho _ has _ (vec_elem_in hA.hdr hi hk)),
      hcs, hds, has, hf.word h480 (by decide), hf.word h256 (by decide)⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hE.setup
    exact ⟨h1, hf.word h2 (by decide), hf.word h3 (by decide), hf.word h4 (by decide), hf.word h5 (by decide),
      hf.word h6 (by decide), hf.word h7 (by decide), hf.word h8 (by decide), hf.word h9 (by decide)⟩
  · obtain ⟨bp, h1, h2, h3, hbp, h4, h5⟩ := hE.bounds
    have hbs : ∀ q, InRange bp (8 * (segmentCount n c.threads + 1)) q →
        st'.data.dmem.get? q = st.data.dmem.get? q := fun q hq ↦
      ho [(bp, 8 * (segmentCount n c.threads + 1))]
        (fun r hr' ↦ by rw [List.mem_singleton.mp hr']; exact hbp) q ⟨_, List.mem_singleton_self _, hq⟩
    exact ⟨bp, hf.word h1 (by decide), hf.word h2 (by decide), fun i hi ↦
        WordAt.of_agree (h3 i hi) fun k hk ↦ hbs _ (inRange_off (by omega)), hbp,
      hf.word h4 (by decide), hf.word h5 (by decide)⟩

/-- **The merge's outputs at new memory** (`MergeOuts.agree`, the frame off the scratch words). -/
theorem MergeOuts.move [ObPin] {s' w : WalkState GPow} {gs : List SegOut} {g gj : SegOut} {ob : BitVec 64}
    {obl : Nat → List Region} (h : MergeOuts c yp p n j own s' gs w g ob obl gj d) (hf : FrameE c d d')
    (hr : AgreeAt d d' (c.ra + 40#64) 8)
    (ho : ∀ l : List Region, l ⊆ own → ∀ q, InRegions l q → d'.get? q = d.get? q)
    (hk : ∀ q, InRegions c.KS.ro q ∨ c.KS.reads q → d'.get? q = d.get? q)
    (hl : WalkMem.LinksKept c.ma d d') :
    MergeOuts c yp p n j own s' gs w g ob obl gj d' := by
  have hj : j < gs.length := (List.getElem?_eq_some_iff.mp h.gj').1
  have hag : ∀ i < gs.length, ∀ q, InRange ob (outBytes * gs.length) q ∨ InRegions (obl i) q ∨
      InRegions c.KS.ro q ∨ c.KS.reads q → d'.get? q = d.get? q := fun i hi q hq ↦ by
    rcases hq with hq | hq | hq
    · exact ho [(ob, outBytes * gs.length)] (fun r hr ↦ by
        rw [List.mem_singleton.mp hr]
        exact h.blocks.1) q ⟨_, List.mem_singleton_self _, hq⟩
    · exact ho (obl i) (h.blocks.2.sub i hi) q hq
    · exact hk q hq
  refine { h with
    others := fun i g' hne hg' ↦ ?_
    out := ?_
    blocks := ⟨h.blocks.1, OutsPin.agree h.blocks.2 (hf 1744 gpowBytes (by decide)) (hf 192 8 (by decide))
      (fun r hr' ↦ hf r.1 r.2 (heldW_offE r hr')) hr ho hl⟩
    words := ⟨hf.word h.words.1 (by decide), hf.word h.words.2.1 (by decide), hf.word h.words.2.2.1 (by decide),
      hf.word h.words.2.2.2.1 (by decide), hf.word h.words.2.2.2.2 (by decide)⟩ }
  · have hi : i < gs.length := (List.getElem?_eq_some_iff.mp hg').1
    have h' := h.others i g' hne hg'
    dsimp only at h' ⊢
    obtain ⟨⟨y, hO, hy⟩, hH, fx, fp, cl, tt, cp, nch, addr, hF, hin⟩ := h'
    exact ⟨⟨y, outAt_keep hi hH hO (hag i hi), hy⟩, heap_keep hi hH (hag i hi), fx, fp, cl, tt, cp,
      nch, addr, fixups_keep hi hF hin fun q hq ↦ hag i hi q (by tauto), hin⟩
  · obtain ⟨⟨y, hO, hy⟩, hH, fx, fp, cl, tt, cp, nch, addr, hF, hin⟩ := h.out
    exact ⟨⟨y, outAt_keep hj hH hO (hag j hj), hy⟩, heap_keep hj hH (hag j hj), fx, fp, cl, tt, cp,
      nch, addr, fixups_keep hj hF hin fun q hq ↦ hag j hj q (by tauto), hin⟩

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
