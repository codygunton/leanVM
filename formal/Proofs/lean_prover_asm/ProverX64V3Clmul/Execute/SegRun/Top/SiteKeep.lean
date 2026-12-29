module

public import ProverX64V3Clmul.Execute.SegRun.Top.Step
public import ProverX64V3Clmul.Execute.SegRun.Top.Sofar.Frees
public import ProverX64V3Clmul.Execute.SegRun.Top.SiteWrDef

/-!
# The merge in `segments::run` (x86-64): the pool stays in place

`SiteIn` (`Top.Cuts`): the pool itself at a cut of the merge (`AtSite`, `PoolHeld`), its places and the scratches' lines not named. The merge calls the
runtime only, so each of its steps keeps it: the same steps as `Sofar`'s (`Step`, `Sofar.write`, `.frees`, `.swapT`),
with the frame's word `64` (`IN_TASK`'s address) kept.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier

open ProverX64V3Clmul.Hints (GPowHdr TableMem TableStep tableNew)

open ProverX64V3Clmul.Execute.ExecOnce (segRunFrame)

open ProverX64V3Clmul.KeccakGkr (Frame)

public section

variable [Host] {c : Ctx} {σ σ' : RtState} {lv lv' : List Region} {tb tb' : Option GPowHdr} {d d' : DataMem}

/-- Fewer of the call's blocks, or in another order. -/
theorem SiteIn.sub (h : SiteIn c σ tb lv d) (hs : ∀ b ∈ lv', b ∈ lv) : SiteIn c σ tb lv' d :=
  h.imp fun _ ⟨l, h, k⟩ ↦ ⟨l, h.sub hs, k⟩

/-- The call's own writes. -/
theorem SiteIn.write (h : SiteIn c σ tb lv d) (hL : Layout c) (so : Sofar c σ lv tb d) {W : BitVec 64 → Prop}
    (hW : ∀ p, W p → Wable c lv p) (hso : SameOutside d d' W) (hk : Kept d d')
    (hag : ∀ i < 8, d'.get? (c.R + 64#64 + BitVec.ofNat 64 i) = d.get? (c.R + 64#64 + BitVec.ofNat 64 i)) :
    SiteIn c σ tb lv d' :=
  h.imp fun _ ⟨l, h, k⟩ ↦ ⟨l, h.write so (so.write hW hso hk) hL.objs_noWrap hW hso hk (h.inTask.of_agree hag),
    fun hr ↦ (k hr).step h.toPoolSite so (.of_write hW hso hk)⟩

/-- A step (`Step`: a leaf on the stack, a call of the runtime that takes no block back): the blocks after it are the
call's before it or new. -/
theorem SiteIn.step (h : SiteIn c σ tb lv d) (hL : Layout c) (so : Sofar c σ lv tb d) (hS : Step c σ d σ' d')
    (so' : Sofar c σ' lv' tb d')
    (hlv : ∀ b ∈ lv', b ∈ lv ∨ ∀ q, InRange b.1 b.2 q → σ.own q ∨ (d.get? q).isNone)
    (hag : ∀ i < 8, d'.get? (c.R + 64#64 + BitVec.ofNat 64 i) = d.get? (c.R + 64#64 + BitVec.ofNat 64 i)) :
    SiteIn c σ' tb lv' d' := by
  have H : SiteStep c σ tb lv [] d σ' d' :=
    { sub := fun _ hb ↦ absurd hb List.not_mem_nil
      kept := fun q hq hm ↦ hS.kept q (hq ∘ .inl) hm
      own := fun q ho ↦ (hS.own q ho).imp_right .inl
      same := fun q hq ↦ hS.safe q ⟨⟨hq ∘ .inl, by
        rcases h' : d.get? q with _ | _
        · exact absurd (by rw [h']; rfl) (hq ∘ .inr ∘ .inl)
        · rfl⟩,
        hq ∘ .inr ∘ .inr ∘ .inl⟩
      live := fun b hb _ ↦ hS.live b hb
      new := fun b hb hn q hq ↦ ((hS.fresh b hb hn).2 q hq).imp_right .inl
      threads := hS.threads }
  exact h.imp fun _ ⟨l, h, k⟩ ↦ ⟨l, h.step so H so' hL.objs_noWrap (h.inTask.of_agree hag)
    (fun b hb q hq ↦ (hlv b hb).elim (fun h ↦ .inr (.inr ⟨b, h, hq⟩)) fun h ↦ (h q hq).imp_right .inl)
    fun _ hq ↦ .inl hq, fun hr ↦ (k hr).step h.toPoolSite so H⟩

/-- Frees of the call's own blocks `bs`. -/
theorem SiteIn.frees {bs : List Region} (h : SiteIn c σ tb lv d) (hL : Layout c) (so : Sofar c σ lv tb d)
    (so' : Sofar c σ' lv' tb d') (hb : ∀ b ∈ bs, b ∈ lv) (hlv : ∀ x ∈ lv', x ∈ lv)
    (hf : Frame c.rt σ σ' (scratch c.m0 (c.S + segRunFrame)) (InRegions bs) (c.virt d) (c.virt d'))
    (hlive : LiveSwap σ σ' bs [])
    (hag : ∀ i < 8, d'.get? (c.R + 64#64 + BitVec.ofNat 64 i) = d.get? (c.R + 64#64 + BitVec.ofNat 64 i)) :
    SiteIn c σ' tb lv' d' :=
  h.imp fun _ ⟨l, h, k⟩ ↦ ⟨l, h.frees so so' hL.objs_noWrap hb hlv hf hlive (h.inTask.of_agree hag),
    fun hr ↦ (k hr).step h.toPoolSite so (.of_frees hb hf hlive)⟩

/-- A call that swaps the blocks `bl` for `nb` and may build `TABLE` (`Sofar.swapT`). -/
theorem SiteIn.swapT {bl own nb : List Region} {m m' : MachineData} (h : SiteIn c σ tb (bl ++ own) m.dmem)
    (hL : Layout c) (so : Sofar c σ (bl ++ own) tb m.dmem) (so' : Sofar c σ' (own ++ nb) tb' m'.dmem)
    {S' : Nat} {G : BitVec 64 → Prop} (hsc : ∀ p, scratch m S' p → scratch c.m0 (c.S + segRunFrame) p)
    (hG : ∀ p, G p → Wable c (bl ++ own) p ∨ TableMem tb' p) (hstep : TableStep tb tb')
    (hpost : RtPostRel c.rt S' σ σ' G (InRegions bl) m m')
    (hgift : ∀ p, σ'.own p → σ.own p ∨ (m.dmem.get? p).isNone ∨ InRegions bl p)
    (hnew : ∀ b ∈ nb ++ tableNew tb tb', b ∈ bl ∨ Handed S' σ σ' (InRegions bl) m m' b.1 b.2)
    (hswap : LiveSwap σ σ' bl (nb ++ tableNew tb tb'))
    (hag : ∀ i < 8, m'.dmem.get? (c.R + 64#64 + BitVec.ofNat 64 i) = m.dmem.get? (c.R + 64#64 + BitVec.ofNat 64 i)) :
    SiteIn c σ' tb' (own ++ nb) m'.dmem :=
  h.imp fun _ ⟨l, h, k⟩ ↦
    ⟨l, h.swapT so so' hL.objs_noWrap hsc hG hstep hpost hgift hnew hswap (h.inTask.of_agree hag),
      fun hr ↦ (k hr).step h.toPoolSite so (SiteStep.of_swapT hsc hG hstep hpost hgift hnew hswap).1⟩

end

end ProverX64V3Clmul.Execute.SegRun.Top
