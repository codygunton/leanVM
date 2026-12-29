module

public import ProverX64V3Clmul.Execute.SegRun.Top.SiteMoveDef

/-!
# Part of `SiteMove` (x86-64)

Declarations of `ProverX64V3Clmul.Execute.SegRun.Top.SiteMove`:
`write`, `of_write`, `frees`, `step`, `of_frees`, `swapT`, `of_swapT`, `sub`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.Hints (GPowHdr TableMem TableStep tableNew)
open ProverX64V3Clmul.Execute.ExecOnce (segRunFrame)

public section

variable [Host] {c : Ctx} {P : PoolPlace} {σ σ' : RtState} {l : Nat → BitVec 64 × Nat} {lv lv' rs : List Region} {tb tb' : Option GPowHdr}
  {d d' : DataMem}

/-- **`AtSite` across a step**: `hw`, the frame's word `64` still has `IN_TASK`'s address. -/
theorem AtSite.step (h : AtSite c P σ l tb lv d) (so : Sofar c σ lv tb d) (H : SiteStep c σ tb lv rs d σ' d') (so' : Sofar c σ' lv' tb' d')
    (hO : ∀ r ∈ objRegions c, NoWrap r.1 r.2) (hw : WordAt d' (c.R + BitVec.ofNat 64 64) 8 (site c P σ l d).it.toNat)
    (hlv : ∀ b ∈ lv', ∀ q, InRange b.1 b.2 q → σ.own q ∨ (d.get? q).isNone ∨ InRegions lv q)
    (htb : ∀ q, TableMem tb' q → TableMem tb q ∨ ∃ b ∈ σ'.live, InRange b.1 b.2 q ∧
      ∀ q, InRange b.1 b.2 q → σ.own q ∨ (d.get? q).isNone ∨ InRegions lv q) : AtSite c P σ' l tb' lv' d' :=
  ⟨h.toPoolSite.step so H so' hO hlv htb, hw, h.clear.of_agree fun _ hi ↦ (H.needed h.toPoolSite so (.inl (.inr (.inl (inRange_ofLt hi))))).1⟩

/-- **The call's own writes** are such a step. -/
theorem SiteStep.of_write {W : BitVec 64 → Prop} (hW : ∀ p, W p → Wable c lv p) (hso : SameOutside d d' W) (hk : Kept d d') :
    SiteStep c σ tb lv [] d σ d' where
  sub _ hb := absurd hb List.not_mem_nil
  kept q _ hm := hk q hm
  own _ ho := .inl ho
  same q hq := hso q fun hp ↦ hq (.inr (.inr ((wable_or (hW q hp)).imp_right .inl)))
  live _ hb _ := hb
  new _ hb hn := absurd hb hn
  threads := ⟨rfl, rfl⟩

/-- **`AtSite` across the call's own writes** (`Sofar.write`'s hypotheses). -/
theorem AtSite.write (h : AtSite c P σ l tb lv d) (so : Sofar c σ lv tb d) (so' : Sofar c σ lv tb d') (hO : ∀ r ∈ objRegions c, NoWrap r.1 r.2)
    {W : BitVec 64 → Prop} (hW : ∀ p, W p → Wable c lv p) (hso : SameOutside d d' W) (hk : Kept d d')
    (hw : WordAt d' (c.R + BitVec.ofNat 64 64) 8 (site c P σ l d).it.toNat) : AtSite c P σ l tb lv d' :=
  h.step so (.of_write hW hso hk) so' hO hw (fun b hb _ hq ↦ .inr (.inr ⟨b, hb, hq⟩)) fun _ hq ↦ .inl hq

/-- **Giving back the blocks `bs`** of the call's own (`Sofar.frees`' hypotheses) is such a step. -/
theorem SiteStep.of_frees {bs : List Region} (hb : ∀ b ∈ bs, b ∈ lv)
    (hf : KeccakGkr.Frame c.rt σ σ' (scratch c.m0 (c.S + segRunFrame)) (InRegions bs) (c.virt d) (c.virt d')) (hlive : LiveSwap σ σ' bs []) :
    SiteStep c σ tb lv bs d σ' d' := by
  obtain ⟨hk, -, -, hso, hown, -, hthr⟩ := hf
  exact
    { sub := hb
      kept := hk
      own := hown
      same := fun q hq ↦ hso q fun hp ↦ by
        rcases hp with hp | hp | ⟨b, hb', hp⟩ | hp
        · exact hq (.inl hp)
        · exact hq (.inr (.inr (.inl (Nat.lt_of_lt_of_le hp (Nat.le_add_right _ _)))))
        · exact hq (.inr (.inr (.inr (.inl ⟨b, List.mem_append_right _ (hb b hb'), hp⟩))))
        · exact hq (.inr (.inl hp))
      live := fun b hb hn ↦ (hlive b).2 (.inl ⟨hb, hn⟩)
      new := fun b hb hn ↦ absurd (((hlive b).1 hb).resolve_right List.not_mem_nil).1 hn
      threads := hthr }

/-- **`AtSite` after giving back the blocks `bs`** of the call's own (`Sofar.frees`' hypotheses). -/
theorem AtSite.frees {bs : List Region} (h : AtSite c P σ l tb lv d) (so : Sofar c σ lv tb d) (so' : Sofar c σ' lv' tb d')
    (hO : ∀ r ∈ objRegions c, NoWrap r.1 r.2) (hb : ∀ b ∈ bs, b ∈ lv) (hlv : ∀ x ∈ lv', x ∈ lv)
    (hf : KeccakGkr.Frame c.rt σ σ' (scratch c.m0 (c.S + segRunFrame)) (InRegions bs) (c.virt d) (c.virt d')) (hlive : LiveSwap σ σ' bs [])
    (hw : WordAt d' (c.R + BitVec.ofNat 64 64) 8 (site c P σ l d).it.toNat) : AtSite c P σ' l tb lv' d' :=
  h.step so (.of_frees hb hf hlive) so' hO hw (fun b hb _ hq ↦ .inr (.inr ⟨b, hlv b hb, hq⟩)) fun _ hq ↦ .inl hq

/-- **A call that swaps the blocks `bl` for `nb` and may build `TABLE`** (`Sofar.swapT`'s hypotheses) is such a step; then where the call's blocks
after it and `TABLE`'s memory come from (`PoolSite.step`'s `hlv`, `htb`). -/
theorem SiteStep.of_swapT {bl own nb : List Region} {m m' : MachineData} {S' : Nat} {G : BitVec 64 → Prop}
    (hsc : ∀ p, scratch m S' p → scratch c.m0 (c.S + segRunFrame) p) (hG : ∀ p, G p → Wable c (bl ++ own) p ∨ TableMem tb' p)
    (hstep : TableStep tb tb') (hpost : RtPostRel c.rt S' σ σ' G (InRegions bl) m m')
    (hgift : ∀ p, σ'.own p → σ.own p ∨ (m.dmem.get? p).isNone ∨ InRegions bl p)
    (hnew : ∀ b ∈ nb ++ tableNew tb tb', b ∈ bl ∨ Handed S' σ σ' (InRegions bl) m m' b.1 b.2)
    (hswap : LiveSwap σ σ' bl (nb ++ tableNew tb tb')) : SiteStep c σ tb (bl ++ own) bl m.dmem σ' m'.dmem ∧
      (∀ b ∈ own ++ nb, ∀ q, InRange b.1 b.2 q → σ.own q ∨ (m.dmem.get? q).isNone ∨ InRegions (bl ++ own) q) ∧
      ∀ q, TableMem tb' q → TableMem tb q ∨ ∃ b ∈ σ'.live, InRange b.1 b.2 q ∧
        ∀ q, InRange b.1 b.2 q → σ.own q ∨ (m.dmem.get? q).isNone ∨ InRegions (bl ++ own) q := by
  obtain ⟨hsv, -, -, hso, -, -, hthr⟩ := hpost
  have hN : ∀ b ∈ nb ++ tableNew tb tb', ∀ q, InRange b.1 b.2 q → σ.own q ∨ (m.dmem.get? q).isNone ∨ InRegions bl q := fun b hb q hq ↦ by
    rcases hnew b hb with h1 | h1
    · exact .inr (.inr ⟨b, h1, hq⟩)
    · have := (h1.2.2 _ hq).1
      rwa [addr_of_sub'] at this
  have hL : ∀ {q}, σ.own q ∨ (m.dmem.get? q).isNone ∨ InRegions bl q → σ.own q ∨ (m.dmem.get? q).isNone ∨ InRegions (bl ++ own) q :=
    Or.imp_right (Or.imp_right fun ⟨b, hb, hin⟩ ↦ ⟨b, List.mem_append_left _ hb, hin⟩)
  -- `TABLE`'s memory after the call is what it was, or in a block that the call built
  have hT : ∀ q, TableMem tb' q → TableMem tb q ∨ ∃ b ∈ tableNew tb tb', InRange b.1 b.2 q := fun q hq ↦ by
    rcases hq with hq | ⟨g, e, b, hb, hin⟩
    · exact .inl (.inl hq)
    · cases tb with
      | none => subst e; exact .inr ⟨b, hb, hin⟩
      | some g' => exact .inl (.inr ⟨g, (hstep rfl) ▸ e, b, hb, hin⟩)
  refine ⟨
    { sub := fun b hb ↦ List.mem_append_left _ hb
      kept := hsv.2
      own := hgift
      same := fun q hq ↦ hso q fun hp ↦ ?_
      live := fun b hb hn ↦ (hswap b).2 (.inl ⟨hb, hn⟩)
      new := fun b hb hn ↦ hN b (((hswap b).1 hb).resolve_left fun h1 ↦ hn h1.1)
      threads := hthr }, fun b hb q hq ↦ ?_, fun q hq ↦ ?_⟩
  · have bad : σ.own q ∨ (m.dmem.get? q).isNone ∨ InRegions bl q → False := fun h1 ↦ by
      rcases h1 with h1 | h1 | ⟨b, hb, h1⟩
      · exact hq (.inl h1)
      · exact hq (.inr (.inl h1))
      · exact hq (.inr (.inr (.inr (.inl ⟨b, List.mem_append_right _ (List.mem_append_left _ hb), h1⟩))))
    rcases hp with hp | hp | hp | hp
    · exact bad (.inl hp)
    · exact hq (.inr (.inr (.inl (Nat.lt_of_lt_of_le (hsc q hp) (Nat.le_add_right _ _)))))
    · rcases hG q hp with hp | hp
      · exact hq (.inr (.inr ((wable_or hp).imp_right .inl)))
      · rcases hT q hp with hp | ⟨b, hb, hin⟩
        · exact hq (.inr (.inr (.inr (.inr hp))))
        · exact bad (hN b (List.mem_append_right _ hb) q hin)
    · exact bad (.inr (.inl hp))
  · rcases List.mem_append.1 hb with hb | hb
    · exact .inr (.inr ⟨b, List.mem_append_right _ hb, hq⟩)
    · exact hL (hN b (List.mem_append_left _ hb) q hq)
  · refine (hT q hq).imp_right fun ⟨b, hb, hin⟩ ↦ ?_
    have hb := List.mem_append_right nb hb
    exact ⟨b, (hswap b).2 (.inr hb), hin, fun q hq ↦ hL (hN b hb q hq)⟩

/-- **`AtSite` across a call that swaps the blocks `bl` for `nb` and may build `TABLE`** (`Sofar.swapT`'s hypotheses). -/
theorem AtSite.swapT {bl own nb : List Region} {m m' : MachineData} (h : AtSite c P σ l tb (bl ++ own) m.dmem) (so : Sofar c σ (bl ++ own) tb m.dmem)
    (so' : Sofar c σ' (own ++ nb) tb' m'.dmem) (hO : ∀ r ∈ objRegions c, NoWrap r.1 r.2) {S' : Nat} {G : BitVec 64 → Prop}
    (hsc : ∀ p, scratch m S' p → scratch c.m0 (c.S + segRunFrame) p) (hG : ∀ p, G p → Wable c (bl ++ own) p ∨ TableMem tb' p)
    (hstep : TableStep tb tb') (hpost : RtPostRel c.rt S' σ σ' G (InRegions bl) m m')
    (hgift : ∀ p, σ'.own p → σ.own p ∨ (m.dmem.get? p).isNone ∨ InRegions bl p)
    (hnew : ∀ b ∈ nb ++ tableNew tb tb', b ∈ bl ∨ Handed S' σ σ' (InRegions bl) m m' b.1 b.2)
    (hswap : LiveSwap σ σ' bl (nb ++ tableNew tb tb'))
    (hw : WordAt m'.dmem (c.R + BitVec.ofNat 64 64) 8 (site c P σ l m.dmem).it.toNat) : AtSite c P σ' l tb' (own ++ nb) m'.dmem :=
  have H := SiteStep.of_swapT (own := own) hsc hG hstep hpost hgift hnew hswap
  h.step so H.1 so' hO hw H.2.1 H.2.2

/-- **`AtSite` for fewer blocks.** -/
theorem AtSite.sub (h : AtSite c P σ l tb lv d) (hs : ∀ b ∈ lv', b ∈ lv) : AtSite c P σ l tb lv' d :=
  { h with blks := fun b hb ↦ h.blks b (hs b hb) }

end

end ProverX64V3Clmul.Execute.SegRun.Top
