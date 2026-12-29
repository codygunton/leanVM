module

public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Pred.Going
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.HeldFree
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.EvCall
public import ProverX64V3Clmul.Execute.SegRun.Top.Prep.Call
public import ProverX64V3Clmul.Execute.SegRun.Top.Prep.Frame
public import ProverX64V3Clmul.Execute.SegRun.Top.PoolAt
public import ProverX64V3Clmul.Execute.SegRun.Top.Leave.PreOf
public import ProverX64V3Clmul.Execute.SegRun.Top.Sofar.Swap

/-!
# `segments::run`'s serial part (x86-64): the model's side of `predict`'s steps

`PCore`: what every cut of `predict` has of the runtime, the blocks and the objects, for a loop's state
(`w`, `es`, `bl`, `tb`) and the function's own live blocks `own`:

- `PCore.pre`: `segments::run`'s precondition there;
- `PCore.wrote`: across writes on the stack and into own blocks; `PCore.leaf`: across a walk's leaf;
- `PCore.swap`: across a call that takes back own blocks and hands out others (`free`, `grow_one`).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial.Pred

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Hints (tableLabel tableBytes GPowHdr TableMem DlogTableAt tableNew OffTable inRange_off0)
open ProverX64V3Clmul.Execute.ExecOnce (segRunFrame SegRunPre)
open ProverX64V3Clmul.Execute.WalkMem (walkFrame)
open ProverX64V3Clmul.Execute.SegRun.Top.Leave (Going EntryPre)
open ProverAsm.Commit.X64 (InRange.exists not_inRange_of_apart')

@[expose] public section

/-- **The runtime, the blocks and the objects in `predict`**, memory `d`: the function's own live blocks
`own`, the objects at the state `w` with the steps `es` in the blocks `bl`. -/
structure PCore [Host] (c : Ctx) (w : WalkState GPow) (es : List ProverAsm.Model.Trace.Emit)
    (bl own : List Region) (tb : Option GPowHdr) (σ : RtState) (d : DataMem) : Prop where
  sofar : Sofar c σ (bl ++ own) tb d
  apart : Disjoint (bl ++ own)
  site : PoolAt c σ tb (bl ++ own) d
  going : Going c w es bl σ tb d

/-- **What a step leaves**, the runtime from `σ` to `σ'`: every safe byte off the blocks `bs` as it was, and safe. -/
def Same [Host] (c : Ctx) (σ σ' : RtState) (bs : List Region) (d d' : DataMem) : Prop :=
  ∀ p, Safe c σ d p → ¬ InRegions bs p → Safe c σ' d' p ∧ d'.get? p = d.get? p

end

public section

variable [Host] {c : Ctx} {w : WalkState GPow} {es : List ProverAsm.Model.Trace.Emit}
  {bl own : List Region} {tb : Option GPowHdr} {σ σ' : RtState} {d d' : DataMem}

omit [Host] in
/-- One byte. -/
theorem self1 (a : BitVec 64) : InRange a 1 a := by simp [InRange]

/-- Two steps in turn. -/
theorem Same.trans {σ1 σ2 : RtState} {bs bs' : List Region} {d1 d2 : DataMem} (h : Same c σ σ1 bs d d1)
    (h' : Same c σ1 σ2 bs' d1 d2) : Same c σ σ2 (bs ++ bs') d d2 := fun p hp hb ↦ by
  obtain ⟨h1, h2⟩ := h p hp fun ⟨r, hr, hin⟩ ↦ hb ⟨r, List.mem_append_left _ hr, hin⟩
  obtain ⟨h3, h4⟩ := h' p h1 fun ⟨r, hr, hin⟩ ↦ hb ⟨r, List.mem_append_right _ hr, hin⟩
  exact ⟨h3, h4.trans h2⟩

/-- A step that leaves everything off the call's stack. -/
theorem Same.of_off (hk : Kept d d') (h : ∀ p, ¬ scratchRet c.m0 (c.S + segRunFrame) p → d'.get? p = d.get? p) :
    Same c σ σ [] d d' := fun p hp _ ↦ ⟨⟨⟨hp.1.1, hk p hp.1.2⟩, hp.2⟩, h p hp.2⟩

/-- More blocks. -/
theorem Same.mono {bs bs' : List Region} (h : Same c σ σ' bs d d') (hb : ∀ b ∈ bs, b ∈ bs') :
    Same c σ σ' bs' d d' := fun p hp hn ↦ h p hp fun ⟨r, hr, hin⟩ ↦ hn ⟨r, hb r hr, hin⟩

/-- **`segments::run`'s precondition.** -/
theorem PCore.pre (h : PCore c w es bl own tb σ d) (hpre : EntryPre c) (hL : Layout c) :
    SegRunPre c.K c.E c.rt c.S σ c.plan c.prog c.threads w es bl tb (c.virt d) :=
  Leave.pre_of hpre hL h.sofar (Leave.StatOff.of_sofar h.sofar) h.going
    (LoopEntry.disjoint_append_iff.mp h.apart).1.2

/-- An own block's bytes are none of another own block's. -/
theorem PCore.pos (h : PCore c w es bl own tb σ d) {b : Region} (hb : b ∈ bl ++ own) : 0 < b.2 :=
  (h.sofar.apart.2.2 b (h.sofar.live_of_lv hb)).2.2.2.2.1

/-- The own blocks in another order. -/
theorem PCore.perm {own' : List Region} (h : PCore c w es bl own tb σ d) (hp : own'.Perm own) :
    PCore c w es bl own' tb σ d := by
  have hP : (bl ++ own').Perm (bl ++ own) := List.Perm.append_left _ hp
  refine ⟨Merge.Sofar.congr h.sofar fun b ↦ hP.mem_iff, ⟨fun b hb ↦ h.apart.1 b (hP.mem_iff.1 hb), ?_⟩,
    h.site.sub fun b hb ↦ hP.mem_iff.1 hb, h.going⟩
  exact (List.Perm.pairwise_iff (fun h ↦ ProverX64V3Clmul.KeccakGkr.apart_symm h) hP).2 h.apart.2

/-- **Across writes** on the call's stack and into the own blocks `ws`, the frame's word `64` left alone. -/
theorem PCore.wrote (h : PCore c w es bl own tb σ d) (hL : Layout c)
    {ws : List Region} (hws : ∀ b ∈ ws, b ∈ own) (hk : Kept d d')
    (hso : SameOutside d d' fun p ↦ scratch c.m0 (c.S + segRunFrame) p ∨ InRegions ws p)
    (h64 : WordAt d' (c.R + BitVec.ofNat 64 64) 8 (itOf c).toNat) :
    PCore c w es bl own tb σ d' := by
  have hW : ∀ p, scratch c.m0 (c.S + segRunFrame) p ∨ InRegions ws p → Wable c (bl ++ own) p :=
    fun p hp ↦ hp.imp_right fun ⟨b, hb, hin⟩ ↦
      ⟨b, List.mem_append_right _ (List.mem_append_right _ (hws b hb)), hin⟩
  have hs' := h.sofar.write hW hso hk
  exact ⟨hs', h.apart, h.site.write hL h.sofar hs' hW (fun p hp hq ↦ hp.elim (fun hp ↦ (h.sofar.mem_byte hL hq).1.2 (scratchRet_of_scratch hp))
      fun ⟨b, hb, hin⟩ ↦ (h.sofar.mem_byte hL hq).2 b (List.mem_append_right _ (hws b hb)) hin) hso hk h64,
    h.going.step hL h.sofar h.apart hws
      (fun p hp hw ↦ hso p fun hc ↦ hc.elim (fun hc ↦ hp.2 (scratchRet_of_scratch hc)) hw)
      (fun p hp ↦ .inl hp) (fun b hb ↦ .inl hb) fun b hb ↦ (h.sofar.apart.2.2 b hb).2.2.2.2.1⟩

/-- **Across a walk's leaf** that writes the frame only, its word `64` left alone. -/
theorem PCore.leaf (h : PCore c w es bl own tb σ d) (hL : Layout c)
    {lim : List (Nat × Nat × Nat)} (hl : Prep.Leaf c σ (bl ++ own) tb lim d d')
    (h64 : (lim.all fun q ↦ decide (q.2.2 ≤ 72 ∨ 80 ≤ q.2.1)) = true) :
    PCore c w es bl own tb σ d' :=
  ⟨hl.sofar, h.apart, h.site.leaf hL h.sofar hl h64,
    h.going.step hL h.sofar h.apart (ws := []) (fun _ hb ↦ absurd hb List.not_mem_nil)
      (fun p hp _ ↦ hl.out p hp.2) (fun _ hp ↦ .inl hp) (fun _ hb ↦ .inl hb)
      fun b hb ↦ (h.sofar.apart.2.2 b hb).2.2.2.2.1⟩

/-- **`TABLE` across a call** that leaves every safe byte off own blocks `bs` alone. -/
theorem PCore.table (h : PCore c w es bl own tb σ d) (hpre : EntryPre c) {bs : List Region}
    (hbs : ∀ b ∈ bs, b ∈ own) (hsame : ∀ p, Safe c σ d p → ¬ InRegions bs p → d'.get? p = d.get? p)
    (hown : ∀ p, σ'.own p → σ.own p ∨ (d.get? p).isNone ∨ InRegions bs p)
    (hlive : ∀ b ∈ σ.live, b ∉ bs → b ∈ σ'.live) : DlogTableAt σ' d' tb := by
  have ht := (h.sofar.table _ hpre.table.1).1
  have hlv : ∀ b ∈ bs, b ∈ bl ++ own := fun b hb ↦ List.mem_append_right _ (hbs b hb)
  have hnw : ∀ b ∈ σ.live, NoWrap b.1 b.2 := fun b hb ↦ (h.sofar.apart.2.2 b hb).2.1
  have hT : ∀ p, InRange (addrOf tableLabel) tableBytes p → Safe c σ d p ∧ ¬ InRegions bs p :=
    fun p hp ↦ by
      obtain ⟨i, hi, rfl⟩ := InRange.exists hp
      refine ⟨⟨⟨ht.2.2.1 _ ⟨_, List.mem_singleton_self _, hp⟩, ht.1 i hi⟩,
        not_inRange_of_apart' hpre.table.2.1 ht.2.1 h.sofar.stack_noWrap hp⟩, fun ⟨b, hb, hin⟩ ↦ ?_⟩
      exact not_inRange_of_apart' ((h.sofar.fresh b (hlv b hb)).2.2.1 b (List.mem_singleton_self _)).1
        (hnw b (h.sofar.live_of_lv (hlv b hb))) ht.2.1 hin hp
  have hB : ∀ g, tb = some g → ∀ x ∈ g.blocks ProverAsm.Model.Hints.babyTable, x ∈ σ.live ∧
      ∀ b ∈ bs, Apart b.1 b.2 x.1 x.2 := fun g e x hx ↦
    ⟨table_live ht e hx, fun b hb ↦
      ((h.sofar.fresh b (hlv b hb)).2.2.1 b (List.mem_singleton_self _)).2 g e x hx⟩
  refine DlogTableAt.swap (DlogTableAt.of_agree ht fun p hp ↦ ?_) (fun p hp ho ↦ ?_) fun g e x hx ↦ ?_
  · rcases hp with hp | ⟨g, e, x, hx, hp⟩
    · exact hsame p (hT p hp).1 (hT p hp).2
    · obtain ⟨hxl, hxb⟩ := hB g e x hx
      exact hsame p (h.sofar.live_safe hxl hp) fun ⟨b, hb, hin⟩ ↦
        not_inRange_of_apart' (hxb b hb) (hnw b (h.sofar.live_of_lv (hlv b hb))) (hnw x hxl) hin hp
  · obtain ⟨r, hr, hin⟩ := hp
    rw [List.mem_singleton] at hr
    subst hr
    obtain ⟨⟨⟨h1, h2⟩, -⟩, h3⟩ := hT p hin
    rcases hown p ho with h' | h' | h'
    · exact h1 h'
    · exact isSome_isNone h2 h'
    · exact h3 h'
  · obtain ⟨hxl, hxb⟩ := hB g e x hx
    refine hlive x hxl fun hb ↦ ?_
    have h1 := hxb x hb
    have h2 := (h.sofar.apart.2.2 x hxl).2.2.2.2.1
    unfold Apart at h1
    omega

end

/-! ## Calls that swap own blocks -/

public section

variable [Host] {c : Ctx} {w : WalkState GPow} {es : List ProverAsm.Model.Trace.Emit}
  {bl L1 bs L2 nb : List Region} {tb : Option GPowHdr} {σ σ' : RtState} {m m' : MachineData}

/-- **Across a call that takes back the own blocks `bs` and hands out `nb`** in their place: the call may write
the frame's 16 bytes at `R + 1024` (a `RawVecInner`) too. Then: every safe byte off `bs` is the same. -/
theorem PCore.swap (h : PCore c w es bl (L1 ++ (bs ++ L2)) tb σ m.dmem) (hpre : EntryPre c) (hL : Layout c)
    (hrsp : rspOf m = c.R - 8#64) {G : BitVec 64 → Prop}
    (hG : ∀ p, G p → InRange (c.R + BitVec.ofNat 64 1024) 16 p ∨ InRegions bs p)
    (hpost : RtPostRel c.rt (c.S + walkFrame) σ σ' G (InRegions bs) m m')
    (hgift : ∀ p, σ'.own p → σ.own p ∨ (m.dmem.get? p).isNone ∨ InRegions bs p)
    (hhole : HoleKept m m') (hdisj : Disjoint nb)
    (hnew : ∀ b ∈ nb, b ∈ bs ∨ Handed (c.S + walkFrame) σ σ' (InRegions bs) m m' b.1 b.2)
    (hswap : LiveSwap σ σ' bs nb) :
    PCore c w es bl (L1 ++ (nb ++ L2)) tb σ' m'.dmem ∧ Same c σ σ' bs m.dmem m'.dmem := by
  have hso := h.sofar
  have hbo : ∀ b ∈ bs, b ∈ L1 ++ (bs ++ L2) := fun b hb ↦
    List.mem_append_right _ (List.mem_append_left _ hb)
  -- the other blocks
  have hnd : ∀ b ∈ bl ++ L1 ++ L2, b ∈ bl ++ (L1 ++ (bs ++ L2)) ∧ b ∉ bs := by
    have h1 := h.apart.2
    rw [List.pairwise_append] at h1
    obtain ⟨-, h2, h3⟩ := h1
    rw [List.pairwise_append] at h2
    obtain ⟨-, h4, h5⟩ := h2
    rw [List.pairwise_append] at h4
    have key : ∀ b ∈ bl ++ (L1 ++ (bs ++ L2)), ¬ Apart b.1 b.2 b.1 b.2 := fun b hb ha ↦ by
      have := h.pos hb
      unfold Apart at ha
      omega
    intro b hb
    simp only [List.mem_append] at hb
    rcases hb with (hb | hb) | hb
    · exact ⟨by simp [hb], fun hc ↦ key b (by simp [hb]) (h3 b hb b (by simp [hc]))⟩
    · exact ⟨by simp [hb], fun hc ↦ key b (by simp [hb]) (h5 b hb b (by simp [hc]))⟩
    · exact ⟨by simp [hb], fun hc ↦ key b (by simp [hb]) (h4.2.2 b hc b hb)⟩
  have hsame : ∀ p, Safe c σ m.dmem p → ¬ InRegions bs p → m'.dmem.get? p = m.dmem.get? p :=
    fun p hp hb ↦ hpost.2.2.2.1 p fun hc ↦ by
      rcases hc with hc | hc | hc | hc
      · exact hp.1.1 hc
      · exact hp.2 (scratchRet_of_scratch (scratch_callee hrsp hc))
      · exact (hG p hc).elim (fun h' ↦ hp.2 (Prep.win_stack hso (by decide) h')) hb
      · exact isSome_isNone hp.1.2 hc
  have ht' := h.table hpre hbo hsame hgift fun b hb hn ↦ (hswap b).2 (.inl ⟨hb, hn⟩)
  have hsoP : Sofar c σ (bs ++ (bl ++ L1 ++ L2)) tb m.dmem := Merge.Sofar.congr hso fun b ↦ by
    simp only [List.mem_append]; tauto
  have hGw : ∀ p, G p → Wable c (bs ++ (bl ++ L1 ++ L2)) p ∨ TableMem tb p := fun p hp ↦ .inl <|
    (hG p hp).elim (fun h' ↦ Prep.win_wable hso (by decide) h' _) fun ⟨b, hb, hin⟩ ↦
      .inr ⟨b, List.mem_append_right _ (List.mem_append_left _ hb), hin⟩
  have hsc : ∀ p, scratch m (c.S + walkFrame) p → scratch c.m0 (c.S + segRunFrame) p := fun p hp ↦
    scratch_callee hrsp hp
  have htn : tableNew tb tb = [] := by cases tb <;> rfl
  have hswap' : LiveSwap σ σ' bs (nb ++ tableNew tb tb) := by rw [htn, List.append_nil]; exact hswap
  have hnew' : ∀ b ∈ nb ++ tableNew tb tb, b ∈ bs ∨
      Handed (c.S + walkFrame) σ σ' (InRegions bs) m m' b.1 b.2 := by
    rw [htn, List.append_nil]; exact hnew
  have hso' : Sofar c σ' ((bl ++ L1 ++ L2) ++ nb) tb m'.dmem :=
    hsoP.swapT hL rfl (fun p hp ↦ scratchRet_of_scratch (c.call_scratch (c.callStk_of_scratchRet hrsp hp)))
      hsc hGw hpre.table.1 (fun b hb ↦ (hnd b hb).2) (fun _ ↦ rfl) ht' hso.tabReads hpost hgift hhole
      (by rw [htn, List.append_nil]; exact hdisj) hnew' hswap'
  have h64 : WordAt m'.dmem (c.R + BitVec.ofNat 64 64) 8 (itOf c).toNat :=
    h.site.inTask.of_agree fun i hi ↦ Prep.call_win hso hrsp hpost (o := 64) (n := 8) (by decide)
      (fun i hi hc ↦ (hG _ hc).elim (fun h' ↦ by
        have e1 := Prep.win_toNat hL (o := 64 + i) (by omega)
        have e2 := Prep.win_toNat hL (o := 1024) (by decide)
        rw [ProverX64V3Clmul.Runtime.inRange_iff (Prep.win_noWrap hL (by decide) (by decide)), e1, e2] at h'
        omega) fun ⟨b, hb, hin⟩ ↦
        (hso.live_safe (hso.live_of_lv (List.mem_append_right _ (hbo b hb))) hin).2
          (Prep.win_stack hso (a := 64 + i) (n := 1) (by omega) (self1 _))) (inRange_off0 hi)
  have hsi' := (h.site.sub (lv' := bs ++ (bl ++ L1 ++ L2)) fun b hb ↦ by
    simp only [List.mem_append] at hb ⊢; tauto).swapT hL hsoP hso' hsc hGw (fun _ ↦ rfl) hpost hgift hnew'
      hswap' h64 (.of_same fun q hq ↦ hsame q (hso.mem_byte hL hq).1 fun ⟨b, hb, hin⟩ ↦ (hso.mem_byte hL hq).2 b (List.mem_append_right _ (hbo b hb)) hin)
  have hmem : ∀ b, b ∈ bl ++ (L1 ++ (nb ++ L2)) ↔ b ∈ (bl ++ L1 ++ L2) ++ nb := fun b ↦ by
    simp only [List.mem_append]; tauto
  have hs2 : Sofar c σ' (bl ++ (L1 ++ (nb ++ L2))) tb m'.dmem := Merge.Sofar.congr hso' hmem
  -- the new block is none of the others
  have hne : ∀ b ∈ nb, ∀ x ∈ bl ++ L1 ++ L2, b ≠ x := fun b hb x hx e ↦ by
    subst e
    obtain ⟨h1, h2⟩ := hnd b hx
    rcases hnew b hb with h' | h'
    · exact h2 h'
    · have hp := h.pos h1
      have hl := hso.live_of_lv h1
      have hs := hso.live_safe hl (p := b.1 + BitVec.ofNat 64 0) (inRange_off0 hp)
      rcases (h'.2.2 0 hp).1 with h' | h' | ⟨y, hy, hin⟩
      · exact hs.1.1 h'
      · exact isSome_isNone hs.1.2 h'
      · have hyl := hso.live_of_lv (List.mem_append_right bl (hbo y hy))
        exact not_inRange_of_apart' (apart_of_ne hso.apart.2.1 hl hyl fun e ↦ h2 (e ▸ hy))
          (hso.apart.2.2 b hl).2.1 (hso.apart.2.2 y hyl).2.1 (inRange_off0 hp) hin
  have hlx : ∀ b ∈ bl ++ (L1 ++ (nb ++ L2)), b ∈ σ'.live := fun b hb ↦ hs2.live_of_lv hb
  have hap2 : Disjoint (bl ++ (L1 ++ (nb ++ L2))) := by
    refine ⟨fun b hb ↦ (hs2.apart.2.2 b (hlx b hb)).2.1, ?_⟩
    have h1 := h.apart.2
    rw [List.pairwise_append] at h1 ⊢
    obtain ⟨p1, h2, h3⟩ := h1
    rw [List.pairwise_append] at h2 ⊢
    obtain ⟨p2, h4, h5⟩ := h2
    rw [List.pairwise_append] at h4 ⊢
    have hx : ∀ b ∈ nb, ∀ x ∈ bl ++ L1 ++ L2, Apart b.1 b.2 x.1 x.2 := fun b hb x hx ↦
      apart_of_ne hs2.apart.2.1 (hlx b (by simp [hb]))
        (hlx x (by simp only [List.mem_append] at hx ⊢; tauto)) (hne b hb x hx)
    refine ⟨p1, ⟨p2, ⟨hdisj.2, h4.2.1, fun a ha b hb ↦ hx a ha b (by simp [hb])⟩, fun a ha b hb ↦ ?_⟩,
      fun a ha b hb ↦ ?_⟩
    · rcases List.mem_append.mp hb with hb | hb
      · exact ProverX64V3Clmul.KeccakGkr.apart_symm (hx b hb a (by simp [ha]))
      · exact h5 a ha b (by simp [hb])
    · simp only [List.mem_append] at hb
      rcases hb with hb | hb | hb
      · exact h3 a ha b (by simp [hb])
      · exact ProverX64V3Clmul.KeccakGkr.apart_symm (hx b hb a (by simp [ha]))
      · exact h3 a ha b (by simp [hb])
  refine ⟨⟨hs2, hap2, hsi'.sub fun b hb ↦ (hmem b).1 hb,
    h.going.step hL hso h.apart hbo hsame hgift (fun b hb ↦ ?_) fun b hb ↦
      (hs2.apart.2.2 b hb).2.2.2.2.1⟩, fun p hp hb ↦ ⟨⟨⟨fun ho ↦ ?_, ?_⟩, hp.2⟩, hsame p hp hb⟩⟩
  rotate_left
  · rcases hgift p ho with h' | h' | h'
    · exact hp.1.1 h'
    · exact isSome_isNone hp.1.2 h'
    · exact hb h'
  · rw [hsame p hp hb]
    exact hp.1.2
  rcases (hswap b).1 hb with h' | h'
  · exact .inl h'.1
  · refine .inr fun p hp ↦ ?_
    rcases hnew b h' with h'' | h''
    · exact .inr (.inr ⟨b, h'', hp⟩)
    · obtain ⟨i, hi, rfl⟩ := InRange.exists hp
      exact (h''.2.2 i hi).1

end

end ProverX64V3Clmul.Execute.SegRun.Top.Serial.Pred
