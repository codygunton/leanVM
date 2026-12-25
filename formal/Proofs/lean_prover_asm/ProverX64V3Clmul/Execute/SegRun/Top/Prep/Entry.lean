module

public import ProverX64V3Clmul.Execute.SegRun.Top.Prep.Cuts
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.HeadStep
public import ProverX64V3Clmul.Execute.SegRun.Top.Sofar.Free

/-!
# `segments::run`'s dispatch's preparation (x86-64): from the cut `Ready` to its template

`at2_ready`: the machine at `Top.Ready` (`1873`) is at part (b)'s first template `cReady`
(`Prep.Cuts`), with the shared ghosts (`baseGhosts`) and the part's own (`prepOwn`: `memcpy`'s GOT
slot, `segs`, the bounds' pointer and length, `&bounds[segs]`, the `Mem`'s pages' count and
pointer), for any facts `P` that hold there.

The template's own regions: `memcpy`'s GOT slot (a runtime symbol's: `GotSlots`; off the call's
stack, `GotOffStack`; none of the objects' bytes, which the call writes and are `OffGot`,
`Sofar.wOk`), and `bounds[0]`, `bounds[segs]`, windows of the bounds' block, one of the function's
own (`Ready.bounds`, `Ready.ownLive`), apart from the frame (`Sofar.stackLive`) and the objects
(`Sofar.objsLive`), so from every base region (`Merge.apart_base`). All three are read-only.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Prep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region Disjoint)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Prediction Arg segmentCount)
open ProverX64V3Clmul.Hints (get?_of_wordAt byteOf_eq' GPowHdr)
open ProverX64V3Clmul.Execute.ExecOnce (segRunFrame)
open ProverX64V3Clmul.Execute.SegRun.Top.Merge (apart_base out_of_apart win_toNat noWrap_win mapped_win
  apart_win inRange_win apart_swap get?_word)
open ProverX64V3Clmul.Trace (apart_of_not_inRange ofNat_toNat')

/-- `omega` with `2 ^ 64` generalized (rule 34). -/
local macro "omega64" : tactic => `(tactic| (generalize (2 : Nat) ^ 64 = N at *; omega))

@[expose] public section

/-- **Part (b)'s own ghosts** at memory `d`, with `segs` and the bounds' pointer `bp`: `memcpy`'s
GOT slot (45), `segs` (46), `bp` (47), `segs + 1` (48), `&bounds[segs]` (49), the `Mem`'s pages'
count and pointer (55, 56). -/
def prepOwn [Kraken.Labels] (c : Ctx) (d : DataMem) (segs : Nat) (bp : BitVec 64) (k : Nat) :
    BitVec 64 :=
  if k = 45 then gotAddr "memcpy" else if k = 46 then BitVec.ofNat 64 segs
  else if k = 47 then bp else if k = 48 then BitVec.ofNat 64 (segs + 1)
  else if k = 49 then BinOp.apply .add .W64 bp (BinOp.apply .mul .W64 (BitVec.ofNat 64 segs)
    (BitVec.ofNat 64 8))
  else if k = 55 then BitVec.ofNat 64 (wordOf d (c.ma + BitVec.ofNat 64 16) 8)
  else if k = 56 then BitVec.ofNat 64 (wordOf d (c.ma + BitVec.ofNat 64 8) 8)
  else 0

end

public section

variable [Host] {c : Ctx}

/-- The frame's byte at body offset `o` (region `0`'s `o + 8`). -/
theorem frAt (c : Ctx) (o : Nat) : c.R - 8#64 + BitVec.ofNat 64 (o + 8) = c.R + BitVec.ofNat 64 o := by
  rw [BitVec.ofNat_add, BitVec.add_comm (BitVec.ofNat 64 o), ← BitVec.add_assoc, BitVec.sub_add_cancel]

/-- **A word of the frame at body offset `o`** as a template's word at region `0`'s `o + 8`. -/
theorem frame_word_byte {d : DataMem} {o o8 v i : Nat} (ho : o8 = o + 8)
    (hw : WordAt d (c.R + BitVec.ofNat 64 o) 8 v) (hv : v < 2 ^ 64) (hi : i < 8) :
    d.get? (c.R - 8#64 + BitVec.ofNat 64 (o8 + i)) =
      some (Sym.byteOf (BitVec.ofNat 64 v) i) := by
  subst ho
  have e : c.R - 8#64 + BitVec.ofNat 64 (o + 8 + i) =
      c.R + BitVec.ofNat 64 o + BitVec.ofNat 64 i := by
    rw [BitVec.ofNat_add (o + 8), ← BitVec.add_assoc, frAt]
  rw [e, get?_of_wordAt hw hi, byteOf_eq', BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv]

/-- **The frame is the call's stack with its return address** (`scratchRet` of the entry). -/
theorem frame_scratchRet {σ : RtState} {lv : List Region} {tb : Option GPowHdr} {d : DataMem}
    (h : Sofar c σ lv tb d) {q : BitVec 64} (hq : InRange (c.R - 8#64) 2456 q) :
    scratchRet c.m0 (c.S + segRunFrame) q := by
  obtain ⟨hsb, hR8, -, h3, h4⟩ := h.toNats
  have hn := segRunFrame_eq
  unfold NoWrap at h4
  have hR8' : (c.R - 8#64).toNat + 2456 ≤ 2 ^ 64 := by rw [hR8]; omega64
  rw [ProverX64V3Clmul.Runtime.inRange_iff hR8', hR8] at hq
  unfold scratchRet
  have hsb' : (rspOf c.m0 - BitVec.ofNat 64 (c.S + segRunFrame)).toNat =
      (rspOf c.m0).toNat - (c.S + segRunFrame) := hsb
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [hsb']; omega64), hsb']
  omega64

/-- **A live block is apart from the frame** (`Sofar.stackLive`: off the call's stack). -/
theorem frame_apart_live {σ : RtState} {lv : List Region} {tb : Option GPowHdr} {d : DataMem}
    (h : Sofar c σ lv tb d) {x : Region} (hx : x ∈ σ.live) :
    Apart (c.R - 8#64) 2456 x.1 x.2 := by
  obtain ⟨-, hnw, -, hlt, hpos, -⟩ := h.apart.2.2 x hx
  obtain ⟨hsb, -, -, h3, h4⟩ := h.toNats
  have hsl := h.stackLive x hx
  have hsb' : (rspOf c.m0 - BitVec.ofNat 64 (c.S + segRunFrame)).toNat =
      (rspOf c.m0).toNat - (c.S + segRunFrame) := hsb
  unfold NoWrap at h4
  have hnwS : NoWrap (rspOf c.m0 - BitVec.ofNat 64 (c.S + segRunFrame)) (c.S + segRunFrame + 8) := by
    unfold NoWrap; rw [hsb']; omega64
  refine apart_of_not_inRange (by decide) hpos fun i hi hin ↦ ?_
  have hs := frame_scratchRet h hin
  unfold scratchRet at hs
  exact notInRange_of_apart hsl hnw hnwS (inRange_of_lt (lt_of_lt_of_le hlt (by norm_num)) hi) hs

/-- **`memcpy`'s GOT slot is apart from the writable regions**: from the frame (`GotOffStack`) and
the objects (`OffGot` of what the call writes, `Sofar.wOk`). -/
theorem got_apart_wrs {σ : RtState} {lv : List Region} {tb : Option GPowHdr} {d : DataMem}
    (h : Sofar c σ lv tb d) {l : Label} (hl : l ∈ runtimeSyms) :
    ∀ v ∈ wrs c, Apart v.1 v.2 (gotAddr l) 8 := by
  have hoff : ∀ r ∈ objRegions c, ∀ i < 8, ¬ InRange r.1 r.2 (gotAddr l + BitVec.ofNat 64 i) :=
    fun r hr i hi hin ↦ (h.wOk _ (.inr ⟨r, List.mem_append_left _ hr, hin⟩)).2.2.2.1 l hl i hi rfl
  have hgos := h.rtPre.2.2.2.2.2
  intro v hv
  simp only [wrs, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl
  · exact apart_of_not_inRange (by simp) (by decide) fun i hi hin ↦
      hgos l hl i hi (frame_scratchRet h hin)
  · exact apart_of_not_inRange (by simp) (by decide) (hoff _ List.mem_cons_self)
  · exact apart_of_not_inRange (by simp) (by decide)
      (hoff _ (List.mem_cons_of_mem _ List.mem_cons_self))
  · exact apart_of_not_inRange (by simp) (by decide)
      (hoff _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  · exact apart_of_not_inRange (by simp) (by decide)
      (hoff _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        List.mem_cons_self))))

/-- **A live block is apart from the writable regions**: from the frame (`frame_apart_live`) and the
objects (`Sofar.objsLive`). -/
theorem live_apart_wrs {σ : RtState} {lv : List Region} {tb : Option GPowHdr} {d : DataMem}
    (h : Sofar c σ lv tb d) {x : Region} (hx : x ∈ σ.live) :
    ∀ v ∈ wrs c, Apart v.1 v.2 x.1 x.2 := by
  intro v hv
  simp only [wrs, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl
  · exact frame_apart_live h hx
  · exact h.objsLive _ List.mem_cons_self x hx
  · exact h.objsLive _ (List.mem_cons_of_mem _ List.mem_cons_self) x hx
  · exact h.objsLive _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) x hx
  · exact h.objsLive _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      List.mem_cons_self))) x hx

/-- **A region apart from the writable regions is apart from every writable base region**, in a
template's order (region first). -/
theorem apart_wIdx {X : Region} (hX : ∀ v ∈ wrs c, Apart v.1 v.2 X.1 X.2) {r : Nat} (hr : r ∈ wIdx)
    {b : Region} (hb : (baseRegions c)[r]? = some b) : Apart X.1 X.2 b.1 b.2 :=
  apart_swap (hX b (wrs_of_wIdx hr hb))

/-- **The part's first template, from `Ready`**: from `Ready` (`1873`), the machine is at `cReady`
with the shared ghosts and the part's own (`prepOwn`), for facts `P` that hold at every such
choice with `IN_TASK` at `it` (`HeadSlots`) and the bounds' pointer `bp` at the frame's word `112`
(and in RBX). -/
theorem at2_ready {s t yp : WalkState GPow} {p : Prediction Arg} {n : Nat}
    {es' : List ProverAsm.Model.Trace.Emit} {bl own : List Region} {σ : RtState}
    {tb : Option GPowHdr} {st : MachineState} (hL : Layout c)
    (hR : Ready c s t yp p n es' bl own σ tb st)
    {P : (Nat → BitVec 64) → MachineData → Prop}
    (hP : ∀ it bp, HeadSlots c it st.data.dmem →
      WordAt st.data.dmem (c.R + 112#64) 8 bp.toNat → reg st.data .rbx = bp →
      P (baseGhosts c it (prepOwn c st.data.dmem (segmentCount n c.threads) bp)) st.data) :
    ∃ g, At2 c.k c.m0 Serial.frameSize (Out c) NoH cReady P g st := by
  obtain ⟨it, hs⟩ := hR.slots
  obtain ⟨bp, hbp, h80, -, hbo, hrbx⟩ := hR.bounds
  set d := st.data.dmem with hd
  set L := segmentCount n c.threads with hL'
  set g := baseGhosts c it (prepOwn c d L bp) with hgdef
  have hg : BaseG c it g := baseG_baseGhosts c it _
  have hso := hR.base.sofar
  have h72 := hR.segs
  have hLlt : L < 2 ^ 64 := Merge.wordAt8_lt h72
  have hL1lt : L + 1 < 2 ^ 64 := Merge.wordAt8_lt h80
  have hmM : Mapped d c.ma 768 := hR.pre.objsMapped.1
  -- the bounds' block, one of the function's own, and its two windows
  have hσB : (bp, 8 * (L + 1)) ∈ σ.live := (hR.ownLive _ hbo).1
  obtain ⟨hmB, hnwB, -, hltB, -, -⟩ := hso.apart.2.2 _ hσB
  have hwB := live_apart_wrs hso hσB
  have hBlt : 8 * (L + 1) < 2 ^ 64 := lt_of_lt_of_le hltB (by norm_num)
  have e0 : bp + BitVec.ofNat 64 0 = bp := BitVec.add_zero bp
  have hlast : BinOp.apply .add .W64 bp (BinOp.apply .mul .W64 (BitVec.ofNat 64 L)
      (BitVec.ofNat 64 8)) = bp + BitVec.ofNat 64 (8 * L) := by
    rw [ProverX64V3Clmul.Trace.mul_apply, ProverX64V3Clmul.Trace.add_apply, Nat.mul_comm]
  have hW0 : 0 + 8 ≤ 8 * (L + 1) := by omega
  have hWL : 8 * L + 8 ≤ 8 * (L + 1) := by omega
  -- `memcpy`'s GOT slot
  have hml : "memcpy" ∈ runtimeSyms := by decide
  obtain ⟨hgw, hgnw, -⟩ := hso.got.1 "memcpy" hml
  have hwG := got_apart_wrs hso hml
  -- the template's regions and environment
  have hRg : cReady.regions g = baseRegions c ++ [(g 45, 8), (g 47, 8), (g 49, 8)] :=
    hg.regions 1873 [(.rbx, .var 47)] (pw ++ []) [(45, 8), (47, 8), (49, 8)]
      [(.var 47, 14, 0), (lastAt, 15, 0)] (13 :: [14, 15]) [] [] 1880 [(gotLabel "memcpy", 13)] [] []
  have g45 : g 45 = gotAddr "memcpy" := by rw [hgdef, baseGhosts_own (by decide)]; simp [prepOwn]
  have g46 : g 46 = BitVec.ofNat 64 L := by rw [hgdef, baseGhosts_own (by decide)]; simp [prepOwn]
  have g47 : g 47 = bp := by rw [hgdef, baseGhosts_own (by decide)]; simp [prepOwn]
  have g48 : g 48 = BitVec.ofNat 64 (L + 1) := by
    rw [hgdef, baseGhosts_own (by decide)]; simp [prepOwn]
  have g49 : g 49 = bp + BitVec.ofNat 64 (8 * L) := by
    rw [hgdef, baseGhosts_own (by decide), ← hlast]; simp [prepOwn]
  have g55 : g 55 = BitVec.ofNat 64 (wordOf d (c.ma + BitVec.ofNat 64 16) 8) := by
    rw [hgdef, baseGhosts_own (by decide)]; simp [prepOwn]
  have g56 : g 56 = BitVec.ofNat 64 (wordOf d (c.ma + BitVec.ofNat 64 8) 8) := by
    rw [hgdef, baseGhosts_own (by decide)]; simp [prepOwn]
  set E := cReady.envAt c.k g st.data with hE
  have hb0 : E.base 0 = c.R - 8#64 :=
    Env.base_eq (n := 2456) (show (cReady.regions g)[0]? = _ by rw [hRg]; rfl)
  have hb3 : E.base 3 = c.ma :=
    Env.base_eq (n := 768) (show (cReady.regions g)[3]? = _ by rw [hRg]; rfl)
  have hb13 : E.base 13 = gotAddr "memcpy" :=
    Env.base_eq (n := 8) (show (cReady.regions g)[13]? = _ by rw [hRg, g45]; rfl)
  have hb14 : E.base 14 = bp :=
    Env.base_eq (n := 8) (show (cReady.regions g)[14]? = _ by rw [hRg, g47]; rfl)
  have hb15 : E.base 15 = bp + BitVec.ofNat 64 (8 * L) :=
    Env.base_eq (n := 8) (show (cReady.regions g)[15]? = _ by rw [hRg, g49]; rfl)
  have ez : ∀ x : BitVec 64, x + BitVec.ofInt 64 0 = x := fun x ↦ BitVec.add_zero x
  refine ⟨g, at2_of_base hR.base hL hg hs (C := cReady) rfl (fun r hr ↦ by cases hr)
    (fun q hq ↦ ?_) ?_ ?_ (fun q hq ↦ by cases hq) (fun q hq ↦ by cases hq)
    (fun q hq ↦ ?_) ?_ (hP it bp hs hbp hrbx)⟩
  · -- RBX the bounds' pointer
    simp only [List.mem_singleton] at hq
    subst hq
    show reg st.data .rbx = g 47
    rw [g47, hrbx]
  · -- the words `pw` reads
    intro w hw i hi
    simp only [pw, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only at hi ⊢
    · rw [hb13, Nat.zero_add, get?_of_wordAt hgw hi, byteOf_eq']
      rfl
    · rw [hb0, show (Sym.var 46).eval E = g 46 from rfl, g46]
      exact frame_word_byte (o := 72) rfl h72 hLlt hi
    · rw [hb0, show (Sym.var 47).eval E = g 47 from rfl, g47]
      have := frame_word_byte (o := 112) (o8 := 120) rfl hbp bp.isLt hi
      rwa [ofNat_toNat'] at this
    · rw [hb0, show (Sym.var 48).eval E = g 48 from rfl, g48]
      exact frame_word_byte (o := 80) rfl h80 hL1lt hi
    · rw [hb3, show (Sym.var 56).eval E = g 56 from rfl, g56]
      exact get?_word (Merge.mapped_win hmM (by decide)) (by decide) hi
    · rw [hb3, show (Sym.var 55).eval E = g 55 from rfl, g55]
      exact get?_word (Merge.mapped_win hmM (by decide)) (by decide) hi
  · -- the aliases: `bounds[0]`, `bounds[segs]`
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · show g 47 = E.base 14 + BitVec.ofInt 64 0
      rw [hb14, ez, g47]
    · show BinOp.apply .add .W64 (g 47) (BinOp.apply .mul .W64 (g 46) (BitVec.ofNat 64 8)) =
        E.base 15 + BitVec.ofInt 64 0
      rw [hb15, ez, g47, g46, hlast]
  · -- `memcpy`'s GOT slot's label
    simp only [List.mem_singleton] at hq
    subst hq
    exact hb13
  · -- the template's own regions: the GOT slot, the bounds' windows; all read-only
    intro r b m hr hr'
    have hown : (r = 13 ∧ b = gotAddr "memcpy" ∧ m = 8) ∨ (r = 14 ∧ b = bp ∧ m = 8) ∨
        (r = 15 ∧ b = bp + BitVec.ofNat 64 (8 * L) ∧ m = 8) := by
      rw [hRg, List.getElem?_append_right (by rw [baseRegions_length]; exact hr),
        baseRegions_length, g45, g47, g49] at hr'
      rcases (show r - 13 = 0 ∨ r - 13 = 1 ∨ r - 13 = 2 ∨ 3 ≤ r - 13 by omega) with e | e | e | e
      · rw [e] at hr'
        simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hr'
        obtain ⟨rfl, rfl⟩ := hr'
        exact .inl ⟨by omega, rfl, rfl⟩
      · rw [e] at hr'
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
          Prod.mk.injEq] at hr'
        obtain ⟨rfl, rfl⟩ := hr'
        exact .inr (.inl ⟨by omega, rfl, rfl⟩)
      · rw [e] at hr'
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
          Prod.mk.injEq] at hr'
        obtain ⟨rfl, rfl⟩ := hr'
        exact .inr (.inr ⟨by omega, rfl, rfl⟩)
      · rw [List.getElem?_eq_none (by simp; omega)] at hr'; cases hr'
    have hro : r ∈ cReady.ro := by
      rcases hown with ⟨rfl, -, -⟩ | ⟨rfl, -, -⟩ | ⟨rfl, -, -⟩ <;> decide
    -- a region apart from the writable regions is apart from the others it must be
    have hapr : ∀ X : Region, (∀ v ∈ wrs c, Apart v.1 v.2 X.1 X.2) → ∀ r2 b2 n2, r2 ≠ r →
        (cReady.regions g)[r2]? = some (b2, n2) → (r ∉ cReady.ro ∨ r2 ∉ cReady.ro) →
        Apart X.1 X.2 b2 n2 := by
      intro X hap r2 b2 n2 _ h2 hor
      have hr2 : r2 ∉ cReady.ro := hor.resolve_left (not_not.mpr hro)
      by_cases hlt : r2 < 13
      · have hw : r2 ∈ wIdx := wIdx_of r2 hlt fun h ↦ hr2 (List.mem_append_left _ h)
        rw [hRg, List.getElem?_append_left (by rw [baseRegions_length]; exact hlt)] at h2
        exact apart_wIdx hap hw h2
      · exfalso
        apply hr2
        rw [hRg, List.getElem?_append_right (by rw [baseRegions_length]; omega),
          baseRegions_length] at h2
        rcases (show r2 - 13 = 0 ∨ r2 - 13 = 1 ∨ r2 - 13 = 2 ∨ 3 ≤ r2 - 13 by omega) with
          e | e | e | e
        · have : r2 = 13 := by omega
          subst this; decide
        · have : r2 = 14 := by omega
          subst this; decide
        · have : r2 = 15 := by omega
          subst this; decide
        · rw [List.getElem?_eq_none (by simp; omega)] at h2; cases h2
    have key : ∀ (X : Region), Mapped d X.1 X.2 → NoWrap X.1 X.2 → X.2 = 8 →
        (∀ v ∈ wrs c, Apart v.1 v.2 X.1 X.2) →
        Mapped d X.1 X.2 ∧ NoWrap X.1 X.2 ∧
        (∀ r2 b2 n2, r2 ≠ r → (cReady.regions g)[r2]? = some (b2, n2) →
          (r ∉ cReady.ro ∨ r2 ∉ cReady.ro) → Apart X.1 X.2 b2 n2) ∧
        ∀ j < X.2, Out c (X.1 + BitVec.ofNat 64 j) ∨ c.m0.dmem.get? (X.1 + BitVec.ofNat 64 j) = none :=
      fun X hm hnw h8 hap ↦ ⟨hm, hnw, hapr X hap,
        fun j hj ↦ .inl (out_of_apart hL hnw hap (inRange_of_lt (by rw [h8]; decide) hj))⟩
    rcases hown with ⟨rfl, hb, rfl⟩ | ⟨rfl, hb, rfl⟩ | ⟨rfl, hb, rfl⟩ <;> rw [hb]
    · exact key (gotAddr "memcpy", 8) hgw.1 hgnw rfl hwG
    · have h := key (bp + BitVec.ofNat 64 0, 8) (mapped_win hmB hW0)
        (noWrap_win hnwB (by simp) hW0) rfl
        (fun v hv ↦ apart_swap (apart_win hnwB (by simp) hW0 (apart_swap (hwB v hv))))
      simpa only [e0] using h
    · exact key (bp + BitVec.ofNat 64 (8 * L), 8) (mapped_win hmB hWL)
        (noWrap_win hnwB (by simp) hWL) rfl
        (fun v hv ↦ apart_swap (apart_win hnwB (by simp) hWL (apart_swap (hwB v hv))))

end

end ProverX64V3Clmul.Execute.SegRun.Top.Prep
