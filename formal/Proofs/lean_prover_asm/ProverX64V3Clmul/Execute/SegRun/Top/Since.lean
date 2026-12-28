module

public import ProverX64V3Clmul.Execute.SegRun.Top.AllocCall
public import ProverX64V3Clmul.Execute.SegRun.Top.SiteKeep
public import ProverX64V3Clmul.Execute.SegRun.Top.Sofar.Call
public import ProverX64V3Clmul.Execute.SegRun.Top.Sofar.Frees
public import ProverX64V3Clmul.Execute.SegRun.Top.Sofar.Write
public import ProverX64V3Clmul.Execute.SegRun.Top.Step

/-!
# `segments::run` (x86-64): the function's own work between two calls that change the objects

`Since c tb lv σ0 d0 xb σ d`: from the runtime `σ0` and memory `d0` the function wrote only its stack and
blocks that it took since, `xb`, and called functions that write no more. So every safe byte of `d0`
(`Safe`) has its value: the objects, the callees' environments and the blocks `lv` that the function had.

- `Since.write`, `Since.call`, `Since.free`: a leaf's writes, a call of the runtime that may hand out blocks, a
  `free` of a block taken since;
- `Since.eq`, `Since.runEnv`, `Since.argsEnv`, `Since.objs`, `Since.site`: what stays.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region InRegions)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Hints (GPowHdr DlogTableAt inRange_off0)
open ProverX64V3Clmul.Execute.ExecOnce (segRunFrame)
open ProverX64V3Clmul.KeccakGkr (Frame Frame.of_postRel)
open ProverAsm.Commit.X64 (InRange.exists not_inRange_of_apart')

@[expose] public section

/-- **From the runtime `σ0` and memory `d0` to `σ` and `d`**, with the blocks `xb` taken since; `lv` are the
call's blocks at the start. -/
structure Since [Host] (c : Ctx) (tb : Option GPowHdr) (lv : List Region) (σ0 : RtState) (d0 : DataMem)
    (xb : List Region) (σ : RtState) (d : DataMem) : Prop where
  step : Step c σ0 d0 σ d
  sofar : Sofar c σ (xb ++ lv) tb d
  new : ∀ b ∈ xb, b ∉ σ0.live
  nodup : xb.Nodup

end

public section

variable [Host] {c : Ctx} {tb : Option GPowHdr} {lv xb xb' nb : List Region} {σ0 σ σ' : RtState}
  {d0 d d' : DataMem} {p : BitVec 64}

/-- The start. -/
theorem Since.refl (h : Sofar c σ0 lv tb d0) : Since c tb lv σ0 d0 [] σ0 d0 where
  step := ⟨fun _ _ h ↦ h, fun _ _ ↦ rfl, fun _ h ↦ .inl h, fun _ h ↦ h, fun _ h hn ↦ absurd h hn, rfl, rfl⟩
  sofar := h
  new _ h := absurd h List.not_mem_nil
  nodup := List.nodup_nil

/-- A block taken since is live. -/
theorem Since.live (S : Since c tb lv σ0 d0 xb σ d) {b : Region} (hb : b ∈ xb) : b ∈ σ.live :=
  S.sofar.live_of_lv (List.mem_append_left _ hb)

/-- A byte of a block taken since was the runtime's or unmapped. -/
theorem Since.src (S : Since c tb lv σ0 d0 xb σ d) (hp : InRegions xb p) : σ0.own p ∨ (d0.get? p).isNone := by
  obtain ⟨b, hb, hin⟩ := hp
  exact (S.step.fresh b (S.live hb) (S.new b hb)).2 p hin

/-- A safe byte is in no block taken since. -/
theorem Since.off (S : Since c tb lv σ0 d0 xb σ d) (hs : Safe c σ0 d0 p) : ¬ InRegions xb p := fun hp ↦
  (S.src hp).elim hs.1.1 (isSome_isNone hs.1.2)

/-- **A safe byte has its value.** -/
theorem Since.eq (S : Since c tb lv σ0 d0 xb σ d) (hs : Safe c σ0 d0 p) : d.get? p = d0.get? p := S.step.safe p hs

/-- A safe byte stays safe. -/
theorem Since.safe (S : Since c tb lv σ0 d0 xb σ d) (hs : Safe c σ0 d0 p) : Safe c σ d p :=
  ⟨⟨fun ho ↦ (S.step.own p ho).elim hs.1.1 (isSome_isNone hs.1.2), S.step.kept p hs.1.1 hs.1.2⟩, hs.2⟩

/-- What the runtime owns or is unmapped now was so at the start. -/
theorem Since.bad (S : Since c tb lv σ0 d0 xb σ d) (hp : σ.own p ∨ (d.get? p).isNone) :
    σ0.own p ∨ (d0.get? p).isNone := by
  rcases hp with hp | hp
  · exact S.step.own p hp
  · by_cases ho : σ0.own p
    · exact .inl ho
    · refine .inr ?_
      rcases h : d0.get? p with _ | _
      · rfl
      · exact (isSome_isNone (S.step.kept p ho (by rw [h]; rfl)) hp).elim

/-! ## The steps -/

/-- **A leaf that writes the stack and the blocks taken since.** -/
theorem Since.write (S : Since c tb lv σ0 d0 xb σ d) {W : BitVec 64 → Prop} (hk : Kept d d')
    (hs : SameOutside d d' W) (hW : ∀ q, W q → scratch c.m0 (c.S + segRunFrame) q ∨ InRegions xb q) :
    Since c tb lv σ0 d0 xb σ d' where
  step := ⟨fun q ho hm ↦ hk q (S.step.kept q ho hm), fun q hq ↦ (hs q fun hw ↦ (hW q hw).elim
    (fun h ↦ hq.2 (scratchRet_of_scratch h)) (S.off hq)).trans (S.eq hq), S.step.own, S.step.live, S.step.fresh,
    S.step.threads⟩
  sofar := S.sofar.write (fun q hq ↦ (hW q hq).imp_right fun ⟨b, hb, hin⟩ ↦
    ⟨b, List.mem_append_right _ (List.mem_append_left _ hb), hin⟩) hs hk
  new := S.new
  nodup := S.nodup

omit [Host] in
/-- A block handed out was not live. -/
theorem handed_not_live {S' : Nat} {m m' : MachineData} (hla : LiveApart σ m.dmem) {b : Region} (hpos : 0 < b.2)
    (h : Handed S' σ σ' (fun _ ↦ False) m m' b.1 b.2) : b ∉ σ.live := fun hb ↦ by
  have hg := live_good hla hb (inRange_off0 hpos)
  rcases (h.2.2 0 hpos).1 with h' | h' | h'
  · exact hg.1 h'
  · exact isSome_isNone hg.2 h'
  · exact h'

/-- **A call of the runtime** from RSP's machine `m`, its stack `S'` in the call's: it writes `G`, on the
call's stack, gives the runtime nothing, and hands out the blocks `nb`. -/
theorem Since.call {m m' : MachineData} (S : Since c tb lv σ0 d0 xb σ m.dmem)
    (htb0 : DlogTableAt c.σ0 c.m0.dmem c.tb0) {S' : Nat} {G : BitVec 64 → Prop}
    (hsc : ∀ q, scratch m S' q → scratch c.m0 (c.S + segRunFrame) q)
    (hG : ∀ q, G q → scratch c.m0 (c.S + segRunFrame) q) (hpost : RtPost c.rt S' σ σ' G m m')
    (hgift : ∀ q, σ'.own q → σ.own q ∨ (m.dmem.get? q).isNone) (hhole : HoleKept m m') (hnd : nb.Nodup)
    (hnb : ∀ b ∈ nb, Handed S' σ σ' (fun _ ↦ False) m m' b.1 b.2)
    (hlive : ∀ x, x ∈ σ'.live ↔ x ∈ nb ∨ x ∈ σ.live) : Since c tb lv σ0 d0 (nb ++ xb) σ' m'.dmem := by
  have hso := S.sofar
  have hla' := hpost.2.2.1
  have hpos : ∀ b ∈ nb, 0 < b.2 := fun b hb ↦ (hla'.2.2 b ((hlive b).2 (.inl hb))).2.2.2.2.1
  have hnl : ∀ b ∈ nb, b ∉ σ.live := fun b hb ↦ handed_not_live hso.apart (hpos b hb) (hnb b hb)
  refine ⟨⟨fun q ho hm ↦ hpost.1.2 q (fun h ↦ h.elim (fun h ↦ (S.step.own q h).elim ho (isSome_isNone hm)) id)
      (S.step.kept q ho hm), fun q hq ↦ ?_, fun q hq ↦ S.bad (hgift q hq),
      fun x hx ↦ (hlive x).2 (.inr (S.step.live x hx)), fun x hx hn ↦ ?_,
      hpost.2.2.2.2.2.2.1.trans S.step.threads.1, hpost.2.2.2.2.2.2.2.trans S.step.threads.2⟩, ?_, fun b hb ↦ ?_, ?_⟩
  · have hs := S.safe hq
    refine (hpost.2.2.2.1 q fun h ↦ ?_).trans (S.eq hq)
    rcases h with h | h | h | h
    · exact hs.1.1 h
    · exact hs.2 (scratchRet_of_scratch (hsc q h))
    · exact hs.2 (scratchRet_of_scratch (hG q h))
    · exact isSome_isNone hs.1.2 h
  · rcases (hlive x).1 hx with hx | hx
    · refine ⟨hpos x hx, fun q hq ↦ ?_⟩
      obtain ⟨i, hi, rfl⟩ := InRange.exists hq
      exact S.bad (((hnb x hx).2.2 i hi).1.imp_right fun h ↦ h.elim id False.elim)
    · exact S.step.fresh x hx hn
  · rw [List.append_assoc]
    exact hso.call rfl hsc (fun q hq ↦ .inl (hG q hq)) (hso.table _ htb0).1 hpost hgift hhole hnb hlive
  · rcases List.mem_append.mp hb with hb | hb
    · exact fun h ↦ hnl b hb (S.step.live b h)
    · exact S.new b hb
  · exact List.nodup_append.mpr ⟨hnd, S.nodup, fun a ha b hb e ↦ hnl a ha (e ▸ S.live hb)⟩

/-- **A `free` of the block `b` taken since**: `xb'` are the others. -/
theorem Since.free {m m' : MachineData} (S : Since c tb lv σ0 d0 xb σ m.dmem) (hL : Layout c)
    (henv : RunEnv c σ tb m.dmem) {S' : Nat} {b : Region} (hb : b ∈ xb)
    (hsc : ∀ q, scratch m S' q → scratch c.m0 (c.S + segRunFrame) q)
    (hpost : RtPostRel c.rt S' σ σ' (InRange b.1 b.2) (InRange b.1 b.2) m m')
    (hlive : σ'.live = σ.live.erase b) (hhole : HoleKept m m') (hnd : xb'.Nodup)
    (hx : ∀ x, x ∈ xb' ↔ x ∈ xb ∧ x ≠ b) (hbl : b ∉ lv) : Since c tb lv σ0 d0 xb' σ' m'.dmem := by
  have hso := S.sofar
  have hlx : ∀ x, x ∈ σ'.live ↔ x ∈ σ.live ∧ x ≠ b := fun x ↦ by
    rw [hlive, (nodup_live hso.apart).mem_erase_iff, and_comm]
  have hsrc : ∀ q, InRange b.1 b.2 q → σ0.own q ∨ (d0.get? q).isNone := fun q hq ↦ S.src ⟨b, hb, hq⟩
  have F : Frame c.rt σ σ' (scratch c.m0 (c.S + segRunFrame)) (InRange b.1 b.2) (c.virt m.dmem) (c.virt m'.dmem) :=
    (Frame.of_postRel hpost fun _ h ↦ h).mono hsc fun _ h ↦ h
  refine ⟨⟨fun q ho hm ↦ hpost.1.2 q (fun h ↦ ?_) (S.step.kept q ho hm), fun q hq ↦ ?_, fun q hq ↦ ?_,
      fun x hx ↦ (hlx x).2 ⟨S.step.live x hx, fun e ↦ S.new b hb (e ▸ hx)⟩,
      fun x hx hn ↦ S.step.fresh x ((hlx x).1 hx).1 hn,
      hpost.2.2.2.2.2.2.1.trans S.step.threads.1, hpost.2.2.2.2.2.2.2.trans S.step.threads.2⟩, ?_,
    fun x hx' ↦ S.new x ((hx x).1 hx').1, hnd⟩
  · exact h.elim (fun h ↦ (S.step.own q h).elim ho (isSome_isNone hm)) fun h ↦
      (hsrc q h).elim ho (isSome_isNone hm)
  · have hs := S.safe hq
    refine (hpost.2.2.2.1 q fun h ↦ ?_).trans (S.eq hq)
    rcases h with h | h | h | h
    · exact hs.1.1 h
    · exact hs.2 (scratchRet_of_scratch (hsc q h))
    · exact (hsrc q h).elim hq.1.1 (isSome_isNone hq.1.2)
    · exact isSome_isNone hs.1.2 h
  · rcases hpost.2.2.2.2.1 q hq with h | h | h
    · exact S.bad (.inl h)
    · exact S.bad (.inr h)
    · exact hsrc q h
  · refine hso.free henv (List.mem_append_left _ hb) (fun x ↦ ?_) F hlive hhole hL
    simp only [List.mem_append, hx x]
    constructor
    · rintro (⟨h1, h2⟩ | h)
      · exact ⟨.inl h1, h2⟩
      · exact ⟨.inr h, fun e ↦ hbl (e ▸ h)⟩
    · rintro ⟨h | h, h2⟩
      · exact .inl ⟨h, h2⟩
      · exact .inr h

/-! ## What stays -/

/-- **The callees' environment stays.** -/
theorem Since.runEnv (S : Since c tb lv σ0 d0 xb σ d) (hL : Layout c) (h0 : Sofar c σ0 lv tb d0)
    (h : RunEnv c σ0 tb d0) : RunEnv c σ tb d := h.step hL h0 S.step

/-- **`Prediction::args`' environment stays.** -/
theorem Since.argsEnv (S : Since c tb lv σ0 d0 xb σ d) (h : ArgsEnv c σ0 d0) : ArgsEnv c σ d := h.step S.step

/-- **The pool stays in place.** -/
theorem Since.site (S : Since c tb lv σ0 d0 xb σ d) (hL : Layout c) (h0 : Sofar c σ0 lv tb d0)
    (h : SiteAt c σ0 tb lv d0)
    (hag : ∀ i < 8, d.get? (c.R + 64#64 + BitVec.ofNat 64 i) = d0.get? (c.R + 64#64 + BitVec.ofNat 64 i)) :
    SiteAt c σ tb (xb ++ lv) d :=
  h.step hL h0 S.step S.sofar (fun b hb ↦ (List.mem_append.mp hb).symm.imp_right fun hb _ hq ↦ S.src ⟨b, hb, hq⟩) hag

/-- A byte of a block that the call had is safe. -/
theorem lv_safe (h0 : Sofar c σ0 lv tb d0) (hp : InRegions lv p) : Safe c σ0 d0 p := by
  obtain ⟨b, hb, hin⟩ := hp
  exact h0.live_safe (h0.live_of_lv hb) hin

/-- **A block taken since is apart from every block that was live.** -/
theorem Since.apart (S : Since c tb lv σ0 d0 xb σ d) {b x : Region} (hb : b ∈ xb) (hx : x ∈ σ0.live) :
    Apart b.1 b.2 x.1 x.2 :=
  ProverX64V3Clmul.KeccakGkr.apart_of_pairwise S.sofar.apart.2.1 (S.live hb) (S.step.live x hx) fun e ↦
    S.new b hb (e ▸ hx)

end

end ProverX64V3Clmul.Execute.SegRun.Top
