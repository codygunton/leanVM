module

public import ProverAsm.Runtime.Hole
public import ProverX64V3Clmul.Shim.Start.Entry

/-!
# `start`'s calls into the runtime: what they keep and what they hand out

A callee of `start` that returns `RtPost` writing `W` (the frame's bytes it writes, or bytes of the
blocks `start` owns, `T`), owning nothing new but what was not data memory, its live blocks those
it had and the new ones `new` it handed out:

- `base_call`: `SBase` after the call with the blocks `todo ++ new`, given the hole left alone;
- `call_frame`, `call_R`, `call_block`: the frame's bytes outside `W`, the input's areas, and the
  blocks owned apart from `T` are as before the call.
-/

namespace ProverX64V3Clmul.Shim.Start

set_option linter.unusedSectionVars false

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Model.End
open ProverX64V3Clmul.Shim (RtNow TodoOk Ctx FreshB)

@[expose] public section

section
variable [Host] {c : SC}

/-- The frame's bytes. -/
abbrev InFrame (c : SC) (a : BitVec 64) : Prop := InRange c.base (fsz + 8) a

/-- A frame byte is held. -/
theorem held_inFrame (h : SHyp c) {a : BitVec 64} (ha : InFrame c a) : c.Held a := by
  have := h.rsp
  have hb := SC.base_toNat h
  obtain ⟨i, hi, rfl⟩ := ProverX64V3Clmul.Shim.inRange_exists (by unfold NoWrap; omega) ha
  exact held_frame h hi

/-- A byte the callee's stack (`scratch` at the frame's base) holds is the callees' stack's. -/
theorem scratch_below {d : MachineData} (hrsp : rspOf d = c.base) {a : BitVec 64}
    (ha : scratch d c.S a) : c.Below a := by
  unfold scratch at ha
  rwa [hrsp] at ha

/-- A byte unmapped after the entry was unmapped at the entry. -/
theorem unm_of_kept {d : DataMem} (hk : Kept c.m0.dmem d) {a : BitVec 64}
    (h : (d.get? a).isNone) : (c.m0.dmem.get? a).isNone := by
  cases h0 : c.m0.dmem.get? a with
  | none => rfl
  | some _ =>
    have := hk a (by rw [h0]; rfl)
    rw [Option.isNone_iff_eq_none.mp h] at this
    cases this

/-- A byte the runtime owned, or unmapped, is fresh. -/
theorem fresh_or {σ : RtState} {d : DataMem} (hn : RtNow c.rc σ d) (hk : Kept c.m0.dmem d)
    {a : BitVec 64} (h : σ.own a ∨ (d.get? a).isNone) : c.rc.Fresh a :=
  h.elim (hn.2.2.2 a) fun hu ↦ .inr (unm_of_kept hk hu)

/-- **What a call keeps**: a byte neither fresh, nor the callees' stack's, nor written. -/
theorem call_keep {σ σ' : RtState} {W : BitVec 64 → Prop} {d1 d2 : MachineData}
    (hn : RtNow c.rc σ d1.dmem) (hk : Kept c.m0.dmem d1.dmem) (hrsp : rspOf d1 = c.base)
    (hpost : RtPost c.rt c.S σ σ' W d1 d2) {a : BitVec 64} (hf : ¬ c.rc.Fresh a)
    (hb : ¬ c.Below a) (hw : ¬ W a) : d2.dmem.get? a = d1.dmem.get? a := by
  refine hpost.2.2.2.1 a fun ha ↦ ?_
  rcases ha with ha | ha | ha | ha
  · exact hf (hn.2.2.2 a ha)
  · exact hb (scratch_below hrsp ha)
  · exact hw ha
  · exact hf (.inr (unm_of_kept hk ha))

/-- **The frame's bytes a call does not write.** -/
theorem call_frame (h : SHyp c) {σ σ' : RtState} {W : BitVec 64 → Prop} {d1 d2 : MachineData}
    (hn : RtNow c.rc σ d1.dmem) (hk : Kept c.m0.dmem d1.dmem) (hrsp : rspOf d1 = c.base)
    (hpost : RtPost c.rt c.S σ σ' W d1 d2) {a : BitVec 64} (ha : InFrame c a) (hw : ¬ W a) :
    d2.dmem.get? a = d1.dmem.get? a :=
  have hh := held_inFrame h ha
  call_keep hn hk hrsp hpost hh.not_fresh hh.2.2.1 hw

/-- **The input's areas across a call** writing the frame or fresh bytes. -/
theorem call_R (h : SHyp c) {σ σ' : RtState} {W T : BitVec 64 → Prop} {d1 d2 : MachineData}
    (hn : RtNow c.rc σ d1.dmem) (hk : Kept c.m0.dmem d1.dmem) (hrsp : rspOf d1 = c.base)
    (hpost : RtPost c.rt c.S σ σ' W d1 d2) (hW : ∀ a, W a → InFrame c a ∨ T a)
    (hT : ∀ a, T a → c.rc.Fresh a) {p : BitVec 64} (hR : c.R p)
    (hm : (c.m0.dmem.get? p).isSome) : d2.dmem.get? p = d1.dmem.get? p := by
  obtain ⟨ho, hs, -⟩ := h.areas p hR
  have hnf : ¬ c.rc.Fresh p := Ctx.not_fresh hm ho
  refine call_keep hn hk hrsp hpost hnf (fun hB ↦ hs ((stack_scratch h).mp (below_stack h hB)))
    fun hw ↦ ?_
  rcases hW p hw with hw | hw
  · exact hs (frame_scratch h hw)
  · exact hnf (hT p hw)

/-- **The blocks `start` owns across a call**, those apart from `T`. -/
theorem call_block (h : SHyp c) {σ σ' : RtState} {W T : BitVec 64 → Prop} {d1 d2 : MachineData}
    {todo : List HeapBlock} (hn : RtNow c.rc σ d1.dmem) (ht : TodoOk c.rc σ todo d1.dmem d1.dmem)
    (hrsp : rspOf d1 = c.base) (hpost : RtPost c.rt c.S σ σ' W d1 d2)
    (hW : ∀ a, W a → InFrame c a ∨ T a) {b : HeapBlock} (hb : b ∈ todo)
    (hbT : ∀ i < b.2, ¬ T (b.1 + BitVec.ofNat 64 i)) :
    ∀ i < b.2, d2.dmem.get? (b.1 + BitVec.ofNat 64 i) = d1.dmem.get? (b.1 + BitVec.ofNat 64 i) := by
  intro i hi
  obtain ⟨hl, hf, -, -⟩ := ht.2 b hb
  refine hpost.2.2.2.1 _ fun ha ↦ ?_
  rcases ha with ha | ha | ha | ha
  · exact hn.2.1.1 b hl i hi ha
  · exact below_not_fresh h (scratch_below hrsp ha) (hf i hi)
  · rcases hW _ ha with ha | ha
    · exact (held_inFrame h ha).not_fresh (hf i hi)
    · exact hbT i hi ha
  · have := (hn.2.1.2.2 b hl).1 i hi
    rw [Option.isNone_iff_eq_none.mp ha] at this
    cases this

/-- **`SBase` after a call** that writes the frame or fresh bytes `T`, owns nothing new but what was
not data memory, and hands out the blocks `new` (fresh before, live after, nonempty), the blocks
`start` owns those before and `new`. -/
theorem base_call (h : SHyp c) {σ σ' : RtState} {W T : BitVec 64 → Prop} {d1 d2 : MachineData}
    {todo new : List HeapBlock} (hn : RtNow c.rc σ d1.dmem)
    (ht : TodoOk c.rc σ todo d1.dmem d1.dmem) (hlv : LiveFrom c σ)
    (hin : ∀ p, c.R p → (c.m0.dmem.get? p).isSome → d1.dmem.get? p = c.m0.dmem.get? p)
    (hk : Kept c.m0.dmem d1.dmem) (hrsp : rspOf d1 = c.base) (hpost : RtPost c.rt c.S σ σ' W d1 d2)
    (hdf : d2.df = false) (hW : ∀ a, W a → InFrame c a ∨ T a) (hT : ∀ a, T a → c.rc.Fresh a)
    (hown : ∀ a, σ'.own a → σ.own a ∨ (d1.dmem.get? a).isNone)
    (hlive : σ'.live = new ++ σ.live) (hnd : new.Nodup)
    (hnew : ∀ b ∈ new, 0 < b.2 ∧ ∀ i < b.2,
      σ.own (b.1 + BitVec.ofNat 64 i) ∨ (d1.dmem.get? (b.1 + BitVec.ofNat 64 i)).isNone)
    (hhole : HoleKept c.m0 d2) (hag : AgreeOn c.m0.dmem d1.dmem (staticsIn c.m0.dmem)) :
    SBase c (todo ++ new) d2 := by
  have hk2 : Kept c.m0.dmem d2.dmem := hk.trans hpost.1.2
  have hfresh : ∀ b ∈ new, FreshB c.rc b := fun b hb i hi ↦
    fresh_or hn hk ((hnew b hb).2 i hi)
  have hn2 : RtNow c.rc σ' d2.dmem := rtNow_post hpost hn.2.2.2 hk fun a ha _ hns hsome ↦ by
    rcases hown a ha with h' | h'
    · exact absurd h' hns
    · rw [Option.isNone_iff_eq_none.mp h'] at hsome
      cases hsome
  have hmem : ∀ b ∈ σ.live, b ∈ σ'.live := fun b hb ↦ by
    rw [hlive]; exact List.mem_append_right _ hb
  refine ⟨hdf, ⟨σ', hn2, ⟨?_, fun b hb ↦ ?_⟩, ⟨fun b hb ↦ hmem b (hlv.1 b hb), fun b hb ↦ ?_⟩⟩,
    fun p hp hm ↦ ?_, hhole, agree_post h hn hrsp hpost (fun a hw ↦ (hW a hw).imp (fun hf ↦ by
      have := h.rsp
      have hb := SC.base_toNat h
      obtain ⟨i, hi, rfl⟩ := ProverX64V3Clmul.Shim.inRange_exists (by unfold NoWrap; omega) hf
      exact writable_frame h hi) (hT a)) hag⟩
  · refine List.nodup_append.mpr ⟨ht.1, hnd, fun b hb b' hb' he ↦ ?_⟩
    subst he
    obtain ⟨hl, -, -, -⟩ := ht.2 b hb
    obtain ⟨hpos, h0⟩ := hnew b hb'
    rcases h0 0 hpos with h0 | h0
    · exact hn.2.1.1 b hl 0 hpos h0
    · have := (hn.2.1.2.2 b hl).1 0 hpos
      rw [Option.isNone_iff_eq_none.mp h0] at this
      cases this
  · rcases List.mem_append.mp hb with hb | hb
    · obtain ⟨hl, hf, -, hpos⟩ := ht.2 b hb
      exact ⟨hmem b hl, hf, fun _ _ ↦ rfl, hpos⟩
    · refine ⟨?_, hfresh b hb, fun _ _ ↦ rfl, (hnew b hb).1⟩
      rw [hlive]; exact List.mem_append_left _ hb
  · rw [hlive] at hb
    rcases List.mem_append.mp hb with hb | hb
    · exact .inr (hfresh b hb)
    · exact hlv.2 b hb
  · rw [call_R h hn hk hrsp hpost hW hT hp hm]
    exact hin p hp hm

end

end

end ProverX64V3Clmul.Shim.Start
