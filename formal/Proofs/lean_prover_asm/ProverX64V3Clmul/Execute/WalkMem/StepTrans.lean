module

public import ProverX64V3Clmul.Execute.WalkMem.Handler
public import ProverX64V3Clmul.Execute.WalkMem.Acc

/-!
# `walk::<Mem>`'s steps compose (x86-64)

A handler runs pieces of code between the calls it makes; each piece is a `Step` of the loop's
state (`WalkMem/Handler.lean`). `Step.refl`: no run. `Step.trans`: two steps in turn, from loop
states the machine holds (`On`), the first handing out no error's blocks. `KeepsLocals.trans`: the
locals kept across both.
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Hints
open ProverX64V3Clmul.KeccakGkr (Frame isNone_of_kept not_isNone_of_isSome apart_of_pairwise
  not_inRange_of_apart')
open ProverX64V3Clmul.Execute.SegWalk (handed_byte tableMem_mono tableStep_trans tableNew_trans
  mem_tableNew base_off inRange_of_lt)

public section

variable [Host] {c : Ctx} {s s1 s2 s3 : LS} {L L1 L2 : Nat} {eb : List Region}
  {m m1 m2 m3 : MachineData}

/-- **No run** is a step. -/
theorem Step.refl (h : On c s L m) : Step c s s [] m m := by
  refine ⟨ProverX64V3Clmul.KeccakGkr.Frame.refl h.rt, fun b ↦ ?_, fun b hb ↦ ?_, fun _ ↦ rfl,
    ⟨rfl, rfl, rfl, rfl⟩, fun h ↦ ⟨h, rfl⟩, fun _ hb ↦ absurd hb List.not_mem_nil⟩
  · have ht : tableNew s.tb s.tb = [] := by cases s.tb <;> rfl
    simp only [ht, List.append_nil]
    constructor
    · intro hb
      by_cases hb' : b ∈ s.blocks
      · exact .inr hb'
      · exact .inl ⟨hb, hb'⟩
    · rintro (⟨hb, -⟩ | hb)
      · exact hb
      · exact h.held.live b hb |>.1
  · have ht : tableNew s.tb s.tb = [] := by cases s.tb <;> rfl
    simp only [ht, List.append_nil] at hb
    exact .inl hb

omit [Host] in
/-- The locals kept across two runs in turn. -/
theorem KeepsLocals.trans {hl : Bool} (h1 : KeepsLocals c hl m1 m2) (h2 : KeepsLocals c hl m2 m3) :
    KeepsLocals c hl m1 m3 :=
  fun p hp ↦ (h2 p hp).trans (h1 p hp)

/-- A byte the second step's gifts cover was the runtime's, unmapped or the first state's blocks'
before the first step. -/
theorem Step.gift_src (h1 : Step c s1 s2 eb m1 m2) {p : BitVec 64}
    (hp : s2.σ.own p ∨ (m2.dmem.get? p).isNone ∨ InRegions s2.blocks p) :
    s1.σ.own p ∨ (m1.dmem.get? p).isNone ∨ InRegions s1.blocks p := by
  rcases hp with hp | hp | ⟨b, hb, hin⟩
  · exact h1.frame.2.2.2.2.1 p hp
  · exact or_assoc.1 (or_right_comm.1 (h1.frame.none_at hp))
  · rcases h1.handed b (by simp [hb]) with hb1 | hd
    · exact .inr (.inr ⟨b, hb1, hin⟩)
    · exact (handed_byte hd hin).1

/-- **A step hands out the same blocks**, in any order. -/
theorem Step.eb_iff {eb eb' : List Region} (h : Step c s1 s2 eb m1 m2) (he : ∀ b, b ∈ eb' ↔ b ∈ eb) : Step c s1 s2 eb' m1 m2 :=
  { h with
    live := fun b ↦ by rw [h.live b]; simp only [List.mem_append, he]
    handed := fun b hb ↦ h.handed b (by simpa only [List.mem_append, he] using hb)
    errNew := fun b hb ↦ h.errNew b ((he b).1 hb) }

/-- **Two steps in turn**, from loop states the machine holds, the first handing out the blocks
`eb1` (live after it, none of its state's, not empty), the second `eb2`: one step handing out
both. -/
theorem Step.trans_eb {eb1 eb2 : List Region} (hon1 : On c s1 L1 m1) (hon2 : On c s2 L2 m2)
    (h1 : Step c s1 s2 eb1 m1 m2) (h2 : Step c s2 s3 eb2 m2 m3)
    (hf : ∀ b ∈ eb1, b ∉ s2.blocks ∧ 0 < b.2) : Step c s1 s3 (eb1 ++ eb2) m1 m3 := by
  have hrsp : rspOf m1 = rspOf m2 := hon1.rsp.trans hon2.rsp.symm
  have htn : ∀ {b : Region}, b ∈ tableNew s1.tb s3.tb ↔
      b ∈ tableNew s1.tb s2.tb ∨ b ∈ tableNew s2.tb s3.tb :=
    tableNew_trans h1.table h2.table
  have hla1 := hon1.rt.2.2.1
  have hla3 : LiveApart s3.σ m3.dmem := h2.frame.2.2.1
  -- A table block the first step built is no block of the middle state.
  have htab2 : ∀ b ∈ tableNew s1.tb s2.tb, b ∉ s2.blocks := by
    intro b hbt hb2
    obtain ⟨-, x, hx, hbx⟩ := mem_tableNew hbt
    have hap := (hon2.held.offTable b (List.mem_append_right _ hb2)).2 x hx b hbx
    have := hon2.held.pos b hb2
    unfold Apart at hap; omega
  -- A block the first step hands out is live after it.
  have hlive1 : ∀ b ∈ eb1, b ∈ s2.σ.live := fun b hb ↦ (h1.live b).2 (.inr (by simp [hb]))
  -- The composed live blocks.
  have hlive :
      LiveSwap s1.σ s3.σ s1.blocks (s3.blocks ++ tableNew s1.tb s3.tb ++ (eb1 ++ eb2)) := by
    intro b
    rw [h2.live b, h1.live b]
    simp only [List.mem_append, htn]
    constructor
    · rintro (⟨(⟨hbl, hb0⟩ | ((hb2 | hbt) | he1)), hb2'⟩ | ((hb3 | hbt) | heb))
      · exact .inl ⟨hbl, hb0⟩
      · exact absurd hb2 hb2'
      · exact .inr (.inl (.inr (.inl hbt)))
      · exact .inr (.inr (.inl he1))
      · exact .inr (.inl (.inl hb3))
      · exact .inr (.inl (.inr (.inr hbt)))
      · exact .inr (.inr (.inr heb))
    · rintro (⟨hbl, hb0⟩ | ((hb3 | (hbt | hbt)) | (he1 | heb)))
      · refine .inl ⟨.inl ⟨hbl, hb0⟩, fun hb2 ↦ ?_⟩
        rcases h1.handed b (by simp [hb2]) with hb1 | hd
        · exact hb0 hb1
        · have hpos := hon2.held.pos b hb2
          have h0 : InRange b.1 b.2 b.1 := by
            show (b.1 - b.1).toNat < b.2
            rw [BitVec.sub_self]; exact hpos
          rcases (handed_byte hd h0).1 with ho | hu | ⟨c', hc, hin⟩
          · exact hla1.1 b hbl 0 hpos (by
              rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero])
          · have := (hla1.2.2 b hbl).1 0 hpos
            rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
            exact not_isNone_of_isSome this hu
          · have hne : b ≠ c' := fun e ↦ hb0 (e ▸ hc)
            have hc1 := hon1.held.live c' hc
            exact not_inRange_of_apart' (hla1.2.2 b hbl).2.1 (hla1.2.2 c' hc1.1).2.1
              (apart_of_pairwise hla1.2.1 hbl hc1.1 hne) h0 hin
      · exact .inr (.inl (.inl hb3))
      · exact .inl ⟨.inr (.inl (.inr hbt)), htab2 b hbt⟩
      · exact .inr (.inl (.inr hbt))
      · exact .inl ⟨.inr (.inr he1), (hf b he1).1⟩
      · exact .inr (.inr heb)
  -- A block the composed step holds is live after it, so none of its bytes is the runtime's.
  have hnown : ∀ b ∈ s3.blocks ++ tableNew s1.tb s3.tb ++ (eb1 ++ eb2), ∀ p, InRange b.1 b.2 p →
      ¬ s3.σ.own p := by
    intro b hb p hp ho
    have hbl := (hlive b).2 (.inr hb)
    have := hla3.1 b hbl _ hp
    rw [base_off] at this
    exact this ho
  -- A handed block of the first step, handed by the composed one.
  have hlift1 : ∀ b ∈ s3.blocks ++ tableNew s1.tb s3.tb ++ (eb1 ++ eb2),
      Handed (c.S + 8) s1.σ s2.σ (InRegions s1.blocks) m1 m2 b.1 b.2 →
      Handed (c.S + 8) s1.σ s3.σ (InRegions s1.blocks) m1 m3 b.1 b.2 := by
    intro b hb hd
    refine ⟨(hla3.2.2 b ((hlive b).2 (.inr hb))).1, hd.2.1, fun i hi ↦ ?_⟩
    obtain ⟨hs, -, hsr⟩ := hd.2.2 i hi
    exact ⟨hs, fun ho ↦ hnown b hb _ (inRange_of_lt b.1 hi) ho, hsr⟩
  -- A handed block of the second step, handed by the composed one.
  have hlift2 : ∀ b : Region, Handed (c.S + 8) s2.σ s3.σ (InRegions s2.blocks) m2 m3 b.1 b.2 →
      Handed (c.S + 8) s1.σ s3.σ (InRegions s1.blocks) m1 m3 b.1 b.2 := by
    intro b hd
    refine ⟨hd.1, hd.2.1, fun i hi ↦ ?_⟩
    obtain ⟨hs, ho, hsr⟩ := hd.2.2 i hi
    exact ⟨h1.gift_src hs, ho, by unfold scratchRet at hsr ⊢; rwa [hrsp]⟩
  -- A block the second step kept or handed, as the composed step hands it.
  have hstep2 : ∀ b ∈ s3.blocks ++ tableNew s1.tb s3.tb ++ (eb1 ++ eb2),
      b ∈ s2.blocks ∨ Handed (c.S + 8) s2.σ s3.σ (InRegions s2.blocks) m2 m3 b.1 b.2 →
      b ∈ s1.blocks ∨ Handed (c.S + 8) s1.σ s3.σ (InRegions s1.blocks) m1 m3 b.1 b.2 := by
    intro b hb h
    rcases h with hb2 | hd
    · rcases h1.handed b (by simp [hb2]) with hb1 | hd1
      · exact .inl hb1
      · exact .inr (hlift1 b hb hd1)
    · exact .inr (hlift2 b hd)
  refine ⟨?_, hlive, fun b hb ↦ ?_, tableStep_trans h1.table h2.table,
    ⟨h2.g.1.trans h1.g.1, h2.g.2.1.trans h1.g.2.1, h2.g.2.2.1.trans h1.g.2.2.1,
    h2.g.2.2.2.trans h1.g.2.2.2⟩, fun h0 ↦ ⟨(h1.mask (h2.mask h0).1).1,
      (h2.mask h0).2.trans (h1.mask (h2.mask h0).1).2⟩, fun b hb hbt ↦ ?_⟩
  · -- memory
    refine ProverX64V3Clmul.Execute.WalkMem.frame_absorb (G' := InRegions s2.blocks)
      ((ProverX64V3Clmul.KeccakGkr.Frame.trans h1.frame h2.frame).mono (fun p hp ↦ ?_)
        (fun _ h ↦ h)) (fun p hp ↦ ?_)
    · rcases hp with (hp | hp | hp) | hp
      · exact .inl hp
      · exact .inr (.inl (tableMem_mono h2.table hp))
      · exact .inr (.inr hp)
      · exact hp
    · rcases h1.gift_src (.inr (.inr hp)) with h' | h' | h'
      · exact .inl h'
      · exact .inr (.inl h')
      · exact .inr (.inr h')
  · -- the blocks held
    have hb' := hb
    simp only [List.mem_append, htn] at hb'
    rcases hb' with (hb3 | hbt | hbt) | he1 | heb
    · exact hstep2 b hb (h2.handed b (by simp [hb3]))
    · rcases h1.handed b (by simp [hbt]) with hb1 | hd1
      · exact .inl hb1
      · exact .inr (hlift1 b hb hd1)
    · exact hstep2 b hb (h2.handed b (by simp [hbt]))
    · rcases h1.handed b (by simp [he1]) with hb1 | hd1
      · exact .inl hb1
      · exact .inr (hlift1 b hb hd1)
    · exact hstep2 b hb (h2.handed b (by simp [heb]))
  · -- none of the errors' blocks one of `TABLE`'s new ones: each step's own, or one live between
    -- the steps and one the second hands out
    have hpos2 : ∀ b ∈ s2.σ.live, 0 < b.2 := fun b hl ↦ (hon2.rt.2.2.1.2.2 b hl).2.2.2.2.1
    rcases htn.1 hbt with ht1 | ht2 <;> rcases List.mem_append.1 hb with he1 | he2
    · exact h1.errNew b he1 ht1
    · have hl : b ∈ s2.σ.live := (h1.live b).2 (.inr (by simp [ht1]))
      rcases h2.handed b (by simp [he2]) with hb2 | hd
      · exact htab2 b ht1 hb2
      · exact Step.not_handed hon2 hl (htab2 b ht1) (hpos2 b hl) hd (hpos2 b hl)
    · rcases h2.handed b (by simp [ht2]) with hb2 | hd
      · exact (hf b he1).1 hb2
      · exact Step.not_handed hon2 (hlive1 b he1) (hf b he1).1 (hf b he1).2 hd (hf b he1).2
    · exact h2.errNew b he2 ht2

/-- **Two steps in turn**, from loop states the machine holds, the first without an error
(`Step.trans_eb` without the first's blocks). -/
theorem Step.trans (hon1 : On c s1 L1 m1) (hon2 : On c s2 L2 m2) (h1 : Step c s1 s2 [] m1 m2)
    (h2 : Step c s2 s3 eb m2 m3) : Step c s1 s3 eb m1 m3 := by
  simpa using Step.trans_eb hon1 hon2 h1 h2 (by simp)

end

end ProverX64V3Clmul.Execute.WalkMem
