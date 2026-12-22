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
  mem_tableNew base_off)

public section

variable [Host] {c : Ctx} {s s1 s2 s3 : LS} {L L1 L2 : Nat} {eb : List Region}
  {m m1 m2 m3 : MachineData}

/-- **No run** is a step. -/
theorem Step.refl (h : On c s L m) : Step c s s [] m m := by
  refine ⟨ProverX64V3Clmul.KeccakGkr.Frame.refl h.rt, fun b ↦ ?_, fun b hb ↦ ?_, fun _ ↦ rfl,
    rfl, rfl, rfl, rfl⟩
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

/-- The locals kept across two runs in turn. -/
theorem KeepsLocals.trans {hl : Bool} (h1 : KeepsLocals c hl m1 m2) (h2 : KeepsLocals c hl m2 m3) :
    KeepsLocals c hl m1 m3 :=
  fun p hp ↦ (h2 p hp).trans (h1 p hp)

/-- A byte the second step's gifts cover was the runtime's, unmapped or the first state's blocks'
before the first step. -/
theorem Step.gift_src (h1 : Step c s1 s2 [] m1 m2) {p : BitVec 64}
    (hp : s2.σ.own p ∨ (m2.dmem.get? p).isNone ∨ InRegions s2.blocks p) :
    s1.σ.own p ∨ (m1.dmem.get? p).isNone ∨ InRegions s1.blocks p := by
  rcases hp with hp | hp | ⟨b, hb, hin⟩
  · exact h1.frame.2.2.2.2.1 p hp
  · exact .inr (.inl (isNone_of_kept h1.frame.1 hp))
  · rcases h1.handed b (by simp [hb]) with hb1 | hd
    · exact .inr (.inr ⟨b, hb1, hin⟩)
    · exact (handed_byte hd hin).1

/-- **Two steps in turn**, from loop states the machine holds, the first without an error. -/
theorem Step.trans (hon1 : On c s1 L1 m1) (hon2 : On c s2 L2 m2) (h1 : Step c s1 s2 [] m1 m2)
    (h2 : Step c s2 s3 eb m2 m3) : Step c s1 s3 eb m1 m3 := by
  have hk1 : Kept m1.dmem m2.dmem := h1.frame.1
  have hk2 : Kept m2.dmem m3.dmem := h2.frame.1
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
  -- The composed live blocks.
  have hlive : LiveSwap s1.σ s3.σ s1.blocks (s3.blocks ++ tableNew s1.tb s3.tb ++ eb) := by
    intro b
    rw [h2.live b, h1.live b]
    simp only [List.mem_append, List.not_mem_nil, or_false, htn]
    constructor
    · rintro (⟨(⟨hbl, hb0⟩ | hb2 | hbt), hb2'⟩ | (hb3 | hbt) | heb)
      · exact .inl ⟨hbl, hb0⟩
      · exact absurd hb2 hb2'
      · exact .inr (.inl (.inr (.inl hbt)))
      · exact .inr (.inl (.inl hb3))
      · exact .inr (.inl (.inr (.inr hbt)))
      · exact .inr (.inr heb)
    · rintro (⟨hbl, hb0⟩ | (hb3 | (hbt | hbt)) | heb)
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
      · exact .inr (.inl hb3)
      · exact .inl ⟨.inr (.inr hbt), htab2 b hbt⟩
      · exact .inr (.inr (.inl hbt))
      · exact .inr (.inr (.inr heb))
  -- A block the composed step holds is live after it, so none of its bytes is the runtime's.
  have hnown : ∀ b ∈ s3.blocks ++ tableNew s1.tb s3.tb ++ eb, ∀ p, InRange b.1 b.2 p →
      ¬ s3.σ.own p := by
    intro b hb p hp ho
    have hbl := (hlive b).2 (.inr hb)
    have := hla3.1 b hbl _ hp
    rw [base_off] at this
    exact this ho
  -- A handed block of the first step, handed by the composed one.
  have hlift1 : ∀ b ∈ s3.blocks ++ tableNew s1.tb s3.tb ++ eb,
      Handed (c.S + 8) s1.σ s2.σ (InRegions s1.blocks) m1 m2 b.1 b.2 →
      Handed (c.S + 8) s1.σ s3.σ (InRegions s1.blocks) m1 m3 b.1 b.2 := by
    intro b hb hd
    refine ⟨fun i hi ↦ hk2 _ (hd.1 i hi), hd.2.1, fun i hi ↦ ?_⟩
    obtain ⟨hs, -, hsr⟩ := hd.2.2 i hi
    refine ⟨hs, fun ho ↦ hnown b hb _ ?_ ho, hsr⟩
    show (b.1 + BitVec.ofNat 64 i - b.1).toNat < b.2
    rw [BitVec.add_sub_cancel_left, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by
      have := hd.2.1; unfold NoWrap at this; omega)]
    exact hi
  -- A handed block of the second step, handed by the composed one.
  have hlift2 : ∀ b, Handed (c.S + 8) s2.σ s3.σ (InRegions s2.blocks) m2 m3 b.1 b.2 →
      Handed (c.S + 8) s1.σ s3.σ (InRegions s1.blocks) m1 m3 b.1 b.2 := by
    intro b hd
    refine ⟨hd.1, hd.2.1, fun i hi ↦ ?_⟩
    obtain ⟨hs, ho, hsr⟩ := hd.2.2 i hi
    exact ⟨h1.gift_src hs, ho, by unfold scratchRet at hsr ⊢; rwa [hrsp]⟩
  refine ⟨?_, hlive, fun b hb ↦ ?_, tableStep_trans h1.table h2.table,
    h2.g.1.trans h1.g.1, h2.g.2.1.trans h1.g.2.1, h2.g.2.2.1.trans h1.g.2.2.1,
    h2.g.2.2.2.trans h1.g.2.2.2⟩
  · -- memory
    refine ProverX64V3Clmul.Execute.WalkMem.frame_absorb (G' := InRegions s2.blocks)
      ((ProverX64V3Clmul.KeccakGkr.Frame.trans h1.frame h2.frame).mono (fun p hp ↦ ?_)
        (fun _ h ↦ h)) (fun p hp ↦ ?_)
    · rcases hp with (hp | hp) | (hp | hp)
      · exact .inl hp
      · exact .inr (tableMem_mono h2.table hp)
      · exact .inl hp
      · exact .inr hp
    · rcases h1.gift_src (.inr (.inr hp)) with h' | h' | h'
      · exact .inl h'
      · exact .inr (.inl h')
      · exact .inr (.inr h')
  · -- the blocks held
    have hb' := hb
    simp only [List.mem_append, htn] at hb'
    rcases hb' with ((hb3 | hbt) | hbt) | heb
    · rcases h2.handed b (by simp [hb3]) with hb2 | hd
      · rcases h1.handed b (by simp [hb2]) with hb1 | hd1
        · exact .inl hb1
        · exact .inr (hlift1 b hb hd1)
      · exact .inr (hlift2 b hd)
    · rcases h1.handed b (by simp [hbt]) with hb1 | hd1
      · exact .inl hb1
      · exact .inr (hlift1 b hb hd1)
    · rcases h2.handed b (by simp [hbt]) with hb2 | hd
      · rcases h1.handed b (by simp [hb2]) with hb1 | hd1
        · exact .inl hb1
        · exact .inr (hlift1 b hb hd1)
      · exact .inr (hlift2 b hd)
    · rcases h2.handed b (by simp [heb]) with hb2 | hd
      · rcases h1.handed b (by simp [hb2]) with hb1 | hd1
        · exact .inl hb1
        · exact .inr (hlift1 b hb hd1)
      · exact .inr (hlift2 b hd)

end

end ProverX64V3Clmul.Execute.WalkMem
