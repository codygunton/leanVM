module

public import ProverAsm.Contract.Prove.ExecutionFreed
public import ProverAsm.Runtime.SharedAlloc
import ProverAsm.Heavy

/-!
# What code does to the runtime and to memory, at the real runtime

`RtMove W Fd r d r' d'`: code that calls the runtime or dispatches, from the runtime at `r` in `d` to `r'` in `d'`: it writes `W`, the runtime's memory, unmapped
bytes and the blocks `Fd`, which it may free. `RtMove.trans`: two steps, one after the other. `RtMove.stay`: a byte that it may not take.
-/

namespace ProverAsm.Contract.Prove

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Model.End (HeapBlock)

@[expose] public section

/-- **What code at the real runtime does**, from the runtime at `r` in `d` to `r'` in `d'`. -/
structure RtMove (W : BitVec 64 → Prop) (Fd : HeapBlock → Prop) (r : RtState) (d : MachineData) (r' : RtState) (d' : MachineData) : Prop where
  kept : KeptOff (Source r d Fd) d.dmem d'.dmem
  same : SameOutside d.dmem d'.dmem fun q ↦ Source r d Fd q ∨ W q
  own : ∀ p, r'.own p → Source r d Fd p
  new : ∀ b ∈ r'.live, b ∉ r.live → ∀ q, InRange b.1 b.2 q → Source r d Fd q
  live : ∀ b ∈ r.live, ¬ Fd b → b ∈ r'.live
  hole : HoleKept d d'

end

public section

section
variable {W W' : BitVec 64 → Prop} {Fd Fd' : HeapBlock → Prop} {r r1 r' : RtState} {d d1 d' : MachineData} {q : BitVec 64}

/-- The first byte of a live block is one of its bytes. -/
theorem live_first (hla : LiveApart r d.dmem) {b : HeapBlock} (hb : b ∈ r.live) : InRange b.1 b.2 b.1 := by
  unfold InRange
  rw [BitVec.sub_self]
  exact (hla.2.2 b hb).2.2.2.2.1

/-- A byte of a live block that is not freed is none that such code may take. -/
theorem source_not_live (hla : LiveApart r d.dmem) {b : HeapBlock} (hb : b ∈ r.live) (hl : ∀ b, Fd b → b ∈ r.live) (hn : ¬ Fd b) (hin : InRange b.1 b.2 q) :
    ¬ Source r d Fd q := by
  obtain ⟨i, hi, rfl⟩ := range_exists hin
  rintro (hx | hx | ⟨b', hb', hx⟩)
  · exact hla.1 b hb i hi hx
  · exact isNone_absurd ((hla.2.2 b hb).1 i hi) hx
  · exact hn (liveApart_eq hla hb (hl b' hb') hin hx ▸ hb')

theorem RtMove.refl : RtMove W Fd r d r d :=
  ⟨fun _ _ h ↦ h, fun _ _ ↦ rfl, fun _ h ↦ .inl h, fun _ h hn ↦ absurd h hn, fun _ h _ ↦ h, fun _ _ h ↦ h⟩

/-- What the second step may take was there for the first one. `hF`: a block that the second step frees is one of the first one's, or of memory that the first
step could take. -/
theorem RtMove.source (h : RtMove W Fd r d r1 d1) (hF : ∀ b, Fd' b → Fd b ∨ ∀ q, InRange b.1 b.2 q → Source r d Fd q) (hq : Source r1 d1 Fd' q) :
    Source r d Fd q := by
  rcases hq with hq | hq | ⟨b, hb, hin⟩
  · exact h.own q hq
  · refine Classical.byContradiction fun hn ↦ isNone_absurd (h.kept q hn ?_) hq
    cases e : d.dmem.get? q with
    | none => exact absurd (.inr (.inl (by rw [e]; rfl))) hn
    | some _ => rfl
  · exact (hF b hb).elim (fun hb ↦ .inr (.inr ⟨b, hb, hin⟩)) fun h ↦ h q hin

/-- **Two steps**, one after the other. -/
theorem RtMove.trans (h : RtMove W Fd r d r1 d1) (h' : RtMove W' Fd' r1 d1 r' d') (hF : ∀ b, Fd' b → Fd b ∨ ∀ q, InRange b.1 b.2 q → Source r d Fd q)
    (hla : LiveApart r d.dmem) (hl : ∀ b, Fd b → b ∈ r.live) : RtMove (fun q ↦ W q ∨ W' q) Fd r d r' d' where
  kept q hq hm := h'.kept q (fun hx ↦ hq (h.source hF hx)) (h.kept q hq hm)
  same q hq := (h'.same q fun hx ↦ hq (hx.imp (h.source hF) .inr)).trans (h.same q fun hx ↦ hq (hx.imp_right .inl))
  own p hp := h.source hF (h'.own p hp)
  new b hb hn q hq := by
    by_cases h1 : b ∈ r1.live
    · exact h.new b h1 hn q hq
    · exact h.source hF (h'.new b hb h1 q hq)
  live b hb hn := by
    refine h'.live b (h.live b hb hn) fun hx ↦ (hF b hx).elim hn fun hs ↦ ?_
    have hin := live_first hla hb
    exact source_not_live hla hb hl hn hin (hs _ hin)
  hole p hp hn := h'.hole p hp (h.hole p hp hn)

end

section
variable {W : BitVec 64 → Prop} {Fd : HeapBlock → Prop} {r r' : RtState} {d d' : MachineData} {q : BitVec 64}

/-- **A byte of data memory that is neither the runtime's nor in a block that the step frees** stays data memory and does not become the runtime's, and no new
block has it. -/
theorem RtMove.stay (h : RtMove W Fd r d r' d') (h1 : (d.dmem.get? q).isSome) (h2 : ¬ r.own q) (h3 : ∀ b, Fd b → ¬ InRange b.1 b.2 q) :
    (d'.dmem.get? q).isSome ∧ ¬ r'.own q ∧ (¬ W q → d'.dmem.get? q = d.dmem.get? q) ∧ ∀ b ∈ r'.live, InRange b.1 b.2 q → b ∈ r.live := by
  have hn : ¬ Source r d Fd q := fun hs ↦ hs.elim h2 fun hs ↦ hs.elim (isNone_absurd h1) fun ⟨b, hb, hin⟩ ↦ h3 b hb hin
  exact ⟨h.kept q hn h1, fun ho ↦ hn (h.own q ho), fun hW ↦ h.same q fun hx ↦ hx.elim hn hW,
    fun b hb hin ↦ Classical.byContradiction fun hl ↦ hn (h.new b hb hl q hin)⟩

omit W in
/-- A byte that a step may take, where a later one may free more blocks. -/
theorem Source.more {Fd' : HeapBlock → Prop} (hF : ∀ b, Fd b → Fd' b) (h : Source r d Fd q) : Source r d Fd' q :=
  h.imp_right (·.imp_right fun ⟨b, hb, hin⟩ ↦ ⟨b, hF b hb, hin⟩)

/-- More blocks that the step may free. -/
theorem RtMove.more {Fd' : HeapBlock → Prop} (h : RtMove W Fd r d r' d') (hF : ∀ b, Fd b → Fd' b) : RtMove W Fd' r d r' d' where
  kept q hq := h.kept q fun hx ↦ hq (hx.more hF)
  same q hq := h.same q fun hx ↦ hq (hx.imp_left (·.more hF))
  own p hp := (h.own p hp).more hF
  new b hb hn q hq := (h.new b hb hn q hq).more hF
  live b hb hn := h.live b hb fun hx ↦ hn (hF b hx)
  hole := h.hole

/-- Fewer bytes written, or more. -/
theorem RtMove.mono {W' : BitVec 64 → Prop} (h : RtMove W Fd r d r' d') (hW : ∀ q, W q → W' q) : RtMove W' Fd r d r' d' :=
  { h with same := fun q hq ↦ h.same q fun hx ↦ hq (hx.imp_right (hW q)) }

end

end

#guard_axioms RtMove.trans

end ProverAsm.Contract.Prove
