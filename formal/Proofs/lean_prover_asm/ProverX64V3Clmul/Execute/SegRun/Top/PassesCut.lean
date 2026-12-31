module

public import ProverX64V3Clmul.Execute.SegRun.Top.PassesFull
import ProverAsm.Heavy

/-!
# The passes of `segments::run`, cut at the last state that a chain names (x86-64)

A chain on a list `L` says that some state at its end has a property `Q`. **`CutAt`** says which one: it is one state `p` of `L`, and the chain holds of each list that has the part of `L` up to `p`, with `p` itself at the chain's end. With `Met.cut` the
chain's end is so one place of one execution.

`JoinFull.cut`, `WalksFull.cut`, `LaunchFull.cut`, `PassesFull.cut`, **`HeadsFullOf.cut`**: for the passes with no stop, from the same for what follows the epilogue (`End`).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Trace (Emit)
open ProverAsm.Model.Segments (Prediction Arg)
open ProverX64V3Clmul.DispKit
open scoped List

@[expose] public section

/-- **The chain `X`, cut at its last state**: a state `p` of `L` with `Q`, after the states `D`, so that `X L' p` holds for each list `L'` with the same states up to `p`. -/
def CutAt (Q : MachineState → Prop) (L D : List MachineState) (X : List MachineState → MachineState → Prop) : Prop :=
  ∃ A p, A ++ [p] <+ L ∧ D <+ A ++ [p] ∧ Q p ∧ ∀ L', A ++ [p] <+ L' → X L' p

end

public section

section
variable {Q : MachineState → Prop} {L D D1 : List MachineState} {X Y : List MachineState → MachineState → Prop} {q : MachineState}

/-- The last state itself. -/
theorem CutAt.last (h : D ++ [q] <+ L) (hq : Q q) : CutAt Q L (D ++ [q]) fun _ p ↦ q = p := ⟨D, q, h, .refl _, hq, fun _ _ ↦ rfl⟩

/-- **From the states `D1` back to a part `D` of them.** -/
theorem CutAt.back (h : CutAt Q L D1 X) (hD : D <+ D1) (hY : ∀ L' p, D1 <+ L' → X L' p → Y L' p) : CutAt Q L D Y :=
  let ⟨A, p, h1, h2, h3, h4⟩ := h
  ⟨A, p, h1, hD.trans h2, h3, fun L' g ↦ hY L' p (h2.trans g) (h4 L' g)⟩

/-- A list without its last state. -/
theorem sub_init (h : D ++ [q] <+ L) : D <+ L := (List.sublist_append_left _ _).trans h

end

section
variable [Host] {Q : MachineState → Prop} {off : Nat} {L D : List MachineState} {End : List MachineState → Prop} {End' : List MachineState → MachineState → List MachineState → Prop}
  {Rec : Ctx → WalkState GPow → List MachineState → Prop} {Rec' : List MachineState → MachineState → Ctx → WalkState GPow → List MachineState → Prop} {c : Ctx} {s : WalkState GPow} {q : MachineState}

theorem JoinFull.cut {t yp : WalkState GPow} {p : Prediction Arg} {n : Nat} {es : List Emit} {ob : BitVec 64} (h : JoinFull namedLeg (fun _ ↦ False) End L Rec c s t yp p n es ob D)
    (hEnd : ∀ D, End D → CutAt Q L D fun L' r ↦ End' L' r D) (hRec : ∀ c s D, Rec c s D → CutAt Q L D fun L' r ↦ Rec' L' r c s D) :
    CutAt Q L D fun L' r ↦ JoinFull namedLeg (fun _ ↦ False) (End' L' r) L' (Rec' L' r) c s t yp p n es ob D := by
  obtain ⟨j, -, h | ⟨a1, a2, f, -, h | ⟨b1, b2, b3, h⟩ | ⟨b1, d, -, h | ⟨d1, v, -, w, d3, d4, d5, h⟩⟩⟩⟩ := h
  · exact h.elim
  · exact h.elim
  · exact (hEnd _ h).back (sub_init (sub_init (.refl _))) fun _ _ g k ↦ ⟨j, sub_init g, .inr ⟨a1, a2, f, g, .inr (.inl ⟨b1, b2, b3, k⟩)⟩⟩
  · exact h.elim
  · exact (hRec _ _ _ h).back (sub_init (sub_init (sub_init (sub_init (.refl _))))) fun _ _ g k ↦
      ⟨j, sub_init (sub_init (sub_init g)), .inr ⟨a1, a2, f, sub_init (sub_init g), .inr (.inr ⟨b1, d, sub_init g, .inr ⟨d1, v, g, w, d3, d4, d5, k⟩⟩)⟩⟩

theorem WalksFull.cut {pc mk r k : Nat} {x : WalkState GPow} {w : MachineState} {Over Fin : List MachineState → MachineState → Prop} {Over' Fin' : List MachineState → MachineState → List MachineState → MachineState → Prop}
    (h : WalksFull (namedLeg L fun _ ↦ False) (fun _ ↦ False) c pc mk Over Fin r k x w D) (hO : ∀ D q, Over D q → CutAt Q L (D ++ [q]) fun L' z ↦ Over' L' z D q) (hF : ∀ D q, Fin D q → CutAt Q L (D ++ [q]) fun L' z ↦ Fin' L' z D q) :
    CutAt Q L D fun L' z ↦ WalksFull (namedLeg L' fun _ ↦ False) (fun _ ↦ False) c pc mk (Over' L' z) (Fin' L' z) r k x w D := by
  induction r generalizing k x w D with
  | zero =>
    obtain ⟨v, -, h | ⟨a, q, -, h | h⟩⟩ := h
    · exact h.elim
    · exact (hO _ _ h).back (sub_init (sub_init (.refl _))) fun _ _ g j ↦ ⟨v, sub_init g, .inr ⟨a, q, g, .inl j⟩⟩
    · exact (hF _ _ h).back (sub_init (sub_init (.refl _))) fun _ _ g j ↦ ⟨v, sub_init g, .inr ⟨a, q, g, .inr j⟩⟩
  | succ r ih =>
    obtain ⟨v, -, h | ⟨a, q, -, h | ⟨x', b1, b2, h⟩⟩⟩ := h
    · exact h.elim
    · exact (hO _ _ h).back (sub_init (sub_init (.refl _))) fun _ _ g j ↦ ⟨v, sub_init g, .inr ⟨a, q, g, .inl j⟩⟩
    · exact (ih h).back (sub_init (sub_init (.refl _))) fun _ _ g j ↦ ⟨v, sub_init g, .inr ⟨a, q, g, .inr ⟨x', b1, b2, j⟩⟩⟩

theorem LaunchFull.cut (h : LaunchFull namedLeg (fun _ ↦ False) off End L Rec c s D q) (hEnd : ∀ D, End D → CutAt Q L D fun L' r ↦ End' L' r D) (hRec : ∀ c s D, Rec c s D → CutAt Q L D fun L' r ↦ Rec' L' r c s D) :
    CutAt Q L (D ++ [q]) fun L' r ↦ LaunchFull namedLeg (fun _ ↦ False) off (End' L' r) L' (Rec' L' r) c s D q := by
  obtain ⟨t, yp, p, n, es, ob, bl, own, σ, tb, a0, a1, a2, ⟨a3, h⟩ | ⟨I, line, a3, w, -, h | ⟨P, σ1, b1, b2, h⟩⟩⟩ := h
  · exact (h.cut hEnd hRec).back (.refl _) fun _ _ _ k ↦ ⟨t, yp, p, n, es, ob, bl, own, σ, tb, a0, a1, a2, .inl ⟨a3, k⟩⟩
  · exact h.elim
  · exact (h.cut hEnd hRec).back (sub_init (.refl _)) fun _ _ g k ↦ ⟨t, yp, p, n, es, ob, bl, own, σ, tb, a0, a1, a2, .inr ⟨I, line, a3, w, g, .inr ⟨P, σ1, b1, b2, k⟩⟩⟩

theorem PassesFull.cut (hEnd : ∀ D, End D → CutAt Q L D fun L' r ↦ End' L' r D) :
    ∀ {k : Nat} {c : Ctx} {s : WalkState GPow} {D : List MachineState}, PassesFull namedLeg (fun _ ↦ False) off End L k c s D → CutAt Q L D fun L' r ↦ PassesFull namedLeg (fun _ ↦ False) off (End' L' r) L' k c s D := by
  intro k
  induction k with
  | zero => exact fun h ↦ h.elim
  | succ k ih =>
    intro c s D h
    have hRec : ∀ c s D, PassesFull namedLeg (fun _ ↦ False) off End L k c s D → CutAt Q L D fun L' r ↦ PassesFull namedLeg (fun _ ↦ False) off (End' L' r) L' k c s D := fun _ _ _ h ↦ ih h
    have over : ∀ D q, OverOn (fun _ ↦ False) End (PassesFull namedLeg (fun _ ↦ False) off End L k) c s D q →
        CutAt Q L (D ++ [q]) fun L' r ↦ OverOn (fun _ ↦ False) (End' L' r) (PassesFull namedLeg (fun _ ↦ False) off (End' L' r) L' k) c s D q := by
      rintro D q (h | ⟨a1, a2, h⟩ | ⟨y, w, a1, a2, a3, h⟩)
      · exact h.elim
      · exact (hEnd _ h).back (.refl _) fun _ _ _ j ↦ .inr (.inl ⟨a1, a2, j⟩)
      · exact (ih h).back (.refl _) fun _ _ _ j ↦ .inr (.inr ⟨y, w, a1, a2, a3, j⟩)
    obtain ⟨v, -, a, u, -, h | ⟨b1, q, -, h | ⟨y, mk, c1, c2, c3, h⟩⟩⟩ := h
    · exact h.elim
    · exact (over _ _ h).back (sub_init (sub_init (sub_init (.refl _)))) fun _ _ g j ↦ ⟨v, sub_init (sub_init g), a, u, sub_init g, .inr ⟨b1, q, g, .inl j⟩⟩
    · exact (WalksFull.cut h over fun _ _ h ↦ h.cut hEnd hRec).back (sub_init (sub_init (sub_init (.refl _)))) fun _ _ g j ↦ ⟨v, sub_init (sub_init g), a, u, sub_init g, .inr ⟨b1, q, g, .inr ⟨y, mk, c1, c2, c3, j⟩⟩⟩

/-- **All passes with no stop, cut at the end of what follows the epilogue.** -/
theorem HeadsFullOf.cut (h : HeadsFullOf namedLeg (fun _ ↦ False) off End L c D) (hEnd : ∀ D, End D → CutAt Q L D fun L' r ↦ End' L' r D) :
    CutAt Q L D fun L' r ↦ HeadsFullOf namedLeg (fun _ ↦ False) off (End' L' r) L' c D := by
  obtain ⟨v, -, a, k, h⟩ := h
  exact (h.cut hEnd).back (sub_init (.refl _)) fun _ _ g j ↦ ⟨v, g, a, k, j⟩

end

end

end ProverX64V3Clmul.Execute.SegRun.Top

#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.HeadsFullOf.cut
