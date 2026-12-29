module

public import ProverAsm.Contract.Commit.TransformOnce
public import ProverAsm.Contract.Commit.Room
import ProverAsm.Heavy

/-!
# `transform`'s precondition at a stronger runtime

A runtime that says how much room the heap has is stronger than the one of the sink's calls (`Weaker`). `transform`'s
own code can be run at the stronger one. Its precondition there says of the sink's code only what its model says: at
`2 ^ 64` bytes of stack no call of the sink starts.

- `transformPre_strong`, `TransformPreOnce.strong`: the preconditions at a stronger runtime whose invariant holds of the
  memory at the entry.
-/

namespace ProverAsm.Contract.Commit

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.Room (Weaker)

public section

variable [Kraken.Labels] {Bad Ro : BitVec 64 → Prop} {exe : Executable} {rt rt' : Runtime} {S Ss : Nat} {σ : RtState}
  {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches} {a : TransformArgs} {j : SinkJob} {J : BitVec 64 → Prop}
  {H : DataMem → List (BitVec 64 × Nat)} {m : MachineData}

/-- **`TransformPre` at a stronger runtime**, where no call of the sink starts. -/
theorem transformPre_strong (h : TransformPre exe rt S Ss σ T pool wp cell sc a j J H m) (hI : rt'.Inv σ m.dmem) :
    TransformPre exe rt' S (2 ^ 64) σ T pool wp cell sc a j J H m := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, ev, tb, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14,
    b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, b32, b33⟩ := h
  refine ⟨a1, a2, ⟨a3.1, hI, a3.2.2⟩, a4, a5, a6, a7, a8, a9, a10, ev, tb, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11,
    b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, ?_, b33⟩
  obtain ⟨B, P, W, R, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10⟩ := b32
  refine ⟨B, P, W, R, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10.imp_right ?_⟩
  rintro ⟨Loc, steps, l0, L, O, d1, d2, d3, d4, _, _, _, _, _, _, _, C⟩
  exact ⟨Loc, steps, l0, L, O, d1, d2, d3, d4, sinkStepsRealized_model C.init C.reads C.final C.split C.bl0 C.flat⟩

/-- The sink's clause at a stronger runtime, where no call of the sink starts. -/
theorem SinkAdmissibleOnce.strong (h : SinkAdmissibleOnce Bad Ro exe rt Ss T a j J H) (hw : Weaker rt' rt) :
    SinkAdmissibleOnce Bad Ro exe rt' (2 ^ 64) T a j J H := by
  have hg : ∀ {γ d}, GhostOk rt' T γ d → GhostOk rt T γ d := fun h => ⟨⟨hw _ _ h.1.1, h.1.2⟩, h.2⟩
  obtain ⟨Loc, steps, l0, L, W, d1, d2, d3, real⟩ := h
  refine ⟨Loc, steps, l0, L, W, d1, d2, d3, fun Base H0 => ?_⟩
  obtain ⟨bsteps, Op, Rep, Bl, Rd, Wr, Priv, segs, At, hpos, hwr, C⟩ := real Base H0
  exact ⟨bsteps, Op, fun M γ s => Rep M γ s ∧ GhostOk rt' T γ M, Bl, fun _ _ _ _ _ _ => False, fun _ _ _ _ _ _ => False,
    fun _ _ _ _ _ _ => False, segs, fun _ _ _ _ _ _ _ _ => False, hpos,
    ⟨fun _ _ _ _ _ _ h => h.elim, fun M γ s q h => hwr.words M γ s q h.1, hwr.once⟩,
    { init := fun d γ h1 h2 h3 h4 h5 => ⟨C.init d γ h1 (hg h2) h3 h4 h5, h2⟩
      ghost := fun _ _ _ h => h.2
      reads := fun M M' γ γ' s h h1 h2 h3 h4 => ⟨C.reads M M' γ γ' s h.1 (hg h1) h2 h3 h4, h1⟩
      final := fun M γ s h => C.final M γ s h.1
      known := fun M γ s h => C.known M γ s h.1
      old := fun M γ s h => C.old M γ s h.1
      split := C.split
      bl0 := C.bl0
      idle0 := C.idle0
      flat := C.flat
      start := fun _ _ _ m0 _ _ _ _ hc => absurd (rspOf m0).isLt (Nat.not_lt.mpr hc.1.1.1)
      rep := fun _ _ _ _ _ _ _ _ h => h.elim
      link := fun _ _ _ _ _ _ _ _ h => h.elim
      seg := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => h.elim
      rdIn := fun _ _ _ _ _ _ h => h.elim
      wrIn := fun _ _ _ _ _ _ h => h.elim
      sets := fun _ _ _ _ _ _ _ _ _ => ⟨id, id⟩
      heap := fun M M0 γ s h => C.heap M M0 γ s h.1
      words := C.words
      wordsOff := fun M γ s q w h => C.wordsOff M γ s q w h.1
      wordsRead := C.wordsRead
      later := fun _ _ _ _ _ _ _ _ _ _ _ _ _ h => h.elim
      excl := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => h.elim
      held := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => h.elim
      priv := fun _ _ _ _ _ _ _ _ _ h => h.elim
      atomicOnly := fun _ _ _ _ _ _ _ _ _ h => h.elim
      keep := fun _ _ _ _ _ _ _ _ _ _ h => h.elim
      stable := fun _ _ _ _ _ _ _ _ _ _ _ h => h.elim
      done := fun _ _ _ _ _ _ _ h => h.elim }⟩

/-- **`TransformPreOnce` at a stronger runtime**, where no call of the sink starts. -/
theorem TransformPreOnce.strong (h : TransformPreOnce Bad exe rt S Ss σ T pool wp cell sc a j J H m)
    (hw : Weaker rt' rt) (hI : rt'.Inv σ m.dmem) :
    TransformPreOnce Bad exe rt' S (2 ^ 64) σ T pool wp cell sc a j J H m := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, ⟨_, h9⟩, h10, h11⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, ⟨_, transformPre_strong h9 hI⟩, h10.strong hw, h11⟩

end

#guard_axioms transformPre_strong
#guard_axioms TransformPreOnce.strong

end ProverAsm.Contract.Commit
