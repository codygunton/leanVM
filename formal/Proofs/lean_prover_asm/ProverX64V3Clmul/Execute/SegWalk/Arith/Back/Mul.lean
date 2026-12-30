module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Pieces
public import ProverX64V3Clmul.Execute.SegWalk.Ranges
import ProverAsm.Heavy

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `back` for `MUL` from its pieces

`backRun false` case by case, as the pieces split it (`written(c)`, then `written(a)`,
`written(b)`, then `get(k)`, the zero test, `get(c)`, `put`):

- `backRun_unwritten`: `c` not written, the machine after `written(c)`;
- `backRun_same`: `c` written, `a` and `b` both or neither written, the machine after the three
  observes;
- `backRun_zero`: exactly one of `a`, `b` written, `k`'s word zero, the fault;
- `backRun_put`: else the other put to `c · k⁻¹`.

`back_mul_of_pieces`: the six pieces' contracts (`Back/Pieces.lean`) give `BackSpec` for `MUL`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Back

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open LeanVM LeanVM.Parameters LeanVM.Semantics
open ProverAsm.Model.Execute (Machine MachineM Fault maxCells)
open ProverAsm.Model.Segments (SegMem inRange)
open ProverAsm.Model.Hints (GPow)

/-! ## The monad's steps on a segment's machine -/

section Steps

variable {α : Type}

private theorem bind_written (x : Nat) (f : Bool → MachineM (SegMem GPow) α) (t : SegMem GPow) :
    (Machine.writtenS x >>= f) t = f ((t.observe x).1.state == .written) (t.observe x).2 := rfl

private theorem bind_get (x : Nat) (f : E → MachineM (SegMem GPow) α) (t : SegMem GPow) :
    (Machine.getS x >>= f) t = f (t.observe x).1.word (t.observe x).2 := rfl

private theorem put_run (x : Nat) (v : E) (t : SegMem GPow) :
    (Machine.putS x v : MachineM (SegMem GPow) Unit) t = .ok ((), t.put x v) := rfl

private theorem pure_run (t : SegMem GPow) :
    (pure () : MachineM (SegMem GPow) Unit) t = .ok ((), t) := rfl

private theorem throw_bind (f : Unit → MachineM (SegMem GPow) α) (t : SegMem GPow) :
    ((throw .backSolveThroughZero : MachineM (SegMem GPow) Unit) >>= f) t =
      .error .backSolveThroughZero := rfl

private theorem ite_run (p : Prop) [Decidable p] (x y : MachineM (SegMem GPow) α)
    (t : SegMem GPow) : (if p then x else y) t = if p then x t else y t := by
  by_cases h : p <;> simp only [h, ↓reduceIte]

end Steps

public section

variable {aa ab ac : Nat} {s : SegMem GPow}

/-- `c` written, as `written(c)`'s `Bool`. -/
private theorem written_true (h : (s.observe ac).1.state = .written) :
    ((s.observe ac).1.state == .written) = true := by
  rw [h]; rfl

/-- `c` not written, as `written(c)`'s `Bool`. -/
private theorem written_false (h : (s.observe ac).1.state ≠ .written) :
    ((s.observe ac).1.state == .written) = false := by
  cases hx : (s.observe ac).1.state <;> first | rfl | exact absurd hx h

/-- **`c` not written**: nothing past `written(c)`. -/
theorem backRun_unwritten (h : (s.observe ac).1.state ≠ .written) :
    backRun false aa ab ac s = .ok ((), (s.observe ac).2) := by
  simp only [backRun, Bool.not_false, ↓reduceIte, bind_written, written_false h,
    Bool.false_eq_true, pure_run]

/-- **`c` written, `a` and `b` both or neither**: nothing past the three observes. -/
theorem backRun_same (h : (s.observe ac).1.state = .written)
    (heq : hasA (s.observe ac).2 aa = hasB (s.observe ac).2 aa ab) :
    backRun false aa ab ac s = .ok ((), obsAB (s.observe ac).2 aa ab) := by
  have hb : (hasA (s.observe ac).2 aa != hasB (s.observe ac).2 aa ab) = false := by
    rw [heq]; exact bne_self_eq_false _
  simp only [hasA, hasB] at hb
  simp only [backRun, Bool.not_false, ↓reduceIte, bind_written, written_true h, hb,
    Bool.false_eq_true, pure_run]
  rfl

/-- **Exactly one of `a`, `b` written, `k`'s word zero**: the fault. -/
theorem backRun_zero (h : (s.observe ac).1.state = .written)
    (hne : hasA (s.observe ac).2 aa ≠ hasB (s.observe ac).2 aa ab)
    (h0 : ((obsAB (s.observe ac).2 aa ab).observe
      (cellK (hasA (s.observe ac).2 aa) aa ab)).1.word = 0) :
    backRun false aa ab ac s = .error .backSolveThroughZero := by
  have hb : (hasA (s.observe ac).2 aa != hasB (s.observe ac).2 aa ab) = true := bne_iff_ne.mpr hne
  simp only [hasA, hasB] at hb
  simp only [obsAB, cellK, hasA] at h0
  simp only [backRun, Bool.not_false, ↓reduceIte, bind_written, written_true h, hb, bind_get,
    ite_run, throw_bind]
  -- `a`'s state fixed, the zero test is the one `if` left
  by_cases hA : (((s.observe ac).2.observe aa).1.state == .written) = true <;>
    simp only [hA, Bool.false_eq_true, ↓reduceIte, reduceIte] at h0 ⊢ <;> split <;> rename_i hz <;>
    first | exact absurd h0 hz | rfl

/-- **Exactly one of `a`, `b` written, `k`'s word not zero**: the other put to `c · k⁻¹`. -/
theorem backRun_put (h : (s.observe ac).1.state = .written)
    (hne : hasA (s.observe ac).2 aa ≠ hasB (s.observe ac).2 aa ab)
    (h0 : ((obsAB (s.observe ac).2 aa ab).observe
      (cellK (hasA (s.observe ac).2 aa) aa ab)).1.word ≠ 0) :
    backRun false aa ab ac s =
      let ha := hasA (s.observe ac).2 aa
      let r := (obsAB (s.observe ac).2 aa ab).observe (cellK ha aa ab)
      .ok ((), (r.2.observe ac).2.put (cellT ha aa ab) ((r.2.observe ac).1.word * r.1.word⁻¹)) := by
  have hb : (hasA (s.observe ac).2 aa != hasB (s.observe ac).2 aa ab) = true := bne_iff_ne.mpr hne
  simp only [hasA, hasB] at hb
  simp only [obsAB, cellK, cellT, hasA] at h0 ⊢
  simp only [backRun, Bool.not_false, ↓reduceIte, bind_written, written_true h, hb, bind_get,
    ite_run]
  -- `a`'s state fixed, the zero test is the one `if` left
  by_cases hA : (((s.observe ac).2.observe aa).1.state == .written) = true <;>
    simp only [hA, Bool.false_eq_true, ↓reduceIte, reduceIte] at h0 ⊢ <;> split <;> rename_i hz <;>
    first | exact absurd hz h0 | exact put_run _ _ _

/-- **The back-solve uses five looks**: at most five events that are no store. -/
theorem backRun_uses {isXor : Bool} {s1 : SegMem GPow} (haa : aa < maxCells) (hab : ab < maxCells) (h : backRun isXor aa ab ac s = .ok ((), s1)) :
    ProverAsm.Model.Segments.Uses 5 0 s s1 := by
  cases isXor with
  | true =>
    have h : (Except.ok ((), s) : Except Fault (Unit × SegMem GPow)) = .ok ((), s1) := h
    obtain rfl : _ = s1 := (Prod.mk.inj (Except.ok.inj h)).2
    exact (ProverAsm.Model.Segments.Uses.refl s).mono (by decide) (Nat.le_refl _)
  | false =>
    have u1 := ProverAsm.Model.Segments.Uses.observe s ac
    have u2 := (u1.trans (.observe _ aa)).trans (.observe _ ab)
    by_cases hw : (s.observe ac).1.state = .written
    · by_cases heq : hasA (s.observe ac).2 aa = hasB (s.observe ac).2 aa ab
      · rw [backRun_same hw heq] at h
        obtain rfl : _ = s1 := (Prod.mk.inj (Except.ok.inj h)).2
        exact u2.mono (by decide) (Nat.le_refl _)
      · by_cases h0 : ((obsAB (s.observe ac).2 aa ab).observe (cellK (hasA (s.observe ac).2 aa) aa ab)).1.word = 0
        · rw [backRun_zero hw heq h0] at h
          exact absurd h (by simp)
        · rw [backRun_put hw heq h0] at h
          obtain rfl : _ = s1 := (Prod.mk.inj (Except.ok.inj h)).2
          exact ((u2.trans (.observe _ _)).trans (.observe _ ac)).trans (.put _ (by unfold cellT; split <;> assumption) _)
    · rw [backRun_unwritten hw] at h
      obtain rfl : _ = s1 := (Prod.mk.inj (Except.ok.inj h)).2
      exact u1.mono (by decide) (Nat.le_refl _)

variable [Host] {ρ : RunCfg} {k : Nat} {c : OpCtx}

/-- **`back`'s contract for `MUL` from its pieces'.** -/
theorem back_mul_of_pieces (hA : ObsCSpec ρ k c) (hB : ObsABSpec ρ k c) (hG : GetSpec ρ k c)
    (hI : InvSpec ρ k c) (hP : PutBSpec ρ k c) (hZ : ZeroSpec ρ k c) : BackSpec ρ k c false := by
  intro aa ab ac m H hF haa hab hac hBP hfit hroom
  refine Eventually.bindR (hA aa ab ac m H hF haa hab hac hBP hfit) fun st h ↦ ?_
  obtain ⟨d, pc⟩ := st
  rcases h with ⟨hpc1, hnw, hRP⟩ | ⟨hpc1, hw, hOA⟩ | hs
  · -- `c` not written
    exact .done _ (.inl ⟨hpc1, _, backRun_unwritten hnw, hRP⟩)
  · -- `c` written: `written(a)`, `written(b)`
    obtain ⟨e, he, hpcE⟩ : ∃ e, (e = 6275 ∧ inRange (c.s.observe ac).2.seg.own.1 aa ∨
        e = 6287 ∧ ¬ inRange (c.s.observe ac).2.seg.own.1 aa) ∧ pc = Host.addrOf (k + e) := by
      rcases hpc1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨6275, .inl ⟨rfl, h2⟩, h1⟩
      · exact ⟨6287, .inr ⟨rfl, h2⟩, h1⟩
    subst hpcE
    have r1 := hroom.uses (n := 5) (k := 1) (r := 4) (j := 0) (.observe c.s ac)
    have r2 := (r1.uses (n := 4) (k := 1) (r := 4) (j := 0) (.observe _ aa)).uses (n := 3) (k := 1) (r := 4) (j := 0) (.observe _ ab)
    refine Eventually.bindR (hB aa ab ac _ d e H hF (SegMem.observe_ranges _ _) (r1.mono (by decide) (by decide)) hOA he) fun st h ↦ ?_
    obtain ⟨d2, pc2⟩ := st
    rcases h with ⟨hpc2, heq, hRP⟩ | ⟨hpc2, hne, hKP⟩ | hs
    · exact .done _ (.inl ⟨hpc2, _, backRun_same hw heq, hRP⟩)
    · -- exactly one written: `get(k)`, the zero test, `get(c)`
      dsimp only at hpc2
      subst hpc2
      have hs2 : SegMem.SameRanges c.s (obsAB (c.s.observe ac).2 aa ab) := ((SegMem.observe_ranges _ _).trans (SegMem.observe_ranges _ _)).trans (SegMem.observe_ranges _ _)
      refine Eventually.bindR (hG aa ab ac _ _ d2 H hF hs2 (r2.mono (by decide) (by decide)) hKP) fun st h ↦ ?_
      obtain ⟨d3, pc3⟩ := st
      rcases h with ⟨hpc3, h0, hZP⟩ | ⟨hpc3, h0, hIP⟩ | hs
      · -- `k`'s word zero
        dsimp only at hpc3
        subst hpc3
        refine (hZ ac _ d3 H hF (hs2.trans (SegMem.observe_ranges _ _)) ((r2.uses (n := 2) (k := 1) (r := 4) (j := 0) (.observe _ _)).mono (by decide) (by decide)) hZP).monoR fun st h ↦ ?_
        rcases h with ⟨hpc4, hE⟩ | hs
        · exact .inr (.inl ⟨hpc4, .backSolveThroughZero, backRun_zero hw hne h0, hE⟩)
        · exact .inr (.inr hs)
      · -- the quotient, `put`
        dsimp only at hpc3
        subst hpc3
        refine Eventually.bindR (hI aa ab ac _ _ _ _ d3 H hF ((hs2.trans (SegMem.observe_ranges _ _)).trans (SegMem.observe_ranges _ _)) h0 hIP) fun st h ↦ ?_
        obtain ⟨d4, pc4⟩ := st
        rcases h with ⟨hpc4, hPP⟩ | hs
        · dsimp only at hpc4
          subst hpc4
          refine (hP aa ab ac _ _ _ d4 H hF ((hs2.trans (SegMem.observe_ranges _ _)).trans (SegMem.observe_ranges _ _))
            (((r2.uses (n := 2) (k := 1) (r := 4) (j := 0) (.observe _ _)).uses (n := 1) (k := 1) (r := 4) (j := 0) (.observe _ _)).mono (by decide) (by decide)) hPP).monoR fun st h ↦ ?_
          rcases h with ⟨hpc5, hRP⟩ | hs
          · exact .inl ⟨hpc5, _, backRun_put hw hne h0, hRP⟩
          · exact .inr (.inr hs)
        · exact .done _ (.inr (.inr hs))
      · exact .done _ (.inr (.inr hs))
    · exact .done _ (.inr (.inr hs))
  · exact .done _ (.inr (.inr hs))

end

#guard_axioms backRun_put
#guard_axioms back_mul_of_pieces

end ProverX64V3Clmul.Execute.SegWalk.Arith.Back
