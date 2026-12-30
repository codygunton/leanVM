module

public import ProverX64V3Clmul.Execute.SegWalk.Room
public import ProverX64V3Clmul.Execute.SegWalk.ModelUses
public import ProverX64V3Clmul.Execute.SegWalk.Deref.Mid
public import ProverX64V3Clmul.Execute.SegWalk.Deref.A2.Model
public import ProverX64V3Clmul.Execute.SegWalk.Deref.Read.Uses
public import ProverX64V3Clmul.Execute.SegWalk.Deref.Write.Model

/-!
# `walk::<Segment>`'s `Deref` handler: what each part of the step adds to the segment's lists

`Uses k j s t` for each machine at which the handler goes on: the read (`readE_uses`; its copy: `Deref/Read/Uses.lean`), `a2`'s logarithms (`a2Res_uses`), the event of
`deref_cell` (`linkEvent_uses`), the write in each mode (`writeOf_uses`), the counts and the row (`bumpsRow_uses`). In all: one event and
three counts (`read`, two `bump`s), and two links of a cell.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Deref

open LeanVM LeanVM.Parameters LeanVM.Semantics
open ProverAsm.Model.Execute (Machine cellAt maxCells asBase)
open ProverAsm.Model.Execute.Except (ok_bind')
open ProverAsm.Runtime
open ProverAsm.Model.Segments
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Execute.SegWalk.Deref.Write (powOf powPut)

public section

section
variable {T : Type} (s : SegMem T)

/-- **The event of a `deref_cell`**, unless both cells are own. -/
theorem linkEvent_uses (a b : Nat) : Uses 1 0 s (if !(s.own a && s.own b) then s.event (.link a b) else s) := by
  split
  · exact ⟨.event s rfl, .of_keep (SegMem.keep_event s _ (fun _ _ h ↦ by cases h) fun _ h ↦ by cases h) fun _ _ ↦ id, Nat.le_refl _,
      fun _ ↦ Nat.le_refl _, id⟩
  · exact (Uses.refl s).mono (Nat.zero_le _) (Nat.le_refl _)

/-- **The counts and the row.** -/
theorem counts_uses {a b : Nat} (ha : a < maxCells) (hb : b < maxCells) : Uses 0 2 s ((((s.bump a).2.bump b).2).row 3) :=
  ((Uses.bump s ha).trans (.bump _ hb)).trans (row_uses _ 3)

end

variable (s : SegMem GPow)

/-- **The read**: one count. -/
theorem readE_uses {s : SegMem GPow} {fp o1 : Nat} {pAddr : K} {p : E} {t : SegMem GPow} (h : readE s fp o1 = .ok (pAddr, p, t)) : Uses 0 1 s t := by
  unfold readE at h
  rcases hc : cellAt fp o1 with f | a <;> rw [hc] at h
  · cases h
  have ha : a < maxCells := by
    unfold cellAt ProverAsm.Model.Execute.runAt at hc
    split_ifs at hc with h1
    cases hc
    omega
  rw [ok_bind'] at h
  have hu := Uses.read s ha
  generalize s.read a = q at h hu
  unfold baseRes at h
  split at h
  · cases h
  · cases h
    exact hu

/-- **`a2`'s logarithms** change the cache alone. -/
theorem a2Res_uses {s : SegMem GPow} {x : K} {b : Nat} {pAddr : K} {o2 : Nat} {p : E} {a2 : Nat} {t : SegMem GPow}
    (h : a2Res (s.gLogBelow x b) pAddr o2 p = .ok (a2, t)) : Uses 0 0 s t := by
  have h0 := gLogBelow_uses s x b
  generalize s.gLogBelow x b = q at h h0
  obtain ⟨o, s1⟩ := q
  have hg : ∀ {a : Nat} {s3 : SegMem GPow}, gLogRes (Machine.gLogBelow s1 (pAddr * g ^ o2) maxCells) (.wildPointer p) = .ok (a, s3) → Uses 0 0 s1 s3 := by
    intro a s3 h
    have hr := gLogBelow_uses s1 (pAddr * g ^ o2) maxCells
    rw [← gLogBelow_seg] at hr
    generalize Machine.gLogBelow s1 (pAddr * g ^ o2) maxCells = q at h hr
    obtain ⟨_ | k, s4⟩ := q
    · cases h
    · simp only [gLogRes, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact hr
  cases o with
  | none => exact h0.trans (hg h)
  | some b =>
    unfold a2Res at h
    dsimp only at h
    split at h
    · simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact h0
    · exact h0.trans (hg h)

theorem powOf_uses (k : Nat) : Uses 0 0 s (powOf s k).2 := (gNote_uses s k).trans (gPow_uses _ k)

/-- **`Pc`'s and `Fp`'s write.** -/
theorem powPut_uses (k : Nat) {a : Nat} (ha : a < maxCells) : Uses 0 0 s (powPut s k a) := (powOf_uses s k).trans (.put _ ha _)

/-- **The write in each mode**: one event and two links of a cell at most. -/
theorem writeOf_uses (mode : DerefMode) (pc fp : Nat) {a b : Nat} (ha : a < maxCells) (hb : b < maxCells) : Uses 1 2 s (writeOf mode pc fp s a b) := by
  cases mode
  · exact .derefCell s ha hb
  · exact (powPut_uses s (pc + 2) ha).mono (Nat.zero_le _) (Nat.zero_le _)
  · exact (powPut_uses s fp ha).mono (Nat.zero_le _) (Nat.zero_le _)

theorem bumpsRow_uses {a b : Nat} (ha : a < maxCells) (hb : b < maxCells) : Uses 0 2 s (bumpsRow s a b) := counts_uses s ha hb

end

end ProverX64V3Clmul.Execute.SegWalk.Deref

#guard_axioms ProverX64V3Clmul.Execute.SegWalk.Deref.readE_uses
#guard_axioms ProverX64V3Clmul.Execute.SegWalk.Deref.a2Res_uses
#guard_axioms ProverX64V3Clmul.Execute.SegWalk.Deref.linkEvent_uses
#guard_axioms ProverX64V3Clmul.Execute.SegWalk.Deref.writeOf_uses
#guard_axioms ProverX64V3Clmul.Execute.SegWalk.Deref.bumpsRow_uses
