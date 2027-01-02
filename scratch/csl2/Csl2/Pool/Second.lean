import Csl2.Pool.End
import Csl2.Pool.Refused

/-!
# A second site: what it costs

`rs` (the claim that copies byte 16 to byte 17, `Refused.lean`) as a site of the theorem: its obligations
(`Site.Ok`) and the end theorem by instantiation. Nothing of the invariant's proof is redone.
-/

namespace Csl2.Pool

open ProverAsm.Threads

theorem rs_run {r r' : Regs} {m m' : Mem} (h : SeqRun rs (20, r, m) (21, r', m')) :
    m' = Ent.apply m ⟨[(17, some (get m 16))], false, false⟩ := by
  generalize hx : ((20 : Nat), r, m) = x at h
  generalize hy : ((21 : Nat), r', m') = y at h
  induction h with
  | refl x => subst hx; cases hy
  | step h1 h2 hr _ =>
    cases hx
    cases hr with
    | refl _ => cases hy; rfl
    | step h1' h2' _ => exact absurd h2' (by simp [rs])

theorem rs_ok : rs.Ok where
  c0 := by simp [rs]
  c01 := by simp [rs]
  ce := by decide
  cn := by decide
  en := by decide
  gc := by decide
  ge := by decide
  gn := by decide
  apart := by
    intro a ha
    rcases ha with ha | ha <;> (simp only [rs] at ha; subst ha; decide)
  reads := fun pc r m m' h => by
    simp only [rs, get]; rw [h 16 (.inl rfl)]
  writes := fun pc r m e he x hx => by simp [rs] at he; subst he; simp at hx; subst hx; rfl
  disj := fun pc r m => by simp [rs]
  stays := fun pc r m _ _ => by simp [rs]
  preX := fun m m' h hp => by simp only [rs, get] at hp ⊢; rw [← h 16 (.inl rfl)]; exact hp
  postX := fun m m' h hp => by
    simp only [rs, get] at hp ⊢; rw [← h 16 (.inl rfl), ← h 17 (.inr rfl)]; exact hp
  triple := fun r m _ r' m' h => by
    have := rs_run h
    subst this
    show get _ 17 = get _ 16
    rw [get_apply_eq, get_apply_ne _ _ (by decide)]

/-- **The second site's theorem**, by instantiation. -/
theorem rs_out {S0 St : Sys TL Mem Ent Unit} (h0 : Start rs S0) (h : Reach (arch rs) S0 St) {t : Thr TL}
    (ht : St.thr 0 = some t) (hout : t.st.pc = 9) : Out rs (S0.view (arch rs) 0) St :=
  site_out rs_ok h0 h ht hout

end Csl2.Pool
