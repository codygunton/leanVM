module

public import ProverX64V3Clmul.Execute.ExecOnce.PlanFold
public import ProverX64V3Clmul.Execute.ExecOnce.MarkRun
import ProverX64V3Clmul.Execute.ExecOnce.RunStreams
import ProverAsm.Heavy

/-!
# The marks that the loop stored are the plan's (x86-64)

`mark_word`: the word `v` that the marks' loop put in list `j` (`MarkIs`) is `planNew`'s mark (`planMark`), for the
loop's streams `ss`, pops `ps` and ids `hsv` as the model has them at the end of the parts (`PSt`).
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Model.Execute
open ProverX64V3Clmul.Execute.WalkMem (markWord)
open LeanVM.Parameters (E)

public section

variable {c : Call} {x : PCx} {H : StrHdr} {ss : List StrE} {ps hsv : List Nat} {cp : Compiled}
  {lp : BitVec 64} {L : Nat} {ln fs : Nat → Nat}

/-- A stream's entries, by its words and by the model: more than 21. -/
private theorem ent_len {wit : List (String × List (List E))} {we : Nat → BitVec 64 × Nat} (hw : WitOf c wit we)
    {s : String} {a : BitVec 64} {b : Nat} (h : EntOk c we s a b) :
    (a ≠ 0 ∧ 21 < if a = 0 then 0 else b) ↔ 5 + 2 * 8 < (Stream.mk (entriesOf wit s) 0).len := by
  obtain ⟨e1, e2⟩ := entriesOf_ent hw h
  unfold Stream.len
  cases he : entriesOf wit s with
  | none =>
    rw [he] at e1
    have ha : a = 0 := by simpa using e1.symm
    simp [ha]
  | some es =>
    rw [he] at e1
    have ha : a ≠ 0 := by simpa using e1.symm
    rw [ite_eq_right ha, ← e2 es he]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨ha, h⟩⟩

/-- **Which streams may be a loop's**, by the loop's words and by the plan. -/
theorem loopS_iff (hw : WitOf c x.wit x.we) (hP : PSt c x x.T H ss ps hsv) (hF : modelAt x x.T = planFold cp x.wit)
    (s : Nat) : LoopS (markP x H ss ps hsv lp L ln fs) s ↔ planLoop cp x.wit s = true := by
  obtain ⟨strs, pr, hmod⟩ := hP.mod
  have hst := modelAt_streams x x.T
  rw [← hmod] at hst hF
  have hst : strs = (ss.map (·.1)).map fun s ↦ ⟨entriesOf x.wit s, 0⟩ := hst
  subst hst
  unfold planLoop LoopS markP
  rw [← hF]
  dsimp only
  have key : ((ss.getD s ("", 0, 0)).2.1 ≠ 0 ∧ 21 < if (ss.getD s ("", 0, 0)).2.1 = 0 then 0 else
      (ss.getD s ("", 0, 0)).2.2) ↔ ProverAsm.Model.Execute.mayBeLoop
        ((((ss.map (·.1)).map fun s ↦ (⟨entriesOf x.wit s, 0⟩ : Stream)).getD s ⟨none, 0⟩).len) = true := by
    unfold ProverAsm.Model.Execute.mayBeLoop
    rw [decide_eq_true_iff]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases hs : ss[s]? with
    | none => simp [Stream.len]
    | some en => exact ent_len hw (hP.ent en (List.mem_of_getElem? hs))
  rw [Bool.and_eq_true, Bool.and_eq_true, ← key, bne_iff_ne, beq_iff_eq, and_assoc]
  exact Iff.rfl

/-- **The stored mark is the plan's.** -/
theorem mark_word (hw : WitOf c x.wit x.we) (hP : PSt c x x.T H ss ps hsv) (hF : modelAt x x.T = planFold cp x.wit)
    {j v : Nat} (hj : j < cp.hints.length) (hln : ln j = cp.hints[j].2.length) (hfs : fs j = planFirst cp j)
    (hroom : fs j + ln j ≤ hsv.length) (h : MarkIs (markP x H ss ps hsv lp L ln fs) j v) :
    v = markWord (planMark cp x.wit j) := by
  have hids : planIds cp x.wit = hsv := by
    obtain ⟨strs, pr, hmod⟩ := hP.mod
    show (planFold cp x.wit).2.2.2.1 = hsv
    rw [← hF, ← hmod]
  have hm : planMark cp x.wit j = ((hsv.drop (fs j)).take (ln j)).find? (planLoop cp x.wit) := by
    unfold planMark
    rw [hids, ← hfs, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some, ← hln]
  have hlen : ((hsv.drop (fs j)).take (ln j)).length = ln j := by
    rw [List.length_take, List.length_drop]
    omega
  have hget : ∀ i (hi : i < ((hsv.drop (fs j)).take (ln j)).length),
      ((hsv.drop (fs j)).take (ln j))[i] = hsv.getD (fs j + i) 0 := fun i hi ↦ by
    rw [List.getElem_take, List.getElem_drop, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem, Option.getD_some]
  have hL := loopS_iff (lp := lp) (L := L) (ln := ln) (fs := fs) hw hP hF
  rw [hm]
  rcases h with ⟨i, hi, rfl, hs, hb⟩ | ⟨rfl, hb⟩
  · have hi' : i < ((hsv.drop (fs j)).take (ln j)).length := hlen.symm ▸ hi
    have hf : ((hsv.drop (fs j)).take (ln j)).find? (planLoop cp x.wit) = some (hsv.getD (fs j + i) 0) := by
      rw [List.find?_eq_some_iff_getElem]
      refine ⟨(hL _).mp hs, i, hi', hget i hi', fun t ht ↦ ?_⟩
      rw [hget t (Nat.lt_trans ht hi')]
      have hn : ¬ planLoop cp x.wit (hsv.getD (fs j + t) 0) = true := fun hp ↦ hb t ht ((hL _).mpr hp)
      rw [Bool.not_eq_true] at hn
      rw [hn]
      rfl
    rw [hf]
    rfl
  · have hf : ((hsv.drop (fs j)).take (ln j)).find? (planLoop cp x.wit) = none := by
      rw [List.find?_eq_none]
      intro s hs hp
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hs
      rw [hget i hi] at hp
      have hi' : i < ln j := by rwa [hlen] at hi
      exact hb i hi' ((hL _).mpr hp)
    rw [hf]
    rfl

#guard_axioms mark_word

end

end ProverX64V3Clmul.Execute.ExecOnce
