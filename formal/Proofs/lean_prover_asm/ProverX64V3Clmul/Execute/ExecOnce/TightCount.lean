module

public import ProverAsm.Model.End.InputSums
public import ProverX64V3Clmul.Execute.ExecOnce.TightReads
public import ProverX64V3Clmul.Execute.SegWalk.ShortNames
public import ProverX64V3Clmul.Execute.WalkMem.BareAt
import ProverX64V3Clmul.Execute.SegWalk.Covered
import ProverX64V3Clmul.Execute.WalkMem.BareFoot
import ProverAsm.Runtime.Ranges
import ProverAsm.Heavy

/-!
# The bytes that the walks read are few (x86-64)

`tight_noLong`: `TightReads` has fewer than `2 ^ 59` bytes, so it has no long name, for a program without functions and lines (`BareAt`) and with the sums that a valid input gives
(`ProverAsm.Model.End.InputSums`).
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Model.Execute
open ProverAsm.Model.End (armLen)
open ProverAsm.Statement.TranscriptTier (Region InRegions)
open ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.SegWalk (Covered NoLong)

public section

private theorem sum_two {α : Type} (f g : α → Nat) (a b : Nat) (xs : List α) :
    (xs.map fun x ↦ a * f x + b * g x).sum = a * (xs.map f).sum + b * (xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih, Nat.mul_add]
    omega

/-- A hint's 40 bytes and what it points to. -/
private theorem hint_covered {d : DataMem} {a : BitVec 64} {h : RHint} (hh : hintFields d a h) :
    Covered (fun p ↦ InRange a 40 p ∨ hintRefs d a h p) (40 * 1 + 4 * armLen h) := by
  cases h
  case allocArm ptr sel sizes =>
    obtain ⟨-, -, p, h3, h4, -⟩ := hh
    refine ((Covered.range a 40).or (Covered.range p (4 * sizes.length))).mono (fun q hq ↦ hq.imp_right ?_) (Nat.le_refl _)
    rintro ⟨sp, len, e1, e2, hin⟩
    have h5 : sp = p.toNat := e1.2.symm.trans h3.2
    have h6 : len = sizes.length := e2.2.symm.trans h4.2
    subst h5 h6
    rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at hin
  all_goals exact ((Covered.range a 40).or Covered.none).mono (fun _ h ↦ h) (by simp [armLen])

/-- **No long name is among the bytes that the walks read.** -/
theorem tight_noLong {R : BitVec 64 → Prop} {d : DataMem} {pl : BitVec 64} {cp : Compiled} {ids : List Nat} {mk : Nat → Option Nat} {at' : List Nat} {ph : PlanHdr}
    {nr er : List Region} (h : PlanSrc R d pl cp ids mk at' ph) (hb : BareAt d ph.program) (size : cp.prog.size < 2 ^ 30) (lists : cp.hints.length < 2 ^ 32)
    (hints : (cp.hints.map (·.2.length)).sum ≤ 2 ^ 32) (arms : (cp.hints.map fun e ↦ (e.2.map armLen).sum).sum ≤ 2 ^ 32) (hids : ids.length ≤ 2 ^ 32)
    (names : (nr.map (·.2)).sum ≤ 2 ^ 32) (entries : (er.map (·.2)).sum ≤ 2 ^ 38) : NoLong (TightReads d pl cp ids ph nr er) := by
  have hH : Covered (fun p ↦ ∃ j, ∃ hj : j < cp.hints.length, ∃ i, ∃ hi : i < cp.hints[j].2.length, InRange (ph.lhp j + BitVec.ofNat 64 (40 * i)) 40 p ∨
      hintRefs d (ph.lhp j + BitVec.ofNat 64 (40 * i)) cp.hints[j].2[i] p) (40 * (cp.hints.map (·.2.length)).sum + 4 * (cp.hints.map fun e ↦ (e.2.map armLen).sum).sum) := by
    rw [← sum_two]
    refine Covered.index (Z := fun j (e : Nat × List RHint) p ↦ ∃ i, ∃ hi : i < e.2.length, InRange (ph.lhp j + BitVec.ofNat 64 (40 * i)) 40 p ∨
      hintRefs d (ph.lhp j + BitVec.ofNat 64 (40 * i)) e.2[i] p) fun j hj ↦ ?_
    have := Covered.index (f := fun x ↦ 40 * 1 + 4 * armLen x) (Z := fun i x p ↦ InRange (ph.lhp j + BitVec.ofNat 64 (40 * i)) 40 p ∨
      hintRefs d (ph.lhp j + BitVec.ofNat 64 (40 * i)) x p) fun i hi ↦ hint_covered (h.hint j hj i hi).2.1
    rw [sum_two (fun _ ↦ 1)] at this
    simpa using this
  have hS : Covered (SegWalk.sitesFoot d ph.program) 40 := (Covered.range (ph.program + 32#64) 40).mono (fun q hq ↦ by
    obtain ⟨j, hj, rfl⟩ := hb.foot hq
    exact inRange_add hj) (Nat.le_refl _)
  refine Covered.noLong ((Covered.range _ _).or ((Covered.range _ _).or ((Covered.range _ _).or (hH.or ((Covered.range _ _).or ((Covered.range _ _).or
    ((Covered.range _ _).or (hS.or ((Covered.regions nr).or (Covered.regions er)))))))))) ?_
  omega

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.tight_noLong
