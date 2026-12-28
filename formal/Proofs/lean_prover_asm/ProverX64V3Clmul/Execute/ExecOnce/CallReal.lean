module

public import ProverX64V3Clmul.Execute.ExecOnce.CallState
public import ProverAsm.Runtime.SharedRt
import ProverX64V3Clmul.Execute.ExecOnce.LoopMove
import ProverAsm.Runtime.DispatchRt
import ProverAsm.Heavy

/-!
# `execute_once` (x86-64): the clauses at 1229 for the real runtime

`execute_once` walks at the runtime that owns the shared memory (`sharedRt`), at the state `view r H`. `segments::run`
has its contract at the real runtime, at `r`. A live block of `r` is one of the view's, or it is all shared memory,
which the view owns (`RealRt`). So each clause of `CallState` holds at `r` too.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region BlocksLive InRegions)
open ProverX64V3Clmul.Execute.SegRun (Fr)
open ProverX64V3Clmul.Execute.WalkMem (WalkW)

@[expose] public section

/-- **`r` is the real state behind `σ'`**: `σ'` owns what `r` owns, its live blocks are live, and each other live
block of `r` is of bytes that `σ'` owns. -/
structure RealRt (σ' r : RtState) : Prop where
  own : ∀ p, r.own p → σ'.own p
  sub : ∀ b ∈ σ'.live, b ∈ r.live
  live : ∀ b ∈ r.live, b ∈ σ'.live ∨ ∀ i < b.2, σ'.own (b.1 + BitVec.ofNat 64 i)

end

public section

/-- The view of a state has it behind. -/
theorem realRt_view {r : RtState} {H K : BitVec 64 → Prop} : RealRt (view r H K) r where
  own _ h := .inl h
  sub _ h := (mem_view.mp h).1
  live b hb := by
    by_cases hm : Meets H b
    · exact .inr fun i hi ↦ .inr (.inl (.inr ⟨b, hb, hm, inRange_add hi⟩))
    · exact .inl (mem_view.mpr ⟨hb, hm⟩)

variable [Host] {c : Call} {d0 d : MachineData} {σ' r : RtState} {B F L : List Region}

theorem live_real (hR : RealRt σ' r) (hrt : c.fr.RtNow σ' B d) (hb : CallBlks c B F L) :
    BlocksLive r d.dmem (F ++ L) := fun X hX ↦
  let h := live_call hrt hb X hX
  ⟨hR.sub X h.1, h.2⟩

/-- **What the run writes** is none of the real runtime's, off the call's stack, and in no live block but its own. -/
theorem wOwn_real (hR : RealRt σ' r) (he : Entry c) (hE : EntryLive c) (hrt : c.fr.RtNow σ' B d) (hd : SegIn c d0 d)
    (hb : CallBlks c B F L) : ∀ p, WalkW d (F ++ L) p → ¬ r.own p ∧ ¬ scratchRet d c.S p ∧
      ∀ b ∈ r.live, b ∉ F ++ L → ¬ InRange b.1 b.2 p := fun p hp ↦ by
  obtain ⟨h1, h2, h3⟩ := wOwn_call he hE hrt hd hb p hp
  refine ⟨fun h ↦ h1 (hR.own p h), h2, fun b hbl hnb hin ↦ ?_⟩
  rcases hR.live b hbl with h | h
  · exact h3 b h hnb hin
  · obtain ⟨i, hi, rfl⟩ := SegRun.inRange_addr hin
    exact h1 (h i hi)

theorem stackLive_real (hR : RealRt σ' r) (hM : LiveMapped r d.dmem) (he : Entry c) (hE : EntryLive c)
    (hrt : c.fr.RtNow σ' B d) (hd : SegIn c d0 d) {S : Nat} (hS : S + segRunFrame = c.S) :
    StackOffLive r (rspOf d - BitVec.ofNat 64 (S + segRunFrame)) (S + segRunFrame + 8) := fun X hX ↦ by
  rcases hR.live X hX with h | h
  · exact stackLive_call he hE hrt hd hS X h
  · refine Apart.symm' (ProverAsm.Runtime.apart_of_bytes (by omega) (hM X hX).2.2.2.2.1 fun i hi hs ↦ ?_)
    rw [hS] at hs
    exact he.ok.not_scratchRet_of_heapish (hrt.own _ (h i hi)) (he.ok.scratch_sub hd.rsp hs)

theorem planHead_real (hR : RealRt σ' r) (he : Entry c) (hE : EntryLive c) (hrt : c.fr.RtNow σ' B d)
    (hd : SegIn c d0 d) (hb : CallBlks c B F L) : ∀ p, InRange (reg d .rsi) 8 p → ¬ r.own p ∧
      ¬ InRegions (F ++ L) p ∧ (d.dmem.get? p).isSome ∧ ¬ scratchRet d c.S p := fun p hp ↦
  let h := planHead_call he hE hrt hd hb p hp
  ⟨fun ho ↦ h.1 (hR.own p ho), h.2⟩

/-- **A byte of an area of the entry** is none of the real runtime's, off the call's stack, data memory, and in no block
that was live since: it is in a live block of `r` only if that block was live at the entry. -/
theorem area_real (hR : RealRt σ' r) (he : Entry c) (hrt : c.fr.RtNow σ' B d) (hd : SegIn c d0 d) {a : BitVec 64}
    {n : Nat} (ha : c.fr.Area a n) {i : Nat} (hi : i < n) :
    (d.dmem.get? (a + BitVec.ofNat 64 i)).isSome ∧ ¬ r.own (a + BitVec.ofNat 64 i) ∧
      ¬ scratchRet d c.S (a + BitVec.ofNat 64 i) ∧
      ∀ b ∈ r.live, InRange b.1 b.2 (a + BitVec.ofNat 64 i) → b ∈ c.σ.live := by
  have hcl := he.ok.clean_of_area ha
  have hno : ¬ σ'.own (a + BitVec.ofNat 64 i) := Fr.not_own_clean hrt.own hcl hi
  refine ⟨ha.mapped hd.keeps i hi, fun h ↦ hno (hR.own _ h), fun hs ↦ ?_, fun b hb hin ↦ ?_⟩
  · have hs' := he.ok.scratch_sub hd.rsp hs
    exact Apart.not_inRange (Apart.symm' ha.2.2.1) ha.2.1 (stack_noWrap he) hi hs'
  · obtain ⟨j, hj, e⟩ := SegRun.inRange_addr hin
    rcases hR.live b hb with h | h
    · rcases (hrt.live b).mp h with h | h
      · exact (Fr.heapish_not_clean (hrt.heapish h j hj) hcl hi e.symm).elim
      · exact h
    · exact (hno (e ▸ h j hj)).elim

#guard_axioms wOwn_real
#guard_axioms stackLive_real
#guard_axioms area_real

end

end ProverX64V3Clmul.Execute.ExecOnce
