module

public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Callees
public import ProverX64V3Clmul.Execute.WalkMem.HolePost
public import ProverX64V3Clmul.Execute.WalkMem.Callee.ShuntNext.Spec
import ProverAsm.Heavy

/-!
# `GenericShunt::next` leaves the hole alone (x86-64)

`shuntNextHole_of_holed`: `ShuntNextHoleSpec` from `next`'s contract (`ShuntNextSpec`) at every runtime `rt.holed H`
that also owns bytes `H` of the hole (`ProverAsm/Runtime/Holed.lean`): with `H` the hole's bytes unmapped at the
entry, the runtime's invariant at the return says that they are unmapped still. `shuntNextHole_spec`: from
`ExecError::new`'s contract at those runtimes and the placed code.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Keccak

open NativeRustcX64 ProverAsm.Runtime
open ProverX64V3Clmul.Execute.WalkMem (notOwned_holed errConstsAt_holed)
open ProverX64V3Clmul.Execute.WalkMem.Callee

public section

section
variable [Kraken.Labels] {rt : Runtime} {H : BitVec 64 → Prop} {σ : RtState} {S : Nat} {m m' : MachineData}
  {env bp res prog : BitVec 64} {pc base j n : Nat}

/-- A result's bytes, which are mapped, at the runtime that also owns `H`. -/
theorem outOk_holed (hH : ∀ p, H p → m.dmem.get? p = none) {a : BitVec 64} {k : Nat} (h : OutOk σ m S a k) :
    OutOk (σ.holed H) m S a k :=
  ⟨h.1, h.2.1, notOwned_holed hH h.2.2.1 fun r hr ↦ by
    obtain rfl := List.mem_singleton.mp hr
    exact h.1, h.2.2.2⟩

/-- **The precondition at the runtime that also owns `H`**, unmapped at the entry. -/
theorem shuntNextPre_holed (hH : ∀ p, H p → m.dmem.get? p = none)
    (h : ShuntNextPre rt S σ env bp res prog pc base j n m) :
    ShuntNextPre (rt.holed H) S (σ.holed H) env bp res prog pc base j n m := by
  obtain ⟨hrt, hdf, hal, w0, w8, w16, w20, w24, e0, e8, hbp, hres, o1, o2, hap, hs, hso, hc, hrest⟩ := h
  exact ⟨hrt.holed hH, hdf, hal, w0, w8, w16, w20, w24, e0, e8, hbp, hres, outOk_holed hH o1, outOk_holed hH o2, hap,
    hs, fun q hq ↦ ⟨RtState.holed_not_own hH (hso q hq).1 ((hs m.dmem fun _ _ ↦ rfl).foot_mapped hq), (hso q hq).2⟩,
    errConstsAt_holed hH hc, hrest⟩

/-- **The return at the runtime that also owns `H`**: one at `rt`, `H` unmapped still. -/
theorem shuntNextPost_unholed (hH : ∀ p, H p → m.dmem.get? p = none)
    (h : ShuntNextPost (rt.holed H) S (σ.holed H) res pc base j n m m') :
    ShuntNextPost rt S σ res pc base j n m m' ∧ ∀ p, H p → m'.dmem.get? p = none := by
  obtain ⟨hdf, σ', eb, hrt, hno, hls, hhd, hret⟩ := h
  obtain ⟨hH', σ1, rfl, hrt1⟩ := hrt.unholed hH
  exact ⟨⟨hdf, σ1, eb, hrt1, fun p hp ho ↦ hno p hp (Or.inl ho), hls, fun b hb ↦ (hhd b hb).unholed hH, hret⟩, hH'⟩

end

section
variable [Host] {rt : Runtime} {S : Nat}

/-- **`next`'s contract with the hole left alone**, from its contract at the runtimes that also own bytes of the
hole. -/
theorem shuntNextHole_of_holed (h : ∀ H, (∀ p, H p → InHole p) → ShuntNextSpec (rt.holed H) S) :
    ShuntNextHoleSpec rt S := by
  intro σ env bp res prog pc base j n m P
  have hH : ∀ p, InHole p ∧ m.dmem.get? p = none → m.dmem.get? p = none := fun _ h ↦ h.2
  refine (h (fun p ↦ InHole p ∧ m.dmem.get? p = none) (fun _ h ↦ h.1) _ env bp res prog pc base j n m
    (shuntNextPre_holed hH P)).mono fun st hst ↦ hst.imp_left fun ⟨hpc, hsp, hr⟩ ↦ ⟨hpc, hsp, ?_⟩
  obtain ⟨hr, hH'⟩ := shuntNextPost_unholed hH hr
  exact ⟨hr, fun p hp hn ↦ Option.isNone_iff_eq_none.mpr (hH' p ⟨hp, Option.isNone_iff_eq_none.mp hn⟩)⟩

/-- **`next` leaves the hole alone**, its code placed and `ExecError::new` `224` bytes below. -/
theorem shuntNextHole_spec {k : Nat} (hp : Placed ProverX64V3Clmul.Execute.ExecuteWalkNext.code k)
    (he : ∀ H, (∀ p, H p → InHole p) → ExecErrorNewSpec (rt.holed H) S) : ShuntNextHoleSpec rt (S + 224) :=
  shuntNextHole_of_holed fun H hH ↦ WalkMem.ShuntNext.shuntNext_spec hp (he H hH)

end

end

#guard_axioms shuntNextHole_spec

end ProverX64V3Clmul.Execute.SegWalk.Keccak
