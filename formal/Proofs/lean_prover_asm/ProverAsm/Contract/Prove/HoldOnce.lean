module

public import ProverAsm.Contract.Prove.Hold
public import ProverAsm.Runtime.Fragment
public import ProverX64V3Clmul.Runtime.Common
import ProverAsm.Heavy

/-!
# `Once::call` at the runtime that holds bytes of the caller

`OnceReturn`, what `Once::call` asks of its closure's return, lets the closure unmap the runtime's own memory. At the
runtime `rt.hold H` the held bytes are among it. So a return there does not give the return that `rt`'s contract asks,
and `OnceCallSpec rt S` does not give `OnceCallSpec (rt.hold H) S`.

`OnceCallInv` is the same contract for the closures whose own post `Q` gives the runtime's invariant at the return.
**For one thread only.** `OnceCallSpec` is the one-thread view of the call: from the entry to the return no other
thread runs. So this lift is for callers in sequential code. A claim of a dispatch calls `Once::call` by the steps
`OnceBeginIn` and `OnceEndIn`, and nothing here is about them.

`OnceCallSpec` gives it (`OnceCallSpec.inv`), and it lifts (`OnceCallInv.hold`): the invariant of `rt.hold H` says that
the held bytes are as before. A closure whose post has an `RtPost` is one of these. No trusted text is changed.
-/

namespace ProverAsm.Runtime

open NativeRustcX64 ProverX64V3Clmul.Runtime

@[expose] public section

section
variable [Host] {rt : Runtime} {H : HoldSet} {S : Nat}

/-- **`Once::call`'s contract for the closures that leave the runtime's invariant**: `OnceCallSpec`, for the posts `Q`
that give `rt.Inv` at the closure's return, at some state of the runtime. -/
def OnceCallInv (rt : Runtime) (S : Nat) : Prop :=
  ∀ (Stp : MachineState → Prop) (σ : RtState) (f : Int64) (P : MachineData → Prop)
    (Q : MachineData → MachineData → MachineData → Prop),
    (∀ m m1 m2, Q m m1 m2 → ∃ σ', rt.Inv σ' m2.dmem) →
    (∀ m, P m → SpecOrStopIn Stp f (OnceCallback rt S σ m)
      (fun m1 m2 ↦ OnceReturn σ m m1 m2 ∧ Q m m1 m2)) →
    SpecOrStopIn Stp (Kraken.label! onceCallLabel)
      (fun m ↦ P m ∧ OncePre rt S σ f m) (OncePost rt S σ Q)

theorem OnceCallSpec.inv (h : OnceCallSpec rt S) : OnceCallInv rt S := fun Stp σ f P Q _ hf ↦ h Stp σ f P Q hf

omit [Host] in
/-- `Once::call`'s frame and the closure's stack are in the stack of the call. -/
theorem onceFrame_sub {m : MachineData} (h1 : S + onceFrame ≤ (rspOf m).toNat) (h2 : (rspOf m).toNat + 8 ≤ 2 ^ 64)
    {q : BitVec 64} (h : onceFrameAt m q) : scratchRet m (S + onceFrame) q := by
  unfold onceFrameAt at h
  unfold scratchRet
  have e1 := Fragment.sub_toNat (x := rspOf m) (n := onceFrame) (by omega)
  have e2 := Fragment.sub_toNat h1
  rw [inRange_iff (by omega)] at h ⊢
  omega

omit [Host] in
theorem callback_sub {m m1 : MachineData} (h1 : S + onceFrame ≤ (rspOf m).toNat) (h2 : (rspOf m).toNat + 8 ≤ 2 ^ 64)
    (h : ∃ j, j ≤ onceFrame ∧ rspOf m1 = rspOf m - BitVec.ofNat 64 j) {q : BitVec 64} (hq : scratchRet m1 S q) :
    scratchRet m (S + onceFrame) q := by
  obtain ⟨j, hj, he⟩ := h
  unfold scratchRet at hq ⊢
  have e0 := Fragment.sub_toNat (x := rspOf m) (n := j) (by omega)
  rw [← he] at e0
  have e1 := Fragment.sub_toNat (x := rspOf m1) (n := S) (by omega)
  have e2 := Fragment.sub_toNat h1
  rw [inRange_iff (by omega)] at hq ⊢
  omega

/-- **The closure's entry**, at the runtime that holds `H`. -/
theorem OnceCallback.hold {σ : RtState} {m m1 : MachineData} (h : OnceCallback rt S σ m m1)
    (hF : HeldAt H (S + onceFrame) σ m) (h1 : S + onceFrame ≤ (rspOf m).toNat) (h2 : (rspOf m).toNat + 8 ≤ 2 ^ 64)
    (hw : ∀ q, H.F q → ¬ InRange (reg m .rdi) 4 q) : OnceCallback (rt.hold H) S (σ.hold H) m m1 ∧ HeldAt H S σ m1 := by
  obtain ⟨a, b, c, d, e, f, g⟩ := h
  have hF1 : HeldAt H S σ m1 := hF.inner (hF.toHeld.frame f fun q hq hx ↦
    hx.elim (fun hx ↦ hF.stack q hq (onceFrame_sub h1 h2 hx)) (hw q hq)) fun q hq ↦ callback_sub h1 h2 a hq
  exact ⟨⟨a, b, c, d, e, f, g.hold hF1⟩, hF1⟩

/-- **The contract at the runtime that holds `H`.** -/
theorem OnceCallInv.hold (h : OnceCallInv rt S) : OnceCallInv (rt.hold H) S := by
  rintro Stp σ f P Q hQ hf m ⟨hP, hp, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11⟩
  obtain ⟨r, rfl, hr, hF⟩ := hp.unhold
  have hw : ∀ q, H.F q → ¬ InRange (reg m .rdi) 4 q := fun q hq hx ↦ (p5 q hx).1 (.inr hq)
  have h1 := hr.1.1
  have h2 := hr.1.2.1
  refine (h Stp r f (fun x ↦ x = m) Q (fun m m1 m2 hq ↦ ?_) (fun x hx m1 hc ↦ ?_) m
    ⟨rfl, hr, p1, p2, p3, p4, fun q hq ↦ ⟨fun ho ↦ (p5 q hq).1 (.inl ho), (p5 q hq).2⟩, p6, p7, p8, p9, p10, p11⟩).mono
    fun _ hs ↦ hs.imp_left fun ⟨a, b, ⟨c1, c2, c3, c4, c5⟩⟩ ↦
      ⟨a, b, ⟨c1.1, fun q hq ↦ c1.2 q fun ho ↦ hq (.inl ho)⟩, c2, fun hw3 ↦ ?_, c4, c5⟩
  · obtain ⟨-, r', -, hI, -⟩ := hQ m m1 m2 hq
    exact ⟨r', hI⟩
  · subst hx
    obtain ⟨hc', hF1⟩ := hc.hold hF h1 h2 hw
    refine (hf x hP m1 hc').mono fun st hs ↦ hs.imp_left fun ⟨a, b, ⟨o1, o2, o3, o4⟩, hq⟩ ↦
      ⟨a, b, ⟨⟨o1.1, fun q hq' hm ↦ ?_⟩, o2, o3, o4⟩, hq⟩
    obtain ⟨-, r', -, -, hH⟩ := hQ x m1 _ hq
    by_cases hf' : H.F q
    · rw [hH.same q hf', ← hF1.same q hf']
      exact hm
    · exact o1.2 q (fun ho ↦ ho.elim hq' hf') hm
  · obtain ⟨m1, m2, d1, d2, d3, d4, d5, d6⟩ := c3 hw3
    exact ⟨m1, m2, (d1.hold hF h1 h2 hw).1,
      ⟨⟨d2.1.1, fun q hq ↦ d2.1.2 q fun ho ↦ hq (.inl ho)⟩, d2.2⟩, d3, d4, d5, d6⟩

end

end

#guard_axioms OnceCallSpec.inv
#guard_axioms OnceCallInv.hold

end ProverAsm.Runtime

-- rebuild
