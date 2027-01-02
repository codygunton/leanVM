module

public import ProverX64V3Clmul.Runtime.FirstOutReturn
public import ProverAsm.Runtime.X64.RunKit
import ProverX64V3Clmul.Runtime.BodyStep
import ProverAsm.Heavy

/-!
# A stretch of one execution, with its dispatches (x86-64)

`Way … r i a P s`: the execution `r`, at a place from `i` on where its state is `s`, comes to `P`, and each place before at the address `a` is inside a dispatch of the pool that `r` made from `i` on. It is a run in the sense of `RunKit` (`Way.kit`), so a proof that joins walks and calls of `drain` gives it:

- `Way.walk`: the executor's walks are such runs, where the function is placed but for the instruction at `a`: a walk does not pass it;
- `Way.of_mask`: each theorem at the host with data at `a` is such a run;
- `Way.firstBack`: at the place `i` it is `FirstBack`.
-/

namespace ProverX64V3Clmul.DispKit

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime

@[expose] public section

/-- **From each place `l₀` of `r` from `i` on where the state is `s`, `r` comes to `P`**, and each place from `l₀` on before, at the address `a`, is inside a dispatch of the pool that `r` made from `i` on. -/
def Way [Host] (rt : Runtime) (S Sw : Nat) (cell : BitVec 64) (off : Nat) (r : Nat → MachineState) (i : Nat) (a : Int64) (P : MachineState → Prop) (s : MachineState) : Prop :=
  ∀ l₀, i ≤ l₀ → r l₀ = s → ∃ j, l₀ ≤ j ∧ P (r j) ∧ ∀ l, l₀ ≤ l → l < j → (r l).pc = a → InDispatch rt S Sw cell off r i l

end

public section

variable [H : Host] {rt : Runtime} {S Sw off i : Nat} {cell : BitVec 64} {r : Nat → MachineState} {a : Int64} {P : MachineState → Prop} {s : MachineState}

theorem Way.kit : RunKit (Way rt S Sw cell off r i a) where
  done h := fun l₀ _ e ↦ ⟨l₀, Nat.le_refl _, e ▸ h, fun _ h1 h2 ↦ absurd h1 (Nat.not_le.2 h2)⟩
  bind h f := fun l₀ h0 e ↦ by
    obtain ⟨j, h1, h2, h3⟩ := h l₀ h0 e
    obtain ⟨j', g1, g2, g3⟩ := f _ h2 j (Nat.le_trans h0 h1) rfl
    exact ⟨j', Nat.le_trans h1 g1, g2, fun l k1 k2 ↦ (Nat.lt_or_ge l j).elim (h3 l k1) fun k ↦ g3 l k k2⟩

theorem Way.firstBack (h : Way rt S Sw cell off r i a P (r i)) : FirstBack rt S Sw cell off r i a P := h i (Nat.le_refl _) rfl

/-- **A theorem at the host with data at `a`** is a run that does not pass `a`. -/
theorem Way.of_mask (hr : Trace r) (hb : (r 0).data.fsBase = Host.tp) (ha : ¬ Host.library.entry a) (h : Eventually (@step1 (H.mask (AtBad (· = a))) (@Host.exe (H.mask (AtBad (· = a))))) P s) : Way rt S Sw cell off r i a P s := fun l₀ _ e ↦ by
  have hbase : s.data.fsBase = Host.tp := e ▸ (hr.base l₀).trans hb
  obtain ⟨j, h1, h2, h3⟩ := along_on ((firstAt_iff (fun _ e ↦ e ▸ ha) hbase).2 h) hr e
  exact ⟨j, h1, h2, fun l k1 k2 k3 ↦ absurd k3 (h3 l k1 k2)⟩

/-- **The executor's walks are such runs.** -/
theorem Way.walk {code : List Directive} {k c : Nat} {jt : List (Nat × Nat)} {cuts : List Nat} {b : Nat} (hr : Trace r) (hb : (r 0).data.fsBase = Host.tp) (ha : ¬ Host.library.entry a) (hp : @PlacedBut (H.mask (AtBad (· = a))) c code k)
    [F : FenceAt c code jt cuts] (hi : b ∉ F.B) : WalkIn (Way rt S Sw cell off r i a) code k jt cuts b := fun {env S' lv} hw hwf hret {st} hpc hm {P} cont ↦ by
  refine Way.kit.bind (P := fun t ↦ ∃ lf ∈ lv, lf.Holds env k t) (Way.of_mask hr hb ha ?_) fun t ⟨lf, hl, h⟩ ↦ cont lf hl t h
  refine @PlacedBut.walkFrom (H.mask (AtBad (· = a))) _ _ _ hp _ _ F _ hi env S' lv hw hwf (fun lf hl ↦ ?_) st (by rw [hpc, mask_addrOf]) hm _ fun lf hl t h ↦ .done _ ⟨lf, hl, holds_mask.1 h⟩
  have := hret lf hl
  cases h : lf.stop <;> rw [h] at this <;> first | exact trivial | (show env.ret = _; rw [mask_addrOf]; exact this)

/-- Inside a dispatch made from a later place on. -/
theorem InDispatch.from_le {i' l : Nat} (hi : i ≤ i') (h : InDispatch rt S Sw cell off r i' l) : InDispatch rt S Sw cell off r i l := by
  obtain ⟨n, h1, h⟩ := h
  exact ⟨n, Nat.le_trans hi h1, h⟩

end

end ProverX64V3Clmul.DispKit

#guard_axioms ProverX64V3Clmul.DispKit.Way.walk
