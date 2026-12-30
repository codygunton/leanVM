module

public import ProverAsm.Contract.Prove.Hold
public import ProverX64V3Clmul.Shim.Spec
import ProverAsm.Heavy

/-!
# Held bytes over a call that writes some of them

`start` writes statics that the set of held bytes may name: `KEYS` and what draws them, and `g_pow`'s `TABLES`. So the set is not held over the call as it is.
`Held.after`: if the call may write only `SM` of the held bytes, the set without `SM` (`HoldSet.less`) is held at the return, with the same blocks and threads.

That no held block has a byte of `SM` is a premise (`hL`). A block is not dropped or cut.
-/

namespace ProverAsm.Runtime

open NativeRustcX64 ProverX64V3Clmul.Shim

@[expose] public section

/-- **The held set without the bytes `SM`**: the blocks, the memory and the threads stay. -/
def HoldSet.less (H : HoldSet) (SM : BitVec 64 → Prop) : HoldSet := { H with F := fun q ↦ H.F q ∧ ¬ SM q }

end

public section

variable {H : HoldSet} {SM G : BitVec 64 → Prop} {rt : Runtime} {S : Nat} {σ σ' : RtState} {m m' : MachineData}

/-- **The set without `SM` is held after a call** of the runtime from `m` to `m'` that writes `G`. `hoff`: a held byte outside `SM` is off the call's stack and none
of `G`. `hk`, `hn`: the live blocks stay live, and a new one was the runtime's or not data memory at the call. `hh`: the hole is left alone. -/
theorem Held.after [Kraken.Labels] (h : Held H σ m.dmem) (hL : ∀ b ∈ H.L, ∀ i < b.2, ¬ SM (b.1 + BitVec.ofNat 64 i))
    (hoff : ∀ q, H.F q → ¬ SM q → ¬ scratch m S q ∧ ¬ G q) (hr : RtPostW rt S σ σ' G m m') (hk : KeepsLive σ σ')
    (hn : ∀ b ∈ σ'.live, b ∈ σ.live ∨ ∀ i < b.2, σ.own (b.1 + BitVec.ofNat 64 i) ∨ (m.dmem.get? (b.1 + BitVec.ofNat 64 i)).isNone)
    (hh : HoleKept m m') : Held (H.less SM) σ' m'.dmem := by
  obtain ⟨⟨-, -, hlive, hsame, -, -, hthr⟩, hown⟩ := hr
  -- a held byte that is not the hole's is data memory at the call; one of the hole's is not, before and after
  have some : ∀ q, H.F q → ¬ InHole q → ¬ (m.dmem.get? q).isNone := fun q hq hq' hx ↦ by
    have := h.mapped q hq hq'
    rw [← h.same q hq, Option.isNone_iff_eq_none.mp hx] at this
    cases this
  have none : ∀ q, H.F q → InHole q → (m'.dmem.get? q).isNone := fun q hq hq' ↦
    hh q hq' (by rw [h.same q hq]; exact h.hole q hq hq')
  refine ⟨fun q hq ↦ ?_, fun q hq ↦ h.mapped q hq.1, fun q hq ↦ h.hole q hq.1, fun q hq hq' ho ↦ ?_, fun b hb hbL i hi hq ↦ ?_,
    fun b hb ↦ ⟨hk b (h.hid b hb).1, (h.hid b hb).2.1, fun i hi ↦ ⟨⟨((h.hid b hb).2.2 i hi).1, hL b hb i hi⟩, ((h.hid b hb).2.2 i hi).2⟩⟩,
    hlive.2.1, hthr.1.trans h.threads.1, hthr.2.trans h.threads.2⟩
  · by_cases hq' : InHole q
    · rw [Option.isNone_iff_eq_none.mp (none q hq.1 hq')]
      exact (Option.isNone_iff_eq_none.mp (h.hole q hq.1 hq')).symm
    · refine (hsame q ?_).trans (h.same q hq.1)
      rintro (hx | hx | hx | hx)
      · exact h.own q hq.1 hq' hx
      · exact (hoff q hq.1 hq.2).1 hx
      · exact (hoff q hq.1 hq.2).2 hx
      · exact some q hq.1 hq' hx
  · exact (hown q ho).elim (h.own q hq.1 hq') (some q hq.1 hq')
  · rcases hn b hb with hb' | hb'
    · exact h.vis b hb' hbL i hi hq.1
    · by_cases hq' : InHole (b.1 + BitVec.ofNat 64 i)
      · have h1 := none _ hq.1 hq'
        have h2 := (hlive.2.2 b hb).1 i hi
        rw [Option.isNone_iff_eq_none.mp h1] at h2
        cases h2
      · exact (hb' i hi).elim (h.own _ hq.1 hq') (some _ hq.1 hq')

end

#guard_axioms Held.after

end ProverAsm.Runtime
