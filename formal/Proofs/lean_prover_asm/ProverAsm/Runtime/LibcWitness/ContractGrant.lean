module

public import ProverAsm.Runtime.LibcWitness.ContractHost
public import ProverAsm.Runtime.LibcWitness.Alloc
import ProverAsm.Heavy

/-!
# The library of contracts that grants `malloc` while its heap has room

`Grants B Lib`: the answer to a call of `malloc` is a block, where the witness's heap has room for it. It is asked of a call that returns outside the code at `Lib`.

**`grants_exists`**: among the answers that the contracts allow there is such a one. It is the state in which the witness's own `malloc` returns, run on a host that has code at `Lib` only. That run ends at the return, so its end is in each postcondition at once
(`one_answer`), for each state of the runtime and each stack.
-/

namespace ProverAsm.Runtime.LibcWitness

open NativeRustcX64 NativeRustcX64.LibStep ProverAsm.Runtime ProverAsm.Runtime.Cause ProverAsm.Runtime.Hrk

@[expose] public section

/-- **The library grants each `malloc` that its heap has room for**, if the call returns outside `Lib`. `h`: where the free part of the heap begins; it ends at `0x1fffffe0`. -/
def Grants [Host] (B : Nat) (Lib : Int64 → Prop) (s t : MachineState) : Prop := s.pc = Kraken.label! "malloc" → ¬ Lib (retOf s.data) → s.data.fsBase = Host.tp → ∀ S σ h, RtPre (wrt B) S σ s.data ∧ 0 < (reg s.data .rdi).toNat ∧ CallRule s.data →
  HeapInv σ s.data.dmem h → h + (reg s.data .rdi).toNat ≤ 0x1fffffe0 → reg t.data .rax ≠ 0

end

public section

/-- **The contracts allow an answer that grants it.** `hL`: the witness's library is placed in `Lib`. -/
theorem grants_exists [K : Host] {N : Names} {k B : Nat} {tb e : BitVec 64} {Lib : Int64 → Prop} (hn : ∀ a, ¬ Host.library.entry a) (hdf : DfKept) (hp : NativeRustcX64.Placed (libcOf N) k) (hL : ∀ i < (libcOf N).length, 0 < Host.layout.size (k + i) → Lib (Host.addrOf (k + i)))
    (hne : ∀ f g : Fn, Kraken.label! f.label = Kraken.label! g.label → f = g) (s : MachineState) (h : ∃ t, Allowed (wrt B) tb e s t) : ∃ t, Allowed (wrt B) tb e s t ∧ Grants B Lib s t := by
  by_cases hc : s.pc = Kraken.label! "malloc" ∧ ¬ Lib (retOf s.data) ∧ s.data.fsBase = Host.tp
  swap
  · obtain ⟨t, ht⟩ := h
    exact ⟨t, ht, fun h1 h2 h3 ↦ absurd ⟨h1, h2, h3⟩ hc⟩
  obtain ⟨hpc, hr, hb⟩ := hc
  by_cases hP : ∃ S σ, RtPre (wrt B) S σ s.data ∧ 0 < (reg s.data .rdi).toNat ∧ CallRule s.data
  swap
  · obtain ⟨t, ht⟩ := h
    exact ⟨t, ht, fun _ _ _ S σ _ h ↦ absurd ⟨S, σ, h⟩ hP⟩
  obtain ⟨m, pc⟩ := s
  dsimp only at hpc hr hb hP ⊢
  subst hpc
  -- the host with code at `Lib` only
  have hp' : @NativeRustcX64.Placed (K.mask (AtBad fun a ↦ ¬ Lib a)) (libcOf N) k := hp.mask fun i hi hz h ↦ h (hL i hi hz)
  have dead : ∀ u, Back ⟨m, Kraken.label! "malloc"⟩ u → Dead (K.mask (AtBad fun a ↦ ¬ Lib a)) u := fun u hu Q hQ ↦ by
    have hx : ¬ Lib u.pc := by rw [hu.1]; exact hr
    rcases step_mask_raw hQ with ⟨-, -, h⟩ | ⟨h, -⟩
    · exact h _ rfl
    · exact absurd (fun k _ e _ ↦ show ¬ Lib (Host.addrOf k) by rw [e]; exact hx) h
  obtain ⟨t, ht⟩ := one_answer dead
  have run := fun S σ ↦ @malloc_fits (K.mask (AtBad fun a ↦ ¬ Lib a)) k B S N hp' hdf.mask σ
  rw [mask_inst] at run
  have at_t : ∀ S σ, RtPre (wrt B) S σ m ∧ 0 < (reg m .rdi).toNat ∧ CallRule m → _ := fun S σ hm ↦
    ht.2 _ (eventually_weaken _ _ _ _ (fun _ h ↦ ⟨⟨h.1, h.2.1⟩, h⟩) (@Eventually.ofNone (K.mask (AtBad fun a ↦ ¬ Lib a)) hn _ _ (run S σ m ⟨hm.1, hm.2.1, hm.2.2.2⟩) hb))
  refine ⟨t, ⟨ht.1, fun f hf ↦ ?_⟩, fun _ _ _ S σ h hm hi hroom ↦ ?_⟩
  · obtain rfl : Fn.malloc = f := hne .malloc f hf
    intro S σ hm
    obtain ⟨h1, h2, ⟨⟨σ', h3, -⟩, -⟩, h4⟩ := at_t S σ hm
    exact ⟨h1, h2, ⟨σ', h3⟩, h4⟩
  · obtain ⟨-, -, ⟨⟨σ', -, h3⟩, -⟩, -⟩ := at_t S σ hm
    exact (h3 h hi hroom).1

end

end ProverAsm.Runtime.LibcWitness

#guard_axioms ProverAsm.Runtime.LibcWitness.grants_exists
