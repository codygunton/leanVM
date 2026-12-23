module

public import ProverAsm.Bus.X64.BalanceCallees.PushTerms.AddTerm.Zero
public import ProverAsm.Heavy

/-!
# `leaf::add_term` meets `AddTermSpec`

`add_term_spec`: from the entry to a loop or `push` (`entry_step`), then the cuts as a table (`node`,
`fact`), each step strictly decreasing `μ`: a loop's elements left, then the path to a return.
-/

namespace ProverAsm.Bus.X64.BalanceCallees.PushTerms.AddTerm

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Contract.Bus.BalanceCallees ProverAsm.Commit.X64.Finish
open ProverX64V3Clmul.Bus.LeafAddTerm

set_option Elab.async false

@[expose] public section

/-- **`leaf::add_term` meets its contract**, with `grow_one`'s contract for `Sg` bytes of stack and `Sg + 32`
bytes for the function. -/
theorem add_term_spec [Host] {k : Nat} {rt : Runtime} {S Sg : Nat} (hp : Placed code k)
    (hgrow : TermGrowOneSpec rt Sg) (hSg : Sg + 32 ≤ S) : AddTermSpec rt S := by
  intro σ0 ts t tp cap m0 hpre
  have hS : 32 ≤ S := by omega
  have hl : Kraken.label! addTermLabel = Host.addrOf (k + 0) := hp.label (j := 0) rfl
  rw [hl, Nat.add_zero]
  refine Eventually.bind (entry_step hp hS hpre) fun st ⟨j, _, g, hA⟩ => ?_
  refine Eventually.mono (Cfg.spec2 node (fun _ _ _ => False) (fact rt σ0 m0 ts t tp cap S) (μ ts.size)
    (Q := fun st => Done rt S σ0 ts t tp cap m0 st ∨ AtStop st) (fun j g st hA => ?_) hA) fun _ h => h
  have loop : ∀ (j' : Nat) (A : Cut2) (tag : Nat), node j' = A →
      fact rt σ0 m0 ts t tp cap S j' = PLoop rt σ0 m0 ts t tp cap tag →
      (∀ g' d, μ ts.size j' g' d = ts.size - (g' 26).toNat + 5) →
      Eventually (step1 Host.exe) (LoopOut k rt S σ0 m0 ts t tp cap A tag g) st →
      Eventually (step1 Host.exe) (fun st' => (Done rt S σ0 ts t tp cap m0 st' ∨ AtStop st') ∨ ∃ j'' g'',
        At2 k m0 32 (OutF σ0 S 32 m0 (Xb tp cap)) ((fun _ _ _ => False) j'') (node j'')
          (fact rt σ0 m0 ts t tp cap S j'') g'' st' ∧
        μ ts.size j'' g'' st'.data < μ ts.size j' g st.data) st := fun j' A tag hn hf hμ h => by
    refine Eventually.mono h fun st' h => .inr ?_
    rw [hμ]
    rcases h with ⟨g', h⟩ | ⟨g', h⟩ | ⟨g', h, h1, h2⟩
    · exact ⟨6, g', h, by simp only [μ]; omega⟩
    · exact ⟨3, g', h, by simp only [μ]; omega⟩
    · exact ⟨j', g', by rw [hn, hf]; exact h, by rw [hμ]; omega⟩
  match j, hA with
  | 0, hA => exact loop 0 li 2 rfl rfl (fun _ _ => rfl) (li_step hp hS hpre hA)
  | 1, hA => exact loop 1 lp 1 rfl rfl (fun _ _ => rfl) (lp_step hp hS hpre hA)
  | 2, hA => exact loop 2 lc 0 rfl rfl (fun _ _ => rfl) (lc_step hp hS hpre hA)
  | 3, hA =>
    exact Eventually.mono (push_step hp hS hpre hgrow hSg hA) fun st' h => by
      rcases h with h | ⟨g', h⟩ | ⟨g', h⟩
      · exact .inl (.inr h)
      · exact .inr ⟨4, g', h, by simp only [μ]; omega⟩
      · exact .inr ⟨5, g', h, by simp only [μ]; omega⟩
  | 4, hA =>
    exact Eventually.mono (grown_step hp hS hpre hA) fun st' ⟨g', h⟩ =>
      .inr ⟨5, g', h, by simp only [μ]; omega⟩
  | 5, hA => exact Eventually.mono (slot_step hp hS hpre hA) fun st' h => .inl (.inl h)
  | 6, hA =>
    exact Eventually.mono (found_step hp hS hpre hA) fun st' h => by
      rcases h with h | ⟨g', h⟩ | ⟨g', h⟩
      · exact .inl (.inl h)
      · exact .inr ⟨7, g', h, by simp only [μ]; omega⟩
      · exact .inr ⟨8, g', h, by simp only [μ]; omega⟩
  | 7, hA => exact Eventually.mono (zl_step hp hS hpre hA) fun st' h => .inl (.inl h)
  | j + 8, hA => exact Eventually.mono (ze_step hp hS hpre hA) fun st' h => .inl (.inl h)

end

#guard_axioms add_term_spec

end ProverAsm.Bus.X64.BalanceCallees.PushTerms.AddTerm
