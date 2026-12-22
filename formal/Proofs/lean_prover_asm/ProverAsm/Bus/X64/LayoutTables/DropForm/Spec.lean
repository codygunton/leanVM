module

public import ProverAsm.Bus.X64.LayoutTables.DropForm.Start

/-!
# `drop_glue::<Form>` meets its contract

The entry to the loop's head (`entry_step`), then the loop as a table of cuts (`cut_step`): the call
of `dying_next` (`top_step`), its result (`back_step`), the key's buffer (`ks_step`, `fr_step`), each
step decreasing the measure `μ` until `dying_next` hands out none and the function returns.
-/

@[expose] public section

namespace ProverAsm.Bus.X64.LayoutTables.DropForm

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutOf.DyingNext (Hn count DyingNextSpec)
open ProverX64V3Clmul.Verifier.LayoutFormForm

set_option Elab.async false

section
variable [Host] {k : Nat} {rt : Runtime} {S Sf Sd : Nat}

/-- **Each cut of the loop** reaches the return or a cut of smaller measure. -/
theorem cut_step (hp : Placed code k) {σ0 : RtState} {t : Option Node} {h : Nat} {m0 : MachineData}
    (C : Ctx rt S σ0 (formBlocks t) m0) (hfree : FreeSpec rt Sf) (hdn : DyingNextSpec rt Sd)
    (hSf : Sf + 128 ≤ S) (hSd : Sd + 128 ≤ S) (hN : ∀ n, t = some n → NodeAt m0.dmem h none n)
    (j : Nat) (g : Nat → BitVec 64) (st : MachineState)
    (hA : At2 k m0 128 (Out σ0 S m0 (formBlocks t)) Hn (node j) (fact rt σ0 t h m0 j) g st) :
    Eventually (step1 Host.exe) (fun st' => Done rt S σ0 t m0 st' ∨ ∃ j' g',
      At2 k m0 128 (Out σ0 S m0 (formBlocks t)) Hn (node j') (fact rt σ0 t h m0 j') g' st' ∧
        μ m0 j' g' st'.data < μ m0 j g st.data) st := by
  match j, hA with
  | 0, hA =>
    exact Eventually.mono (top_step hp C hdn hSd hN hA) fun _ ⟨g', h1, h2⟩ => .inr ⟨1, g', h1, h2⟩
  | 1, hA =>
    exact Eventually.mono (back_step hp C hN hA) fun _ h' =>
      h'.imp id fun ⟨g', h1, h2⟩ => ⟨2, g', h1, h2⟩
  | 2, hA =>
    exact Eventually.mono (ks_step hp C hfree hSf hA) fun _ h' =>
      .inr (h'.elim (fun ⟨g', h1, h2⟩ => ⟨0, g', h1, h2⟩) fun ⟨g', h1, h2⟩ => ⟨3, g', h1, h2⟩)
  | 3, hA =>
    exact Eventually.mono (fr_step hp C hA) fun _ ⟨g', h1, h2⟩ => .inr ⟨0, g', h1, h2⟩
  | j + 4, hA => exact absurd hA.p (by unfold fact; simp)

/-- **`drop_glue::<Form>` meets its contract**, with `free`'s contract for `Sf` bytes of stack and
`dying_next`'s for `Sd`, each `128` bytes below `S`. -/
theorem dropForm_spec (hp : Placed code k) (hfree : FreeSpec rt Sf) (hdn : DyingNextSpec rt Sd)
    (hSf : Sf + 128 ≤ S) (hSd : Sd + 128 ≤ S) : DropFormSpec rt S := by
  intro σ0 f t m0 hpre
  have C := Ctx.of_pre hpre (by omega)
  obtain ⟨-, -, hfa, -⟩ := hpre
  obtain ⟨h, hroot, hsome⟩ : ∃ h, UsizeAt m0.dmem (reg m0 .rdi) (rootOf t) ∧ ∀ n, t = some n →
      UsizeAt m0.dmem (off (reg m0 .rdi) 8) h ∧ UsizeAt m0.dmem (off (reg m0 .rdi) 16) (count n) ∧
        NodeAt m0.dmem h none n := by
    cases t with
    | none => exact ⟨0, hfa.1, fun n hn => by cases hn⟩
    | some n =>
      obtain ⟨h, h0, h8, h16, hN, he⟩ := hfa
      refine ⟨h, h0, fun n' hn' => ?_⟩
      cases hn'
      refine ⟨h8, ?_, hN⟩
      rw [show count n = f.terms.length by unfold count; rw [he]]
      exact h16
  have hl : Kraken.label! dropFormLabel = Host.addrOf (k + 0) := hp.label (j := 0) rfl
  rw [hl, Nat.add_zero]
  refine Eventually.bind (entry_step hp C hroot hsome) fun st ⟨g, hA⟩ => ?_
  exact Cfg.spec2 node (fun _ => Hn) (fact rt σ0 t h m0) (μ m0)
    (fun j g st hA => cut_step hp C hfree hdn hSf hSd (fun n hn => (hsome n hn).2.2) j g st hA)
    (j := 0) hA

end

#guard_axioms dropForm_spec

end ProverAsm.Bus.X64.LayoutTables.DropForm

end
