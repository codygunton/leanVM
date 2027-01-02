module

public import ProverAsm.Bus.X64.Products.Round.Step
public import ProverAsm.Bus.X64.Products.Kit.Path
public import ProverAsm.Bus.X64.Products.Kit.Entry
public import ProverAsm.Bus.X64.Products.Two.Enter
import ProverAsm.Bus.X64.Products.Keep
import ProverAsm.Heavy

/-!
# A step of two levels: the head of the rounds from a stretch that kept the step's state

`InStep.move`: a step's state across a stretch that leaves its words and its blocks alone. `first_round`: the head of the rounds (5159) from the place 2773, such a stretch and the first messages.
-/

namespace ProverAsm.Bus.X64.Products.Two

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Contract.Prove.Cut
open ProverAsm.Contract.Bus.Callees ProverAsm.Model.Bus.Stages ProverAsm.Bus.X64.Stages ProverAsm.Bus.X64.Products.RowText ProverAsm.Bus.X64.Products.Kit ProverAsm.Bus.X64.Products.Frame ProverAsm.Statement.Transcript
open LeanVM.Semantics LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover

set_option Elab.async false

public section

variable [Host] {rt : Runtime} {S : Nat} {σ σ' σ'' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {g : ProductsArgs} {m0 m m' : MachineData} {j r : Nat} {x : RoundState} {sp : Sponge} {bytes : List UInt8}
  {lines lines' : Nat → BitVec 64 × Nat} {B : Bufs} {P R : Buf} {L : Fin 3 → TreeBufs} {ls : Fin 3 → Layer} {ch : List (Nat × Nat)}

/-- **A step's state across a step of the code** that leaves its words and its blocks alone, with the transcript after it. The ranges `ch` are off the words of `InRound`, which are those of `InStep` and more. -/
theorem _root_.ProverAsm.Bus.X64.Products.Frame.InStep.move (h : InStep rt S σ T pool wp tb cell sc g m0 j r x sp bytes σ' lines B P R L ls m)
    (hk : ProductsKept rt S σ T pool wp tb cell sc g m0 σ'' lines' (B.blocks g ++ (P.block 24 ++ R.block 24 ++ (List.finRange 3).flatMap fun t ↦ (L t).blocks)) m') (hb : reg m' .rbp = reg m .rbp) (h13 : reg m' .r13 = reg m .r13)
    (hf : FrSame m0 ch m.dmem m'.dmem) (hc : roundClear ch = true) (ho : OwnSame (roundHeld g B P R L) m.dmem m'.dmem) (hT : TranscriptIn σ'' m'.dmem (reg m0 .rdx) g.ps sp bytes B.proof) :
    InStep rt S σ T pool wp tb cell sc g m0 j r x sp bytes σ'' lines' B P R L ls m' := by
  simp only [roundClear, Bool.and_eq_true] at hc
  obtain ⟨⟨c1, c2⟩, c3⟩ := hc
  have ag : ∀ {o k : Nat}, (o, k) ∈ roundOffs → Ag m.dmem m'.dmem (gf m0 o) k := fun hm ↦ by
    have := List.all_eq_true.mp c3 _ hm
    simp only [Bool.and_eq_true, Nat.ble_eq] at this
    exact hf.ag this.1 this.2
  have hW := h.walking
  have hP : ∀ b ∈ P.block 24, b ∈ roundHeld g B P R L := fun _ hx ↦ List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ hx))
  have hR : ∀ b ∈ R.block 24, b ∈ roundHeld g B P R L := fun _ hx ↦ List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ hx))
  refine { h with
    walking := ⟨⟨hk, hb.trans hW.rbp, hW.fixed.keep hf c1 ho fun _ hx ↦ List.mem_append_left _ (List.mem_append_left _ hx), hW.ends.keep hf c2, fun u ↦ (hW.trees u).keep (ag ?_) ho fun _ hx ↦
      List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨u, List.mem_finRange u, hx⟩)), hT⟩, h13.trans hW.r13⟩
    left := Ag.word h.left (ag (by decide))
    values := ⟨h.values.1, Ag.es h.values.2 (by rw [h.values.1]; exact ag (by decide))⟩
    point := ⟨h.point.1, h.point.2.1.keep (ag (by decide)), Ag.es h.point.2.2 (Buf.ag ho hP h.point.2.1.le)⟩
    rs := ⟨h.rs.1, h.rs.2.1.keep (ag (by decide)), Ag.es h.rs.2.2.1 (Buf.ag ho hR (by rw [h.rs.1]; exact h.rs.2.1.le)), h.rs.2.2.2⟩
    trees := fun t ↦ (h.trees t).keep (ag ?_) ho fun _ hx ↦ List.mem_append_right _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨t, List.mem_finRange t, hx⟩)) }
  · revert u; decide
  · revert t; decide

/-- **The head of the rounds (5159)** from the place 2773, a stretch that left the step's words and blocks alone, and the first messages in their words. -/
theorem first_round (h : OpenHead rt S σ T pool wp tb cell sc g m0 j x sp bytes σ' lines B P R L ls m)
    (hk : ProductsKept rt S σ T pool wp tb cell sc g m0 σ'' lines' (B.blocks g ++ (P.block 24 ++ R.block 24 ++ (List.finRange 3).flatMap fun t ↦ (L t).blocks)) m') (hb : reg m' .rbp = reg m .rbp) (h13 : reg m' .r13 = reg m .r13)
    (hf : FrSame m0 ch m.dmem m'.dmem) (hc : roundClear ch = true) (ho : OwnSame (roundHeld g B P R L) m.dmem m'.dmem) (hT : TranscriptIn σ'' m'.dmem (reg m0 .rdx) g.ps sp bytes B.proof) (hx : reg m' .rbx = 0) (hM : MessagesAt m0 x.fold m') :
    Round rt S σ T pool wp tb cell sc g m0 j 0 m' := by
  have hc' := hc
  simp only [roundClear, Bool.and_eq_true] at hc'
  have ag : ∀ {o k : Nat}, (o, k) ∈ roundOffs → Ag m.dmem m'.dmem (gf m0 o) k := fun hm ↦ by
    have := List.all_eq_true.mp hc'.2 _ hm
    simp only [Bool.and_eq_true, Nat.ble_eq] at this
    exact hf.ag this.1 this.2
  exact ⟨x, sp, bytes, σ'', lines', B, P, R, L, ls, h.step.move hk hb h13 hf hc ho hT, by have := h.lt; omega, hx, ⟨Ag.word h.rounds.1 (ag (by decide)), Ag.word h.rounds.2 (ag (by decide))⟩,
    Ag.es h.combiner (ag (o := 2816) (k := 24) (by decide)), hM⟩

end

#guard_axioms first_round

end ProverAsm.Bus.X64.Products.Two
