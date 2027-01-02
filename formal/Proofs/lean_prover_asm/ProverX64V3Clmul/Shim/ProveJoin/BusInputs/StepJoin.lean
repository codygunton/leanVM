import ProverX64V3Clmul.Shim.ProveJoin.BusInputs.BuildStep
import ProverX64V3Clmul.Shim.ProveJoin.BusInputs.Carry
import ProverAsm.Heavy

/-!
# Steps of `prove_execution` joined (x86-64)

- **`BuildStep.rebase`**: a step from a state that an earlier one made is a step from the earlier one;
- **`BuildStep.carry`**: a step goes on over the commitment (`Carried`, 2656 to 3748).
-/

namespace ProverX64V3Clmul.Shim.ProveJoin.BusInputs

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Commit.X64.Keep (live_not_own live_mapped)

section
variable [Kraken.Labels] {rt : Runtime} {S T : Nat} {σ σ1 σ' σe : RtState} {P : PoolSt} {old freed news bs : List (BitVec 64 × Nat)} {tb pool wp cell q : BitVec 64} {sc : Scratches} {m m1 m2 m' : MachineData}
  {lines : Nat → BitVec 64 × Nat} {Code Code1 : BitVec 64 → Prop}

/-- **A step from `m1`, from the state `m` before it**: what was loose or the pool's at `m1` was so at `m`, no live block went, and only such bytes and the code's changed. -/
theorem BuildStep.rebase (h : BuildStep Code1 σ1 P old tb freed m1 σ' T pool wp sc news m') (hL : ∀ q, Loose σ1 old freed m1.dmem q → Loose σ old freed m.dmem q)
    (hR : ∀ q, ReturnW σ1 tb P m1.dmem q → ReturnW σ tb P m.dmem q) (hl : ∀ b ∈ σ.live, b ∈ σ1.live) (hf : ∀ b ∈ σ1.live, b ∈ σ.live ∨ ∀ q, InRange b.1 b.2 q → Loose σ old freed m.dmem q)
    (hs : SameOutside m.dmem m1.dmem fun q ↦ Loose σ old freed m.dmem q ∨ ReturnW σ tb P m.dmem q ∨ Code q) (hc : ∀ q, Code1 q → Code q) : BuildStep Code σ P old tb freed m σ' T pool wp sc news m' where
  back q hq := hL q (h.back q hq)
  shared q hq := (h.shared q hq).imp (hL q) (hR q)
  live b hb := h.live b (hl b hb)
  same q hq := (h.same q fun hx ↦ hq (hx.imp (hL q) fun hx ↦ hx.imp (hR q) (hc q))).trans (hs q hq)
  fresh b hb := (h.fresh b hb).elim (hf b) fun h ↦ .inr fun q hq ↦ hL q (h q hq)
  news b hb q hq := hL q (h.news b hb q hq)

/-- **The step over the commitment**, which hands back the blocks `bs` of those that the step may free. -/
theorem BuildStep.carry (h : BuildStep Code σ P old tb freed m σ' T pool wp sc news m2) (C : Carried rt S σ' T pool wp cell sc bs m2 σe lines m') (hla : LiveApart σ m.dmem) (hb : ∀ b ∈ bs, b ∈ freed)
    (hc : ∀ q, CodeByte S m2 q → Code q) : BuildStep Code σ P old tb freed m σe T pool wp { sc with lines := lines } news m' := by
  have hG : ∀ {q}, Given σ' T sc bs m2 q → Loose σ old freed m.dmem q := fun hq ↦ hq.elim (h.back _) fun ⟨b, hx, hq⟩ ↦ .inr (.inr (.inr ⟨b, hb b hx, hq⟩))
  exact {
    back := fun q hq ↦ by
      rcases hq with hq | hq | ⟨i, hi, hq⟩
      · exact hG (C.back q (.inl hq))
      · exact hG (C.back q (.inr hq))
      · exact hG (C.lines i hi q hq)
    shared := fun q hq ↦ by
      rcases hq with hq | ⟨r, hr, hq⟩
      · exact h.shared q (.inl (C.pool q hq))
      · obtain ⟨i, hi, hr⟩ := List.mem_flatMap.mp hr
        have hi := List.mem_range.mp hi
        rcases List.mem_cons.mp hr with rfl | hr
        · exact h.shared q (.inr (cell_regions hi hq))
        · obtain rfl := List.mem_singleton.mp hr
          exact .inl (hG (C.lines i hi q hq))
    live := fun b hx hf ho ↦ by
      obtain ⟨h1, h2⟩ := h.live b hx hf ho
      exact C.keep b h1 (hla.2.2 b hx).2.2.2.2.1 (fun hy ↦ hf (hb b hy)) h2
    same := fun q hq ↦ (C.same q fun hx ↦ hq (by
      rcases hx with hx | hx | hx
      · exact .inl (hG hx)
      · exact .inr (.inr (hc q hx))
      · by_cases hu : (PoolMem pool wp T m2.dmem q ∨ 2 ≤ T ∧ LateMem σ' T sc.tbs q) ∨ InRegions (sc.regions T) q
        · exact (h.shared q hu).imp_right .inl
        · exact absurd ⟨fun h ↦ hu (.inl (.inl h)), fun h ↦ hu (.inl (.inr h)), fun h ↦ hu (.inr h)⟩ hx)).trans (h.same q hq)
    fresh := fun b hx ↦ (C.fresh b hx).elim (h.fresh b) fun h ↦ .inr fun q hq ↦ hG (h q hq)
    news := h.news }

/-- **A live block that a step may not free is as it was, where the pool has no byte of it.** -/
theorem BuildStep.held (h : BuildStep Code σ P old tb freed m σ' T pool wp sc news m') (hla : LiveApart σ m.dmem) (ho : ∀ b ∈ old, 0 < b.2 → b ∈ σ.live) (hfl : ∀ b ∈ freed, 0 < b.2 → b ∈ σ.live) {b : BitVec 64 × Nat} (hb : b ∈ σ.live)
    (hf : b ∉ freed) (hn : b ∉ old) (hq : InRange b.1 b.2 q) (hr : ¬ ReturnW σ tb P m.dmem q) (hc : ¬ Code q) : m'.dmem.get? q = m.dmem.get? q ∧ ¬ Loose σ old freed m.dmem q := by
  have hL : ¬ Loose σ old freed m.dmem q := by
    rintro (h | h | ⟨c, hx, h⟩ | ⟨c, hx, h⟩)
    · exact live_not_own hla hb hq h
    · exact isNone_not_some h (live_mapped hla hb hq)
    · exact hn (live_eq hla hb (ho c hx (Nat.lt_of_le_of_lt (Nat.zero_le _) h)) hq h ▸ hx)
    · exact hf (live_eq hla hb (hfl c hx (Nat.lt_of_le_of_lt (Nat.zero_le _) h)) hq h ▸ hx)
  exact ⟨h.same q fun hx ↦ hx.elim hL fun hx ↦ hx.elim hr hc, hL⟩

end

#guard_axioms BuildStep.rebase
#guard_axioms BuildStep.carry
#guard_axioms BuildStep.held

end ProverX64V3Clmul.Shim.ProveJoin.BusInputs
