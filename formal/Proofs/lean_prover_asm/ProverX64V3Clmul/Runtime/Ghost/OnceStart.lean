module

public import ProverX64V3Clmul.Runtime.Ghost.OnceCfg
import ProverAsm.Heavy

/-!
# The start of a claim's ghost run that uses a shared `Once` cell (x86-64)

`once_start`: at its entry a claim knows nothing of the cell. So its ghost memory has an INCOMPLETE word, whatever the machine's memory holds, and the claim is in the mode
`closed`.
-/

namespace ProverAsm.Runtime

open NativeRustcX64

public section

variable [Host] {O : OnceCell} {F : List (BitVec 64 × Nat)} {S : Nat} {tb : BitVec 64} {R W : BitVec 64 → Prop} {m : MachineData}

omit [Host] in
theorem OnceCell.rg_closed : O.Rg .closed R = R := by
  funext q
  simp only [OnceCell.Rg, or_false]

omit [Host] in
theorem OnceCell.wr_closed : O.Wr .closed W = W := by
  funext q
  simp only [OnceCell.Wr, OnceMode.open?, Option.isSome, Bool.false_eq_true, false_and, or_false]

omit [Host] in
private theorem sum_zero : ∀ l : List Nat, l.sum = 0 → ∀ x ∈ l, x = 0
  | [], _, _, hx => nomatch hx
  | y :: l, h, x, hx => by
    rw [List.sum_cons] at h
    rcases List.mem_cons.mp hx with rfl | hx
    · omega
    · exact sum_zero l (by omega) x hx

omit [Host] in
/-- A word whose first byte is not `0` is not `0`. -/
private theorem not_zero {d : DataMem} {a : BitVec 64} {b : UInt8} (hb : b.toNat ≠ 0) (h : d.get? a = some b) {n : Nat} (hn : 0 < n) : ¬ WordAt d a n 0 := fun hw ↦ by
  have h0 := sum_zero _ hw.2 _ (List.mem_map_of_mem (List.mem_range.mpr hn))
  rw [show a + BitVec.ofNat 64 0 = a from BitVec.add_zero a, h, Option.getD_some, Nat.pow_zero, Nat.mul_one] at h0
  exact hb h0

omit [Host] in
/-- The machine's memory with another value `b` at the cell. -/
private theorem other_cell (O : OnceCell) (d : DataMem) (b : UInt8) :
    ∃ d1 : DataMem, (∀ q, O.A q → d1.get? q = some b) ∧ ∀ q, ¬ O.A q → d1.get? q = d.get? q := by
  classical
  obtain ⟨d1, hd⟩ := exists_mem fun q ↦ if O.A q then some b else d.get? q
  exact ⟨d1, fun q hq ↦ by rw [hd, ite_eq_left hq], fun q hq ↦ by rw [hd, ite_eq_right hq]⟩

omit [Host] in
private theorem byte_one : ∃ b : UInt8, b.toNat ≠ 0 := ⟨UInt8.ofNat 1, by decide⟩

/-- **The ghost run's first state** of a claim that uses the cell `O`, from its entry `st`: it holds no block, reads the shared blocks `F`, and has not seen the value
(see the module's docstring). -/
theorem once_start (rt : Runtime) (hO : O.Ok S R W m) {st : MachineState} (hb : ∀ q, GBase S R W O.A m q → (st.data.dmem.get? q).isSome) (hh : ∀ q, GBase S R W O.A m q → ¬ InHole q)
    (hgot : ∀ l ∈ runtimeSyms, WordAt st.data.dmem (gotAddr l) 8 (Kraken.label! l).toBitVec.toNat ∧ NoWrap (gotAddr l) 8)
    (hgp : runtimeSyms.Pairwise fun l l' ↦ Apart (gotAddr l) 8 (gotAddr l') 8) (hgA : ∀ q, AnyGot q → ¬ O.A q)
    (hF : ∀ b ∈ F, Mapped st.data.dmem b.1 b.2 ∧ NoWrap b.1 b.2 ∧ b.1 ≠ 0 ∧ b.2 < 2 ^ 63 ∧ 0 < b.2 ∧ b.1.toNat + b.2 < 2 ^ 64)
    (hFp : F.Pairwise fun b b' ↦ Apart b.1 b.2 b'.1 b'.2) (hFo : ∀ q, InWords F q → ¬ InHole q ∧ ¬ GBase S R W O.A m q) (hFg : ∀ b ∈ F, GotApart b.1 b.2) :
    ∃ (g : DataMem) (σ : RtState), OSim O F S tb R W m .closed ⟨{ st.data with dmem := g }, st.pc⟩ st [] ∧ RtAt (ghostRt rt S tb R W O.A m) σ g ∧
      σ.live = F ∧ ¬ WordAt g O.a 4 0 ∧ ∀ q, AllocRd S R W m [] q ∨ AnyGot q ∨ InWords F q → g.get? q = st.data.dmem.get? q := by
  obtain ⟨b1, hb1⟩ := byte_one
  obtain ⟨d1, h1, h2⟩ := other_cell O st.data.dmem b1
  have offF : ∀ q, InWords F q → ¬ O.A q := fun q hq h ↦ (hFo q hq).2 (.inr (.inr h))
  obtain ⟨sd, sp⟩ := st
  have e1 : ∀ q, GBase S R W O.A m q → (d1.get? q).isSome := fun q hq ↦ by
    by_cases h : O.A q
    · rw [h1 q h]; rfl
    · rw [h2 q h]; exact hb q hq
  have e2 : ∀ l ∈ runtimeSyms, WordAt d1 (gotAddr l) 8 (Kraken.label! l).toBitVec.toNat ∧ NoWrap (gotAddr l) 8 := fun l hl ↦
    ⟨LocalJob.wordAt_congr (hgot l hl).1 fun i hi ↦ h2 _ (hgA _ ⟨l, hl, inRange_at _ hi⟩), (hgot l hl).2⟩
  have e3 : ∀ b ∈ F, Mapped d1 b.1 b.2 ∧ NoWrap b.1 b.2 ∧ b.1 ≠ 0 ∧ b.2 < 2 ^ 63 ∧ 0 < b.2 ∧ b.1.toNat + b.2 < 2 ^ 64 := fun b hb' ↦
    ⟨fun i hi ↦ by rw [h2 _ (offF _ ⟨b, hb', inRange_at _ hi⟩)]; exact (hF b hb').1 i hi, (hF b hb').2⟩
  obtain ⟨g, σ, hs, hrt, hl, hg⟩ := ghost_start (rt := rt) (tb := tb) (st := ⟨{ sd with dmem := d1 }, sp⟩) e1 hh e2 hgp e3 hFp hFo hFg
  have g1 : ∀ q, GBase S R W O.A m q ∨ InWords F q → g.get? q = d1.get? q := hg
  have hw : ¬ WordAt g O.a 4 0 := by
    have ha : InRange O.a 4 O.a := by unfold InRange; rw [BitVec.sub_self]; exact Nat.zero_lt_succ 3
    exact not_zero hb1 ((g1 O.a (.inl (.inr (.inr (.inl ha))))).trans (h1 O.a (.inl ha))) (Nat.zero_lt_succ 3)
  have g2 : ∀ q, AllocRd S R W m [] q ∨ AnyGot q ∨ InWords F q → g.get? q = sd.dmem.get? q := fun q hq ↦ by
    have hA : ¬ O.A q := by
      rcases hq with h | h | h
      · exact hO.off q h
      · exact hgA q h
      · exact offF q h
    refine (g1 q ?_).trans (h2 q hA)
    rcases hq with h | h | h
    · exact .inl (.inl h)
    · exact .inl (.inr (.inl h))
    · exact .inr h
  have hs' : Sim S tb R W O.A m ⟨{ sd with dmem := g }, sp⟩ ⟨sd, sp⟩ ([] ++ F) :=
    ⟨rfl, rfl, fun q hq ↦ (g2 q ((allocRd_iff.mp hq).imp_right .inr)).symm, hs.base, hs.own⟩
  refine ⟨g, σ, ⟨?_, hw⟩, hrt, hl, hw, g2⟩
  rw [OnceCell.rg_closed, OnceCell.wr_closed]
  exact hs'

end

#guard_axioms once_start

end ProverAsm.Runtime
