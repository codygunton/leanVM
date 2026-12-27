module

public import ProverAsm.Contract.Prove.CpuProveSeg
import ProverAsm.Heavy

/-!
# `ExecuteWithPostM` at one runtime does not give the two clauses

- `ExecuteWithEnd.add_live`: a state that meets the post still meets it with one more live block, any mapped bytes that
  are off the runtime's memory, the live blocks and the GOT slots, if the runtime's invariant does not read the list
  of the live blocks. So the post does not say where a live block comes from.
- `rtPostW_map_byte`: a memory that meets `RtPostW` still meets it with one more byte mapped, any byte that was
  not data memory and is not the runtime's. So it does not say that the hole stays unmapped.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Prove ProverAsm.Model.End ProverAsm.Statement
open ProverX64V3Clmul.Shim LeanVM LeanVM.Prover ProverAsm.Model.Orch

public section

variable [Kraken.Labels] {Trace Block : Type} {C : Callees (EntryTypes Trace Block)} {XR : ExecRepr Trace Block}
  {rt : Runtime} {S : Nat} {σ σ' : RtState} {x : Input} {program : ProverAsm.Model.Shim.Program} {m m' : MachineData}

/-- **One more live block.** -/
theorem ExecuteWithEnd.add_live (h : ExecuteWithEnd C XR rt S σ σ' x program m m') {b : HeapBlock}
    (hI : rt.Inv { σ' with live := b :: σ'.live } m'.dmem) (ho : ∀ i < b.2, ¬ σ'.own (b.1 + BitVec.ofNat 64 i))
    (hd : ∀ c ∈ σ'.live, Apart b.1 b.2 c.1 c.2)
    (hm : Mapped m'.dmem b.1 b.2 ∧ NoWrap b.1 b.2 ∧ b.1 ≠ 0 ∧ b.2 < 2 ^ 63 ∧ 0 < b.2 ∧ b.1.toNat + b.2 < 2 ^ 64)
    (hg : GotApart b.1 b.2) :
    ExecuteWithEnd C XR rt S σ { σ' with live := b :: σ'.live } x program m m' := by
  obtain ⟨⟨⟨h1, -, ⟨h2, h3, h4⟩, h5, h6, ⟨h7, h8, h9⟩, h10⟩, h11⟩, h12, h13, h14, ebl, kbl, h15, h16, h17⟩ := h
  refine ⟨⟨⟨h1, hI, ⟨fun c hc ↦ ?_, List.pairwise_cons.mpr ⟨hd, h3⟩, fun c hc ↦ ?_⟩, h5, h6,
    ⟨h7, fun c hc ↦ ?_, h9⟩, h10⟩, h11⟩, h12, h13, fun c hc ↦ List.mem_cons_of_mem _ (h14 c hc), ebl, kbl, h15,
    ⟨h16.1, fun c hc ↦ ⟨(h16.2 c hc).1, List.mem_cons_of_mem _ (h16.2 c hc).2.1, (h16.2 c hc).2.2⟩⟩, h17⟩
  · rcases List.mem_cons.mp hc with rfl | hc
    · exact ho
    · exact h2 c hc
  · rcases List.mem_cons.mp hc with rfl | hc
    · exact hm
    · exact h4 c hc
  · rcases List.mem_cons.mp hc with rfl | hc
    · exact hg
    · exact h8 c hc

/-- **One more mapped byte.** -/
theorem rtPostW_map_byte {W : BitVec 64 → Prop} (h : RtPostW rt S σ σ' W m m') {p : BitVec 64} (v : UInt8)
    (h0 : (m.dmem.get? p).isNone) (h1 : (m'.dmem.get? p).isNone) (ho : ¬ σ'.own p) :
    RtPostW rt S σ σ' W m { m' with dmem := m'.dmem.insert p v } ∧
      (InHole p → ¬ HoleKept m { m' with dmem := m'.dmem.insert p v }) := by
  have hp : (m'.dmem.insert p v).get? p = some v := by
    rw [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert_self]
  have hq : ∀ q, q ≠ p → (m'.dmem.insert p v).get? q = m'.dmem.get? q := fun q hq ↦ by
    rw [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert, Std.ExtHashMap.get?_eq_getElem?]
    simp [Ne.symm hq]
  have hs : ∀ q, (m'.dmem.get? q).isSome → (m'.dmem.insert p v).get? q = m'.dmem.get? q := fun q hm ↦
    hq q fun e ↦ not_none_of_some hm (e ▸ h1)
  obtain ⟨⟨⟨a1, a2⟩, a3, ⟨a4, a5, a6⟩, a7, a8, ⟨a9, a10, a11⟩, a12⟩, a13⟩ := h
  refine ⟨⟨⟨⟨a1, fun q hn hm ↦ ?_⟩, rt.inv_frame σ' _ _ a3 fun q hx ↦ hq q fun e ↦ ho (e ▸ hx),
    ⟨a4, a5, fun b hb ↦ ⟨fun i hi ↦ ?_, (a6 b hb).2⟩⟩, fun q hx ↦ ?_, a8,
    ⟨fun l hl ↦ ⟨(a9 l hl).1.of_agree fun i hi ↦ hs _ ((a9 l hl).1.1 i hi), (a9 l hl).2⟩, a10, a11⟩, a12⟩, a13⟩,
    fun hi hk ↦ ?_⟩
  · have h2 := a2 q hn hm
    show ((m'.dmem.insert p v).get? q).isSome
    rw [hs q h2]
    exact h2
  · have h2 := (a6 b hb).1 i hi
    show ((m'.dmem.insert p v).get? _).isSome
    rw [hs _ h2]
    exact h2
  · exact (hq q fun e ↦ hx (.inr (.inr (.inr (e ▸ h0))))).trans (a7 q hx)
  · have h2 : ((m'.dmem.insert p v).get? p).isNone := hk p hi h0
    rw [hp] at h2
    cases h2

end

#guard_axioms ExecuteWithEnd.add_live
#guard_axioms rtPostW_map_byte

end ProverAsm.Contract.Prove.EntryImage
