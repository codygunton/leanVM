import ProverX64V3Clmul.Shim.ProveJoin.BusInputs.ExecHeld
import ProverX64V3Clmul.Shim.ProveJoin.BusInputs.WitnessAt3748
import ProverAsm.Heavy

/-!
# The blocks that the call holds at 3748 since the build (x86-64)

The blocks of the `Witness` and of the `Layout`: the call holds them at 3748 (`HeldMine`), each once, and the run from 2656 was not given a byte of them.
-/

namespace ProverX64V3Clmul.Shim.ProveJoin.BusInputs

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Model.End.Repr (CallShape callRepr)
open ProverAsm.Model.End (HeapBlock EntryTypes)
open ProverAsm.Model.Orch (Execution Blocks)
open ProverAsm.Contract.Bus.LayoutDrop ProverAsm.Contract.Bus.Callees
open ProverAsm.Commit.X64.Keep (live_not_own live_mapped OffLines)
open ProverX64V3Clmul.Shim.ProveJoin.Rows

namespace AtPacket
variable [CallShape] [Host] {Block : Type} {cold : Option Nat} {rt : Runtime} {S : Nat} {σ σ1 σ' σe : RtState} {T T' : Nat} {pool wp pool' wp' cell tb q : BitVec 64} {off : Nat} {sc sc' : Scratches} {x : ProverAsm.Statement.Input}
  {program : ProverAsm.Model.Shim.Program} {bl ebl kbl : List HeapBlock} {e : Execution (EntryTypes RunTrace Block)} {ks : Blocks} {ρ : Nat} {mx d m1 m2 m' : MachineData} {a : BuildArgs}
  {W : ProverAsm.Model.Witness.Columns.StackWitness} {Q : BitVec 64 × BitVec 64} {iv pi : LeanVM.Protocol.Digest256} {lines : Nat → BitVec 64 × Nat}
  {κ : Nat} {prog : LeanVM.Semantics.LeanIsaProgram} {img : LeanVM.Semantics.MemoryImage κ} {steps : Array LeanVM.Prover.Step}
  (Z : AtPacket cold rt S σ T pool wp cell tb off sc x program bl ebl kbl e ks ρ mx d σ1 m1 σ' T' pool' wp' sc' a W Q iv pi m2 σe lines m')
include Z

/-- The blocks of the `Witness` at 2656, and of its `Layout`. -/
local notation "wit" => witnessBlocks m2.dmem (frameAt m2 1824)
local notation "lay" => layoutBlocks a.layout m2.dmem (frameAt m2 1896)

theorem wit_eq : proveBuildLoc.witness m1 = frameAt m2 1824 := by
  show rspOf m1 + _ = rspOf m2 + _
  rw [Z.built.rsp]

/-- The `Layout`'s blocks are those that `layout_of` made, from the state at 69. -/
theorem lay_made : (lay).Nodup ∧ ∀ b ∈ lay, Fresh (S + 8) σ σ1 d m1 b.1 b.2 := by
  obtain ⟨bs, -, -, -, -, -, -, -, hf, hl, -⟩ := id Z.start.layout
  have h := (hl.layout m1.dmem fun _ _ ↦ rfl).2
  have e : proveLayoutOfLoc.layout d = proveBuildLoc.layout m1 := by
    show rspOf d + _ = rspOf m1 + _
    rw [Z.rsp1]
  rw [e, ← Z.layout, ← Z.built.layoutSame] at h
  exact ⟨h ▸ hl.nodup, fun b hb ↦ hf b (h ▸ hb)⟩

theorem old_live : ∀ b ∈ wit ++ lay, b ∈ σ'.live ∧ b ∉ traceBlocks m2.dmem (frameAt m2 536) ∧ b ∉ sc'.blocks T' := fun b hb ↦ by
  have E := Z.built
  have hw := E.witnessOff
  have hp := E.witnessPool
  have ho := E.owned
  rw [Z.wit_eq] at hw hp ho
  have hl := ho b (List.mem_append_left _ hb)
  have h0 := (E.state.rt.2.2.1.2.2 b hl).2.2.2.2.1
  have hn : b ∉ traceBlocks m2.dmem (frameAt m2 536) ∧ ∀ q, InRange b.1 b.2 q → ¬ InRegions (sc'.regions T') q := by
    rcases List.mem_append.1 hb with hb | hb
    · exact ⟨(hw b hb).1, fun q hq ↦ (hp b hb q hq).2⟩
    · rw [E.layoutSame] at hb
      exact ⟨E.layoutFree b hb, fun q hq ↦ (E.layoutPool b hb q hq).2.2⟩
  refine ⟨hl, hn.1, fun hx ↦ ?_⟩
  obtain ⟨i, hi, he⟩ := List.mem_map.1 hx
  refine hn.2 b.1 (inRange_self h0) (line_regions (List.mem_range.1 hi) ?_)
  rw [show lineBlock (sc'.lines i) = b from he]
  exact inRange_self h0

/-- **The run from 2656 was not given a byte of them.** -/
theorem old_given {b : BitVec 64 × Nat} (hb : b ∈ wit ++ lay) (hq : InRange b.1 b.2 q) : ¬ Given σ' T' sc' (traceBlocks m2.dmem (frameAt m2 536)) m2 q :=
  let ⟨h1, h2, h3⟩ := Z.old_live b hb
  not_given Z.built.state.rt.2.2.1 (Z.cellEq ▸ Z.built.state.ready) (fun b hb ↦ Z.trace.lend.live b hb) h1 h2 h3 hq

/-- **The call holds them.** -/
theorem old_held (hf : ∀ i < 312, m'.dmem.get? (frameAt m2 1824 + BitVec.ofNat 64 i) = m2.dmem.get? (frameAt m2 1824 + BitVec.ofNat 64 i)) :
    ∀ b ∈ wit ++ lay, HeldMine σ (sc.blocks T) (buildFreed a m1) mx σe T' pool' wp' (withLines sc' lines) m' b := fun b hb ↦ by
  obtain ⟨h, -⟩ := witness_carried Z.built Z.carried (fun b hb ↦ Z.trace.lend.live b hb) hf
  obtain ⟨⟨h1, -⟩, h2⟩ := h b hb
  refine ⟨h1, fun q hq ↦ ?_⟩
  obtain ⟨p1, p2, p3⟩ := (h2 q hq).2.pool
  refine ⟨fun hx ↦ hx.elim (fun hx ↦ hx.elim p1 p2) p3, ?_⟩
  rcases List.mem_append.1 hb with hb | hb
  · exact Z.step.news b (by rw [Z.wit_eq]; exact hb) q hq
  · obtain ⟨⟨-, hw, hh⟩, -⟩ := Z.lay_made.2 b hb
    obtain ⟨i, hi, rfl⟩ := Fragment.off_of_inRange hw hq
    rcases (hh i hi).1 with h | h | h
    · exact .inl h
    · exact .inr (.inl (by_contra fun hn ↦ isNone_not_some h (Z.start.head.kept _ (by simpa using hn))))
    · exact h.elim

/-- **Each is named once.** -/
theorem old_nodup (F : WarmStartAt cold rt (S + 8) σ1 tb off prog img steps a T pool wp sc m1) : (wit ++ lay).Nodup := by
  have hla := Z.built.state.rt.2.2.1
  have self : ∀ b ∈ wit ++ lay, InRange b.1 b.2 b.1 := fun b hb ↦ inRange_self (hla.2.2 b (Z.old_live b hb).1).2.2.2.2.1
  refine List.nodup_append'.2 ⟨?_, Z.lay_made.1, fun b hb hl ↦ ?_⟩
  · refine Z.built.witness.2.imp_of_mem fun {b c} hb _ h he ↦ ?_
    subst he
    exact h b.1 (self b (List.mem_append_left _ hb)) (self b (List.mem_append_left _ hb))
  have hs := self b (List.mem_append_left _ hb)
  have hn := Z.build.news b (by rw [Z.wit_eq]; exact hb) b.1 hs
  have hl1 := hl
  rw [Z.built.layoutSame] at hl1
  have hv := F.owned b (List.mem_append_right _ hl1)
  have hla1 := F.runtime.2.2.1
  rcases hn with h | h | ⟨c, hc, h⟩ | ⟨c, hc, h⟩
  · exact live_not_own hla1 hv hs h
  · exact isNone_not_some h (live_mapped hla1 hv hs)
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hc
    exact F.scratchOff _ (line_regions (List.mem_range.1 hi) h) ⟨b, List.mem_cons_of_mem _ (List.mem_append_right _ hl1), hs⟩
  · rcases List.mem_append.1 hc with hc | hc
    · exact F.layoutOffTaken _ ⟨b, hl1, hs⟩ ⟨c, hc, h⟩
    · obtain rfl : b = c := live_eq hla1 hv (F.owned c (List.mem_append_left _ (List.mem_append_right _ hc))) hs h
      rw [Z.trace.same] at hc
      exact Z.built.layoutFree b hl1 hc

end AtPacket

#guard_axioms AtPacket.old_held
#guard_axioms AtPacket.old_nodup

end ProverX64V3Clmul.Shim.ProveJoin.BusInputs
