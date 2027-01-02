module

public import ProverAsm.Bus.X64.Balance.Decompose.OBlock
public import ProverAsm.Bus.X64.LeafFns.Form.Main
public import Bridge.ProverX64V3Clmul.Code.Field.MultilinearEqEval
import ProverX64V3Clmul.Mle.EqEval.Proof
import ProverAsm.Commit.X64.RegionsRo

/-!
# `decompose_prove`'s owned blocks: what the callees give

`jumpOk_of_pre`: the jump table of `accumulate_form` at the entry, from `BalancePre`. `accTo`: its contract for the calls of a run, its stops those of `grow_one`. `eqTo`: `eq_eval`'s, placed.
-/

namespace ProverAsm.Bus.X64.Balance.Decompose

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Bus.Balance ProverAsm.Bus.X64 ProverAsm.Bus.X64.Balance LeanVM.Parameters
open ProverAsm.Contract.Bus (jumpTableRegion accumulateFormJT accumulateFormArms)

public section

/-- **The jump table at the entry**, from `prove_balance`'s precondition. -/
theorem jumpOk_of_pre [Kraken.Labels] {rt : Runtime} {S T : Nat} {σ : RtState} {pool wp cell : BitVec 64} {sc : Scratches} {a : BalanceArgs} {m : MachineData} (h : BalancePre rt S σ T pool wp cell sc a m) : JumpOk S σ a m := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hro, -, -, -, -, -, -, -, -, hj, -⟩ := h
  have hm := List.mem_append_right (tlsIndexRegions [addrOf inTaskTlsIndexLabel, addrOf workerIdTlsIndexLabel] ++ tableRegions ProverAsm.Statement.Bus.balanceRodata)
    (show jumpTableRegion accumulateFormJT accumulateFormArms ∈ [(ProverAsm.Statement.TranscriptTier.rcAddr, ProverAsm.Statement.TranscriptTier.rcSize), jumpTableRegion ProverAsm.Contract.Bus.pushTermsJT ProverAsm.Contract.Bus.pushTermsArms,
      jumpTableRegion accumulateFormJT accumulateFormArms] by simp)
  obtain ⟨h1, h2, h3⟩ := hro.entry (List.mem_append_right _ hm)
  refine ⟨⟨fun i hi => ?_, h1.1, fun j hlt => ?_⟩, h1, h2, h3, fun x hx => hro.cross hm (List.mem_append_left _ hx)⟩
  · obtain ⟨v, ⟨hmap, -⟩, -⟩ := hj (i / 4) (by omega)
    have := hmap (i % 4) (Nat.mod_lt _ (by decide))
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 4 * (i / 4) + i % 4 = i by omega] at this
    exact this
  · obtain ⟨v, hv, he⟩ := hj j hlt
    refine ⟨v, fun t ht => ?_, by rw [he]; dsimp only; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]⟩
    have ht4 : t < 4 := by simpa using ht
    rw [hv.byte ht4, List.getElem_map, List.getElem_range]
    refine congrArg some (UInt8.toNat_inj.mp ?_)
    simp

/-- **`accumulate_form`'s contract for the calls of a run**, its stops `Stp` those of `grow_one`. -/
theorem accTo [Host] {ka : Nat} {rt : Runtime} {Sa Sc : Nat} {s0 : MachineState} {Stp : MachineState → Prop} (hp : Placed ProverX64V3Clmul.Bus.LeafAccumulateForm.code ka) (hgr : ProverAsm.Bus.X64.LayoutOf.Body.GrowTo Stp rt Sc) (hSc : Sc + 80 ≤ Sa) :
    AccTo s0 Stp rt Sa := fun _ _ _ _ _ _ _ _ m hm _ => ProverAsm.Bus.X64.LeafFns.Form.form_to hp hgr hSc m hm

/-- **`eq_eval`'s contract**, placed. -/
theorem eqTo [Host] {ke : Nat} (hp : Placed ProverX64V3Clmul.Field.MultilinearEqEval.code ke) (r x : List E) :
    Spec (Kraken.label! eqEvalSym) (ProverX64V3Clmul.Mle.EqEval.EqEvalPre r x) (fun m m' => ProverX64V3Clmul.Mle.EqEval.EqEvalPost r x m m' ∧ m'.df = m.df) :=
  ProverX64V3Clmul.Mle.EqEval.eq_eval_df hp r x

end

#guard_axioms jumpOk_of_pre
#guard_axioms accTo
#guard_axioms eqTo

end ProverAsm.Bus.X64.Balance.Decompose
