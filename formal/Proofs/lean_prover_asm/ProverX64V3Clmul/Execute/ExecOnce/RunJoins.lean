module

public import ProverX64V3Clmul.Execute.ExecOnce.ProveRun
public import ProverX64V3Clmul.Execute.SegRun.Top.JoinEvents
import ProverAsm.Heavy

/-!
# The segments' outputs at each join of a call of Prove (x86-64)

**`RunOut.joins`**: where `prove_run` comes to the end of the build, the first call of `segments::run` has each dispatch of the model's run on the path (`JoinsOn`): the launch, and after it the join, where
output `i` holds the model's segment `i`. Else a state of the path is at Prove's return address, or at a stop. It holds for each `SegMode`: with `prove_run_fit` (`eventsFit x.adv = true`) a stop inside
`segments::run` is a failed allocation.

Not said: anything of the joins of a call that returns with status 18, whose end in `RunOut` does not name its passes. For a path that ends at a stop, `JoinedCut.events` gives the same at each join
that `RunOut.stopped` names.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open ProverAsm.Model.End.Repr (CallShape)
open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Prover
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Runtime
open ProverAsm.Model.End (EntryTypes ReplayFacts)
open ProverAsm.Model.Orch (Callees)
open ProverX64V3Clmul.DispKit (Runs)
open ProverX64V3Clmul.Execute.SegRun.Top (JoinsOn HeadsOnOf.joins)

public section

/-- **Each dispatch of the call is on the path, and at its join each output holds the model's segment**; or a state of the path is at Prove's return address, or at a stop. -/
theorem RunOut.joins [CallShape] [Host] {md : ProverX64V3Clmul.Execute.SegRun.Top.SegMode} {W Et Ep : MachineState → Prop} {Lc : LayoutEnds} {Block : Type} {C₀ : Callees (EntryTypes RunTrace Block)} {b : ProverX64V3Clmul.Shim.Ctx}
    {tb : BitVec 64} {off cd S k ks ke : Nat} {M : BitVec 64 → Prop} {t : Option Hints.GPowHdr} {x : ProverAsm.Statement.Input} {ex : Execution x.prog} {Rp : ReplayFacts x.prog x.input ex}
    {L : List MachineState} (h : RunOut md W Et Ep Lc C₀ b tb off cd S k ks ke M t x Rp L) :
    (∃ (program : ProverAsm.Model.Shim.Program) (m : MachineData) (c : SegRun.Top.Ctx), ProverX64V3Clmul.Shim.StartProgram x program ∧ RunCall b.rt tb off S ks x program m c ∧
      (⟨c.m0, Host.addrOf c.k⟩ : MachineState) ∈ L ∧ JoinsOn off L c) ∨
    ∃ q ∈ L, q.pc = retOf b.m0 ∨ RunStop md Et Ep Lc (Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩) b tb off cd q := by
  cases h with
  | refused path _ back => exact .inr ⟨_, path.subset (by simp), .inl back.ret.1⟩
  | late path _ _ _ _ back => exact .inr ⟨_, path.subset (by simp), .inl back.ret.1⟩
  | stopped mem stop => exact .inr ⟨_, mem, .inr stop⟩
  | built path _ _ made _ _ call steps => exact .inl ⟨_, _, _, made, call, path.subset (by simp), HeadsOnOf.joins steps⟩

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.RunOut.joins
