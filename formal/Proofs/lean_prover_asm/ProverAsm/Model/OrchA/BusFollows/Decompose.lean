module

public import ProverAsm.Model.OrchA.BusFollows.Fold
public import ProverAsm.Model.Bus.Balance.Equiv

/-!
# The decomposition's moves, with its forms written out

`Bus/Balance/Equiv.lean`'s `busDecompose_eq` hides the sides' forms behind an existential; the
bus's following needs them, so `busDecompose_eq'` is its copy with the three sides' forms the
walks' own. And the bytecode's share follows the verifier's (`followsUpTo_bytecodeShare`).
-/

namespace ProverAsm.Model.OrchA.BusFollows

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Prover LeanVM.Protocol.Compile
open LeanVM.Prover.Script (FollowsUpTo)
open ProverAsm.Model.Bus.Balance
open ProverAsm.Model.KeccakGkr.Stage

@[expose] public section

/-! ## The sides, with their forms -/

theorem decompose_push' (logMem logBc : Nat) (blocks : List BusBlock) (lay : LeafLayout)
    (cols : Array (Array K)) (zeta w : List E) (beta : E) (forms : Array BusForm) :
    decomposeProve (frameworkPush logMem logBc ++ blocks.map tableBlock) lay cols zeta w beta
      (ownersOf 3 blocks) forms [] =
        (Script.sendList ((pushClaims cols zeta logMem).map (·.value))).bind fun _ ↦
          .ret (walkForms lay zeta w beta (ownersOf 3 blocks) []
            (frameworkPush logMem logBc ++ blocks.map tableBlock) forms, pushClaims cols zeta logMem) := by
  simp only [decomposeProve, jobs_push]
  rfl

theorem decompose_pull' (logMem logBc : Nat) (blocks : List BusBlock) (lay : LeafLayout)
    (cols : Array (Array K)) (zeta w : List E) (beta : E) (forms : Array BusForm) :
    decomposeProve (frameworkPull logMem logBc ++ blocks.map tableBlock) lay cols zeta w beta
      (ownersOf 3 blocks) forms (pushClaims cols zeta logMem) =
        (Script.sendE (mleK (cols.getD memoryFinalCounters #[]) (zeta.take logMem))).bind fun _ ↦
        (Script.sendE (mleK (cols.getD bytecodeFinalCounters #[]) (zeta.take logBc))).bind fun _ ↦
          .ret (walkForms lay zeta w beta (ownersOf 3 blocks) (pushClaims cols zeta logMem)
            (frameworkPull logMem logBc ++ blocks.map tableBlock) forms,
            frameworkClaims cols zeta logMem logBc) := by
  simp only [decomposeProve, jobs_pull]
  rfl

/-- **The `Bus decompose` stage**, as `busDecompose_eq`, its three sides' forms the walks' own. -/
theorem busDecompose_eq' (layout : LeanVM.Protocol.Verifier.Layout) (cols : Array (Array K)) (countLay : LeafLayout)
    (zeta w : List E) (beta : E) (hw : w.length = 2 ^ busBits)
    (hsize : layout.bytecode.length = 2 ^ layout.logBytecode * 2 ^ busBits)
    (hzero : ∀ i < 3 * 2 ^ layout.logBytecode, layout.bytecode.getD i 0 = 0) :
    busDecompose (frameworkPush layout.logMemory layout.logBytecode ++ layout.push.map tableBlock)
      (frameworkPull layout.logMemory layout.logBytecode ++ layout.pull.map tableBlock)
      (layout.count.map tableBlock)
      (ProverAsm.Model.Bus.Balance.layout (frameworkPush layout.logMemory layout.logBytecode ++ layout.push.map tableBlock))
      (ProverAsm.Model.Bus.Balance.layout (frameworkPull layout.logMemory layout.logBytecode ++ layout.pull.map tableBlock))
      countLay cols layout.bytecode.toArray
      [ownersOf 3 layout.push, ownersOf 3 layout.pull, ownersOf 0 layout.count] tableSpans zeta w beta =
    (Script.sendList [mleK (cols.getD memory0 #[]) (zeta.take layout.logMemory),
        mleK (cols.getD memory1 #[]) (zeta.take layout.logMemory),
        mleK (cols.getD memory2 #[]) (zeta.take layout.logMemory)]).bind fun _ ↦
      (Script.sendE (mleK (cols.getD memoryFinalCounters #[]) (zeta.take layout.logMemory))).bind
        fun _ ↦
      (Script.sendE (mleK (cols.getD bytecodeFinalCounters #[]) (zeta.take layout.logBytecode))).bind
        fun _ ↦
      (bytecodeShareA w (bytecodeSlotsA layout.bytecode.toArray layout.logBytecode
        (zeta.take layout.logBytecode))).bind fun _ ↦
      .ret ⟨frameworkClaims cols zeta layout.logMemory layout.logBytecode, zeta,
        [walkForms (ProverAsm.Model.Bus.Balance.layout (frameworkPush layout.logMemory layout.logBytecode ++
              layout.push.map tableBlock)) zeta w beta (ownersOf 3 layout.push) []
            (frameworkPush layout.logMemory layout.logBytecode ++ layout.push.map tableBlock)
            (tableSpans.map fun t ↦ BusForm.new t.2).toArray,
          walkForms (ProverAsm.Model.Bus.Balance.layout (frameworkPull layout.logMemory layout.logBytecode ++
              layout.pull.map tableBlock)) zeta w beta (ownersOf 3 layout.pull)
            (pushClaims cols zeta layout.logMemory)
            (frameworkPull layout.logMemory layout.logBytecode ++ layout.pull.map tableBlock)
            (tableSpans.map fun t ↦ BusForm.new t.2).toArray,
          walkForms countLay zeta countWeights 0 (ownersOf 0 layout.count)
            (frameworkClaims cols zeta layout.logMemory layout.logBytecode)
            (layout.count.map tableBlock) (tableSpans.map fun t ↦ BusForm.new t.2).toArray]⟩ := by
  unfold busDecompose
  simp only [List.getD_cons_zero, List.getD_cons_succ]
  rw [decompose_push', script_bind_assoc, script_ret_bind, decompose_pull']
  simp only [script_bind_assoc]
  rw [script_ret_bind, decompose_count, script_ret_bind,
    proveBytecodeShare_eq _ _ _ _ _ _ hw hsize hzero, pushClaims_values]
  rfl

/-! ## The bytecode's share -/

/-- **The bytecode's share follows the verifier's**: the share, the product sumcheck's rounds,
the last slot value. -/
theorem followsUpTo_bytecodeShare (w low : List E) (slots : Array E) :
    FollowsUpTo (fun _ _ ↦ True) (bytecodeShare w low) (bytecodeShareA w slots) := by
  unfold bytecodeShare bytecodeShareA
  refine .read _ ?_
  refine (followsUpTo_sumcheck prodRound prodFold 3 (by decide) length_prodRound (fun _ ↦ True)
    (fun _ _ _ ↦ trivial) _ _ _ trivial).bind fun a b _ ↦ ?_
  refine .read _ ?_
  exact followsUpTo_require fun _ ↦ .ret trivial

end

end ProverAsm.Model.OrchA.BusFollows
