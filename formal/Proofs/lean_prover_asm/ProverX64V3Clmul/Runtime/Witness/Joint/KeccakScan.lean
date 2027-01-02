import ProverX64V3Clmul.Runtime.Witness.Joint.MlePar
import ProverX64V3Clmul.KeccakGkr.Skip.StoresTarget
import ProverX64V3Clmul.KeccakGkr.Prove.Mid.ScanTarget
import ProverX64V3Clmul.Mle.EqTab.Proof
import ProverAsm.Runtime.X64.GrowOneKg

/-!
# C9.06 and C9.09: the premises hold together

- C9.06 has no host: each environment meets the premises, with the values that it reads itself (`stores_joint`).
- C9.09 on `hostS` (`Joint/Host.lean`), with the runtime `wrt 64`: the code is placed, and the contracts of the library, of `grow_one` and of `eq_table` hold, so the three parts hold there (`scan_joint`).

**No pre-state is shown**: no theorem here says that a state meets `At267`, `NewPre` or `SwPre`. The real runs check these.
-/

namespace ProverX64V3Clmul.Runtime.Witness.Joint

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Runtime.LibcWitness ProverAsm.Witness
open ProverAsm.Contract.Prove.EntryImage ProverAsm.Witness.PlaceCells ProverAsm.Witness.Place.Stand
open ProverX64V3Clmul.KeccakGkr ProverX64V3Clmul.Mle.EvalPar

/-- **C9.06: each environment meets the premises**, with the group's values, weights, sums and words that it reads itself; so its stores are the model's of these values. -/
theorem stores_joint [Kraken.Labels] (env : Env) (gr tr : Nat) :
    (∃ e w, Skip.CofAtoms env e w ∧ ∀ c < 2, ∀ n < 4, ∀ j : Fin 4, (Skip.cofLane c n j).eval env = Skip.cofVal e w c n j) ∧
    ∃ tot a b : Nat → BitVec 64, (∀ k < 4, (Skip.AM.g k).eval env = a k) ∧ (∀ k < 3, env.load gr (8 * k) 8 = b k) ∧ (∀ t < 7, env.load tr (8 * t) 8 = tot t) ∧
      ∀ t < 7, ((Skip.amWords gr tr).getD (6 - t) Skip.AM.z).eval env = ProverAsm.Model.KeccakGkr.Clmul.addMul 4 3 tot a b t := by
  have hA : Skip.CofAtoms env (fun x j ↦ env.load 0 (512 * x + 8 * j) 8)
      (fun x k j ↦ if (x, k) = (0, 0) then lane64 (env.zmms .mm12) j else if (x, k) = (0, 2) then lane64 (env.zmms .mm14) j else env.load 1 (Skip.wOff x k + 8 * j) 8) :=
    ⟨fun _ _ _ _ ↦ rfl, fun _ _ _ _ h h' _ ↦ by simp only [ite_eq_right h, ite_eq_right h'], fun _ ↦ rfl, fun _ ↦ rfl⟩
  exact ⟨⟨_, _, hA, Deployment.C9.Target.CarrylessStores_holds.1 env _ _ hA⟩, fun t ↦ env.load tr (8 * t) 8, fun k ↦ (Skip.AM.g k).eval env, fun k ↦ env.load gr (8 * k) 8,
    fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, Deployment.C9.Target.CarrylessStores_holds.2.2 env gr tr _ _ _ (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) fun _ _ ↦ rfl⟩

section

attribute [local instance] hostS
attribute [local instance high] instLabelsOfHost

/-- **C9.09 on the joint host**: `Witness::prove`, `BitFold::new` and `slot_weights` are placed; the scan's callees meet their contracts for each call
with the runtime `wrt 64` and 160 bytes or more, `grow_one` with its stop named; `eq_table` meets its own, with its stops named, for the pool of two
threads. So all three parts of C9.09 apply; the third one is written out for this `eq_table`. -/
theorem scan_joint {S : Nat} (hS : 64 ≤ S) :
    (∃ k, Placed WitnessProve.code k) ∧
    (∀ c : Prove.Call, c.rt = wrt 64 → 160 ≤ c.S → MallocSpec c.rt c.S ∧ ReallocSpec c.rt c.S ∧
      ProverX64V3Clmul.Runtime.GrowOneStopFor AllocStop ProverAsm.Runtime.X64.GrowOneKg.growOneSym 24 8 c.rt c.S) ∧
    (∃ k, Placed ProverX64V3Clmul.Field.BitFoldNew.code k) ∧ MallocSpec (wrt 64) S ∧ MemsetSpec (wrt 64) S ∧ MemcpySpec (wrt 64) S ∧
    Deployment.C9.Target.WeightScanAndBitTables (wrt 64) S ∧
    ∃ k ke kf, Placed OpenSlotWeights.code k ∧ Placed ProverX64V3Clmul.Field.MultilinearEqTable.code ke ∧
      ∀ σ lines sh c pp wp first count (st : MachineState), st.pc = Host.addrOf k →
      SlotWeights.SwPre (wrt 64) S (calleeStack 64) σ dispJ lines (dispJ.W lines st.data.dmem) sh c pp wp first count st.data →
      SlotWeights.SwFits sh c first count →
      Eventually (step1 Host.exe) (fun e ↦
        StageStop (failStage (SlotWeights.swCalls k ++ (ProverX64V3Clmul.Mle.eqTabCalls ke ++ ProverX64V3Clmul.Mle.fillCalls kf))) st e ∨
        e.pc = retOf st.data ∧ rspOf e.data = rspOf st.data + 8#64 ∧
        SlotWeights.SwPost (wrt 64) S σ dispJ lines (dispJ.W lines st.data.dmem) sh c first count st.data e.data) st := by
  have lib : ∀ {S}, 64 ≤ S → MallocSpec (wrt 64) S ∧ ReallocSpec (wrt 64) S ∧ FreeSpec (wrt 64) S ∧ MemsetSpec (wrt 64) S ∧ MemcpySpec (wrt 64) S := fun h ↦ by
    obtain ⟨⟨-, -, hmc, -, hms, -, hmal, -, hrea, -, hfree, -⟩, -⟩ := stand_contracts h 0
    exact ⟨hmal, hrea, hfree, hms, hmc⟩
  obtain ⟨kb, hb⟩ := placedS (f := Place.Field1.fBitFoldNew) (Place.Lists.in_Field1 (List.mem_of_getElem? (show Place.Field1.fns[2]? = some Place.Field1.fBitFoldNew from rfl))) (by decide +kernel)
  obtain ⟨ke, he⟩ := placedS (f := Place.Field1.fMultilinearEqTable) (Place.Lists.in_Field1 (List.mem_of_getElem? (show Place.Field1.fns[24]? = some Place.Field1.fMultilinearEqTable from rfl))) (by decide +kernel)
  obtain ⟨k, hk⟩ := placedS (f := Place.KeccakGkr1.fOpenSlotWeights) (Place.Lists.in_KeccakGkr1 (List.mem_of_getElem? (show Place.KeccakGkr1.fns[16]? = some Place.KeccakGkr1.fOpenSlotWeights from rfl))) (by decide +kernel)
  obtain ⟨kg, hg⟩ := placedS (f := Place.Std1.fRawVecGrowOne5) (Place.Lists.in_Std1 (List.mem_of_getElem? (show Place.Std1.fns[28]? = some Place.Std1.fRawVecGrowOne5 from rfl))) (by decide +kernel)
  obtain ⟨kf, hf⟩ := placedS (f := Place.Std1.fRawVecInnerFinishGrow4) (Place.Lists.in_Std1 (List.mem_of_getElem? (show Place.Std1.fns[34]? = some Place.Std1.fRawVecInnerFinishGrow4 from rfl))) (by decide +kernel)
  obtain ⟨_, _, _, _, _, _, _, _, _, hM⟩ := mle_premises
  have heq := ProverX64V3Clmul.Mle.EvalPar.eqTable_named_libc (X := dispJ) he hM.fill hM.doubling hM.job hM.fits hM.malloc hM.free hM.tls hM.plt hM.drain WarmProve.tb_eq.symm rfl rfl
  have hT := Deployment.C9.Target.WeightScanAndBitTables_holds (rt := wrt 64) (S := S)
  obtain ⟨hmal, hrea, hfree, hms, hmc⟩ := lib hS
  refine ⟨placedS (f := Place.KeccakGkr5.fWitnessProve) (Place.Lists.in_KeccakGkr5 (List.mem_of_getElem? (show Place.KeccakGkr5.fns[0]? = some Place.KeccakGkr5.fWitnessProve from rfl))) (by decide +kernel), fun c hr h ↦ ?_,
    ⟨kb, hb⟩, hmal, hms, hmc, hT, k, ke, _, hk, he, fun σ lines sh c pp wp first count st hpc hpre hfit ↦
      (hT.2.2 k _ σ dispJ lines sh c pp wp first count st _ _ hk heq hmal (lib (by omega)).2.2.1 hpc hpre).mono fun _ h ↦
        h.imp_left fun h ↦ h.named ⟨hfit, (by decide : 2 < 2 ^ 56)⟩⟩
  rw [hr]
  exact ⟨(lib (by omega)).1, (lib (by omega)).2.1, Prove.growOne_named hg hf (lib (Nat.le_refl 64)).1 (lib (Nat.le_refl 64)).2.1 (by omega)⟩

end

#guard_axioms stores_joint
#guard_axioms scan_joint

end ProverX64V3Clmul.Runtime.Witness.Joint
