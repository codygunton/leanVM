module

public import ProverAsm.Bus.X64.Table.Prove.Whole.Run
import ProverAsm.Bus.X64.BodyKit.EqAbort
import ProverAsm.Bus.X64.Table.Prove.DropVec.Proof
import ProverAsm.Transcript.X64Tier.Duplex
import ProverX64V3Clmul.Field.Inv
import ProverAsm.Heavy

/-!
# What the stretches of `table_sumcheck::prove` need, from the bus's premises

`TableLib.of_bus`: the contracts of the library and the placed code (`BusCalls`) give `TableLib`.
-/

namespace ProverAsm.Bus.X64.Table.Prove

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Bus ProverAsm.Contract.Prove.Cut ProverAsm.Bus.X64.BodyKit ProverAsm.Model.Table
open ProverAsm.Contract.Bus.Rows (tableCode BusCalls busStack)
open ProverAsm.Statement.TranscriptTier (VecHdr duplexStack addScalarStack DuplexSpec)
open ProverX64V3Clmul.Field.Inv (InvPre InvPost invStack)

set_option Elab.async false

public section

/-- **The premises of the stretches**, a claim with `Sd` bytes of stack. -/
theorem TableLib.of_bus [Host] {c : TCall} {S0 Sw Sd : Nat} (he : Entry c) (hB : BusCalls c.rt S0 Sw c.tb c.cell c.sc.off) (hS : busStack S0 ≤ c.S) (hb : c.rt.budget = S0) (hd1 : S0 + 16384 ≤ Sd) (hd2 : Sd ≤ S0 + 65536) : TableLib c S0 Sd := by
  have hS1 : S0 + 73728 ≤ c.S := hS
  have at_ : ∀ (a : Nat) {b : Nat} {dir : List (String × Program)} {l : String} {F : Program}, ProverAsm.Statement.X64.proverDirs[a]? = some dir → dir[b]? = some (l, F) → ∃ k, Placed F k :=
    fun _ _ _ l F ha hb ↦ hB.list (l, F) (List.mem_flatten.mpr ⟨_, List.mem_of_getElem? ha, List.mem_of_getElem? hb⟩)
  have hw := hB.worker
  obtain ⟨-, -, hcpy, -, -, -, hmal, hcal, hre, hpm, hfree, -, htls, hplt, -, hcxa, -⟩ := hB.contracts.1
  obtain ⟨_, p1⟩ := at_ 0 (b := 85) (F := ProverX64V3Clmul.Bus.TableSumcheckMessageSmall.code) rfl rfl
  obtain ⟨_, p2⟩ := at_ 0 (b := 6) (F := ProverX64V3Clmul.Bus.Closure0Closure0Closure0.code) rfl rfl
  obtain ⟨_, p3⟩ := at_ 0 (b := 14) (F := ProverX64V3Clmul.Bus.Closure2Closure0.code) rfl rfl
  obtain ⟨_, p4⟩ := at_ 0 (b := 15) (F := ProverX64V3Clmul.Bus.Closure3Closure0.code) rfl rfl
  obtain ⟨_, p5⟩ := at_ 0 (b := 78) (F := ProverX64V3Clmul.Bus.MessageSmallClosure4.code) rfl rfl
  obtain ⟨_, p6⟩ := at_ 0 (b := 88) (F := ProverX64V3Clmul.Bus.TableSumcheckTableVec.code) rfl rfl
  obtain ⟨_, q1⟩ := at_ 3 (b := 29) (F := ProverX64V3Clmul.Field.MultilinearMleEval.code) rfl rfl
  obtain ⟨_, q2⟩ := at_ 3 (b := 31) (F := ProverX64V3Clmul.Field.MultilinearPackedEq.code) rfl rfl
  obtain ⟨_, q3⟩ := at_ 3 (b := 28) (F := ProverX64V3Clmul.Field.MultilinearFoldLadder.code) rfl rfl
  obtain ⟨_, q4⟩ := at_ 3 (b := 27) (F := ProverX64V3Clmul.Field.MultilinearFillEqTable.code) rfl rfl
  obtain ⟨_, q5⟩ := at_ 3 (b := 26) (F := ProverX64V3Clmul.Field.MultilinearFillEqDoubling.code) rfl rfl
  obtain ⟨_, q6⟩ := at_ 3 (b := 3) (F := ProverX64V3Clmul.Field.F64Inv.code) rfl rfl
  obtain ⟨_, q7⟩ := at_ 3 (b := 8) (F := ProverX64V3Clmul.Field.Gf264Frobenius.code) rfl rfl
  obtain ⟨_, r1⟩ := at_ 10 (b := 48) (F := ProverX64V3Clmul.Runtime.ReserveFiatShamir.code) rfl rfl
  obtain ⟨_, r2⟩ := at_ 10 (b := 14) (F := ProverX64V3Clmul.Runtime.FinishGrowFiatShamir.code) rfl rfl
  obtain ⟨_, t1⟩ := at_ 12 (b := 2) (F := ProverX64V3Clmul.Transcript.FiatShamirStateDuplex.code) rfl rfl
  obtain ⟨_, t2⟩ := at_ 12 (b := 6) (F := ProverX64V3Clmul.Transcript.ProverStateAddScalar.code) rfl rfl
  have hD : DuplexSpec := ProverAsm.Transcript.X64Tier.Duplex.duplex_spec t1
  exact
    { forms := .of_bus hB hS
      eq := ⟨_, eq_table_abort hB hb, by unfold ProverX64V3Clmul.Mle.EvalPar.calleeStack ProverX64V3Clmul.Mle.EvalPar.claimStack; omega, by unfold eqStack ProverX64V3Clmul.Mle.EvalPar.calleeStack ProverX64V3Clmul.Mle.EvalPar.claimStack drainFrame; omega⟩
      tls := htls
      plt := hplt
      inv := ProverX64V3Clmul.Field.Inv.inv_spec q6 q7
      invS := by unfold invStack ProverX64V3Clmul.Field.Inv.invFrame; omega
      add := ⟨S0 + 80, add_scalar_abort t2 hD r1 r2 hmal hre le_rfl, by unfold addScalarStack duplexStack; omega⟩
      duplex := hD
      duplexS := by unfold duplexStack; omega
      small := ⟨S0 + 1728, Bind.small_msg p1 p2 p3 p4 p5 hmal hpm hfree (by omega) (by omega), by omega⟩
      drain := hB.contracts.2.1 Sd (by omega) (by omega)
      foldS := by unfold Bind.foldStack foldFrame; omega
      evalsS := by unfold Evals.evalsStack evalsFrame mleFrame; omega
      stack := by unfold drainFrame; omega
      lone := by
        have hm := MemSpecs.of_contracts hB.contracts.1 hB.df.bcmp
        rw [he.tbs]
        subst hb
        exact ⟨hm, hplt, htls, hcxa, hpm, hmal, hcal, hfree, hre⟩
      memalign := hpm
      mle := ⟨464 + S0, mle_task_spec q1 q2 q3 q4 q5 hmal hpm hfree le_rfl, by omega⟩
      reserve := ⟨S0 + 80, reserve_abort r1 r2 hmal hre le_rfl, by omega⟩
      drop := ⟨S0 + 80, DropVec.tableVecDrop_spec p6 hfree le_rfl, hfree.up (by omega), by omega⟩
      fold := at_ 0 (b := 20) rfl rfl
      evals := at_ 0 (b := 7) rfl rfl
      ladder := ⟨_, q3⟩
      fill := ⟨_, q4⟩
      doubling := ⟨_, q5⟩ }

end

#guard_axioms TableLib.of_bus

end ProverAsm.Bus.X64.Table.Prove
