module

import ProverAsm.Heavy
public import ProverX64V3Clmul.Mle.EvalPar.Proof
public import ProverX64V3Clmul.Mle.MleEval.Spec
public import ProverX64V3Clmul.Mle.PackedEq.Proof
public import ProverX64V3Clmul.Mle.FoldLadder.Proof
public import ProverAsm.Runtime.Mono

/-!
# `mle_eval_par`'s and `mle_eval`'s contracts from the runtime's (x86-64)

`mleEvalPar_spec_placed` and `mleEval_spec_placed`: `MleEvalParSpec` and `MleEvalSpec` from the placed code
of the functions they run and the end statements' runtime contracts (`RuntimeContracts rt S0 Sw tb cell off`),
every callee's contract discharged: `mle_eval` (`mleEval_spec`), `packed_eq` (`packed_eq_spec`),
`fill_eq_table` (`fill_spec`) and `fold_ladder` (`fold_ladder_spec`). What stays a hypothesis:

- the placements (the ELF's functions);
- `DfKept`, that no step of the host changes the direction flag;
- `claimStack S0 ≤ Sw`, that a worker's stack holds a claim of the rows' job: the instance's constants.

The stacks, from the contracts' budget `S0`: the trampoline calls `__tls_get_addr` with `max S0 24` bytes, `152`
below its claim's entry (`claimStack`); `drain` needs `drainFrame` more, and the other callees fit in that
(`calleeStack`); `mle_eval_par` has `stackNeed` of it (`closedStack`).
-/

namespace ProverX64V3Clmul.Mle.EvalPar

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime
open ProverAsm.Statement.Commit
open ProverAsm.Contract.Commit.MleEvalPar
open ProverX64V3Clmul.Mle.FillTab (Disp FillTabSpec mleDisp fill_spec)
open ProverX64V3Clmul.Mle.PackedEq (PackedEqSpec packed_eq_spec)
open ProverX64V3Clmul.Mle.FoldLadder (fold_ladder_spec)
open ProverX64V3Clmul.Mle.MleEval (evalStack mleEval_spec)

@[expose] public section

/-- A claim's stack (`drain`'s budget): the trampoline's `152` bytes over `__tls_get_addr`'s. -/
def claimStack (S0 : Nat) : Nat := max S0 24 + 152

/-- The stack of every other callee's contract: `drain`'s, with its own frame. -/
def calleeStack (S0 : Nat) : Nat := claimStack S0 + drainFrame

/-- `mle_eval_par`'s stack: `max S0 24 + 2024`. -/
def closedStack (S0 : Nat) : Nat := stackNeed (calleeStack S0)

end

public section

/-- The stacks' relations. -/
theorem closed_budget (S0 : Nat) :
    24 ≤ max S0 24 ∧ S0 ≤ max S0 24 ∧ S0 ≤ claimStack S0 ∧ S0 ≤ calleeStack S0 ∧ 24 ≤ claimStack S0 ∧
      160 ≤ calleeStack S0 ∧ evalStack (calleeStack S0) ≤ closedStack S0 ∧ closedStack S0 = max S0 24 + 2024 := by
  unfold closedStack stackNeed evalStack calleeStack claimStack drainFrame
  omega

variable [Host] {rt : Runtime} {S0 Sw : Nat} {tb cell : BitVec 64} {off : Nat}

/-- **`fill_eq_table`'s contract**, for a dispatch of the thread that the runtime's contracts name. -/
theorem fillTab_spec_placed {kf kd kj : Nat}
    (hpf : Placed ProverX64V3Clmul.Field.MultilinearFillEqTable.code kf)
    (hpd : Placed ProverX64V3Clmul.Field.MultilinearFillEqDoubling.code kd)
    (hpj : Placed ProverX64V3Clmul.Pool.Closure0Closure02.code kj) (hdk : DfKept)
    (hrt : RuntimeContracts rt S0 Sw tb cell off) (hSw : claimStack S0 ≤ Sw) {X : Disp}
    (htb : X.tb = tb) (hcell : X.cell = cell) (hoff : X.off = off) :
    FillTabSpec rt (calleeStack S0) X := by
  subst htb hcell hoff
  obtain ⟨-, -, h0d, h0c, h24, -⟩ := closed_budget S0
  obtain ⟨-, -, -, -, hmal, -, -, -, hfree, hwake, htls, hplt, -⟩ := contracts_up hrt.1 h0c
  exact fill_spec hpf hpd hpj hdk hmal hfree htls hplt (hrt.2.1 _ h0d hSw).1 (Nat.le_refl _) h24 hwake
    (Nat.le_refl _)

/-- **`packed_eq`'s contract**, for a dispatch of the thread that the runtime's contracts name. -/
theorem packedEq_spec_placed {kp kf kd kj : Nat}
    (hpp : Placed ProverX64V3Clmul.Field.MultilinearPackedEq.code kp)
    (hpf : Placed ProverX64V3Clmul.Field.MultilinearFillEqTable.code kf)
    (hpd : Placed ProverX64V3Clmul.Field.MultilinearFillEqDoubling.code kd)
    (hpj : Placed ProverX64V3Clmul.Pool.Closure0Closure02.code kj) (hdk : DfKept)
    (hrt : RuntimeContracts rt S0 Sw tb cell off) (hSw : claimStack S0 ≤ Sw) {X : Disp}
    (htb : X.tb = tb) (hcell : X.cell = cell) (hoff : X.off = off) :
    PackedEqSpec rt (calleeStack S0) X := by
  obtain ⟨-, -, -, h0c, -⟩ := closed_budget S0
  obtain ⟨-, -, -, -, hmal, -, -, hpm, hfree, -⟩ := contracts_up hrt.1 h0c
  exact packed_eq_spec hpp hmal hpm hfree (fillTab_spec_placed hpf hpd hpj hdk hrt hSw htb hcell hoff)

/-- **`mle_eval`'s contract** (`MleEvalSpec`), from the placed code of the functions it runs and the runtime's
contracts. -/
theorem mleEval_spec_placed {ke kp kl kf kd kj : Nat}
    (hpe : Placed ProverX64V3Clmul.Field.MultilinearMleEval.code ke)
    (hpp : Placed ProverX64V3Clmul.Field.MultilinearPackedEq.code kp)
    (hpl : Placed ProverX64V3Clmul.Field.MultilinearFoldLadder.code kl)
    (hpf : Placed ProverX64V3Clmul.Field.MultilinearFillEqTable.code kf)
    (hpd : Placed ProverX64V3Clmul.Field.MultilinearFillEqDoubling.code kd)
    (hpj : Placed ProverX64V3Clmul.Pool.Closure0Closure02.code kj) (hdk : DfKept)
    (hrt : RuntimeContracts rt S0 Sw tb cell off) (hSw : claimStack S0 ≤ Sw) {S : Nat}
    (hS : evalStack (calleeStack S0) ≤ S) : MleEvalSpec rt S cell tb off := by
  obtain ⟨-, -, -, h0c, -, h160, -⟩ := closed_budget S0
  obtain ⟨-, -, -, -, hmal, -, -, -, hfree, -⟩ := contracts_up hrt.1 h0c
  exact mleEval_spec hpe
    (fun T pool wp w0 sc htb hoff ↦ packedEq_spec_placed (X := mleDisp T pool wp cell w0 sc) hpp hpf hpd hpj
      hdk hrt hSw htb rfl hoff)
    hmal (fold_ladder_spec hpl hfree) hfree hS h160

/-- **`mle_eval_par`'s contract** (`MleEvalParSpec`), from the placed code of the functions it runs (itself, the
rows' trampoline and row evaluation, `mle_eval`, `packed_eq`, `fold_ladder`, `fill_eq_table` with its trampoline,
`fill_eq_doubling`) and the runtime's contracts, with `closedStack S0 = max S0 24 + 2024` bytes of stack. -/
theorem mleEvalPar_spec_placed {km kt kr ke kp kl kf kd kj : Nat}
    (hpm : Placed ProverX64V3Clmul.Field.MultilinearMleEvalPar.code km)
    (hpt : Placed ProverX64V3Clmul.Pool.Closure0Closure1.code kt)
    (hpr : Placed ProverX64V3Clmul.Field.MleEvalParClosure0.code kr)
    (hpe : Placed ProverX64V3Clmul.Field.MultilinearMleEval.code ke)
    (hpp : Placed ProverX64V3Clmul.Field.MultilinearPackedEq.code kp)
    (hpl : Placed ProverX64V3Clmul.Field.MultilinearFoldLadder.code kl)
    (hpf : Placed ProverX64V3Clmul.Field.MultilinearFillEqTable.code kf)
    (hpd : Placed ProverX64V3Clmul.Field.MultilinearFillEqDoubling.code kd)
    (hpj : Placed ProverX64V3Clmul.Pool.Closure0Closure02.code kj) (hdk : DfKept)
    (hrt : RuntimeContracts rt S0 Sw tb cell off) (hSw : claimStack S0 ≤ Sw) {S : Nat}
    (hS : closedStack S0 ≤ S) : MleEvalParSpec rt S cell tb off := by
  obtain ⟨h24, h0t, h0d, h0c, -, h160, hev, -⟩ := closed_budget S0
  obtain ⟨-, -, -, -, hmal, -, -, hpma, hfree, hwake, htls, hplt, -⟩ := contracts_up hrt.1 h0c
  obtain ⟨-, -, -, -, -, -, -, -, -, -, htlsT, -⟩ := contracts_up hrt.1 h0t
  exact mleEvalPar_spec (St := max S0 24) (Sd := claimStack S0) hpm hpt hpr
    (mleEval_spec_placed hpe hpp hpl hpf hpd hpj hdk hrt hSw (Nat.le_trans hev hS))
    (fun T pool wp w0 sc htb hoff ↦ packedEq_spec_placed (X := mleDisp T pool wp cell w0 sc) hpp hpf hpd hpj
      hdk hrt hSw htb rfl hoff)
    (fun T pool wp w0 sc htb hoff ↦ fillTab_spec_placed (X := mleDisp T pool wp cell w0 sc) hpf hpd hpj
      hdk hrt hSw htb rfl hoff)
    hmal hpma hfree htls hplt htlsT h24 (Nat.le_refl _) (hrt.2.1 _ h0d hSw).1 (Nat.le_refl _) hwake
    (Nat.le_refl _) hS h160

end

#guard_axioms ProverX64V3Clmul.Mle.EvalPar.mleEval_spec_placed
#guard_axioms ProverX64V3Clmul.Mle.EvalPar.mleEvalPar_spec_placed

end ProverX64V3Clmul.Mle.EvalPar
