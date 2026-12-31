module

public import ProverAsm.Contract.Prove.ProgressUp
public import ProverAsm.Contract.Layout.TableFill
public import ProverAsm.Layout.X64.Build.Run
public import ProverAsm.Runtime.X64.BcmpDf
public import ProverAsm.Runtime.X64.Budget
import ProverAsm.Heavy

/-!
# The library's contracts of the build, with no fact on the direction flag and none at the runtime's own budget

`RuntimeContracts rt S Sw` has `rt.budget ≤ S`, and the walk's `LoneLib` is at the budget of its runtime. With
`rt.withBudget S` for `rt`, the contracts at `S` are enough. `DfKept` is used for `bcmp` alone, and `MemSpecs` has
`bcmp`'s contract with the flag.

- `loneLib_of_memSpecs`: `LoneLib` at `rt.withBudget S`, from `RuntimeContracts` and `MemSpecs rt.budget`.
- `contracts_at_budget`: `Contracts` at `rt.budget`, if `S ≤ rt.budget`.
- `buildLibs_of_contracts`: `BuildLibs` at `rt.withBudget S`, but the sort's contract and the fills' walk.
- `buildPreAt_withBudget`, `buildPost_withBudget`, `fillsSpecOn_withBudget`: the start, the result and the fills'
  contract do not read the budget.
- `ProgressSizes`: the bounds on the stacks in the progress statement. `ProgressSizes.stacks`: `BuildStacks` for
  `rt.withBudget S`, if `S + 2728 ≤ Sw`. `sizes_not_enough`: the bounds do not give that inequality.
-/

namespace ProverAsm.Contract.Prove.Progress

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.RawVec (ReserveSpecFor coreReserveSym)
open ProverAsm.Contract.Sort (IpnsortHoleSpec)
open ProverAsm.Layout.TableFill (FillsSpecOn)
open ProverAsm.Layout.X64.Build

@[expose] public section

/-- **The bounds on the stacks in the build's progress statement**, with `B` the runtime's budget. -/
structure ProgressSizes (B S Sw Sbuild Sj Sl Sb Sp Sf SdFill Ss Si S2 Sm : Nat) : Prop where
  runtime : B ≤ S
  reserve : S + 136 ≤ Sbuild
  setup : Si + 8 ≤ Sbuild
  drain : Sj + drainFrame + 8 ≤ Sbuild
  sort : Ss + 8 ≤ Sbuild
  padding : ProverAsm.Statement.Keccak.linearStack + 1408 ≤ Sbuild
  workerRuntime : B ≤ S2
  claim : S2 + 2728 ≤ Sj
  linear : ProverAsm.Statement.Keccak.linearStack ≤ S2 + 1328
  inlineClaim : Sj + 768 ≤ Sbuild
  laterCopy : Sm + 488 ≤ Sbuild
  fillClaim : B + 4312 ≤ Sj
  fillDrain : 72464 + Sj + drainFrame + 8 ≤ Sbuild
  fillLibc : S + 72464 + 8 ≤ Sbuild
  fillSetup : Si + 72464 + 8 ≤ Sbuild
  jobLow : S ≤ Sj
  jobHigh : Sj ≤ Sw
  setupLow : S ≤ Si
  blockLanes : Sb + 8 ≤ Sbuild
  lanes : Sl + 8 ≤ Sbuild
  pad : Sp + 8 ≤ Sbuild
  fill : Sf + 8 ≤ Sbuild
  fillLow : S ≤ SdFill
  fillHigh : SdFill ≤ Sw
  fillJob : B + 4312 ≤ SdFill
  fillRuntime : S + 72464 ≤ Sf
  fillInit : Si + 72464 ≤ Sf
  fillPool : 72464 + SdFill + drainFrame ≤ Sf

end

public section

/-- **The bounds hold for some stacks with `B < S` and `Sw < S + 2728`.** -/
theorem sizes_not_enough : ∃ B S Sw Sbuild Sj Sl Sb Sp Sf SdFill Ss Si S2 Sm,
    ProgressSizes B S Sw Sbuild Sj Sl Sb Sp Sf SdFill Ss Si S2 Sm ∧ B < S ∧ Sw < S + 2728 :=
  ⟨0, 50000, 50000, 200000, 50000, 0, 0, 0, 122592, 50000, 0, 50000, 40000, 0, by constructor <;> decide, by decide,
    by decide⟩

variable [Host] {rt : Runtime} {S Sw off : Nat} {tb cell : BitVec 64}

/-- **The library's functions for a claim that runs alone**, with no `DfKept`, at the runtime whose budget is the
contracts' own. -/
theorem loneLib_of_memSpecs (h : RuntimeContracts rt S Sw tb cell off) (hm : MemSpecs rt rt.budget) :
    LoneLib (rt.withBudget S) tb := by
  have hc : BcmpSpecDf S := BcmpSpecDf.up hm.cmp h.1.1.1
  have hC := h.withBudget.1
  obtain ⟨-, -, -, -, -, -, hmal, hcal, hre, hpm, hfree, -, htls, hplt, -, hcxa, -⟩ := id hC
  exact ⟨.of_contracts hC hc, hplt, htls, hcxa, hpm, hmal, hcal, hfree, hre⟩

/-- **The contracts at the runtime's own budget**, if they are given at no larger one. -/
theorem contracts_at_budget (h : RuntimeContracts rt S Sw tb cell off) (hS : S ≤ rt.budget) :
    Contracts rt rt.budget tb cell off := by
  obtain rfl := Nat.le_antisymm hS h.1.1.1
  exact h.1

section
variable {b Sbuild Sr Sb Sf Ss Sd cd T : Nat} {pool wp : BitVec 64} {sc : Scratches}

theorem buildPreAt_withBudget {cold : Option Nat} {σ : RtState} {loc : BuildLoc} {a : BuildArgs} {m : MachineData} :
    BuildPreAt cold (rt.withBudget b) S σ T pool wp cell tb sc loc a m ↔
      BuildPreAt cold rt S σ T pool wp cell tb sc loc a m := Iff.rfl

theorem buildPost_withBudget {σ : RtState} {loc : BuildLoc} {a : BuildArgs} {m m' : MachineData} :
    BuildPostRtTabs (rt.withBudget b) S σ T pool wp cell tb sc loc a m m' ↔
      BuildPostRtTabs rt S σ T pool wp cell tb sc loc a m m' := Iff.rfl

/-- **The fills' contract does not read the budget.** -/
theorem fillsSpecOn_withBudget {Stp : MachineState → Prop} (h : FillsSpecOn rt Sf cell tb off Stp) :
    FillsSpecOn (rt.withBudget b) Sf cell tb off Stp :=
  fun v kind hk σ T pool wp sc a ho hst m he ↦ h v kind hk σ T pool wp sc a ho hst m { he with
    src := fun q hq ↦ let ⟨⟨u1, u2, u3, u4⟩, hw⟩ := he.src q hq; ⟨⟨u1, u2, u3, u4⟩, hw⟩
    wsUse := fun q hq ↦ let ⟨⟨u1, u2, u3, u4⟩, hw⟩ := he.wsUse q hq; ⟨⟨u1, u2, u3, u4⟩, hw⟩ }

/-- **The build's contracts at `rt.withBudget S`**, from those of the progress statement at `rt`. The sort's contract
and the walk of the fills stay premises. -/
theorem buildLibs_of_contracts (hrc : RuntimeContracts rt S Sw tb cell off) (hm : MemSpecs rt rt.budget)
    (hal : RustAllocSpec rt S) (hres : ReserveSpecFor coreReserveSym 24 8 true rt S) (hbl : BlockLanesIntoSpec rt Sb)
    (htb : sc.tbs 0 = tb) (hoff : sc.off = off) (hSr : S ≤ Sr) (hSb : Sb ≤ Sr) (hSd : S ≤ Sd) (hSw : Sd ≤ Sw)
    (hsort : IpnsortHoleSpec rt Ss) (hfills : FillsRun AtStop (rt.withBudget S) Sbuild cd T pool wp cell tb sc) :
    BuildLibs (rt.withBudget S) Sbuild Sr Ss Sd cd T pool wp cell tb sc := by
  subst htb hoff
  obtain ⟨-, -, -, -, hmal, -, -, -, hfree, -, htls, -⟩ := contracts_up hrc.1 hSr
  exact {
    malloc := hmal
    tls := htls
    drain := hrc.withBudget.2.1 Sd hSd hSw
    lone := loneLib_of_memSpecs hrc hm
    alloc := rustAllocSpec_up hal hSr
    free := hfree
    reserve := reserveSpecFor_up (by decide) hres hSr
    sort := hsort
    blockLanes := blockLanesIntoSpec_up hbl hSb
    fills := hfills }

omit [Host] in
/-- **The stacks of the build at `rt.withBudget S`**, if a worker's stack has a claim's frames above `S`. -/
theorem ProgressSizes.stacks {Sj Sl Sp SdFill Si S2 Sm : Nat}
    (h : ProgressSizes rt.budget S Sw Sbuild Sj Sl Sb Sp Sf SdFill Ss Si S2 Sm) (hw : S + 2728 ≤ Sw) :
    ∃ Sr Sd S2', BuildStacks (rt.withBudget S) Sbuild Sr Ss Sd S2' Sm ∧ S ≤ Sr ∧ Sb ≤ Sr ∧ S ≤ Sd ∧ Sd ≤ Sw := by
  have e1 : ProverAsm.Statement.Keccak.linearStack = 40984 := rfl
  have e2 : drainFrame = 128 := rfl
  have e3 : (rt.withBudget S).budget = S := rfl
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, -⟩ := h
  exact ⟨max S Sb, max S 39656 + 2728, max S 39656, ⟨by omega, h5, h11, by omega, by omega, by omega, by omega,
    e1.le.trans (by omega)⟩, by omega, by omega, by omega, by omega⟩

end

end

#guard_axioms loneLib_of_memSpecs
#guard_axioms contracts_at_budget
#guard_axioms fillsSpecOn_withBudget
#guard_axioms buildLibs_of_contracts
#guard_axioms ProgressSizes.stacks

end ProverAsm.Contract.Prove.Progress
