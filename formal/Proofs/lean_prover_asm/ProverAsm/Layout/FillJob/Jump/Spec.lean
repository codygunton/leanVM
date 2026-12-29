module

public import ProverAsm.Layout.FillJob.Jump.StartSteps
public import ProverAsm.Layout.FillJob.Jump.RowStepsL4
public import ProverAsm.Layout.FillJob.Jump.RowEnd

/-!
# `JUMP`'s block closure's contract

`jumpBlockIn_of`: the piece meets its contract (`Contract.Layout.FillJobJump.JumpBlockIn`) given each cut's step
(`StepOk`) at every placement and block: from `node n` with its facts, the machine reaches the piece's end with
`FillBlockPost`, a stop entry, or another cut of smaller measure. The piece's start is at `c0` (`c0_at`), the end `cE`
gives `FillBlockPost` at once (`e_done`). `jumpBlockIn`: the contract, its callees placed.
-/

namespace ProverAsm.Layout.FillJob.Jump

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Layout.FillJob.Block
open ProverAsm.Contract.Layout.FillJobJump (code)

@[expose] public section

section
variable [Host]

/-- **At the end, `FillBlockPost`**. -/
theorem e_done {k : Nat} {J : Job} (hJ : Start J) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k J.m0 8 J.Out H0 cE (EAt J) g st) : Q k J st := by
  obtain ⟨⟨⟨hmem, hkeep⟩, hdf, hkg⟩, hbuf⟩ := hA.p
  refine .inl ⟨hA.pc, post_of hJ.pre hJ.s8 hmem hA.kept ?_ hdf ((bufIs_iff hJ).mp hbuf) hkeep fun r hr => ?_⟩
  · rw [show rspOf st.data = _ from hA.m.regs .rsp (.ptr 0 8) rfl]
    show (cE.envAt k g st.data).base 0 + BitVec.ofInt 64 8 = _
    rw [Env.base_eq (frame_region rowCut_cE hA st.data)]
    exact BitVec.sub_add_cancel _ _
  · obtain rfl := List.mem_singleton.mp hr
    exact (hA.m.regs .rbx (.var 103) rfl).trans (hkg 103 (by decide))

/-- The table's places without a cut. -/
theorem none_step {k : Nat} {J : Job} {n : Nat} (h : fact J n = fun _ _ => False) : StepOk k J n := fun g st hA =>
  absurd hA.p (by rw [h]; exact id)

/-- **`JUMP`'s block closure meets its contract**, given each cut's step below the end (`node 57`). -/
theorem jumpBlockIn_of {rt : Runtime} {S : Nat} (hS8 : 8 ≤ S)
    (hsteps : ∀ k, Placed code k → ∀ J : Job, J.rt = rt → J.S = S → Start J → ∀ n < 57, StepOk k J n) :
    ProverAsm.Contract.Layout.FillJobJump.JumpBlockIn rt S := by
  intro k hp y a tb t m0 Stp hst hpre
  let J : Job := ⟨rt, S, y, a, tb, t, m0, Stp⟩
  have hJ : Start J := ⟨hpre, hS8, hst⟩
  have hA := c0_at hpre hS8 (k := k) (H := H0) (P := C0At J) ⟨rfl, rfl⟩
  refine Cfg.spec2R (tr := J.tr shape) node (fun _ => H0) (fact J) (μ J) (Q := Q k J) (fun n g st hA => ?_) (j := 0) hA
  by_cases hn : n < 57
  · exact hsteps k hp J rfl rfl hJ n hn g st hA
  · have h0 : ¬ n = 0 := by omega
    have h1 : ¬ n = 1 := by omega
    have h8 : ¬ n < 8 := by omega
    have h53 : ¬ n < 53 := by omega
    have h53' : ¬ n = 53 := by omega
    have h54 : ¬ n = 54 := by omega
    have h55 : ¬ n = 55 := by omega
    have h56 : ¬ n = 56 := by omega
    have hE : node n = cE := by simp only [node, h0, h1, h8, h53, h53', h54, h55, h56, ↓reduceIte]
    have hF : fact J n = EAt J := by simp only [fact, h0, h1, h8, h53, h53', h54, h55, h56, ↓reduceIte]
    rw [hE, hF] at hA
    exact .done _ (.inl (e_done hJ hA))

/-- **`JUMP`'s block closure meets its contract**, `clmul`, `F64::inv` and `frobenius` placed, with `invStack` and 8
bytes of stack below the piece's frame. -/
theorem jumpBlockIn {rt : Runtime} {S kc ki kf : Nat} (hc : Placed ProverX64V3Clmul.Verifier.FieldClmul.code kc)
    (hi : Placed ProverX64V3Clmul.Field.F64Inv.code ki) (hf : Placed ProverX64V3Clmul.Field.Gf264Frobenius.code kf)
    (hS : ProverX64V3Clmul.Field.Inv.invStack + 8 ≤ S) :
    ProverAsm.Contract.Layout.FillJobJump.JumpBlockIn rt S := by
  have hS' : 56 ≤ S := by have : 48 ≤ ProverX64V3Clmul.Field.Inv.invStack := by decide
                          omega
  refine jumpBlockIn_of (by omega) fun k hp J _ hJS hJ n hn => ?_
  have hcl : J.Clmul shape 48 := ProverAsm.Bus.X64.LayoutTables.Clmul.clmul_specR (J.lift shape) hc le_rfl
  have hSc : 48 + 8 ≤ J.S := by omega
  have hinv : Inv J ProverX64V3Clmul.Field.Inv.invStack :=
    ProverAsm.Contract.Layout.F64Inv.inv_tables_specR (J.lift shape) hi hf
  have hSi : ProverX64V3Clmul.Field.Inv.invStack + 8 ≤ J.S := by omega
  have hiS := le_refl ProverX64V3Clmul.Field.Inv.invStack
  interval_cases n
  · exact c0_step hp hJ
  · exact step_cR hp hJ
  · exact step_cC0 hp hJ
  · exact step_cC1 hp hJ
  · exact step_cC2 hp hJ
  · exact step_cC3 hp hJ
  · exact step_cC4 hp hJ
  · exact step_cC5 hp hJ
  · exact step_cG0 hp hJ
  · exact step_cZ0 hp hJ
  · exact step_cT0 hp hJ hcl hSc
  · exact step_cM0 hp hJ
  · exact none_step rfl
  · exact step_cG1 hp hJ
  · exact step_cZ1 hp hJ
  · exact step_cT1 hp hJ hcl hSc
  · exact step_cM1 hp hJ
  · exact none_step rfl
  · exact step_cG2 hp hJ
  · exact step_cZ2 hp hJ
  · exact step_cT2 hp hJ hcl hSc
  · exact step_cM2 hp hJ
  · exact none_step rfl
  · exact step_cG3 hp hJ
  · exact step_cZ3 hp hJ
  · exact step_cT3 hp hJ hcl hSc
  · exact step_cM3 hp hJ
  · exact none_step rfl
  · exact step_cG4 hp hJ
  · exact step_cZ4 hp hJ
  · exact step_cT4 hp hJ hcl hSc
  · exact step_cM4 hp hJ
  · exact none_step rfl
  · exact step_cG5 hp hJ
  · exact step_cZ5 hp hJ
  · exact step_cT5 hp hJ hcl hSc
  · exact step_cM5 hp hJ
  · exact none_step rfl
  · exact step_cG6 hp hJ
  · exact step_cZ6 hp hJ
  · exact step_cT6 hp hJ hcl hSc
  · exact step_cM6 hp hJ
  · exact none_step rfl
  · exact step_cG7 hp hJ
  · exact step_cZ7 hp hJ
  · exact step_cT7 hp hJ hcl hSc
  · exact step_cM7 hp hJ
  · exact none_step rfl
  · exact step_cG8 hp hJ hinv hSi hiS
  · exact step_cZ8 hp hJ hinv hSi hiS
  · exact step_cT8 hp hJ hcl hSc
  · exact step_cM8 hp hJ hinv hSi hiS
  · exact none_step rfl
  · exact cV_step hp hJ
  · exact cB_step hp hJ
  · exact cW_step
  · exact step_cO hp hJ

#guard_axioms jumpBlockIn

end

end

end ProverAsm.Layout.FillJob.Jump
