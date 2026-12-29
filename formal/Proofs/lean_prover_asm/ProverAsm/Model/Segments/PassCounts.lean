module

public import ProverAsm.Model.Segments.E3Facts
public import ProverAsm.Model.Segments.E3Links
public import ProverAsm.Model.Segments.Sim.Store
public import ProverAsm.Model.Segments.SegEmits
public import ProverAsm.Model.Trace.Counts
public import ProverAsm.Model.Execute.EmitCount
public import ProverAsm.Model.Execute.EmitKeccak

/-!
# A step's bytecode counts, over any machine

A hint keeps the run's bytecode counts and its pc (`runHintS_bc`), and an instruction keeps the counts and emits at the run's pc
(`runOpE_bc`). `Segments/RowsPc.lean` takes a row's pc from this.
-/

namespace ProverAsm.Model.Execute

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover
open Machine

@[expose] public section

variable {M : Type}

/-! ## The bytecode counts -/

section Bytecode

variable [Machine M]

local syntax "res_step" : tactic

set_option hygiene false in
local macro_rules | `(tactic| res_step) => `(tactic| first
  | dsimp only
  | split
  | with_reducible exact ResS.pure ⟨rfl, rfl⟩
  | with_reducible exact ResS.pure ⟨rfl, trivial⟩
  | with_reducible exact ResS.throw _
  | with_reducible refine ResS.bind (ResS.triv _) fun _ _ ↦ ?_)

theorem allocateS_bc (r : Run) (ptr size : Nat) :
    ResS (fun r' ↦ r'.bytecodeCount = r.bytecodeCount ∧ r'.pc = r.pc)
      (allocateS r ptr size : MachineM M Run) := by
  unfold allocateS; repeat' res_step

theorem runHintS_bc (r : Run) (h : RHint) (sid : Nat) :
    ResS (fun r' ↦ r'.bytecodeCount = r.bytecodeCount ∧ r'.pc = r.pc)
      (runHintS r h sid : MachineM M Run) := by
  unfold runHintS
  cases h <;> repeat' (first | with_reducible exact allocateS_bc _ _ _ | res_step)

local syntax "bc_step" : tactic

set_option hygiene false in
local macro_rules | `(tactic| bc_step) => `(tactic| first
  | dsimp only
  | split
  | with_reducible exact ResS.pure ⟨rfl, rfl⟩
  | with_reducible exact ResS.pure ⟨rfl, trivial⟩
  | with_reducible exact ResS.throw _
  | with_reducible refine ResS.bind (ResS.triv _) fun _ _ ↦ ?_)

theorem runArithS_bc (isXor : Bool) (r : Run) (a b c : Nat) :
    ResS (fun r' ↦ r'.bytecodeCount = r.bytecodeCount ∧ True)
      (runArithS isXor r a b c : MachineM M Run) := by
  unfold runArithS; repeat' bc_step

/-- An instruction keeps the bytecode counts, its emit's pc the run's. -/
theorem runOpE_bc (plan : Plan) (prog : LeanIsaProgram) (ks : Array KeccakState) (r : Run) (op : Op) :
    ResS (fun y ↦ y.1.1.bytecodeCount = r.bytecodeCount ∧ y.2.pc = UInt32.ofNat r.pc)
      (runOpE plan prog ks r op : MachineM M ((Run × Array KeccakState) × Trace.Emit)) := by
  unfold runOpE
  cases op <;> dsimp only
  case xor => exact ResS.bind (runArithS_bc _ _ _ _ _) fun _ h ↦ ResS.pure ⟨h.1, rfl⟩
  case mul => exact ResS.bind (runArithS_bc _ _ _ _ _) fun _ h ↦ ResS.pure ⟨h.1, rfl⟩
  all_goals repeat' bc_step

end Bytecode

end

end ProverAsm.Model.Execute
