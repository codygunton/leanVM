module

public import ProverX64V3Clmul.Runtime.FreshRefusal
public import ProverX64V3Clmul.Shim.ProgramNew.Entry.Step

/-!
# The first allocation of `Program::new`: what is to be proved of its failure (x86-64)

`Program::new` first asks `calloc` for `128 n` bytes, `n` the number of instructions. On null it goes to `.LBB188_8` (92), sets EDI to `8`, jumps to `.LBB188_2` (21) and calls `raw_vec::handle_error`.

- `callocWay`: these directives, from `calloc`'s return (34) to the call. `callocWay_plain`: each is a label, a test, a register's `mov` or a jump, but the last, the call; so the way has no `ret` and no
  other call.
- `FirstAllocCause`: the statement for a call of `Program::new` inside a run from any `s0`. `Entry/Refused.lean` proves it.

**Limits.** It does not say that `start`, or any run, comes to this call: `Runs s0` is a premise. It says nothing of another stop of `Program::new` or of `start`, and nothing of a returned status (4,
`ALLOC_FAILED`). Those of `FreshRefusal` hold here too: between `calloc`'s call and its return the code is the library's.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Entry

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverX64V3Clmul.DispKit
open ProverX64V3Clmul.Runtime (FreshRefusal)
open ProverX64V3Clmul.Isa.ProgramNew

@[expose] public section

/-- **The directives from `calloc`'s return to the call of the handler**, where `calloc` returned null. -/
def callocWay : List Nat := [34, 35, 92, 93, 94, 21, 22, 23]

/-- A label, or an instruction that only tests, moves to a register or jumps to a label. -/
def Plain : Directive → Bool
  | .label _ => true
  | .instr (.regular _ _ (.test _ _)) => true
  | .instr (.regular _ _ (.mov (.reg _) _)) => true
  | .instr (.regular _ _ (.jcc _ _)) => true
  | .instr (.regular _ _ (.jmp (.rel _))) => true
  | _ => false

/-- The address of a directive of `callocWay`, the code placed at `k`. -/
def OnCallocWay [Host] (k : Nat) (a : Int64) : Prop := ∃ d ∈ callocWay, a = Host.addrOf (k + d)

/-- **`Program::new`'s first allocation.** For a call in a run from `s0`: each run from the entry comes to a stop of the handler that comes from the refusal of this `calloc`, or past the allocation:
to the first instruction's arm, or to `err` with no instruction. -/
def FirstAllocCause [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ (s0 : MachineState) (r : Run), r.Ok rt S → Runs Host.exe s0 ⟨r.m0, Host.addrOf r.k⟩ →
    Eventually (step1 Host.exe) (fun st ↦ FreshRefusal rt (OnCallocWay r.k) s0 st ∨ (∃ j, r.In S (arm j) (PArm rt r 0 j) st) ∨ r.In S err (PErr rt r) st)
      ⟨r.m0, Host.addrOf r.k⟩

end

public section

/-- **The way has no `ret` and no call but the one at its end.** -/
theorem callocWay_plain : ∀ d ∈ callocWay, d = 23 ∨ (ProverX64V3Clmul.Isa.ProgramNew.code[d]?).any Plain = true := by decide +kernel

/-- The way begins where `calloc` returns to. -/
theorem callocWay_start : ent2.i = 34 := by decide +kernel

end

#guard_axioms callocWay_plain

end ProverX64V3Clmul.Shim.ProgramNew.Entry
