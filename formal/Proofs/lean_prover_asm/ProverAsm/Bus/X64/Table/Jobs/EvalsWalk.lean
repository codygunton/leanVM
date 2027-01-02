module

public import Elf.X64.Sym.WalkCmd
public import ProverAsm.Heavy
public import ProverX64V3Clmul.Pool.GPowers.Exec
public import Bridge.ProverX64V3Clmul.Code.Bus.Closure0Closure0Closure02
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Pool.GPowers.Exec
public meta import Bridge.ProverX64V3Clmul.Code.Bus.Closure0Closure0Closure02

/-!
# The walks of the job of the tables' claims

The trampoline of `map_collect`, by directive. Region 0 is its frame: the 88 bytes from 80 below the entry's RSP, with the callee's return address at 0, the
value at 8, the six registers from 32, the entry's return address at 80.

- `wEnt` from 0 (`entS`), region 1 the environment: to the first task at 19, or to the end at 42 if there is none;
- `wGo` from 19 (`goS`), regions 1 to 4 the words that the code follows: the bounds check, to the panic at 51, else the call of `mle_eval`, back at 34;
- `wBack` from 34 (`backS`), region 1 the task's place in the output: the value stored, to the next task at 19, or the pops and `ret`.
-/

namespace ProverAsm.Bus.X64.Table.Evals

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Bus.Closure0Closure0Closure02

@[expose] public section

def entS : SState := initRo [1] [88, 8] [(.rsp, .ptr 0 80), (.rdi, .ptr 1 0)]

def goS : SState :=
  initRo [1, 2, 3, 4] [88, 16, 32, 8, 16] [(.rsp, .ptr 0 8), (.r12, .ptr 1 0)]
    (aliases := [(.load 1 8 8, 2, 0), (.load 1 0 8, 3, 0), (.bin .add .W64 (.load 2 0 8) (.reg .r13), 4, 8)])

def backS : SState := init [88, 24] [(.rsp, .ptr 0 8)] (aliases := [(.bin .add .W64 (.reg .r15) (.reg .rbp), 1, 0)])

end

set_option Elab.async false

sym_walk wEnt := run code (jumpTable code) [19, 42] 0 entS
sym_walk wGo := run code (jumpTable code) [51] 19 goS
sym_walk wBack := run code (jumpTable code) [19] 34 backS

@[expose] public section

/-- The entry's writes: the six registers. -/
def pushes : List Write :=
  [⟨0, 32, 8, .reg .rbx⟩, ⟨0, 40, 8, .reg .r12⟩, ⟨0, 48, 8, .reg .r13⟩, ⟨0, 56, 8, .reg .r14⟩, ⟨0, 64, 8, .reg .r15⟩, ⟨0, 72, 8, .reg .rbp⟩]

/-- The value's store: its three words, from the frame to the output. -/
def stores : List Write := [⟨1, 8, 8, .load 0 16 8⟩, ⟨1, 0, 8, .load 0 8 8⟩, ⟨1, 16, 8, .load 0 24 8⟩]

/-- The register pushed at the frame's offset `32 + 8 j`, `j < 6`. -/
def pushedAt : Nat → Reg64
  | 0 => .rbx | 1 => .r12 | 2 => .r13 | 3 => .r14 | 4 => .r15 | _ => .rbp

def startS : Sym := .bin .or .W64 (.bin .shl .W64 (.reg .rsi) (.lit 4)) (.lit 8)
def outS : Sym := .bin .add .W64 (.bin .mul .W64 (.reg .rsi) (.lit 8)) (.bin .mul .W64 (.bin .mul .W64 (.reg .rsi) (.lit 8)) (.lit 2))

theorem ent_out : wEnt.S1.mem = pushes ∧ wEnt.S1.reg .rsp = some (.ptr 0 8) ∧ wEnt.S1.reg .rbx = some (.reg .rsi) ∧ wEnt.S1.reg .r12 = some (.load 1 0 8) ∧
    wEnt.S1.reg .r13 = some startS ∧ wEnt.S1.reg .r14 = some (.reg .rdx) ∧ wEnt.S1.reg .rbp = some outS := by decide +kernel

theorem go_out : wGo.S1.mem = [⟨0, 0, 8, .retAddr⟩] ∧ wGo.S1.reg .rsp = some (.ptr 0 0) ∧ wGo.S1.reg .rdi = some (.ptr 0 8) ∧
    wGo.S1.reg .rsi = some (.load 4 0 8) ∧ wGo.S1.reg .rdx = some (.load 4 8 8) ∧ wGo.S1.reg .rcx = some (.load 2 16 8) ∧ wGo.S1.reg .r8 = some (.load 2 24 8) ∧
    wGo.S1.reg .rbx = some (.bin .add .W64 (.reg .rbx) (.lit 1)) ∧ wGo.S1.reg .r15 = some (.load 3 0 8) ∧ wGo.S1.reg .r12 = some (.ptr 1 0) ∧
    wGo.S1.reg .r13 = some (.reg .r13) ∧ wGo.S1.reg .r14 = some (.reg .r14) ∧ wGo.S1.reg .rbp = some (.reg .rbp) := by decide +kernel

theorem back_out : wBack.S0.mem = stores ∧ wBack.S0.reg .rsp = some (.ptr 0 8) ∧ wBack.S0.reg .rbx = some (.reg .rbx) ∧ wBack.S0.reg .r12 = some (.reg .r12) ∧
    wBack.S0.reg .r13 = some (.bin .add .W64 (.lit 16) (.reg .r13)) ∧ wBack.S0.reg .r14 = some (.reg .r14) ∧
    wBack.S0.reg .rbp = some (.bin .add .W64 (.lit 24) (.reg .rbp)) := by decide +kernel

theorem ret_out : wBack.S1.mem = stores ∧ wBack.S1.reg .rsp = some (.ptr 0 88) ∧ ∀ j < 6, wBack.S1.reg (pushedAt j) = some (.load 0 (32 + 8 * j) 8) := by decide +kernel

theorem pushes_find : ∀ j < 6, ∀ t < 8, findWrite 0 (32 + 8 * j + t) pushes = some (.reg (pushedAt j), t) := by decide

theorem pushes_in : ∀ w ∈ pushes, w.r = 0 ∧ 32 ≤ w.off ∧ w.off + w.n ≤ 80 := by decide

theorem stores_find : ∀ t < 8, findWrite 1 (0 + t) stores = some (.load 0 8 8, t) ∧ findWrite 1 (8 + t) stores = some (.load 0 16 8, t) ∧
    findWrite 1 (16 + t) stores = some (.load 0 24 8, t) := by decide

theorem stores_in : ∀ w ∈ stores, w.r = 1 ∧ w.off + w.n ≤ 24 := by decide

end

end ProverAsm.Bus.X64.Table.Evals
