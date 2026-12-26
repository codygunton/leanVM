module

public import ProverX64V3Clmul.Execute.WalkMem.E5.Pre.States
public import ProverX64V3Clmul.Execute.WalkMem.Jt
public import ProverX64V3Clmul.Execute.WalkMem.ErrExit
public meta import ProverX64V3Clmul.Execute.WalkMem.E5.Pre.States
public meta import ProverX64V3Clmul.Execute.WalkMem.Jt
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `walk::<Mem>`'s `KECCAK` handler after its inlined `keccak_f` (x86-64): the base's walks

From the rounds' end (4718):

- `wBase`: the output's base `out + fp` (`2080(%rsp)` plus `48(%rsp)`) against `MAX_CELLS`: in
  range, on to `.LBB484_860` (5750) with RCX the base; past it, `.LBB484_858` (5738);
- `wBE`: `ExecError::new(464(%rsp), program, pc, &OutOfMemory)` (the fault at `1024(%rsp)`), back
  at 5746; `wBEr` the error's copy and the exit (7658).
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E5.Out

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.WalkMem.E5.Pre (sNone)
open ProverX64V3Clmul.Execute.SegWalk (execErrorNewLabel)

@[expose] public section

/-- The output's base: `out` (`2080(%rsp)`) plus `fp` (`48(%rsp)`). -/
def baseS : Sym := .bin .add .W64 (.load 0 2088 8) (.load 0 56 8)

/-- The base is at or past `MAX_CELLS` (`cmpq $268435456; jae`). -/
def baseOut : SBool := (SBool.cmp .ult .W64 baseS (.lit 268435456)).not

end

set_option Elab.async false

sym_walk wBase := run code jt [5738, 5750] 4718 sNone
sym_walk wBE := run code jt [] 5738 sNone
sym_walk wBEr := run code jt [7658, 5750] 5746 sNone

/-- **The base's walk** (`wBase`): in range to 5750, past `MAX_CELLS` to 5738. -/
public theorem base_eq : run code jt [5738, 5750] 4718 sNone =
    some [⟨[(baseOut, true)], wBase.S0, .at 5738⟩, ⟨[(baseOut, false)], wBase.S1, .at 5750⟩] :=
  wBase

/-- **The base's leaves**: nothing written, RSP `R`; in range, RCX the base. -/
public theorem base_leaves : (writesWithin wBase.S0 [] = true ∧
      wBase.S0.reg .rsp = some (.ptr 0 8)) ∧
    (writesWithin wBase.S1 [] = true ∧ wBase.S1.reg .rsp = some (.ptr 0 8) ∧
      wBase.S1.reg .rcx = some baseS) := by
  decide +kernel

/-- `wBE`, its call by name. -/
public theorem bE_eq :
    run code jt [] 5738 sNone = some [⟨[], wBE.S0, .call execErrorNewLabel 5746⟩] := wBE

/-- **The error's call** as `WalkMem.oom_exitAt` takes it: `ExecError::new` into `464(%rsp)` with
the fault at `1024(%rsp)`; RSI the program (`72(%rsp)`). -/
public theorem bE_leaf : (∀ t < 4, findWrite 0 (1024 + 8 + t) wBE.S0.mem = some (.lit 6, t)) ∧
    wBE.S0.reg .rdi = some (.ptr 0 ((464 + 8 : Nat) : Int)) ∧
    wBE.S0.reg .rcx = some (.ptr 0 ((1024 + 8 : Nat) : Int)) ∧
    wBE.S0.reg .rsi = some (.load 0 80 8) ∧ wBE.S0.reg .rsp = some (.ptr 0 0) ∧
    writesWithin wBE.S0 [(0, 0, 8), (0, 1024 + 8, 1024 + 12)] = true ∧
    frameFree true [] [(0, 0, 8), (0, 1024 + 8, 1024 + 12)] = true := by
  decide +kernel

/-- The error's call has the pc in EDX. -/
public theorem bE_dx : dxOk wBE.S0 = true := by decide +kernel

/-- **The error's return** (`exitLeafOk`: the result's copy and the error exit, or on). -/
public theorem bEr_ok : ∃ lv, run code jt [7658, 5750] 5746 (handlerS [] [] [] []) = some lv ∧
    lv.all (exitLeafOk 464 []) = true :=
  ⟨_, wBEr, by decide +kernel⟩

end ProverX64V3Clmul.Execute.WalkMem.E5.Out
