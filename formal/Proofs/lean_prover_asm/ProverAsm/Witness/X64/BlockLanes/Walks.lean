module

public import ProverAsm.Witness.X64.BlockLanes.Cuts
public import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.Call2
public meta import ProverAsm.Witness.X64.BlockLanes.Cuts
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.WitnessBlockLanesInto

/-!
# `block_lanes_into`'s body: the walks between its cuts

Each walk from a cut (`ProverAsm.Witness.X64.BlockLanes.Cuts`) to the next cuts, calls and stops,
checked by the kernel. The two divisions (`24 / depth` at directive `19`, a round by `depth` at
`605`) are not the executor's: the walks stop before them, and go on from the state `step_div`
leaves (`afterDiv`), the quotient and remainder ghosts. The 64-bit division at `597` is not reached
(the round and `depth` fit in 32 bits).
-/

namespace ProverAsm.Witness.X64.BlockLanes.Into

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.KeccakGkr.WitnessBlockLanesInto

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

@[expose] public section

/-- The state after a division: RAX and RDX the ghosts `i` and `j`, the flags unknown. -/
def afterDiv (i j : Nat) (S : SState) : SState :=
  ((S.setReg .rax (some (.var i))).setReg .rdx (some (.var j))).setFlags unknownFlags

/-- The frame's region, whole: what the walks from `c10` on write. -/
def L6 : List (Nat × Nat × Nat) := [(6, 0, 1256)]

sym_walk vEntry := run code jt cuts entry.i entry.S
sym_walk v10 := run code jt cuts c10.i c10.S
sym_walk vD19 := run code jt cuts 20 (afterDiv 25 26 c19.S)
sym_walk v36 := run code jt cuts c36.i c36.S
sym_walk v39 := run code jt cuts c39.i c39.S
sym_walk v49 := run code jt cuts c49.i c49.S
sym_walk v56 := run code jt cuts c56.i c56.S
sym_walk v372 := run code jt cuts c372.i c372.S
sym_walk v429 := run code jt cuts c429.i c429.S
sym_walk v590 := run code jt cuts c590.i c590.S
sym_walk vD605 := run code jt cuts 606 (afterDiv 40 41 v590.S0)
sym_walk v617 := run code jt cuts c617.i c617.S
sym_walk v452 := run code jt cuts c452.i c452.S
sym_walk v618 := run code jt cuts c618.i c618.S
sym_walk v624 := run code jt cuts c624.i c624.S
sym_walk v626 := run code jt cuts c626.i c626.S

/-! ## The checks on the walks' leaves

The walks' states are definitions of this module, which a kernel check elsewhere cannot unfold; the
checks of the leaves' edges, calls and writes are here. -/

theorem chk_entry : writesWithin vEntry.S0 [(0, 0, 48)] = true ∧
    edgeOk2 σ10 entry c10 6 vEntry.S0 [(0, 0, 48)] = true := by decide +kernel

theorem chk_10 : writesWithin v10.S2 L6 = true ∧ edgeOk2 [] c10 c19 7 v10.S2 L6 = true := by
  decide +kernel

theorem chk_19 : writesWithin vD19.S0 L6 = true ∧ vD19.S0.reg .rsp = some (.ptr 6 0) ∧
    vD19.S0.reg .rdi = some (.bin .mul .W64 (.un .trunc .W32 (.var 25)) (.lit 102400)) ∧
    callOk2 σ36 [(.rax, 22)] [] c19 c36 7 vD19.S0 L6 [] [] = true := by decide +kernel

theorem chk_36 : v36.S0.reg .rsp = some (.ptr 6 8) ∧ writesWithin v36.S1 L6 = true ∧
    edgeOk2 [] c36 c39 7 v36.S1 L6 = true := by decide +kernel

theorem chk_39 : writesWithin v39.S0 L6 = true ∧ v39.S0.reg .rsp = some (.ptr 6 0) ∧
    v39.S0.reg .rdi = some (.lit 102400) ∧ v39.S0.reg .rsi = some (.lit 1) ∧
    callOk2 [] [(.rax, 23)] [] c39 c49 7 v39.S0 L6 [] [] = true := by decide +kernel

theorem chk_49 : v49.S0.reg .rsp = some (.ptr 6 8) ∧ writesWithin v49.S1 L6 = true ∧
    v49.S1.reg .rsp = some (.ptr 6 0) ∧ v49.S1.reg .rdi = some (.lit 102400) ∧
    v49.S1.reg .rsi = some (.lit 1) ∧
    callOk2 [] [(.rax, 24)] [] c49 c56 7 v49.S1 L6 [] [] = true := by decide +kernel

theorem chk_56 : v56.S0.reg .rsp = some (.ptr 6 8) ∧ writesWithin v56.S1 L6 = true ∧
    edgeOk2 σ62 c56 c62 7 v56.S1 L6 = true := by decide +kernel

theorem chk_372 : writesWithin v372.S0 L6 = true ∧ v372.S0.reg .rsp = some (.ptr 6 0) ∧
    v372.S0.reg .rdi = some (.var 22) ∧ v372.S0.reg .rsi = some (.var 27) ∧
    v372.S0.reg .rdx = some (.lit 0) ∧ v372.S0.reg .rcx = some (.var 23) ∧
    callOk2 [] [] [] c372 c429 7 v372.S0 L6 [] [] = true := by decide +kernel

theorem chk_429 : writesWithin v429.S0 L6 = true ∧ edgeOk2 [] c429 c618 7 v429.S0 L6 = true ∧
    writesWithin v429.S1 L6 = true ∧ edgeOk2 σ460 c429 c460 7 v429.S1 L6 = true := by
  decide +kernel

theorem chk_590 : v590.S0.reg .rax = some (.un .trunc .W32 (.var 39)) ∧
    v590.S0.reg .rbx = some (.var 4) ∧ v590.S0.reg .rdx = some (.lit 0) ∧
    writesWithin v590.S0 [] = true := by decide +kernel

theorem chk_605 : writesWithin vD605.S0 L6 = true ∧ edgeOk2 [] c590 c452 7 vD605.S0 L6 = true ∧
    writesWithin vD605.S1 L6 = true ∧ edgeOk2 [] c590 c452 7 vD605.S1 L6 = true ∧
    writesWithin vD605.S2 L6 = true ∧ vD605.S2.reg .rsp = some (.ptr 6 0) ∧
    vD605.S2.reg .rdi = some (.var 22) ∧ vD605.S2.reg .rsi = some (.var 27) ∧
    vD605.S2.reg .rdx = some (.var 40) ∧ vD605.S2.reg .rcx = some (.var 23) ∧
    callOk2 [] [] [] c590 c617 7 vD605.S2 L6 [] [] = true := by decide +kernel

theorem chk_617 : writesWithin v617.S0 L6 = true ∧ edgeOk2 [] c617 c452 7 v617.S0 L6 = true := by
  decide +kernel

theorem chk_452 : writesWithin v452.S0 L6 = true ∧ edgeOk2 [] c452 c618 7 v452.S0 L6 = true ∧
    edgeOk2 σNext c452 c460 7 v452.S0 L6 = true := by
  decide +kernel

theorem chk_618 : writesWithin v618.S0 L6 = true ∧ v618.S0.reg .rsp = some (.ptr 6 0) ∧
    v618.S0.reg .rdi = some (.var 24) ∧ callOk2 [] [] [] c618 c624 7 v618.S0 L6 [] [] = true := by
  decide +kernel

theorem chk_624 : writesWithin v624.S0 L6 = true ∧ v624.S0.reg .rsp = some (.ptr 6 0) ∧
    v624.S0.reg .rdi = some (.var 23) ∧ callOk2 [] [] [] c624 c626 7 v624.S0 L6 [] [] = true := by
  decide +kernel

theorem chk_626 : exitOk 48 c626.toCut v626.S0 (.var 16) [(1, 0, 24)] = true ∧
    writesWithin v626.S0 [(1, 0, 24)] = true := by decide +kernel

/-- The result's words the epilogue writes: the capacity and the length (ghost `27`), the pointer
(ghost `22`). -/
theorem chk_626w : (∀ i < 8, findWrite 1 (0 + i) v626.S0.mem = some (.var 27, i)) ∧
    (∀ i < 8, findWrite 1 (8 + i) v626.S0.mem = some (.var 22, i)) ∧
    (∀ i < 8, findWrite 1 (16 + i) v626.S0.mem = some (.var 27, i)) := by decide +kernel

end

end ProverAsm.Witness.X64.BlockLanes.Into
