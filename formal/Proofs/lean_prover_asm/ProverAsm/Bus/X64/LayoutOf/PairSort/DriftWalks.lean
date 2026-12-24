module

public import ProverAsm.Bus.X64.LayoutOf.PairSort.DriftCuts
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.LayoutOf.PairSort.DriftCuts
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.SortByClosure03

/-!
# `drift::sort` for pairs: the walks

From each cut to the next. The entry's walk stops at the two divisions (`divl` at 23, `divq` at 19);
after the 64-bit one (`wD`, from the state `step_div` leaves) to `s`. Every edge check is its own
theorem, by the kernel on the walk's states.

The leaves, in order:
- `wD`: `p0` (an empty slice, `len` from 4097), `s` (`len` from 4097), `p0` (an empty slice), `s`;
- `wS`: `p0` (two pairs), `a0`, the descending start, `p0` (one pair), a run too short;
- `wA`: the scan's stop, `a0`, a run too short, `p0`, the reverse;
- `wP0`: `t`, the return;
- `wT`: `s`, `p1`;
- `wP1`: `t`, the return, the tail call of `quicksort`.
-/

namespace ProverAsm.Bus.X64.LayoutOf.PairSort.Drift

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Verifier.SortByClosure03

set_option Elab.async false

@[expose] public section

sym_walk wE := run code (jumpTable code) cuts entry.i entry.S

sym_walk wD := run code (jumpTable code) cuts 20 (afterDiv 18 19 wE.S0)

sym_walk wS := run code (jumpTable code) cuts s.i s.S

sym_walk wA := run code (jumpTable code) cuts a0.i a0.S

sym_walk wP0 := run code (jumpTable code) cuts p0.i p0.S

sym_walk wT := run code (jumpTable code) cuts t.i t.S

sym_walk wP1 := run code (jumpTable code) cuts p1.i p1.S

/-! ## The division -/

/-- The 64-bit division: `divq %rsi`. -/
theorem code19 : code[19]? = some (divDir .W64 .rsi) := by decide +kernel

/-- At the 64-bit division: RAX `2^62 - 1 + len`, RDX zero, RSI `len`. -/
theorem wE_div : wE.S0.reg .rax = some (add64 (.var 4) (.lit 4611686018427387903)) ∧
    wE.S0.reg .rdx = some (.lit 0) ∧ wE.S0.reg .rsi = some (.var 4) := by
  decide +kernel

/-- The entry does not mention the division's ghosts. -/
theorem entry_free : stFree (some 18) entry.S = true ∧ stFree (some 19) entry.S = true := by decide +kernel

/-! ## The edges' checks -/

theorem okDS : edgeOk2 σS entry s 1 wD.S3 [(0, 0, 776)] = true := by decide +kernel

theorem okSA : edgeOk2 σA s a0 2 wS.S1 [(0, 0, 776)] = true := by decide +kernel

theorem okAA : edgeOk2 σN a0 a0 2 wA.S1 [(0, 0, 776)] = true := by decide +kernel

theorem okAP : edgeOk2 σP0 a0 p0 1 wA.S3 [(0, 0, 776)] = true := by decide +kernel

theorem okPT : edgeOk2 [] p0 t 1 wP0.S0 [(0, 0, 776)] = true := by decide +kernel

theorem okTP : edgeOk2 σP1 t p1 1 wT.S1 [(0, 0, 776)] = true := by decide +kernel

/-- The return: RSP, the callee-saved registers, the frame. -/
theorem okX : exitOk 776 p1.toCut wP1.S1 (.var 16) [(0, 0, 776)] = true := by decide +kernel

end

end ProverAsm.Bus.X64.LayoutOf.PairSort.Drift
