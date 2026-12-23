module

public import ProverX64V3Clmul.Execute.SegWalk.Log2Ceil.Front.Cuts
public meta import ProverX64V3Clmul.Execute.SegWalk.Log2Ceil.Front.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.Call2
public meta import Elf.X64.Sym.Cfg.Call2
public import ProverX64V3Clmul.Execute.SegWalk.ObsKit.HeapBase

/-!
# `walk::<Segment>`'s `Log2Ceil` handler (x86-64), to the read loop: the walks from the cuts

One walk per cut (`Front.Cuts`), the terms of its tests (the hint's fields are ghosts `60` to
`64` at the entry, loads of the hint after `heap_base`), and the edges' checks (`decide +kernel`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Log2Ceil.Front

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegmentsSegment

set_option Elab.async false

sym_walk wEntry := run code jt [errB.i, head.i, ends.i] entry.i entry.S

sym_walk wAfterHB := run code jt [errB.i, reHB.i] afterHB.i afterHB.S

sym_walk wReHB := run code jt [head.i, ends.i] reHB.i reHB.S

sym_walk wErrB := run code jt [] errB.i errB.S

sym_walk wAfterErrB := run code jt [exitErrB.i] afterErrB.i afterErrB.S

@[expose] public section

/-- A hint's `u32` field, ghost `j`, as the code reads it. -/
abbrev u32 (j : Nat) : Sym := .un (.bytes 0 4) .W64 (.var j)

/-- The bits' offset from `fp`: the stack run's base or the heap pointer's cell. -/
def offS : Sym := .bin .add .W64 (.var 55) (u32 64)

/-- The bits' tag is not `heap` (`cmpl $1, 16(%rdi)`). -/
def tagC : SBool := (SBool.cmp .eq .W32 (u32 63) (.lit 1)).not

/-- The stack run's end past `MAX_CELLS` (`ja`). -/
def runC : SBool :=
  (SBool.cmp .ult .W64 (.bin .add .W64 offS (u32 61)) (.lit 268435456)).not.and
    (SBool.cmp .eq .W64 (.bin .add .W64 offS (u32 61)) (.lit 268435456)).not

/-- `nbits = 0` at the entry. -/
def zeroC : SBool := SBool.cmp .eq .W32 (.bin .and .W32 (u32 61) (u32 61)) (.lit 0)

/-- The heap pointer's cell past `MAX_CELLS` (`jae`). -/
def cellC : SBool := (SBool.cmp .ult .W64 offS (.lit 268435456)).not

/-- To the loop's head from the entry: `nbits`, the stack run's base. -/
def σS : List (Nat × Sym) := [(35, u32 61), (49, .un .trunc .W32 offS)]

/-- To the loop's head after `heap_base`: `nbits` from the hint, the heap's base. -/
def σR : List (Nat × Sym) := [(35, .load 2 8 4), (49, .un .trunc .W32 (.var 49))]

/-- `OutOfMemory`'s tag (`6`), `heap_base`'s fault's, to `errB`. -/
def σOom : List (Nat × Sym) := [(49, .lit 6)]
def σHBF : List (Nat × Sym) := [(49, .un (.bytes 0 4) .W64 (.var 27))]

/-- To the hint read again after `heap_base`: the heap's base. -/
def σBR : List (Nat × Sym) := [(49, .un (.bytes 4 4) .W64 (.var 27))]

/-- Into `heap_base`: `nbits` (ghost 35, RBX). -/
def σHB : List (Nat × Sym) := [(35, u32 61)]

/-- The run's base at `1084(%rsp)`; with `nbits` at `24(%rsp)` and the base at `48(%rsp)`. -/
def limB : List (Nat × Nat × Nat) := [(0, 1092, 1096)]
def limHd : List (Nat × Nat × Nat) := [(0, 56, 64), (0, 32, 40), (0, 1092, 1096)]

/-- `heap_base`'s fault copied to `848(%rsp)`, with the run's base. -/
def limHBE : List (Nat × Nat × Nat) := [(0, 856, 920), (0, 1092, 1096)]

/-- A call's return slot. -/
def limCall : List (Nat × Nat × Nat) := [(0, 0, 8)]

/-- The shared `ExecError::new`: its return slot, the fault at `528(%rsp)`. -/
def limErrB : List (Nat × Nat × Nat) := [(0, 0, 8), (0, 536, 624)]

end

public section

/-! ## The entry -/

theorem ok_entryErr : edgeOk2 σOom entry errB 2 wEntry.S0 [] = true ∧
    edgeOk2 σOom entry errB 2 wEntry.S3 [] = true ∧
    entry.dirty.all (covered σOom [] entry errB) = true := by decide +kernel

theorem ok_entryEnds : edgeOk2 [] entry ends 2 wEntry.S1 limB = true ∧
    (entry.dirty ++ limB).all (covered [] [] entry ends) = true := by decide +kernel

theorem ok_entryHead : edgeOk2 σS entry head 2 wEntry.S2 limHd = true ∧
    (entry.dirty ++ limHd).all (covered σS [] entry head) = true := by decide +kernel

theorem ok_entryHB : callOk2 σHB [] ObsKit.resHB entry afterHB 2 wEntry.S4 limCall
      ObsKit.climHB [] = true ∧ writesWithin wEntry.S4 limCall = true ∧
    (entry.dirty ++ limCall ++ ObsKit.climHB).all
      (covered σHB (exOf [] ObsKit.resHB) entry afterHB) = true ∧
    wEntry.S4.reg .rsp = some (.ptr 0 0) ∧ wEntry.S4.reg .rdi = some (.ptr 0 200) ∧
    wEntry.S4.reg .rsi = some (.ptr 1 0) ∧ wEntry.S4.reg .rdx = some offS := by
  decide +kernel

/-! ## After `heap_base` -/

theorem ok_BErr : edgeOk2 σHBF afterHB errB 2 wAfterHB.S0 limHBE = true ∧
    (afterHB.dirty ++ limHBE).all (covered σHBF [] afterHB errB) = true := by decide +kernel

theorem ok_BRun : edgeOk2 σOom afterHB errB 2 wAfterHB.S1 [] = true ∧
    afterHB.dirty.all (covered σOom [] afterHB errB) = true := by decide +kernel

theorem ok_BR : edgeOk2 σBR afterHB reHB 2 wAfterHB.S2 [] = true ∧
    afterHB.dirty.all (covered σBR [] afterHB reHB) = true := by decide +kernel

theorem ok_RH : edgeOk2 σR reHB head 2 wReHB.S0 limHd = true ∧
    (reHB.dirty ++ limHd).all (covered σR [] reHB head) = true := by decide +kernel

theorem ok_REnds : edgeOk2 [] reHB ends 2 wReHB.S1 limB = true ∧
    (reHB.dirty ++ limB).all (covered [] [] reHB ends) = true := by decide +kernel

/-! ## The bits' fault -/

theorem ok_errB : callOk2 [] [] errRes errB afterErrB 2 wErrB.S0 limErrB errClim [] = true ∧
    writesWithin wErrB.S0 limErrB = true ∧
    (errB.dirty ++ limErrB ++ errClim).all (covered [] (exOf [] errRes) errB afterErrB) = true ∧
    wErrB.S0.reg .rsp = some (.ptr 0 0) ∧ wErrB.S0.reg .rdi = some (.ptr 0 200) ∧
    wErrB.S0.reg .rcx = some (.ptr 0 536) ∧ wErrB.S0.reg .rsi = some (.var 56) ∧
    (∀ i < 4, findWrite 0 (536 + i) wErrB.S0.mem = some (.un .trunc .W32 (.var 49), i)) := by
  decide +kernel

theorem ok_afterErrB : edgeOk2 [] afterErrB exitErrB 2 wAfterErrB.S0 [] = true ∧
    afterErrB.dirty.all (covered [] [] afterErrB exitErrB) = true := by decide +kernel

end

end ProverX64V3Clmul.Execute.SegWalk.Log2Ceil.Front
