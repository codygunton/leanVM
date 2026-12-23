module

public import ProverX64V3Clmul.Execute.SegWalk.BitDecompose.Body.Cuts
public meta import ProverX64V3Clmul.Execute.SegWalk.BitDecompose.Body.Cuts
public import ProverX64V3Clmul.Execute.SegWalk.BitDecompose.Cuts
public meta import ProverX64V3Clmul.Execute.SegWalk.BitDecompose.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.Call2
public meta import Elf.X64.Sym.Cfg.Call2

/-!
# `walk::<Segment>`'s `BitDecompose` handler (x86-64), the loop: the walks from the cuts

One walk per cut (`Body.Cuts`); the edges' checks are here (`decide +kernel`):

- `wH` (`head`): the bit's lane, to `lane` (`S1`), or `j = 192`'s panic (`S0`);
- `wLn` (`lane`): the bit, the cell `t = bb + j`, `ensure`'s store, to `ens`;
- `wN` (`ens`): the own test, then the page table's bound: `over`'s call, the bounds panic, the
  page's slot; R14 the not-own flag;
- `wP` (`pgSlot`), `wC` (`cell`), `wT` (`stored`), `wR` (`gret`), `wG` (`grow`), `wV` (`evSlot`),
  `wL` (`linked`), `wS` (`afterSpread`): as `Arith/Put/Walks.lean`'s;
- `wX` (`exit`): `j + 1`, to the head or, at `nbits`, the hint loop's next hint (250).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.BitDecompose.Body

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegmentsSegment
open ProverX64V3Clmul.Execute.SegWalk.BitDecompose (jt)

set_option Elab.async false

sym_walk wH := run code jt [lane.i, 10600] head.i head.S

sym_walk wLn := run code jt [ens.i] lane.i lane.S

sym_walk wN := run code jt [pgSlot.i, 9665] ens.i ens.S

sym_walk wP := run code jt [cell.i] pgSlot.i pgSlot.S

sym_walk wC := run code jt [stored.i, exit.i] cell.i cell.S

sym_walk wT := run code jt [grow.i, linked.i] stored.i stored.S

sym_walk wR := run code jt [grow.i] gret.i gret.S

sym_walk wG := run code jt [evSlot.i] grow.i grow.S

sym_walk wV := run code jt [linked.i] evSlot.i evSlot.S

sym_walk wL := run code jt [exit.i] linked.i linked.S

sym_walk wS := run code jt [exit.i] afterSpread.i afterSpread.S

sym_walk wX := run code jt [head.i, 250] exit.i exit.S

@[expose] public section

/-- A leaf's register, `0` if unknown. -/
def rg (S : SState) (r : Reg64) : Sym := (S.reg r).getD (.lit 0)

/-- To the bit's load: its lane. -/
def σH (S : SState) : List (Nat × Sym) := [(56, rg S .rdi)]

/-- To `ens`: the bit (and the value's zero lanes), the cell, `ensure`'s `used`. -/
def σE (S : SState) : List (Nat × Sym) :=
  [(30, rg S .rbp), (31, .lit 0), (32, .lit 0), (33, rg S .rbx),
    (47, (findWrite 1 248 S.mem).elim (.lit 0) (·.1))]

/-- To the page's slot: its address, the not-own flag, the cell's offset, the page's index. -/
def σN (S : SState) : List (Nat × Sym) :=
  [(21, mkAdd64 (.var 45) (mkBin .mul .W64 (rg S .rcx) (.lit 8))), (34, rg S .r14),
    (36, rg S .rax), (37, rg S .rcx)]

/-- Through `over`: the not-own flag. -/
def σO (S : SState) : List (Nat × Sym) := [(34, rg S .r14)]

/-- To the cell: its address. -/
def σP (S : SState) : List (Nat × Sym) := [(22, rg S .rax)]

/-- To the stored cell: its old state. -/
def σT (S : SState) : List (Nat × Sym) := [(48, rg S .r12)]

/-- To `grow` or `gret`: the events' length. -/
def σG (S : SState) : List (Nat × Sym) := [(38, rg S .r14)]

/-- To the event's slot: its address, the events' pointer. -/
def σV (S : SState) : List (Nat × Sym) := [(23, mkAdd64 (rg S .rax) (rg S .rcx)), (39, rg S .rax)]

/-- The head's write: the value's copy. -/
def limH : List (Nat × Nat × Nat) := [(0, 200, 224)]

/-- `lane`'s writes: the value at `528(%rsp)`, `used`. -/
def limE : List (Nat × Nat × Nat) := [(0, 536, 560), (1, 248, 256)]

/-- A call's return slot; the callee's ranges, the segment. -/
def limCall : List (Nat × Nat × Nat) := [(0, 0, 8)]
def climSeg : List (Nat × Nat × Nat) := [(1, 0, 272)]

/-- `over`'s result: RAX the cell (ghost 22). -/
def resOver : List (Reg64 × Nat) := [(.rax, 22)]

/-- The flag `abandoned`. -/
def limAb : List (Nat × Nat × Nat) := [(1, 264, 265)]

/-- The event's push: the length, the slot. -/
def limEv : List (Nat × Nat × Nat) := [(1, 16, 24), (2, 0, 32)]

end

public section

theorem ok_HL : edgeOk2 (σH wH.S0) head lane 2 wH.S0 limH = true ∧
    (head.dirty ++ limH).all (covered (σH wH.S0) [] head lane) = true := by decide +kernel

theorem ok_LE : edgeOk2 (σE wLn.S0) lane ens 2 wLn.S0 limE = true ∧
    (lane.dirty ++ limE).all (covered (σE wLn.S0) [] lane ens) = true := by decide +kernel

theorem ok_NP2 : edgeOk2 (σN wN.S2) ens pgSlot 2 wN.S2 [] = true ∧
    ens.dirty.all (covered (σN wN.S2) [] ens pgSlot) = true := by decide +kernel
theorem ok_NP4 : edgeOk2 (σN wN.S4) ens pgSlot 2 wN.S4 [] = true ∧
    ens.dirty.all (covered (σN wN.S4) [] ens pgSlot) = true := by decide +kernel

theorem ok_NO : callOk2 (σO wN.S0) resOver [] ens cell 2 wN.S0 limCall climSeg [] = true ∧
    writesWithin wN.S0 limCall = true ∧
    (ens.dirty ++ limCall ++ climSeg).all (covered (σO wN.S0) (exOf resOver []) ens cell) = true ∧
    wN.S0.reg .rsp = some (.ptr 0 0) ∧ wN.S0.reg .rdi = some (.ptr 1 0) ∧
    wN.S0.reg .rsi = some (.un .trunc .W32 (.var 33)) := by decide +kernel

theorem ok_Npanic : wN.S1.reg .rsp = some (.ptr 0 8) ∧ wN.S3.reg .rsp = some (.ptr 0 8) := by
  decide +kernel

theorem ok_PC : edgeOk2 (σP wP.S0) pgSlot cell 2 wP.S0 [] = true ∧
    pgSlot.dirty.all (covered (σP wP.S0) [] pgSlot cell) = true := by decide +kernel

theorem ok_CT : edgeOk2 (σT wC.S0) cell stored 2 wC.S0 cellDirty = true ∧
    dirtyRs.all (covered (σT wC.S0) [] cell stored) = true := by decide +kernel
theorem ok_CX1 : edgeOk2 [] cell exit 2 wC.S1 limAb = true ∧
    (dirtyRs ++ limAb).all (covered [] [] cell exit) = true := by decide +kernel
theorem ok_CX2 : edgeOk2 [] cell exit 2 wC.S2 limAb = true := by decide +kernel
theorem ok_CX3 : edgeOk2 [] cell exit 2 wC.S3 [(2, 8, 24)] = true := by decide +kernel
theorem ok_CX4 : edgeOk2 [] cell exit 2 wC.S4 limAb = true := by decide +kernel

theorem ok_TL : edgeOk2 [] stored linked 2 wT.S0 [] = true ∧
    stored.dirty.all (covered [] [] stored linked) = true := by decide +kernel
theorem ok_TG : edgeOk2 (σG wT.S1) stored grow 2 wT.S1 [] = true ∧
    stored.dirty.all (covered (σG wT.S1) [] stored grow) = true := by decide +kernel
theorem ok_TGc : callOk2 (σG wT.S2) [] [] stored gret 2 wT.S2 limCall climSeg [] = true ∧
    writesWithin wT.S2 limCall = true ∧
    (stored.dirty ++ limCall ++ climSeg).all (covered (σG wT.S2) [] stored gret) = true ∧
    wT.S2.reg .rsp = some (.ptr 0 0) ∧ wT.S2.reg .rdi = some (.ptr 1 0) := by decide +kernel

theorem ok_RG : edgeOk2 [] gret grow 2 wR.S0 [] = true ∧
    gret.dirty.all (covered [] [] gret grow) = true := by decide +kernel

theorem ok_GV : edgeOk2 (σV wG.S0) grow evSlot 2 wG.S0 [] = true ∧
    grow.dirty.all (covered (σV wG.S0) [] grow evSlot) = true := by decide +kernel

theorem ok_VL : edgeOk2 [] evSlot linked 2 wV.S0 limEv = true ∧
    (dirtyRs ++ [(1, 16, 24)]).all (covered [] [] evSlot linked) = true := by decide +kernel

theorem ok_LS : callOk2 [] [] [] linked afterSpread 2 wL.S0 limCall climSeg [] = true ∧
    writesWithin wL.S0 limCall = true ∧
    (linked.dirty ++ limCall ++ climSeg).all (covered [] [] linked afterSpread) = true ∧
    wL.S0.reg .rsp = some (.ptr 0 0) ∧ wL.S0.reg .rdi = some (.ptr 1 0) ∧
    wL.S0.reg .rsi = some (.un .trunc .W32 (.var 33)) ∧ wL.S0.reg .rdx = some (.ptr 0 536) := by decide +kernel
theorem ok_LX : edgeOk2 [] linked exit 2 wL.S1 [] = true ∧
    linked.dirty.all (covered [] [] linked exit) = true := by decide +kernel

theorem ok_SX : edgeOk2 [] afterSpread exit 2 wS.S0 [] = true ∧
    afterSpread.dirty.all (covered [] [] afterSpread exit) = true := by decide +kernel

end

end ProverX64V3Clmul.Execute.SegWalk.BitDecompose.Body
