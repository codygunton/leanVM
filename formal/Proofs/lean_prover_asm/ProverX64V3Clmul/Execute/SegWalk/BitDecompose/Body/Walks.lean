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
def σH (S : SState) : List (Nat × Sym) := [(49, rg S .rdi)]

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


/-! ## The leaves' values -/

@[expose] public section

/-- The bit's lane `j >> 6`. -/
def laneT : Sym := .bin .shr .W32 (.un .trunc .W32 (.var 50)) (.lit 6)

/-- The bit: lane `j >> 6` of the value's copy, shifted by `j`, its low bit. -/
def bitT : Sym :=
  .bin .and .W32 (.bin .shr .W64 (.loadx 0 200 (.bin .mul .W64 (.var 49) (.lit 8)) 8) (.var 50))
    (.lit 1)

/-- The cell `bb + j`. -/
def cellT : Sym := .bin .add .W64 (.var 52) (.var 50)

/-- `t + 1` from `t`'s `u32`. -/
def cell1T : Sym := .bin .add .W64 (.un .trunc .W32 cellT) (.lit 1)

/-- `ensure`'s new `used`: `cmova` of `t + 1` over `used` (ghost 44). -/
def usedT : Sym :=
  .ite ((SBool.cmp .ult .W64 cell1T (.var 44)).not.and (SBool.cmp .eq .W64 cell1T (.var 44)).not)
    cell1T (.var 44)

/-- The page's index `t >> 16`. -/
def idxT : Sym := .bin .shr .W32 (.un .trunc .W32 (.var 33)) (.lit 16)

/-- The cell's offset in its page, `32 (t mod 2^16)`. -/
def offT : Sym := .bin .shl .W32 (.un (.zext .W16) .W32 (.un .trunc .W32 (.var 33))) (.lit 5)

/-- A `u32` ghost as the code reads it. -/
abbrev u32v (j : Nat) : Sym := .un (.bytes 0 4) .W64 (.var j)

/-- The not-own flag after the second own range's test (`seta %r14b; orb %cl, %r14b`). -/
def flagT : Sym :=
  .bin .merge .W8 (.bin .merge .W8 (.reg .r14) (.ite ((SBool.cmp .ult .W32 (u32v 42) (.var 33)).not.and
      (SBool.cmp .eq .W32 (u32v 42) (.var 33)).not) (.lit 1) (.lit 0)))
    (.bin .or .W8 (.bin .merge .W8 (.reg .r14) (.ite ((SBool.cmp .ult .W32 (u32v 42) (.var 33)).not.and
      (SBool.cmp .eq .W32 (u32v 42) (.var 33)).not) (.lit 1) (.lit 0)))
      (.bin .merge .W8 (.reg .rcx) (.ite (SBool.cmp .ult .W32 (.var 33) (u32v 43)).not (.lit 1)
        (.lit 0))))

end

public section

theorem ok_H_rdi : rg wH.S0 .rdi = laneT := by decide +kernel

theorem ok_E_vals : σE wLn.S0 = [(30, bitT), (31, .lit 0), (32, .lit 0), (33, cellT), (47, usedT)] := by
  decide +kernel

theorem ok_N_regs : rg wN.S0 .r14 = flagT ∧ rg wN.S2 .r14 = flagT ∧ rg wN.S2 .rax = offT ∧
    rg wN.S2 .rcx = idxT ∧ rg wN.S4 .r14 = .lit 0 ∧ rg wN.S4 .rax = offT ∧
    rg wN.S4 .rcx = idxT := by decide +kernel

theorem ok_P_rax : rg wP.S0 .rax = .bin .add .W64 (.load 2 0 8) (.var 36) := by decide +kernel

theorem ok_C_r12 : rg wC.S0 .r12 = .un (.zext .W8) .W32 (.load 2 28 1) := by decide +kernel

/-- The store's writes: the bit, two zero lanes, the state `written`. -/
theorem ok_C_store : (∀ i < 8, findWrite 2 (0 + i) wC.S0.mem = some (.var 30, i)) ∧
    (∀ i < 8, findWrite 2 (8 + i) wC.S0.mem = some (.lit 0, i)) ∧
    (∀ i < 8, findWrite 2 (16 + i) wC.S0.mem = some (.lit 0, i)) ∧
    (∀ i < 1, findWrite 2 (28 + i) wC.S0.mem = some (.lit 2, i)) := by decide +kernel

/-- The store leaves the count's bytes. -/
theorem ok_C_keep : ∀ i < 4, findWrite 2 (24 + i) wC.S0.mem = none := by decide +kernel

/-- The flag `abandoned`'s store. -/
theorem ok_C_ab : (∀ i < 1, findWrite 1 (264 + i) wC.S1.mem = some (.lit 1, i)) ∧
    (∀ i < 1, findWrite 1 (264 + i) wC.S2.mem = some (.lit 1, i)) ∧
    (∀ i < 1, findWrite 1 (264 + i) wC.S4.mem = some (.lit 1, i)) := by decide +kernel

/-- The same word rewritten: its zero lanes. -/
theorem ok_C_same : ∀ i < 16, findWrite 2 (8 + i) wC.S3.mem = some (.lit 0, i % 8) := by
  decide +kernel

theorem ok_T_r14 : rg wT.S1 .r14 = .load 1 16 8 ∧ rg wT.S2 .r14 = .load 1 16 8 := by decide +kernel

theorem ok_G_regs : rg wG.S0 .rax = .load 1 8 8 ∧
    rg wG.S0 .rcx = .bin .shl .W64 (.var 38) (.lit 5) := by decide +kernel

/-- The event's push: the length plus one, the event `Put(t, v)`. -/
theorem ok_V_push : (∀ i < 8, findWrite 1 (16 + i) wV.S0.mem =
      some (.bin .add .W64 (.var 38) (.lit 1), i)) ∧
    (∀ i < 4, findWrite 2 (0 + i) wV.S0.mem = some (.lit 0, i)) ∧
    (∀ i < 4, findWrite 2 (4 + i) wV.S0.mem = some (.un .trunc .W32 (.var 33), i)) ∧
    (∀ i < 8, findWrite 2 (8 + i) wV.S0.mem = some (.var 30, i)) ∧
    (∀ i < 8, findWrite 2 (16 + i) wV.S0.mem = some (.lit 0, i)) ∧
    (∀ i < 8, findWrite 2 (24 + i) wV.S0.mem = some (.lit 0, i)) := by decide +kernel

theorem ok_X_r13 : rg wX.S0 .r13 = .bin .add .W64 (.var 50) (.lit 1) := by decide +kernel

/-- `exit`'s walk writes nothing; RSP, R13 and R15 as it leaves them. -/
theorem ok_X : writesWithin wX.S0 [] = true ∧ wX.S0.reg .rsp = some (.ptr 0 8) ∧
    wX.S0.reg .r13 = some (.bin .add .W64 (.var 50) (.lit 1)) ∧
    wX.S0.reg .r15 = some (.var 15) := by decide +kernel

end

end

end ProverX64V3Clmul.Execute.SegWalk.BitDecompose.Body
