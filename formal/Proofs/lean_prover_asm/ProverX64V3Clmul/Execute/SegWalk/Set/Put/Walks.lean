module

public import ProverX64V3Clmul.Execute.SegWalk.Set.Put.Cuts
public meta import ProverX64V3Clmul.Execute.SegWalk.Set.Put.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.Call2
public meta import Elf.X64.Sym.Cfg.Call2
public import ProverAsm.Heavy
public meta import ProverAsm.Heavy

/-!
# `walk::<Segment>`'s `Set` handler (x86-64), `put`: the walks from the cuts

One walk per cut (`Put.Cuts`); the edges' checks are here (`decide +kernel`), each leaf's new
ghosts under `σ`:

- `wE` (entry): `ensure`'s store, to `ens` (`used` in ghost 47);
- `wN` (`ens`): the own test, then the page table's bound: `over`'s call (`S0`), the bounds
  panic (`S1`, `S3`), the page's slot (`S2`, `S4`); RBP the not-own flag. Its eight leaves: the
  second range's test is reached twice (from the first range's two bounds), leaves `0` to `2` and
  `3` to `5` with the states `S0` to `S2`; then the own path's `S3`, `S4`;
- `wP` (`pgSlot`): the page's cell, to `cell`;
- `wC` (`cell`): not written, the store, to `stored` (`S0`); written, another word, the flag
  `abandoned` (`S1`, `S2`, `S4`) or the same word (`S3`), to `exit`;
- `wT` (`stored`): own, to `linked` (`S0`); the event's room there (`S1`) or `grow_one<Event>`
  (`S2`), to `grow`;
- `wG` (`grow`): to the event's slot; `wV` (`evSlot`): the event pushed, to `linked`;
- `wL` (`linked`): `spread` (`S0`) or not (`S1`); `wS` (`afterSpread`): to `exit`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Set.Put

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegmentsSegment

set_option Elab.async false

sym_walk wE := run code jt [ens.i] entry.i entry.S

sym_walk wN := run code jt [pgSlot.i, 9665] ens.i ens.S

sym_walk wP := run code jt [cell.i] pgSlot.i pgSlot.S

sym_walk wC := run code jt [stored.i, exit.i] cell.i cell.S

sym_walk wT := run code jt [grow.i, linked.i] stored.i stored.S

sym_walk wG := run code jt [evSlot.i] grow.i grow.S

sym_walk wV := run code jt [linked.i] evSlot.i evSlot.S

sym_walk wL := run code jt [exit.i] linked.i linked.S

sym_walk wS := run code jt [exit.i] afterSpread.i afterSpread.S

@[expose] public section

/-- `c + 1` (`incq %rcx`). -/
abbrev ac1' : Sym := c1

/-- `ensure`'s new `used`: `cmova` of `c + 1` over `used` (ghost 44). -/
def usedSym : Sym :=
  .ite ((SBool.cmp .ult .W64 ac1' (.var 44)).not.and (SBool.cmp .eq .W64 ac1' (.var 44)).not)
    ac1' (.var 44)

/-- A `u32` ghost as the code reads it. -/
abbrev u32v (j : Nat) : Sym := .un (.bytes 0 4) .W64 (.var j)

/-- The page's index `c >> 16` (`movl %eax, %ecx; shrl $16, %ecx`, `c` from `48(%rsp)`). -/
def idxSym : Sym := .bin .shr .W32 c32 (.lit 16)

/-- The cell's offset in its page, `32 · (c mod 2^16)` (`movzwl %ax, %eax`, `shll $5`). -/
def offSym : Sym := .bin .shl .W32 (.un (.zext .W16) .W32 c32) (.lit 5)

/-- The not-own flag after the second own range's test (`seta %bpl; orb %al, %bpl`), over RBP and
RAX at the cut. -/
def flagSym : Sym :=
  .bin .merge .W8 (.bin .merge .W8 (.reg .rbp) (.ite ((SBool.cmp .ult .W32 (u32v 42) (.var 33)).not.and
      (SBool.cmp .eq .W32 (u32v 42) (.var 33)).not) (.lit 1) (.lit 0)))
    (.bin .or .W8 (.bin .merge .W8 (.reg .rbp) (.ite ((SBool.cmp .ult .W32 (u32v 42) (.var 33)).not.and
      (SBool.cmp .eq .W32 (u32v 42) (.var 33)).not) (.lit 1) (.lit 0)))
      (.bin .merge .W8 (.reg .rax) (.ite (SBool.cmp .ult .W32 (.var 33) (u32v 43)).not (.lit 1)
        (.lit 0))))

/-- A leaf's register, `0` if unknown. -/
def rg (S : SState) (r : Reg64) : Sym := (S.reg r).getD (.lit 0)

/-- `ensure`'s `used`, the leaf's store to `248` of the segment. -/
def σE (S : SState) : List (Nat × Sym) := [(47, (findWrite 1 248 S.mem).elim (.lit 0) (·.1))]

/-- To the page's slot: its address, the not-own flag, the cell's offset, the page's index. -/
def σN (S : SState) : List (Nat × Sym) :=
  [(21, mkAdd64 (.var 45) (mkBin .mul .W64 (rg S .rcx) (.lit 8))), (34, rg S .rbp),
    (36, rg S .rax), (37, rg S .rcx)]

/-- Through `over`: the not-own flag. -/
def σO (S : SState) : List (Nat × Sym) := [(34, rg S .rbp)]

/-- To the cell: its address. -/
def σP (S : SState) : List (Nat × Sym) := [(22, rg S .rax)]

/-- To the stored cell: its old state. -/
def σT (S : SState) : List (Nat × Sym) := [(48, rg S .rbx)]

/-- To `grow`: the events' length. -/
def σG (S : SState) : List (Nat × Sym) := [(38, rg S .rbp)]

/-- To the event's slot: its address, the events' pointer. -/
def σV (S : SState) : List (Nat × Sym) := [(23, mkAdd64 (rg S .rax) (rg S .rcx)), (39, rg S .rax)]

/-- The entry's writes: `c` at `48(%rsp)`, `c + 1` at `96(%rsp)`, the value at `192(%rsp)`,
`used`. -/
def limE : List (Nat × Nat × Nat) := [(0, 56, 64), (0, 104, 112), (0, 200, 224), (1, 248, 256)]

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

theorem ok_EN : edgeOk2 (σE wE.S0) entry ens 2 wE.S0 limE = true ∧
    (entry.dirty ++ limE).all (covered (σE wE.S0) [] entry ens) = true := by decide +kernel

theorem ok_NP2 : edgeOk2 (σN wN.S2) ens pgSlot 2 wN.S2 [] = true ∧
    ens.dirty.all (covered (σN wN.S2) [] ens pgSlot) = true := by decide +kernel
theorem ok_NP4 : edgeOk2 (σN wN.S4) ens pgSlot 2 wN.S4 [] = true ∧
    ens.dirty.all (covered (σN wN.S4) [] ens pgSlot) = true := by decide +kernel

theorem ok_NO : callOk2 (σO wN.S0) resOver [] ens cell 2 wN.S0 limCall climSeg [] = true ∧
    writesWithin wN.S0 limCall = true ∧
    (ens.dirty ++ limCall ++ climSeg).all (covered (σO wN.S0) (exOf resOver []) ens cell) = true ∧
    wN.S0.reg .rsp = some (.ptr 0 0) ∧ wN.S0.reg .rdi = some (.ptr 1 0) ∧
    wN.S0.reg .rsi = some (.var 33) := by decide +kernel

/-- The panic's leaves: RSP `R`. -/
theorem ok_Npanic : wN.S1.reg .rsp = some (.ptr 0 8) ∧ wN.S3.reg .rsp = some (.ptr 0 8) := by
  decide +kernel

theorem ok_PC : edgeOk2 (σP wP.S0) pgSlot cell 2 wP.S0 [] = true ∧
    pgSlot.dirty.all (covered (σP wP.S0) [] pgSlot cell) = true := by decide +kernel

theorem ok_CT : edgeOk2 (σT wC.S0) cell stored 2 wC.S0 cellDirty = true ∧
    dirtyRs.all (covered (σT wC.S0) [] cell stored) = true := by decide +kernel
theorem ok_CX1 : edgeOk2 [] cell exit 2 wC.S1 limAb = true ∧
    (dirtyRs ++ limAb).all (covered [] [] cell exit) = true := by decide +kernel
theorem ok_CX2 : edgeOk2 [] cell exit 2 wC.S2 limAb = true := by decide +kernel
theorem ok_CX3 : edgeOk2 [] cell exit 2 wC.S3 [] = true := by decide +kernel
theorem ok_CX4 : edgeOk2 [] cell exit 2 wC.S4 limAb = true := by decide +kernel

theorem ok_TL : edgeOk2 [] stored linked 2 wT.S0 [] = true ∧
    stored.dirty.all (covered [] [] stored linked) = true := by decide +kernel
theorem ok_TG : edgeOk2 (σG wT.S1) stored grow 2 wT.S1 [] = true ∧
    stored.dirty.all (covered (σG wT.S1) [] stored grow) = true := by decide +kernel
theorem ok_TGc : callOk2 (σG wT.S2) [] [] stored grow 2 wT.S2 limCall climSeg [] = true ∧
    writesWithin wT.S2 limCall = true ∧
    (stored.dirty ++ limCall ++ climSeg).all (covered (σG wT.S2) [] stored grow) = true ∧
    wT.S2.reg .rsp = some (.ptr 0 0) ∧ wT.S2.reg .rdi = some (.ptr 1 0) := by decide +kernel

theorem ok_GV : edgeOk2 (σV wG.S0) grow evSlot 2 wG.S0 [] = true ∧
    grow.dirty.all (covered (σV wG.S0) [] grow evSlot) = true := by decide +kernel

theorem ok_VL : edgeOk2 [] evSlot linked 2 wV.S0 limEv = true ∧
    (dirtyRs ++ [(1, 16, 24)]).all (covered [] [] evSlot linked) = true := by decide +kernel

theorem ok_LS : callOk2 [] [] [] linked afterSpread 2 wL.S0 limCall climSeg [] = true ∧
    writesWithin wL.S0 limCall = true ∧
    (linked.dirty ++ limCall ++ climSeg).all (covered [] [] linked afterSpread) = true ∧
    wL.S0.reg .rsp = some (.ptr 0 0) ∧ wL.S0.reg .rdi = some (.ptr 1 0) ∧
    wL.S0.reg .rsi = some (.var 33) ∧ wL.S0.reg .rdx = some (.ptr 0 200) := by decide +kernel
theorem ok_LX : edgeOk2 [] linked exit 2 wL.S1 [] = true ∧
    linked.dirty.all (covered [] [] linked exit) = true := by decide +kernel

theorem ok_SX : edgeOk2 [] afterSpread exit 2 wS.S0 [] = true ∧
    afterSpread.dirty.all (covered [] [] afterSpread exit) = true := by decide +kernel


/-! ## The leaves' values -/

theorem ok_E_used : σE wE.S0 = [(47, usedSym)] := by decide +kernel

theorem ok_N_regs : rg wN.S0 .rbp = flagSym ∧ rg wN.S2 .rbp = flagSym ∧ rg wN.S2 .rax = offSym ∧
    rg wN.S2 .rcx = idxSym ∧ rg wN.S4 .rbp = .lit 0 ∧ rg wN.S4 .rax = offSym ∧
    rg wN.S4 .rcx = idxSym := by decide +kernel

theorem ok_P_rax : rg wP.S0 .rax = .bin .add .W64 (.load 2 0 8) (.var 36) := by decide +kernel

theorem ok_C_rbx : rg wC.S0 .rbx = .un (.zext .W8) .W32 (.load 2 28 1) := by decide +kernel

/-- The store's writes: the word's lanes, the state `written`. -/
theorem ok_C_store : (∀ i < 8, findWrite 2 (0 + i) wC.S0.mem = some (.var 30, i)) ∧
    (∀ i < 8, findWrite 2 (8 + i) wC.S0.mem = some (.var 31, i)) ∧
    (∀ i < 8, findWrite 2 (16 + i) wC.S0.mem = some (.var 32, i)) ∧
    (∀ i < 1, findWrite 2 (28 + i) wC.S0.mem = some (.lit 2, i)) := by decide +kernel

/-- The store leaves the count's bytes. -/
theorem ok_C_keep : ∀ i < 4, findWrite 2 (24 + i) wC.S0.mem = none := by decide +kernel

/-- The flag `abandoned`'s store. -/
theorem ok_C_ab : (∀ i < 1, findWrite 1 (264 + i) wC.S1.mem = some (.lit 1, i)) ∧
    (∀ i < 1, findWrite 1 (264 + i) wC.S2.mem = some (.lit 1, i)) ∧
    (∀ i < 1, findWrite 1 (264 + i) wC.S4.mem = some (.lit 1, i)) := by decide +kernel

theorem ok_T_rbp : rg wT.S1 .rbp = .load 1 16 8 ∧ rg wT.S2 .rbp = .load 1 16 8 := by decide +kernel

theorem ok_G_regs : rg wG.S0 .rax = .load 1 8 8 ∧
    rg wG.S0 .rcx = .bin .shl .W64 (.var 38) (.lit 5) := by decide +kernel

/-- The event's push: the length plus one, the event `Put(c, v)`. -/
theorem ok_V_push : (∀ i < 8, findWrite 1 (16 + i) wV.S0.mem =
      some (.bin .add .W64 (.var 38) (.lit 1), i)) ∧
    (∀ i < 4, findWrite 2 (0 + i) wV.S0.mem = some (.lit 0, i)) ∧
    (∀ i < 4, findWrite 2 (4 + i) wV.S0.mem = some (.un .trunc .W32 (.var 33), i)) ∧
    (∀ i < 8, findWrite 2 (8 + i) wV.S0.mem = some (.var 30, i)) ∧
    (∀ i < 8, findWrite 2 (16 + i) wV.S0.mem = some (.var 31, i)) ∧
    (∀ i < 8, findWrite 2 (24 + i) wV.S0.mem = some (.var 32, i)) := by decide +kernel

end

end ProverX64V3Clmul.Execute.SegWalk.Set.Put
