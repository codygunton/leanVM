module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Put.Cuts
public meta import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Put.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.Call2
public meta import Elf.X64.Sym.Cfg.Call2
public import ProverAsm.Heavy
public meta import ProverAsm.Heavy
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Put.Walks
public meta import ProverX64V3Clmul.Execute.SegWalk.Arith.Put.Walks

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `back`'s `put`: the walks from the cuts

One walk per cut (`Back.Put.Cuts`), as `Arith/Put/Walks.lean`'s; the edges' checks
(`decide +kernel`), each leaf's new ghosts under `σ`:

- `wE` (entry): `ensure`'s store and lane 2's, to `ens` (`used` in ghost 47, `t`'s low half 49);
- `wN` (`ens`): the first own range's tests, then the second's or the page table's bound; past
  either end of the first range, `over`'s call (`S0`), the bounds panic (`S1`) or the page's slot
  (`S2`); in it, the bounds panic (`S3`) or the page's slot (`S4`); the not-own flag at
  `144(%rsp)`;
- `wP` (`pgSlot`): the page's cell, to `cell`;
- `wC` (`cell`): not written, the store, to `stored` (`S0`); written, another word, the flag
  `abandoned` (`S1`, `S2`, `S4`) or the same word (`S3`), to `exit`;
- `wT` (`stored`): own, to `linked` (`S0`); the event's room there (`S1`) or `grow_one<Event>`
  (`S2`), to `grow`;
- `wG` (`grow`): to the event's slot; `wV` (`evSlot`): the event pushed, to `linked`;
- `wL` (`linked`): `spread` (`S0`) or not (`S1`); `wS` (`afterSpread`): to `exit`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Put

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

/-- A leaf's write at `off` of region `r`, `0` if none. -/
def wv (S : SState) (r off : Nat) : Sym := (findWrite r off S.mem).elim (.lit 0) (·.1)

/-- `t`'s low half (`movl %ebx, %eax`), RAX at `ens`. -/
abbrev tLo : Sym := .un .trunc .W32 (.var 33)

/-- `t + 1` (`leaq 1(%rax), %rdx`). -/
abbrev t1 : Sym := .bin .add .W64 tLo (.lit 1)

/-- `ensure`'s new `used`: `cmova` of `t + 1` over `used` (ghost 44). -/
def usedB : Sym :=
  .ite ((SBool.cmp .ult .W64 t1 (.var 44)).not.and (SBool.cmp .eq .W64 t1 (.var 44)).not) t1
    (.var 44)

/-- The page's index `t >> 16` (`movl %eax, %ecx; shrl $16, %ecx`). -/
def idxB : Sym := .bin .shr .W32 (.un .trunc .W32 (.var 49)) (.lit 16)

/-- The cell's offset in its page, `32 · (t mod 2^16)` (`movzwl %ax, %eax; shll $5, %eax`). -/
def offB : Sym := .bin .shl .W32 (.un (.zext .W16) .W32 (.var 49)) (.lit 5)

/-- The second own range's test `lo ≤ t` negated (`seta %r8b`). -/
def above42 : Sym :=
  .ite ((SBool.cmp .ult .W32 (Arith.Put.u32v 42) (.var 33)).not.and
    (SBool.cmp .eq .W32 (Arith.Put.u32v 42) (.var 33)).not) (.lit 1) (.lit 0)

/-- The not-own flag after the second own range's test (`seta %r8b; orb %cl, %r8b`), R8 and RCX
at the cut. -/
def flagB : Sym :=
  .bin .merge .W8 (.bin .merge .W8 (.reg .r8) above42)
    (.bin .or .W8 (.bin .merge .W8 (.reg .r8) above42)
      (.bin .merge .W8 (.reg .rcx) (.ite (SBool.cmp .ult .W32 (.var 33) (Arith.Put.u32v 43)).not
        (.lit 1) (.lit 0))))

/-- `ensure`'s `used` and `t`'s low half. -/
def σE (S : SState) : List (Nat × Sym) := [(47, wv S 1 248), (49, Arith.Put.rg S .rax)]

/-- To the page's slot: its address, the not-own flag, the cell's offset, the page's index. -/
def σN (S : SState) : List (Nat × Sym) :=
  [(21, mkAdd64 (.var 45) (mkBin .mul .W64 (Arith.Put.rg S .rcx) (.lit 8))), (34, wv S 0 152),
    (36, Arith.Put.rg S .rax), (37, Arith.Put.rg S .rcx)]

/-- Through `over`: the not-own flag. -/
def σO (S : SState) : List (Nat × Sym) := [(34, wv S 0 152)]

/-- To the cell: its address. -/
def σP (S : SState) : List (Nat × Sym) := [(22, Arith.Put.rg S .rax)]

/-- To the stored cell: its old state. -/
def σT (S : SState) : List (Nat × Sym) := [(48, Arith.Put.rg S .r13)]

/-- To `grow`: the events' length. -/
def σG (S : SState) : List (Nat × Sym) := [(38, Arith.Put.rg S .rcx)]

/-- To the event's slot: its address, the events' pointer. -/
def σV (S : SState) : List (Nat × Sym) :=
  [(23, mkAdd64 (Arith.Put.rg S .rax) (Arith.Put.rg S .rcx)), (39, Arith.Put.rg S .rax)]

/-- The entry's writes: lane 2 at `208(%rsp)`, `used`. -/
def limE : List (Nat × Nat × Nat) := [(0, 216, 224), (1, 248, 256)]

/-- The not-own flag's 4 bytes at `144(%rsp)`. -/
def limF : List (Nat × Nat × Nat) := [(0, 152, 156)]

/-- `over`'s call: its return slot, the flag. -/
def limNc : List (Nat × Nat × Nat) := [(0, 0, 8), (0, 152, 156)]

/-- The events' length at `144(%rsp)`. -/
def limLen : List (Nat × Nat × Nat) := [(0, 152, 160)]

/-- `grow_one`'s call: its return slot, the events' length. -/
def limGc : List (Nat × Nat × Nat) := [(0, 0, 8), (0, 152, 160)]

end

public section

theorem ok_EN : edgeOk2 (σE wE.S0) entry ens 2 wE.S0 limE = true ∧
    (entry.dirty ++ limE).all (covered (σE wE.S0) [] entry ens) = true := by decide +kernel

theorem ok_E_σ : σE wE.S0 = [(47, usedB), (49, tLo)] := by decide +kernel

theorem ok_NO0 : callOk2 (σO wN.S0) Arith.Put.resOver [] ens cell 2 wN.S0 limNc
      Arith.Put.climSeg [] = true ∧
    writesWithin wN.S0 limNc = true ∧
    (ens.dirty ++ limNc ++ Arith.Put.climSeg).all
      (covered (σO wN.S0) (exOf Arith.Put.resOver []) ens cell) = true ∧
    wN.S0.reg .rsp = some (.ptr 0 0) ∧ wN.S0.reg .rdi = some (.ptr 1 0) ∧
    wN.S0.reg .rsi = some tLo := by decide +kernel
theorem ok_NP2 : edgeOk2 (σN wN.S2) ens pgSlot 2 wN.S2 limF = true ∧
    (ens.dirty ++ limF).all (covered (σN wN.S2) [] ens pgSlot) = true := by decide +kernel
theorem ok_NP4 : edgeOk2 (σN wN.S4) ens pgSlot 2 wN.S4 limF = true ∧
    (ens.dirty ++ limF).all (covered (σN wN.S4) [] ens pgSlot) = true := by decide +kernel

/-- The panic's leaves: RSP `R`. -/
theorem ok_Npanic : wN.S1.reg .rsp = some (.ptr 0 8) ∧ wN.S3.reg .rsp = some (.ptr 0 8) := by
  decide +kernel

theorem ok_PC : edgeOk2 (σP wP.S0) pgSlot cell 2 wP.S0 [] = true ∧
    pgSlot.dirty.all (covered (σP wP.S0) [] pgSlot cell) = true := by decide +kernel

theorem ok_CT : edgeOk2 (σT wC.S0) cell stored 2 wC.S0 cellDirty = true ∧
    dirtyRs.all (covered (σT wC.S0) [] cell stored) = true := by decide +kernel
theorem ok_CX1 : edgeOk2 [] cell exit 2 wC.S1 Arith.Put.limAb = true ∧
    (dirtyRs ++ Arith.Put.limAb).all (covered [] [] cell exit) = true := by decide +kernel
theorem ok_CX2 : edgeOk2 [] cell exit 2 wC.S2 Arith.Put.limAb = true := by decide +kernel
theorem ok_CX3 : edgeOk2 [] cell exit 2 wC.S3 [] = true := by decide +kernel
theorem ok_CX4 : edgeOk2 [] cell exit 2 wC.S4 Arith.Put.limAb = true := by decide +kernel

theorem ok_TL : edgeOk2 [] stored linked 2 wT.S0 [] = true ∧
    stored.dirty.all (covered [] [] stored linked) = true := by decide +kernel
theorem ok_TG : edgeOk2 (σG wT.S1) stored grow 2 wT.S1 limLen = true ∧
    (stored.dirty ++ limLen).all (covered (σG wT.S1) [] stored grow) = true := by decide +kernel
theorem ok_TGc : callOk2 (σG wT.S2) [] [] stored grow 2 wT.S2 limGc Arith.Put.climSeg [] = true ∧
    writesWithin wT.S2 limGc = true ∧
    (stored.dirty ++ limGc ++ Arith.Put.climSeg).all (covered (σG wT.S2) [] stored grow) = true ∧
    wT.S2.reg .rsp = some (.ptr 0 0) ∧ wT.S2.reg .rdi = some (.ptr 1 0) := by decide +kernel

theorem ok_GV : edgeOk2 (σV wG.S0) grow evSlot 2 wG.S0 [] = true ∧
    grow.dirty.all (covered (σV wG.S0) [] grow evSlot) = true := by decide +kernel

theorem ok_VL : edgeOk2 [] evSlot linked 2 wV.S0 Arith.Put.limEv = true ∧
    (dirtyRs ++ [(1, 16, 24)]).all (covered [] [] evSlot linked) = true := by decide +kernel

theorem ok_LS : callOk2 [] [] [] linked afterSpread 2 wL.S0 Arith.Put.limCall Arith.Put.climSeg
      [] = true ∧
    writesWithin wL.S0 Arith.Put.limCall = true ∧
    (linked.dirty ++ Arith.Put.limCall ++ Arith.Put.climSeg).all
      (covered [] [] linked afterSpread) = true ∧
    wL.S0.reg .rsp = some (.ptr 0 0) ∧ wL.S0.reg .rdi = some (.ptr 1 0) ∧
    wL.S0.reg .rsi = some tLo ∧ wL.S0.reg .rdx = some (.ptr 0 200) := by decide +kernel
theorem ok_LX : edgeOk2 [] linked exit 2 wL.S1 [] = true ∧
    linked.dirty.all (covered [] [] linked exit) = true := by decide +kernel

theorem ok_SX : edgeOk2 [] afterSpread exit 2 wS.S0 [] = true ∧
    afterSpread.dirty.all (covered [] [] afterSpread exit) = true := by decide +kernel

/-! ## The leaves' values -/

/-- The not-own flag's store (`movl %r8d, 144(%rsp)`, or `movl $0` in the first own range), the
page's index and the cell's offset. -/
theorem ok_N_vals : wv wN.S0 0 152 = .un .trunc .W32 flagB ∧
    wv wN.S2 0 152 = .un .trunc .W32 flagB ∧ wv wN.S4 0 152 = .lit 0 ∧
    Arith.Put.rg wN.S2 .rax = offB ∧ Arith.Put.rg wN.S2 .rcx = idxB ∧
    Arith.Put.rg wN.S4 .rax = offB ∧ Arith.Put.rg wN.S4 .rcx = idxB := by decide +kernel

theorem ok_P_rax : Arith.Put.rg wP.S0 .rax = .bin .add .W64 (.load 2 0 8) (.var 36) := by
  decide +kernel

theorem ok_C_r13 : Arith.Put.rg wC.S0 .r13 = .un (.zext .W8) .W32 (.load 2 28 1) := by
  decide +kernel

/-- The store's writes: the word's lanes, the state `written`. -/
theorem ok_C_store : (∀ i < 8, findWrite 2 (0 + i) wC.S0.mem = some (.var 30, i)) ∧
    (∀ i < 8, findWrite 2 (8 + i) wC.S0.mem = some (.var 31, i)) ∧
    (∀ i < 8, findWrite 2 (16 + i) wC.S0.mem = some (.var 32, i)) ∧
    (∀ i < 1, findWrite 2 (28 + i) wC.S0.mem = some (.lit 2, i)) := by decide +kernel

/-- The store keeps the count's bytes. -/
theorem ok_C_count : ∀ i < 4, findWrite 2 (24 + i) wC.S0.mem = none := by decide +kernel

/-- The flag `abandoned`'s store. -/
theorem ok_C_ab : (∀ i < 1, findWrite 1 (264 + i) wC.S1.mem = some (.lit 1, i)) ∧
    (∀ i < 1, findWrite 1 (264 + i) wC.S2.mem = some (.lit 1, i)) ∧
    (∀ i < 1, findWrite 1 (264 + i) wC.S4.mem = some (.lit 1, i)) := by decide +kernel

theorem ok_T_rcx : Arith.Put.rg wT.S1 .rcx = .load 1 16 8 ∧ Arith.Put.rg wT.S2 .rcx = .load 1 16 8 :=
  by decide +kernel

theorem ok_G_regs : Arith.Put.rg wG.S0 .rax = .load 1 8 8 ∧
    Arith.Put.rg wG.S0 .rcx = .bin .shl .W64 (.var 38) (.lit 5) := by decide +kernel

/-- The event's push: the length plus one, the event `Put(t, v)`. -/
theorem ok_V_push : (∀ i < 8, findWrite 1 (16 + i) wV.S0.mem =
      some (.bin .add .W64 (.var 38) (.lit 1), i)) ∧
    (∀ i < 4, findWrite 2 (0 + i) wV.S0.mem = some (.lit 0, i)) ∧
    (∀ i < 4, findWrite 2 (4 + i) wV.S0.mem = some (tLo, i)) ∧
    (∀ i < 8, findWrite 2 (8 + i) wV.S0.mem = some (.var 30, i)) ∧
    (∀ i < 8, findWrite 2 (16 + i) wV.S0.mem = some (.var 31, i)) ∧
    (∀ i < 8, findWrite 2 (24 + i) wV.S0.mem = some (.var 32, i)) := by decide +kernel

end


end ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Put
