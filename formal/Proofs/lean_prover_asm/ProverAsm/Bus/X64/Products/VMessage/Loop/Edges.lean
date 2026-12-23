module

public import ProverAsm.Bus.X64.Products.VMessage.Loop.Cuts
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Products.VMessage.Loop.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Bus.MessageClosure0

/-!
# `vertical::message`'s task: the walks into the loop

`wEn`, the entry to `f` (the frame pushed, RSP realigned); `wFt`, `f` to the loop's body `lc` (the
accumulators and the message zeroed, the loop's words stored) or to the exit (no group); `wHd`, the
loop's head to `lc` (the next group) or to the exit (the last). Each edge checked.
-/

namespace ProverAsm.Bus.X64.Products.VMessage

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.Products.Closure
open ProverX64V3Clmul.Bus.MessageClosure0 (code)

set_option Elab.async false

@[expose] public section

/-- The task's first group, `32 task` (`task` in RDX, ghost 3). -/
def firstS : Sym := .bin .shl .W64 (.var 3) (.lit 5)

/-- The task's last group (exclusive), `min(count, 32 task + 32)`, the count at region 8. -/
def lastS : Sym :=
  .ite (.cmp .ult .W64 (.load 8 0 8) (.bin .add .W64 firstS (.lit 32))) (.load 8 0 8) (.bin .add .W64 firstS (.lit 32))

/-- The first group's block: shifted right by `(61 + loBits) & 63`, `loBits`'s byte at region 9. -/
def blkS : Sym :=
  .bin .shr .W64 firstS (.bin .merge .W8 (.un (.zext .W8) .W32 (.load 9 72 1))
    (.bin .add .W8 (.lit 61) (.un (.zext .W8) .W32 (.load 9 72 1))))

/-- The loop's exit (directive 2220, `.LBB396_24`): the head's state but R12 and R13 (a group on);
its call `memcpy`'s returning to 2227. -/
def ex : Cut2 := { head with i := 2220, ret := 2227, regs := head.regs.filter fun q => q.1 != .r12 && q.1 != .r13 }

/-- The edge from the head to the next group's body: R12 and R13 a group on. -/
def σH : List (Nat × Sym) := [(29, .bin .add .W64 (.var 29) (.lit 1)), (30, .bin .add .W64 (.lit 1536) (.var 30))]

/-- R13 at the first group: its rows' address past 1360, `(3 task << 14) + rows + 1360`. -/
def r13S : Sym :=
  .bin .add .W64 (.lit 1360)
    (.bin .add .W64 (.bin .shl .W64 (.bin .add .W64 (.var 3) (.bin .mul .W64 (.var 3) (.lit 2))) (.lit 14))
      (.load 2 32 8))

end

sym_walk wEn := run code jt [f.i] entryT.i entryT.S

sym_walk wFt := run code jt [lc.i, 2220] f.i f.S

sym_walk wHd := run code jt [lc.i, 2220] head.i head.S

public section

theorem edgeE : edgeOk2 σF entryT f 6 wEn.S0 [(0, 0, 48)] = true := by decide +kernel

theorem edgeF : edgeOk2 (σAt wFt.S1 lc 23) f lc 8 wFt.S1 dirtyB = true := by decide +kernel

theorem edgeH : edgeOk2 (σAt wHd.S0 lc 23) head lc 8 wHd.S0 dirtyB = true := by decide +kernel

theorem eHn : edgeOk2 σH head lc 8 wHd.S0 dirtyB = true ∧ (head.dirty ++ dirtyB).all (covered σH [] head lc) = true := by
  decide +kernel

theorem eHx : edgeOk2 [] head ex 8 wHd.S0 dirtyB = true ∧ (head.dirty ++ dirtyB).all (covered [] [] head ex) = true := by
  decide +kernel

theorem edgeF_cov : (f.dirty ++ dirtyB).all (covered (σAt wFt.S1 lc 23) [] f lc) = true := by decide +kernel

/-- The edge to the loop's body: the loop's words from the environment (its words 1 to 5 and the
groups' count, region 8), the task's first group and its block (the `SplitEq`'s low bits' byte,
region 9). -/
theorem σFt_vals :
    (σAt wFt.S1 lc 23).lookup 23 = some (.load 2 8 8) ∧ (σAt wFt.S1 lc 23).lookup 24 = some blkS ∧
    (σAt wFt.S1 lc 23).lookup 25 = some lastS ∧ (σAt wFt.S1 lc 23).lookup 26 = some (.load 2 40 8) ∧
    (σAt wFt.S1 lc 23).lookup 27 = some (.load 2 32 8) ∧ (σAt wFt.S1 lc 23).lookup 28 = some (.load 2 24 8) ∧
    (σAt wFt.S1 lc 23).lookup 29 = some firstS ∧ (σAt wFt.S1 lc 23).lookup 30 = some r13S ∧
    (σAt wFt.S1 lc 23).lookup 31 = some (.load 2 16 8) := by
  decide +kernel

/-- The edge keeps the label regions' bases. -/
theorem σFt_low : (List.range 5).all (fun j => (σAt wFt.S1 lc 23).lookup (18 + j) == none) = true := by
  decide +kernel

/-- The accumulators and the message zero. -/
theorem σFt_zero : ∀ i < 60, (σAt wFt.S1 lc 23).lookup (300 + i) = some (.lit 0) := by decide +kernel

/-- The edge sets the ghosts 23 to 31 and 300 to 359 only. -/
theorem σFt_keys : ∀ q ∈ σAt wFt.S1 lc 23, 23 ≤ q.1 ∧ (q.1 < 32 ∨ (300 ≤ q.1 ∧ q.1 < 360)) := by decide +kernel

end

end ProverAsm.Bus.X64.Products.VMessage
