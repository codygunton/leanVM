module

public import ProverX64V3Clmul.Ntt.Transform.PoQuiet
public import ProverX64V3Clmul.Ntt.Transform.HaSite
public import ProverX64V3Clmul.Ntt.Transform.DpWindow
public import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Ntt.Transform.Cuts
public meta import ProverX64V3Clmul.Ntt.Transform.PoSite
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.AdditiveNttF64Transform
import ProverAsm.Heavy

/-!
# `transform`'s deep pass: its job on the pool, from directive 1036

`deepSite` is the site: the walk from 1036, before `POOL` is read, to the store that opens the dispatch (1066); the
window to `drain`'s call (1077, the certificate in `DpWindow.lean`); the wait (1078 to 1097). `IN_TASK`'s address is in
RBX, and the walk stores it at `(%rsp)`. From there the site holds the pool in RBX, the lock's address is at `8(%rsp)`,
the lock guard's flag at `96(%rsp)`. The walk stops at the slow paths (1774, 1777, 1784, 1790).

RBP's low byte is the defer flag. On this path it is `1`: the plan fuses rows.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.TransformJobs

set_option Elab.async false

@[expose] public section

/-- The walk's cuts: the store that opens the dispatch, and the slow paths. -/
def dpCuts : List Nat := [1066, 1774, 1777, 1784, 1790]

sym_walk wPubD := run AdditiveNttF64Transform.code jt dpCuts 1036 poS

/-- **The site of the deep pass**, a task for each block of the window. -/
def deepSite : PubSite where
  vtl := deepInPlaceVtableLabel
  env := 128
  tasks := fun c => c.a.windowRows / 2 ^ c.a.blockLog c.T
  wr := [(0, 8), (8, 8), (16, 8), (104, 4)]
  start := 1036
  opens := 1066
  cuts := dpCuts
  nR := .r14
  iR := some .rbx
  regs0 := fun _ R => (R .rbp).toNat % 256 = 1
  rv := [(.rbp, .reg .rbp)]
  regs := fun _ R => (R .rbp).toNat % 256 = 1
  saved := [.rbp]
  pR := .rbx
  cert := dpCert
  head := dpHead
  fin := dpFin
  out := 19
  known := []
  after := [.rbx, .rbp]
  lockO := some 16
  flagO := 104

end

public section

/-- The vtable of the deep pass's job is one of `transform`'s. -/
theorem deepVt_mem : (deepInPlaceVtableLabel, (transformVtables.lookup deepInPlaceVtableLabel).getD "") ∈
    transformVtables := by
  decide +kernel

theorem deepSite_ok [Kraken.Labels] : deepSite.Ok where
  env := by decide
  vt := deepVt_mem
  tasks := fun _ hp => hp.handTasks_le
  wr := by decide
  slot := ⟨(0, 8), by decide, rfl, Nat.le_refl _⟩
  lock := ⟨_, wPubD, by decide +kernel⟩
  opened := fun _ E R h0 h => by
    have h : ∀ y ∈ [(Reg64.rbp, Sym.reg .rbp)], R y.1 = y.2.eval E := h
    have h1 : R .rbp = E.regs .rbp := h _ List.mem_cons_self
    show (R .rbp).toNat % 256 = 1
    rw [h1]
    exact h0
  noRd := rfl
  noWr := rfl
  check := dp_check
  fixed := dp_fixed
  pool := ⟨by simp [Open.callee, deepSite], dp_regs.1⟩
  saved := fun r hr => by
    have hr : r ∈ [Reg64.rbp] := hr
    obtain rfl := List.mem_singleton.mp hr
    exact ⟨by simp [Open.callee], 7, by decide, rfl, dp_regs.2⟩
  regs := fun _ R R' hs h => by
    have hs : ∀ r ∈ [Reg64.rbp], R' r = R r := hs
    show (R' .rbp).toNat % 256 = 1
    rw [hs _ List.mem_cons_self]
    exact h
  known := fun _ _ _ r n hn => by
    have hn : ([] : List (Reg64 × Nat)).lookup r = some n := hn
    cases hn
  wait := by decide +kernel
  after := by decide +kernel
  last := by decide +kernel
  lockO := fun o ho => by
    have ho : some 16 = some o := ho
    cases ho
    decide
  flag := by decide

end

#guard_axioms deepSite_ok

end ProverX64V3Clmul.Ntt.Transform
