module

public import ProverX64V3Clmul.Ntt.Transform.PoQuiet
public import ProverX64V3Clmul.Ntt.Transform.HaWindow
public import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Ntt.Transform.Cuts
public meta import ProverX64V3Clmul.Ntt.Transform.PoSite
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.AdditiveNttF64Transform
import ProverAsm.Heavy

/-!
# `transform`'s `hand_over`: its job on the pool, from directive 1246

`handSite` is the site: the walk from 1246, before `POOL` is read, to the store that opens the dispatch (1275); the
window to `drain`'s call (1286, the certificate in `HaWindow.lean`); the wait (1287 to 1306). The site holds the pool in
RBX, and loads the closing bit in the wait. `IN_TASK`'s address is at `(%rsp)`, the lock guard's flag at `16(%rsp)`, the
lock's address at `96(%rsp)`. The walk stops at the slow paths (1620, 1623, 1630, 1636).

RBP's low byte is the defer flag. On this path it is `0`: the code comes here only if the plan has no deep pass.

No theorem here takes the machine to 1246: the setup of `hand_over` (from 1160) has no walk.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.TransformJobs

set_option Elab.async false

@[expose] public section

/-- The walk's cuts: the store that opens the dispatch, and the slow paths. -/
def haCuts : List Nat := [1275, 1620, 1623, 1630, 1636]

sym_walk wPubH := run AdditiveNttF64Transform.code jt haCuts 1246 poS

/-- **The site of `hand_over`**, a task for each block of the window. -/
def handSite : PubSite where
  vtl := handOverVtableLabel
  env := 176
  tasks := fun c => c.a.windowRows / 2 ^ c.a.blockLog c.T
  wr := [(0, 8), (24, 4), (104, 8)]
  start := 1246
  opens := 1275
  cuts := haCuts
  nR := .r14
  iR := none
  regs0 := fun _ R => (R .rbp).toNat % 256 = 0
  rv := [(.rbp, .reg .rbp)]
  regs := fun _ R => (R .rbp).toNat % 256 = 0
  saved := [.rbp]
  pR := .rbx
  cert := haCert
  head := haHead
  fin := haFin
  out := 19
  known := []
  after := [.rbx, .rbp]
  lockO := some 104
  flagO := 24

end

public section

/-- The vtable of `hand_over`'s job is one of `transform`'s. -/
theorem handVt_mem : (handOverVtableLabel, (transformVtables.lookup handOverVtableLabel).getD "") ∈
    transformVtables := by
  decide +kernel

/-- `hand_over` has at most `2 ^ 62` tasks: the window's words do not wrap around. -/
theorem Pre.handTasks_le [Kraken.Labels] {c : Call} (hp : Pre c) :
    c.a.windowRows / 2 ^ c.a.blockLog c.T ≤ 2 ^ 62 := by
  obtain ⟨ev, tb, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hR, -⟩ := hp.args
  have hnw : NoWrap c.a.w (8 * (c.a.windowRows * c.a.numNtts)) :=
    (hR.entry (r := (c.a.w, 8 * (c.a.windowRows * c.a.numNtts))) (by simp [TransformArgs.regions])).1.1
  have h1 : c.a.windowRows ≤ c.a.windowRows * c.a.numNtts := Nat.le_mul_of_pos_right _ hp.num_pos
  refine Nat.le_trans (Nat.div_le_self _ _) (Nat.le_trans h1 ?_)
  unfold NoWrap at hnw
  generalize c.a.windowRows * c.a.numNtts = n at hnw
  omega

theorem handSite_ok [Kraken.Labels] : handSite.Ok where
  env := by decide
  vt := handVt_mem
  tasks := fun _ hp => hp.handTasks_le
  wr := by decide
  slot := ⟨(0, 8), by decide, rfl, Nat.le_refl _⟩
  lock := ⟨_, wPubH, by decide +kernel⟩
  opened := fun _ E R h0 h => by
    have h : ∀ y ∈ [(Reg64.rbp, Sym.reg .rbp)], R y.1 = y.2.eval E := h
    have h1 : R .rbp = E.regs .rbp := h _ List.mem_cons_self
    show (R .rbp).toNat % 256 = 0
    rw [h1]
    exact h0
  noRd := rfl
  noWr := rfl
  check := ha_check
  fixed := ha_fixed
  pool := ⟨by simp [Open.callee, handSite], ha_regs.1⟩
  saved := fun r hr => by
    have hr : r ∈ [Reg64.rbp] := hr
    obtain rfl := List.mem_singleton.mp hr
    exact ⟨by simp [Open.callee], 7, by decide, rfl, ha_regs.2⟩
  regs := fun _ R R' hs h => by
    have hs : ∀ r ∈ [Reg64.rbp], R' r = R r := hs
    show (R' .rbp).toNat % 256 = 0
    rw [hs _ List.mem_cons_self]
    exact h
  known := fun _ _ _ r n hn => by
    have hn : ([] : List (Reg64 × Nat)).lookup r = some n := hn
    cases hn
  wait := by decide +kernel
  after := by decide +kernel
  last := by decide +kernel
  lockO := fun o ho => by
    have ho : some 104 = some o := ho
    cases ho
    decide
  flag := by decide

end

#guard_axioms handSite_ok

end ProverX64V3Clmul.Ntt.Transform
