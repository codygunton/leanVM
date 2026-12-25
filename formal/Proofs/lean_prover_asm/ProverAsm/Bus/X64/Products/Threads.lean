module

public import ProverAsm.Bus.X64.Products.Step
public import ProverX64V3Clmul.Pool.Basic
public import ProverX64V3Clmul.Trace.Common

/-!
# `gkr::prove_products_with`: a dispatch's threads' test

The code reads `POOL` only past the test that `TOPOLOGY`'s two counts give at least two threads. `thrQ` is that
test's condition and `thrQ_two` what it says; `RL` and `Q` refute `POOL`'s `OnceLock` setup with them, since the
pool is ready only with two threads.
-/

namespace ProverAsm.Bus.X64.Products

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime

set_option Elab.async false

@[expose] public section

/-- Fewer than two threads (`TOPOLOGY`'s two counts, constant region 21): a dispatch's test before `POOL` is read. -/
def thrQ : SBool :=
  (SBool.cmp .ult .W64 (.bin .add .W64 (.load 21 8 8) (.load 21 0 8)) (.lit 1)).or
    (.cmp .eq .W64 (.bin .add .W64 (.load 21 8 8) (.load 21 0 8)) (.lit 1))

/-- `TOPOLOGY`'s counts at an environment whose region 21 it is: `thrQ` is false only with two threads. -/
theorem thrQ_two [Kraken.Labels] {env : Env} (h21 : env.base 21 = addrOf topologyLabel) {T : Nat}
    (ht : TopologyAt T env.mem0) (h : thrQ.eval env = false) : 2 ≤ T := by
  obtain ⟨perf, eff, hp, he, -, hT, -⟩ := ht
  have hl : ∀ {o v : Nat}, WordAt env.mem0 (addrOf topologyLabel + BitVec.ofNat 64 o) 8 v →
      env.load 21 o 8 = BitVec.ofNat 64 v := fun {o v} hw => by
    rw [ProverX64V3Clmul.Pool.load_eq_wordOf, h21, hw.2]
  have hx : (Sym.bin .add .W64 (.load 21 8 8) (.load 21 0 8)).eval env = BitVec.ofNat 64 ((eff + perf) % 2 ^ 64) := by
    show BinOp.apply .add .W64 (env.load 21 8 8) (env.load 21 0 8) = _
    rw [hl he, hl (o := 0) (by rw [BitVec.add_zero]; exact hp), ProverX64V3Clmul.Trace.add_ofNat_apply]
    apply BitVec.eq_of_toNat_eq
    simp
  have hm : (eff + perf) % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by decide)
  have h' : (CmpOp.apply .ult .W64 ((Sym.bin .add .W64 (.load 21 8 8) (.load 21 0 8)).eval env) (BitVec.ofNat 64 1) ||
      CmpOp.apply .eq .W64 ((Sym.bin .add .W64 (.load 21 8 8) (.load 21 0 8)).eval env) (BitVec.ofNat 64 1)) =
        false := h
  rw [hx, ProverX64V3Clmul.Trace.ult_apply hm (by decide), ProverX64V3Clmul.Trace.eq_apply hm (by decide)] at h'
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at h'
  have := Nat.mod_le (eff + perf) (2 ^ 64)
  omega

end

end ProverAsm.Bus.X64.Products
