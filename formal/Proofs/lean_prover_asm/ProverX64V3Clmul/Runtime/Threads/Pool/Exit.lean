module

public import ProverX64V3Clmul.Runtime.Threads.Drain.Counter
public import Bridge.ProverX64V3Clmul.Code.Pool.Closure0Closure1Closure12
public meta import Bridge.ProverX64V3Clmul.Code.Pool.Closure0Closure1Closure12

/-!
# A worker's exit from a dispatch, one step from any memory (threads, step 2)

The worker's loop (`Closure0Closure1Closure12.code`, `__rust_begin_short_backtrace` of `pool::{closure#0}::{closure#1}`)
leaves a dispatch, after `drain` returns, by `lock incq 384(%r14)` (directive 205): `exited` one more. The other
workers write `exited` too, so the step is taken from whatever memory it finds, as `drain`'s counter accesses are
(`Drain/Counter.lean`): `oneStep` checks that the symbolic executor steps it from `tExit` (`exited` the only region,
R14 384 bytes below it), and `oneStep_sound` makes that one machine step.

- `exit205`: from any memory in which `exited` is data, the step adds one to it, changes nothing else of memory, and
  keeps every register and the direction flag. With `balance_exit` (`Pool/Balance.lean`) it keeps the balance of joins.
-/

namespace ProverAsm.Threads.Pool

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Pool ProverAsm.Threads.DrainWalk
open ProverAsm.Runtime.LibcWitness (inRange_ofNat wordAt_of_write)
open ProverAsm.Runtime.DrainWalk (add64)

@[expose] public section

/-- At the worker's exit (`lock incq 384(%r14)`): `exited` alone, R14 384 bytes below it. -/
def tExit : SState := init [8] [(.r14, .ptr 0 (-384))]

/-- `exited`, 384 bytes into the pool at `p`. -/
abbrev exitedAt (p : BitVec 64) : BitVec 64 := p + 384#64

end

set_option Elab.async false

sym_walk ex205 := run Closure0Closure1Closure12.code Closure0Closure1Closure12.jumpTargets [206] 205 tExit

public section

theorem ok205 : oneStep Closure0Closure1Closure12.code 205 tExit ex205.S0 = true := by decide +kernel

variable [Host] {k : Nat} {m : MachineData} {p : BitVec 64}

/-- `exited`'s environment is well formed and describes `m` from `tExit`. -/
theorem envX_ok (hb : reg m .r14 = p) (hnw : NoWrap p poolBytes) (hmap : Mapped m.dmem (exitedAt p) 8) :
    (envC m (exitedAt p)).WF ∧ Match (envC m (exitedAt p)) tExit m := by
  refine ⟨Env.wf_of ⟨⟨hmap, ?_⟩, trivial⟩ (List.pairwise_singleton _ _),
    match_ofMachine ⟨rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial trivial⟩
  · unfold NoWrap poolBytes at *
    bv_omega
  · show reg m .r14 = exitedAt p + BitVec.ofInt 64 (-384)
    rw [hb, BitVec.add_assoc, show (384#64 : BitVec 64) + BitVec.ofInt 64 (-384) = 0#64 by decide, BitVec.add_zero]

/-- **A worker's exit** (`lock incq 384(%r14)`, directive 205): from any memory in which `exited` is data, `exited`
one more (modulo `2^64`), the rest of memory, the registers and the direction flag as they were. -/
theorem exit205 (hp : Placed Closure0Closure1Closure12.code k) (hb : reg m .r14 = p) (hnw : NoWrap p poolBytes)
    (hmap : Mapped m.dmem (exitedAt p) 8) :
    step1Acc (fun _ ↦ True) (fun _ ↦ True) Host.exe ⟨m, Host.addrOf (k + 205)⟩ fun st ↦
      st.pc = Host.addrOf (k + 205 + 1) ∧ st.data.df = m.df ∧ (∀ r, reg st.data r = reg m r) ∧
      SameOutside m.dmem st.data.dmem (InRange (exitedAt p) 8) ∧
      WordAt st.data.dmem (exitedAt p) 8 ((wordOf m.dmem (exitedAt p) 8 + 1) % 2 ^ 64) := by
  obtain ⟨hwf, hm⟩ := envX_ok hb hnw hmap
  have hnw8 : (exitedAt p).toNat + 8 ≤ 2 ^ 64 := by
    unfold NoWrap poolBytes at *
    bv_omega
  refine Kraken.Effects.AllAcc.mono (fun _ _ ↦ trivial) (fun _ _ ↦ trivial)
    ((oneStep_sound hp ok205 hwf.toWFRo hm).post ?_)
  rintro st ⟨hs, hpc⟩
  refine ⟨hpc, hs.df, fun r ↦ ?_, fun q hq ↦ ?_, ?_⟩
  · obtain ⟨v, hv⟩ : ∃ v, tExit.reg r = some v := by cases r <;> exact ⟨_, rfl⟩
    have hr : ex205.S0.reg r = tExit.reg r := by cases r <;> rfl
    exact (hs.regs r v (hr.trans hv)).trans (hm.regs r v hv).symm
  · refine hs.sameOutside_ro hwf.toWFRo q fun ⟨w, hw, b, sz, hb', hlo, hhi⟩ ↦ hq ?_
    rw [show ex205.S0.mem = [⟨0, 0, 8, .bin .add .W64 (.load 0 0 8) (.lit 1)⟩] by decide, List.mem_singleton] at hw
    subst hw
    cases hb'
    rw [inRange_iff hnw8]
    exact ⟨by simpa using hlo, by simpa using hhi⟩
  · have h := wordAt_of_write hs (r := 0) (b := exitedAt p) (sz := 8) rfl (o := 0) (n := 8)
      (by decide) (v := .bin .add .W64 (.load 0 0 8) (.lit 1)) (by decide)
      (x := (wordOf m.dmem (exitedAt p) 8 + 1) % 2 ^ 64) (by
        simp only [Sym.eval, add64, envC_load hmap]
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (wordOf_lt_pow m.dmem (exitedAt p) 8)]
        exact Nat.mod_mod_of_dvd _ (by decide))
    rwa [BitVec.add_zero] at h

end

end ProverAsm.Threads.Pool
