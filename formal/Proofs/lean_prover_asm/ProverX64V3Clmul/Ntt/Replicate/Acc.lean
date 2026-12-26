module

public import ProverX64V3Clmul.Ntt.Replicate.Copy
public import ProverX64V3Clmul.Calib.RunAcc
public import ProverAsm.Runtime.RegsIn
public import Elf.X64.Sym.Cfg.Acc

/-!
# What `replicate`'s task closure accesses

The closure is proved under any step relation `tr` that takes its steps within `Rd` and `Wr` and runs `memcpy` by its
contract (`Run.Acc`): with the machine's step this is `ReplSpec`, with the pool's `RunStepIn` the confined walk of a claim.
`env_in`, `ent_in`: the walk's environments are within them.
-/

namespace ProverX64V3Clmul.Ntt.Replicate

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Calib ProverAsm.Runtime
open ProverAsm.Commit.X64 (StepRel MemcpyIn)

namespace Run

@[expose] public section

/-- **`tr` runs the closure's steps, and `Rd` and `Wr` hold what it accesses**: the captures, `memcpy`'s GOT slot, each
task's source and destination, the stack. -/
structure Acc [Host] (R : Run) (tr : StepRel) (Rd Wr : BitVec 64 → Prop) : Prop where
  step : ∀ s P, step1Acc Rd Wr Host.exe s P → tr s P
  copy : MemcpyIn tr Rd Wr R.S
  reads : ∀ r ∈ reads (reg R.m0 .rdi) R.c, ∀ q, InRange r.1 r.2 q → Rd q
  got : ∀ q, InRange (gotAddr "memcpy") 8 q → Rd q
  src : ∀ t, R.lo ≤ t → t < R.hi → ¬R.c.Skip t → ∀ q, InRange (R.c.copySrc t) (8 * R.c.len t) q → Rd q
  dst : ∀ t, R.lo ≤ t → t < R.hi → ¬R.c.Skip t → ∀ q, InRange (R.c.copyDst t) (8 * R.c.len t) q → Wr q
  stk : ∀ q, scratchRet R.m0 R.n q → Rd q ∧ Wr q

end

public section

variable [Host] {R : Run} {tr : StepRel} {Rd Wr : BitVec 64 → Prop}

theorem Acc.frame (ha : R.Acc tr Rd Wr) (h : R.Pre) : ∀ i < 72, Rd (R.F + BitVec.ofNat 64 i) ∧ Wr (R.F + BitVec.ofNat 64 i) :=
  fun i hi ↦ ha.stk _ (frame_scratchRet (F := replFrame) (stack_ok h) (by unfold n replStack; omega) (by decide) i hi)

theorem Acc.read (ha : R.Acc tr Rd Wr) {a : BitVec 64} {m : Nat} (hm : m ≤ 2 ^ 64) (hr : (a, m) ∈ Replicate.reads (reg R.m0 .rdi) R.c) :
    ∀ i < m, Rd (a + BitVec.ofNat 64 i) := fun _ hi ↦ ha.reads _ hr _ (inRange_ofNat hi hm)

/-- The task loop's environment. -/
theorem Acc.env_in (ha : R.Acc tr Rd Wr) (h : R.Pre) (k t : Nat) (d : MachineData) : EnvIn Rd Wr (R.env k t d) :=
  EnvIn.of ⟨rwIn (ha.frame h), roIn (ro := [1, 2, 3, 4, 5, 6]) (by decide) (ha.read (by dsimp only; decide) (by simp [Replicate.reads])),
    roIn (ro := [1, 2, 3, 4, 5, 6]) (by decide) (ha.read (by dsimp only; decide) (by simp [Replicate.reads])),
    roIn (ro := [1, 2, 3, 4, 5, 6]) (by decide) (ha.read (by dsimp only; decide) (by simp [Replicate.reads])),
    roIn (ro := [1, 2, 3, 4, 5, 6]) (by decide) (ha.read (by dsimp only; decide) (by simp [Replicate.reads])),
    roIn (ro := [1, 2, 3, 4, 5, 6]) (by decide) (ha.read (by dsimp only; decide) (by simp [Replicate.reads])),
    roIn (ro := [1, 2, 3, 4, 5, 6]) (by decide) (ha.read (by dsimp only; decide) (by simp [Replicate.reads])), trivial⟩

omit [Host] in
/-- An environment with no region. -/
theorem nil_in (m : MachineData) : EnvIn Rd Wr (Env.ofMachine m []) := EnvIn.of trivial

end

end Run

end ProverX64V3Clmul.Ntt.Replicate
