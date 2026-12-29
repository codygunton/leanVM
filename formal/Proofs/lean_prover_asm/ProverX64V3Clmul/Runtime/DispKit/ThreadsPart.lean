module

public import ProverX64V3Clmul.Runtime.DispKit.Spec

/-!
# Part of `Threads` (x86-64)

Declarations of `ProverX64V3Clmul.Runtime.DispKit.Threads`:
`AtPoolT`.
-/

namespace ProverX64V3Clmul.DispKit

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym ProverAsm.Runtime
open ProverX64V3Clmul.Runtime (PubOff keepsOff keepsOff_none wroteAt wroteAt_get)
open ProverX64V3Clmul.Runtime.WakeLoop (WakeRegs WakeCode WakeCodeG)
open ProverX64V3Clmul.Trace (eval_load add_ofNat_zero add_ofInt_zero writesIn get?_of_unwritten
  apart_of_not_inRange apart_symm)
open ProverX64V3Clmul.Pool.GPowers (keepsAll reg_of_keepsAll)

@[expose] public section

section
variable [Host]

/-- **At `POOL`'s test** (directive `pool`), two tasks and two threads at least: `AtPool` without a
`HeadCode`. -/
structure AtPoolT (K : DispSite) (pool : Nat) (rs : List (Reg64 × Sym)) (k : Nat) (c : DispCtx)
    (n : Nat) (d0 : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + pool)
  n2 : 2 ≤ n
  T2 : 2 ≤ c.X.T
  rsp : rspOf st.data = c.base + 16#64
  df : st.data.df = false
  keep : PubKeep K c K.hslots d0 st.data.dmem
  pool : ∀ q, 2 ≤ c.X.T → PoolMem c.X.p c.X.wp c.X.T d0.dmem q →
    st.data.dmem.get? q = d0.dmem.get? q
  regs : ∀ r ∈ rs, reg st.data r.1 = r.2.eval (K.headEnv c d0)
  /-- The job's environment in `DispSite.dataR`. -/
  dat : ∀ r, K.dataR = some r → reg st.data r = K.e c

end

end

end ProverX64V3Clmul.DispKit
