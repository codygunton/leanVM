module

public import ProverX64V3Clmul.Execute.ExecOnce.PoolLater
public import ProverX64V3Clmul.Execute.ExecOnce.AtCommit
public import ProverX64V3Clmul.Execute.ExecOnce.SetupsKept
import ProverAsm.Heavy

/-!
# The pool of 2658 at Prove's return and at the next call, if the code after 2658 keeps it (x86-64)

**Scope.** The pinned shim's C entry, x86-64. At 2658 of `prove_execution` the build is at its end, and with two threads or more the pool is set up (`AtCommit`).

- **`AtCommit.pool_at_return`**: a later state `m'` that a new call can start from (`KeptState`), with the bytes of `TOPOLOGY`, `POOL` and the pool's word `Pool::workers` of 2658, has the same pool, ready;
- **`AtCommit.pool_at_next`**: then a next call finds both setups done, and the pool of `T` threads at the same address.

**Not proved: that a call returns with a proof, or that a state at such a return has these premises.** The commitment, the proof and the frees come after 2658, and their steps are premises here (`hk`, `ht`, `hp`, `hw`).
With one thread there is no pool, and nothing is said.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Hints (GPowHdr)

public section

variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {H M M' : BitVec 64 → Prop} {S k T : Nat} {tb pi pool wp : BitVec 64} {off : Nat} {x : ProverAsm.Statement.Input} {hold : List (BitVec 64 × Nat)} {a : BuildArgs}
  {m cut m' m'' : MachineData} {σ σ' σ'' : RtState} {sc : Scratches} {w : ProverAsm.Model.Witness.Columns.StackWitness} {st : MachineState} {t : Option GPowHdr} {rt : Runtime}

/-- **The pool of 2658 at a later kept state.** `hk`: a new call can start from `m'`. `ht`, `hp`, `hw`: the code from 2658 to `m'` left the bytes of `TOPOLOGY`, of `POOL` and of the pool's word `Pool::workers` as they were. -/
theorem AtCommit.pool_at_return (h : AtCommit b H S k tb off x pi hold a m cut σ T pool wp sc w st) (hT : 2 ≤ T) (hk : KeptState σ' tb off M' t m')
    (ht : ∀ q, InRange (addrOf topologyLabel) 24 q → m'.dmem.get? q = st.data.dmem.get? q) (hp : ∀ q, InRange (addrOf poolLabel) 16 q → m'.dmem.get? q = st.data.dmem.get? q)
    (hw : ∀ q, InRange (pool + BitVec.ofNat 64 poolWorkers) 8 q → m'.dmem.get? q = st.data.dmem.get? q) :
    SetupsSet m'.dmem ∧ ∃ sc', sc'.tbs 0 = tb ∧ sc'.off = off ∧ PoolReady σ' T pool wp (tb + addrOf workerIdDtpoffLabel) sc' m'.dmem := by
  obtain ⟨-, -, -, -, -, -, -, hP, -⟩ := h.packet
  exact hk.ready.pool_later hP hT ht hp hw

/-- **The pool of 2658 at the next call.** The premises of `pool_at_return` but for the pool's own word, and the steps between the two calls (`B`). `m''`: the next call's entry. -/
theorem AtCommit.pool_at_next (h : AtCommit b H S k tb off x pi hold a m cut σ T pool wp sc w st) (hT : 2 ≤ T) (hk : KeptState σ' tb off M' t m')
    (ht : ∀ q, InRange (addrOf topologyLabel) 24 q → m'.dmem.get? q = st.data.dmem.get? q) (hp : ∀ q, InRange (addrOf poolLabel) 16 q → m'.dmem.get? q = st.data.dmem.get? q)
    (hr : RtAt rt σ' m'.dmem) (hlk : LinkOk proveImageAll)
    (hx : ∀ r ∈ execOnly.readOnly, ∀ w ∈ proveImage.writable ++ proveImage.cells tb, ∀ q, InRange r.1 r.2 q → ¬ InRange w.1 w.2 q) (B : Between rt tb off M' σ' m' σ'' m'') :
    SetupsSet m''.dmem ∧ ∃ wp' sc', sc'.tbs 0 = tb ∧ sc'.off = off ∧ PoolReady σ'' T pool wp' (tb + addrOf workerIdDtpoffLabel) sc' m''.dmem := by
  obtain ⟨-, -, -, -, -, -, -, hP, -⟩ := h.packet
  obtain ⟨_, hk', -⟩ := hk.between hr hlk hx B
  have hs := hk.setupStatics hr hlk hx B
  exact hk'.ready.pool_addr_later hP hT (fun q hq ↦ (hs (topologyLabel, 24) (by decide +kernel) q hq).trans (ht q hq))
    fun q hq ↦ (hs (poolLabel, 16) (by decide +kernel) q hq).trans (hp q hq)

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.AtCommit.pool_at_return
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.AtCommit.pool_at_next
