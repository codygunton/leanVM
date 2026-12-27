module

public import ProverX64V3Clmul.Ntt.Replicate.FnPool
import ProverAsm.Heavy

/-!
# `source::replicate`'s contract from its parts (x86-64)

`fn_spec`: the entry (`entry`: the frame, `replicas = len / msg_len`, the closure's captures, `__tls_get_addr`),
`IN_TASK` and the split
(`task_spec`), the inline copy loop (`inline_path`) or the pool's path (`pool_path`: the lock, the dispatch, the locks'
release), each ending at `IN_TASK`'s clear, and the return (`done_spec`), which gives `Replicate.FnPost` (`RInv.post`).
-/

namespace ProverX64V3Clmul.Ntt.ReplicateFn

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Contract.Commit.TransformJobs
open ProverX64V3Clmul.Ntt.SourceReplicate (code)
open ProverX64V3Clmul.Ntt.Replicate (replStack)

public section

variable [Host] {k kt : Nat}

/-- **`source::replicate`'s contract**, its code and the task closure's placed, under its callees' contracts:
`__tls_get_addr` with `St`
bytes of stack, `memcpy` with `Smc` (at least the runtime's budget), and the pool's one contract at the closure's stack,
each below `replicate`'s `176`-byte frame in its `S` bytes. -/
theorem fn_spec (hp : Placed code k) (hpT : Placed ProverX64V3Clmul.Ntt.ReplicateClosure1Closure0.code kt)
    {rt : Runtime}
    {S : Nat} {cell tb : BitVec 64} {off : Nat} {St Smc : Nat} (htls : TlsGetAddrSpec rt St tb)
    (hplt : PltJmp "__tls_get_addr") (hSt : St + 176 ≤ S) (hmc : MemcpySpec Smc) (hbud : rt.budget ≤ Smc)
    (hd : DrainSpecMachine rt (replStack Smc) cell off) (hSd : replStack Smc + drainFrame + 176 ≤ S) :
    Replicate.FnSpec rt S cell tb off := by
  intro σ T pool wp sc numNtts firstRow held msgRows msgW htb hoff m hpre
  subst htb hoff
  let X : RX := ⟨S, σ, T, pool, wp, cell, sc, numNtts, held, msgRows, msgW, m⟩
  have h : X.Pre rt := hpre
  have hS : 176 ≤ X.S := by show 176 ≤ S; omega
  have hSmc : Smc + 176 ≤ X.S := by
    show Smc + 176 ≤ S
    unfold replStack at hSd
    omega
  have done : ∀ σ' lc st, AtDone k rt X σ' lc st → Eventually (step1 Host.exe) (Goal rt X firstRow) st :=
    fun _ _ _ hD ↦ done_spec hp h hS hD firstRow
  exact entry (X := X) hp h htls hplt hSt fun σ1 st hA ↦
    task_spec hp h hS hA
      (fun st' hG ↦ Eventually.bind (inline_path hp h hS hmc hSmc hG) fun st'' hD ↦ done σ1 _ st'' hD)
      fun st' hT hN hG ↦ Eventually.bind (pool_path hp hpT h hT hN hd hbud hSd hG) fun st'' ⟨σ', lc, hD⟩ ↦
        done σ' lc st'' hD

end

#guard_axioms ProverX64V3Clmul.Ntt.ReplicateFn.fn_spec

end ProverX64V3Clmul.Ntt.ReplicateFn
