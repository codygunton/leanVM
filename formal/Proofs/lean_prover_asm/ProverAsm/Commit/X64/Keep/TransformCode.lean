module

public import ProverAsm.Commit.X64.Keep.CommitCode
public import ProverAsm.Commit.X64.Keep.StackBudget
public import ProverAsm.Runtime.X64.BcmpDf
public import ProverAsm.Runtime.X64.Budget
public import ProverX64V3Clmul.Ntt.Transform.Whole
import ProverX64V3Clmul.Ntt.Transpose.ReserveCall
import ProverAsm.Heavy

/-!
# `transform`'s contract at the commitment's stacks, from the placed code and the runtime's contracts

- `transform_parts`: all that `transform`'s run takes beside its precondition (`WholeParts`), from the caller's host
  (`CommitCode`), the runtime's contracts (`RuntimeContracts`) and the stacks of `StackBudget.lean`. It asks that the
  runtime's budget is the contracts' own; `RuntimeContracts.withBudget` gives a runtime for which it is.
- `transform_code`: `TransformSpecOnce` at these stacks.

One premise has no proof here, `BcmpSpecDf`: `bcmp` leaves the direction flag clear. `BcmpSpec` does not say it. No code
of `transform` calls `bcmp`. The machine's step for a memory function speaks of all four, so the lone worker's run takes
the contract of each.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Contract.Commit (TransformSpecOnce)
open ProverX64V3Clmul.Ntt.Transform (WholeParts TransformStops TransformSpecOnceTo transform_once transform_onceTo)
open ProverX64V3Clmul.Runtime.ReservePcsSeg (growCalls)

public section

section
variable [Host] {rt : Runtime} {S0 Sw : Nat} {cell tb : BitVec 64} {off : Nat} {k : Nat}

/-- **The parts of `transform`** at the commitment's stacks: `__tls_get_addr`, `memcpy` and the rest of the library with
`S0` bytes, the transpose's callees with the 128 of `do_reserve_and_handle` more, a claim with `jobStack S0`. -/
theorem transform_parts (hC : CommitCode)
    (hk : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.AdditiveNttF64Transform.code k)
    (hR : RuntimeContracts rt S0 Sw tb cell off) (hb : rt.budget = S0) (hbc : BcmpSpecDf S0) (hSw : jobStack S0 ≤ Sw) :
    WholeParts rt (transformStack S0) (sinkStack S0) cell tb off k S0 (S0 + 128) (jobStack S0) S0 := by
  subst hb
  obtain ⟨⟨-, -, hmc, hmv, hms, -, hmal, hcal, hrea, hpma, hfree, -, htls, hplt, -, hcxa, -⟩, hdr, -⟩ := hR
  obtain ⟨-, hj, ht, -⟩ := commit_fits (Nat.le_refl rt.budget) hSw (Nat.le_refl _)
  obtain ⟨_, hkr⟩ := hC.register
  obtain ⟨_, hka⟩ := hC.allocGlobal
  obtain ⟨_, hkf⟩ := hC.finishGrow
  have h1 : rt.budget ≤ rt.budget + 128 := Nat.le_add_right _ _
  have h2 := ht.transpose
  have h3 := ht.claim
  have h4 := hj.gathered
  exact {
    code := hk
    tile := hC.transpose
    run := hC.gathered
    handOver := hC.handOver
    deepTask := hC.deepRow
    replicate := hC.replicate
    replTask := hC.replicateRow
    register := hC.register
    alloc := hC.allocGlobal
    finish := hC.finishGrow
    numeric := hC.num
    tls := htls
    tlm := ⟨hmc.up h1, hms.up h1, htls.up h1, hplt, fun σ m hm =>
      ProverX64V3Clmul.Runtime.Register.register_specR hkr (C := ProverAsm.Runtime.X64.Conf.all)
        (hcxa.up h1).toR .atStop σ m ⟨hm, .all⟩,
      ProverX64V3Clmul.Ntt.Transpose.ReserveCall.reserve_lines hka hkf hpma hmc hfree (Nat.le_refl _)⟩
    lib := ⟨⟨hmc, hmv, hms, hbc⟩, hplt, htls, hcxa, hpma, hmal, hcal, hfree, hrea⟩
    drain := hdr _ hj.runtime hj.workers
    drainRepl := hdr _ hj.replicate hj.replicateWorkers
    memcpy := hmc
    tlmStack := by
      have h5 : ProverX64V3Clmul.Ntt.Transpose.tlmStack (rt.budget + 128) =
          ProverX64V3Clmul.Ntt.Transpose.tlmFrame + 56 + (rt.budget + 128) := rfl
      have h6 : ProverX64V3Clmul.Ntt.Transpose.tlmFrame = 176 := rfl
      omega
    claimStack := h3
    replRoom := Nat.le_refl _
    replTls := ht.replicateCall
    replBound := ht.replicate
    sinkStack := hj.deep
    room := h4 }

/-- **`transform`'s contract at the commitment's stacks.** -/
theorem transform_code (hC : CommitCode) (hR : RuntimeContracts rt S0 Sw tb cell off) (hb : rt.budget = S0)
    (hbc : BcmpSpecDf S0) (hSw : jobStack S0 ≤ Sw) :
    TransformSpecOnce InHole rt (transformStack S0) (sinkStack S0) cell tb off :=
  let ⟨_, hk⟩ := hC.transform
  transform_once (fun _ h => h) (transform_parts hC hk hR hb hbc hSw)

/-- **`transform`'s contract at the commitment's stacks, with its stops named**: the sink's refused allocations `calls`, and a refused
`posix_memalign` of `finish_grow`, placed at `kg`. -/
theorem transform_named {kg : Nat} (hkg : NativeRustcX64.Placed ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code kg)
    {calls : List LibSite} (hc : AllocExits calls) (hC : CommitCode) (hR : RuntimeContracts rt S0 Sw tb cell off)
    (hb : rt.budget = S0) (hbc : BcmpSpecDf S0) (hSw : jobStack S0 ≤ Sw) :
    TransformSpecOnceTo (ClaimStop (growCalls kg ++ calls)) (ClaimNull calls) InHole rt (transformStack S0) (sinkStack S0) cell tb off :=
  let ⟨_, hk⟩ := hC.transform
  transform_onceTo (.named hkg hc) (fun _ h => h) (transform_parts hC hk hR hb hbc hSw)

end

end

#guard_axioms transform_parts
#guard_axioms transform_named
#guard_axioms transform_code

end ProverAsm.Commit.X64.Keep
