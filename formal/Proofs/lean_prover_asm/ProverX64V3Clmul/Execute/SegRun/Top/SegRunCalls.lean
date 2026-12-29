module

public import Bridge.ProverX64V3Clmul.Code.Isa.RustcRustAlloc
public import ProverAsm.Runtime.X64.AllocLone
public import ProverX64V3Clmul.Execute.LibSpecs
public import ProverX64V3Clmul.Runtime.DfCalls
import ProverAsm.Runtime.X64.RustAlloc
import ProverAsm.Heavy

/-!
# The contracts that `segments::run` takes (x86-64)

- `SegRunCalls`: the contracts of the functions outside of the executor that `segments::run`, its claims, its merge and `finish` call, each at one stack depth. It has no
  contract of `posix_memalign`, `log10`, `__cxa_thread_atexit_impl`, a futex wake or `TOPOLOGY`'s setup;
- `SegRunCalls.alloc`, `SegRunCalls.withBudget`: its parts for a function that runs alone, and for the runtime whose budget is `S0`;
- `SegRunCalls.of_contracts`: from the runtime's contracts of the end statements.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.X64

@[expose] public section

/-- **The contracts that `segments::run` takes**: the C library's and Rust's allocator's at the stack `S0`, `POOL`'s setup and `Once::call`'s at `Si`, and the pool's dispatch
at `Sd`, for the calling thread's block `tb` and `SCRATCH` at the offset `off`. -/
structure SegRunCalls [Host] (rt : Runtime) (S0 Si Sd : Nat) (tb : BitVec 64) (off : Nat) : Prop where
  budget : rt.budget ≤ S0
  /-- The heap and the copies: the walks, the seeds, the link's table, the merge, `finish` and the drops. -/
  lib : LibSpecs rt S0
  /-- The merge and the checked iterations compare values. -/
  compare : BcmpSpecDf S0
  /-- `__rust_alloc`: the claims' blocks, the merge's and `finish`'s. It pushes one register and calls. -/
  rustAlloc : RustAllocSpec rt (S0 + 16)
  /-- The prologue and `finish` read thread-locals. -/
  tls : TlsGetAddrSpec rt S0 tb
  tlsPlt : PltJmp "__tls_get_addr"
  /-- The first dispatch of a process sets the pool up. -/
  pool : ProverX64V3Clmul.DispKit.PoolSpecDf rt Si tb off
  /-- `bounded_dlog`'s table, which the serial walk builds. -/
  once : OnceCallSpec rt Si
  /-- The segments' dispatch and `finish`'s. -/
  drain : DrainSpecMachine rt Sd (tb + addrOf workerIdDtpoffLabel) off

end

public section

variable [Host] {rt : Runtime} {S S' S0 Si Sd Sw off : Nat} {tb cell : BitVec 64}

/-- `__rust_alloc`'s contract with more stack. -/
theorem _root_.ProverAsm.Runtime.RustAllocSpec.up (h : RustAllocSpec rt S) (hle : S ≤ S') : RustAllocSpec rt S' := fun σ ↦
  Spec.weaken (h σ) (fun _ ⟨a, r⟩ ↦ ⟨RtPre.down hle a, r⟩) fun _ _ hm ⟨⟨σ', al⟩, d⟩ ↦ ⟨⟨σ', Allocated.up hm.1 hle al⟩, d⟩

/-- **The C library for a function that runs alone**, at the runtime whose budget is `S0`. -/
theorem SegRunCalls.alloc (h : SegRunCalls rt S0 Si Sd tb off) : AllocLib (rt.withBudget S0) tb :=
  ⟨⟨h.lib.memcpy, h.lib.memmove, h.lib.memset, h.compare⟩, h.tlsPlt, h.tls, h.lib.malloc, h.lib.calloc, h.lib.free, h.lib.realloc⟩

/-- **For the runtime whose budget is `S0`**: only `drain`'s contract reads the budget. -/
theorem SegRunCalls.withBudget (h : SegRunCalls rt S0 Si Sd tb off) : SegRunCalls (rt.withBudget S0) S0 Si Sd tb off where
  budget := Nat.le_refl _
  lib := ⟨h.lib.malloc, h.lib.calloc, h.lib.realloc, h.lib.free, h.lib.memcpy, h.lib.memmove, h.lib.memset⟩
  compare := h.compare
  rustAlloc := h.rustAlloc
  tls := h.tls
  tlsPlt := h.tlsPlt
  pool := h.pool
  once := h.once
  drain := h.drain.withBudget h.budget

/-- **From the runtime's contracts of the end statements**, at the C library's stack `S0` and the workers' `Sw`. `hra`: `__rust_alloc`'s placed code. -/
theorem SegRunCalls.of_contracts (h : RuntimeContracts rt S0 Sw tb cell off) (hdk : DfKept) (hra : ∃ k, Placed ProverX64V3Clmul.Isa.RustcRustAlloc.code k)
    (hi : S0 ≤ Si) (hd : S0 ≤ Sd) (hw : Sd ≤ Sw) : SegRunCalls rt S0 Si Sd tb off := by
  obtain ⟨_, hra⟩ := hra
  obtain ⟨⟨⟨hb, -⟩, rfl, hcpy, hmv, hms, hcmp, hmal, hcal, hre, hpm, hfree, -, htls, hplt, -, -, htopo, hpool, -⟩, hdr, honce⟩ := h
  have D : ProverX64V3Clmul.DispKit.DfCalls rt S0 Si Si tb off := .of_kept hdk hcmp (htopo.up hi) (hpool.up hi)
  exact ⟨hb, ⟨hmal, hcal, hre, hfree, hcpy, hmv, hms⟩, D.bcmp, RustAlloc.rust_alloc_spec hra (hmal.up (Nat.le_add_right _ _)) hpm (Nat.le_refl _), htls, hplt,
    ⟨hpool.up hi, D.pool⟩, honce Si, hdr Sd hd hw⟩

end

end ProverX64V3Clmul.Execute.SegRun.Top

#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.SegRunCalls.alloc
#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.SegRunCalls.withBudget
#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.SegRunCalls.of_contracts
