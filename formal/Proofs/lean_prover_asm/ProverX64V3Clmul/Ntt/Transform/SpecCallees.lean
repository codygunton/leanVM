module

public import ProverX64V3Clmul.Ntt.Transform.SpecHo
public import ProverX64V3Clmul.Ntt.Transpose.Spec
public import ProverX64V3Clmul.Ntt.Replicate.Spec
public import ProverX64V3Clmul.Ntt.ReplicateFn.Proof
public import ProverX64V3Clmul.Ntt.Transpose.ReserveSym

/-!
# `transform` meets its contract, the transpose's closure and `replicate` from their code

`transform_spec_ho` takes two contracts of `transform`'s callees as premises: the transpose's task closure's
(`Transpose.TlmSpec`) and `source::replicate`'s (`ReplicateFnSpec`). Both have machine proofs from their code's
placement (`Transpose.tlm_spec`, `ReplicateFn.replicateFn_spec`); this module composes them.

- `tlmSpec_placed`: `TlmSpec` from the closure's placement and its callees: `memcpy`, `memset`,
  `__tls_get_addr` and its PLT entry, `register` (`Runtime.Register.register_spec`, from its placement and
  `__cxa_thread_atexit_impl`'s contract) and `pcs`'s copy of `do_reserve_and_handle` on `Vec<Line>`
  (`Transpose.reserve_spec`, from the placements of that copy and of its `finish_grow` and the contracts of
  `posix_memalign`, `memcpy` and `free`, each with `Salloc` bytes of stack);
- `replicateFnSpec_placed`: `ReplicateFnSpec` from `replicate`'s placement and its task closure's
  (`Replicate.repl_spec`), with `__tls_get_addr`, `memcpy`, `drain` (race-free) and the futex wake;
- `transform_spec_callees`: `transform_spec_ho` with these two premises discharged.

A `Line` is `64` bytes aligned to `64` (`lineBytes`): `pcs`'s `finish_grow` (`Std.RawVecInnerFinishGrow`) takes its
`posix_memalign` path, for a new block and for a grown one (`posix_memalign`, `memcpy`, `free`)
(`Runtime.X64.FinishGrowPcs`); `pcs`'s `do_reserve_and_handle` (`Std.AllocGlobal2`) is `lean_vm_core`'s code with
its labels renamed (`Runtime.X64.ReservePcs.pcs_copy`). Its two frames take `ReservePcs.Rf` bytes above the
allocator's `Salloc`.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 hiding rcAddr
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.TransformJobs

@[expose] public section

section
variable [Host]

/-- **The transpose's task closure meets its contract** from its placement, the placements of `register`, of
`pcs`'s `do_reserve_and_handle` and of its `finish_grow`, and the contracts of its other callees, each with `St`
bytes of stack; the allocator's `posix_memalign`, `memcpy` and `free` with `Salloc` bytes, `ReservePcs.Rf` below
`St`. -/
theorem tlmSpec_placed {kT kR kA kG : Nat} (hpT : Placed TransposeLaneMajorClosure0Closure0.code kT)
    (hpR : Placed ProverX64V3Clmul.Runtime.Register.code kR) (hpA : Placed ProverX64V3Clmul.Std.AllocGlobal2.code kA)
    (hpG : Placed ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code kG) (hdf : DfKept) {rt : Runtime} {St : Nat}
    {tb : BitVec 64} {off : Nat} (hmc : MemcpySpec St) (hms : MemsetSpec St) (htls : TlsGetAddrSpec rt St tb)
    (hplt : PltJmp "__tls_get_addr") (hcxa : CxaThreadAtexitSpec rt St) {Salloc : Nat}
    (hpm : PosixMemalignSpec rt Salloc) (hmcA : MemcpySpec Salloc) (hfree : FreeSpec rt Salloc)
    (hSA : Salloc + ProverAsm.Runtime.X64.ReservePcs.Rf ≤ St) :
    Transpose.TlmSpec rt St tb off :=
  Transpose.tlm_spec hpT
    ⟨hmc, hms, htls, hplt, ProverX64V3Clmul.Runtime.Register.register_spec hpR hdf hcxa,
      Transpose.reserve_spec hpA hpG hpm hmcA hfree hSA⟩

/-- **`source::replicate` meets its contract** from its placement and its task closure's, under
`__tls_get_addr` with `St` bytes of stack, `memcpy` with `Smc`, `drain` with the closure's stack and the futex
wake with `Sw`, each below `replicate`'s frame in its `S` bytes. -/
theorem replicateFnSpec_placed {kF kQ : Nat} (hpF : Placed SourceReplicate.code kF)
    (hpQ : Placed ReplicateClosure1Closure0.code kQ) {rt : Runtime} {S : Nat} {cell tb : BitVec 64}
    {off St Smc Sw : Nat} (htls : TlsGetAddrSpec rt St tb) (hplt : PltJmp "__tls_get_addr") (hSt : St + 176 ≤ S)
    (hmc : MemcpySpec Smc) (hSmc : Smc + 176 ≤ S)
    (hd : DrainSpecRaceFree rt (Replicate.replStack Smc) cell off)
    (hSd : Replicate.replStack Smc + drainFrame + 176 ≤ S) (hw : FutexWakeSpec Sw) (hSw : Sw + 176 ≤ S) :
    ReplicateFnSpec rt S cell tb off :=
  ReplicateFn.replicateFn_spec hpF htls hplt hSt hmc hSmc (Replicate.repl_spec hpQ hmc) hd hSd hw hSw

end

section
variable [Host] {k : Nat}

/-- **`transform` meets its contract**, `transform_spec_ho` with the transpose's closure's contract
(`tlmSpec_placed`) and `replicate`'s (`replicateFnSpec_placed`) from their code. Open: as `transform_spec_ho`
(`hdpF`, `hrl`, `hgr`, `hopen`). `replicate` runs in `transform`'s `S - fsz` bytes, with `__tls_get_addr`'s `Sr` and the
futex wake's `Sw`; `pcs`'s `do_reserve_and_handle` in the closures' `St` and
`deepSc S0 Ss`, above the allocator's `Salloc`. -/
theorem transform_spec_callees (hk : Placed AdditiveNttF64Transform.code k) {kT kR kF kQ kA kG kD : Nat}
    (hpT : Placed TransposeLaneMajorClosure0Closure0.code kT)
    (hpR : Placed ProverX64V3Clmul.Runtime.Register.code kR) (hpF : Placed SourceReplicate.code kF)
    (hpA : Placed ProverX64V3Clmul.Std.AllocGlobal2.code kA)
    (hpG : Placed ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code kG)
    (hpQ : Placed ReplicateClosure1Closure0.code kQ)
    (hpD : Placed ProverX64V3Clmul.Ntt.DeepDeepPassClosure0.code kD)
    (hdf : DfKept) {rt : Runtime} {S Ss : Nat}
    {cell tb : BitVec 64} {off : Nat} {Sr St Sw : Nat} (htls : TlsGetAddrSpec rt Sr tb)
    (hplt : PltJmp "__tls_get_addr") (hSr : Sr + fsz ≤ S)
    (hd : DrainSpecRaceFree rt (Transpose.tlmStack St) cell off)
    (hmcT : MemcpySpec St) (hmsT : MemsetSpec St) (htlsT : TlsGetAddrSpec rt St tb)
    (hcxa : CxaThreadAtexitSpec rt St)
    {Salloc : Nat} (hpm : PosixMemalignSpec rt Salloc) (hmcA : MemcpySpec Salloc) (hfree : FreeSpec rt Salloc)
    (hSA : Salloc + ProverAsm.Runtime.X64.ReservePcs.Rf ≤ St)
    (hw : FutexWakeSpec Sw) (hSd : Transpose.tlmStack St + drainFrame + 8 + fsz ≤ S) (hSw : Sw + 8 + fsz ≤ S)
    {Sg : Nat} (hdg : DrainSpecRaceFree rt Sg cell off)
    (hgr : ∀ tbs : Nat → BitVec 64, tbs 0 = tb → GatheredRunSpec rt Sg cell tbs off)
    (hSg : Sg + drainFrame + 8 + fsz ≤ S)
    {S0 : Nat} (htlsD : TlsGetAddrSpec rt (Deep.deepSc S0 Ss) tb) (hsetD : MemsetSpec (Deep.deepSc S0 Ss))
    (hcxaD : CxaThreadAtexitSpec rt (Deep.deepSrg S0 Ss))
    (hresD : Deep.Sres Salloc ProverAsm.Runtime.X64.ReservePcs.Rf ≤ Deep.deepSc S0 Ss)
    (hrl : Deep.RunLayersSpecD (Deep.deepSr S0 Ss))
    (hdd : DrainSpecRaceFree rt (Deep.deepSd S0 Ss) cell off) (hSdp : Deep.deepSd S0 Ss + drainFrame + 8 + fsz ≤ S)
    (hdpF : ∀ c, Pre c → c.Of rt S Ss cell tb off → c.plan.fusesRows = true →
      SegSpec k c.m0 c.Out c.heap (fact c c.pm) AtStop c1022 c1158)
    {Sh Swh : Nat} (hopen : ∀ c, Pre c → c.Of rt S Ss cell tb off → c.HoOpen k Sh Swh)
    {Smc : Nat} (hmc : MemcpySpec Smc) (hSmc : Smc + 176 ≤ S - fsz)
    (hdr : DrainSpecRaceFree rt (Replicate.replStack Smc) cell off)
    (hSdr : Replicate.replStack Smc + drainFrame + 176 ≤ S - fsz) (hSrr : Sr + 176 ≤ S - fsz)
    (hSwr : Sw + 176 ≤ S - fsz) :
    TransformSpec rt S Ss cell tb off :=
  transform_spec_ho hk htls hplt hSr hd
    (tlmSpec_placed hpT hpR hpA hpG hdf hmcT hmsT htlsT hplt hcxa hpm hmcA hfree hSA) hw hSd hSw
    hdg hgr hSg hpD htlsD hsetD hpR hdf hcxaD hpA hpG hpm hmcA hfree hresD hrl hdd hSdp hdpF hopen
    (replicateFnSpec_placed hpF hpQ htls hplt hSrr hmc hSmc hdr hSdr hw hSwr)

end

#guard_axioms tlmSpec_placed
#guard_axioms replicateFnSpec_placed
#guard_axioms transform_spec_callees

end

end ProverX64V3Clmul.Ntt.Transform
