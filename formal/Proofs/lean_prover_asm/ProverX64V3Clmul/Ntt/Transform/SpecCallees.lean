module

public import ProverAsm.Commit.X64.RunLayers.Driver.Spec
public import ProverAsm.Commit.X64.TwiddleCorrect
public import ProverX64V3Clmul.Ntt.Transform.ValHoEntry
public import ProverX64V3Clmul.Ntt.Transform.ValDpEntry
public import ProverX64V3Clmul.Ntt.HandOver.Spec
public import ProverX64V3Clmul.Ntt.Transpose.Spec
public import ProverX64V3Clmul.Ntt.Replicate.Spec
public import ProverX64V3Clmul.Ntt.ReplicateFn.Proof
public import ProverX64V3Clmul.Ntt.Transpose.ReserveSym
public import ProverX64V3Clmul.Ntt.Transform.ValGaEntry
public import ProverX64V3Clmul.Ntt.Gathered.End

/-!
# `transform` meets its contract, the transpose's and the gathered passes' closures and `replicate` from their code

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
- `runLayersD_placed`: `run_layers`' contract with the direction flag clear, from its placements and
  `memcpy`'s contract;
- `transform_spec_callees`: `transform_spec_ho` with these two premises discharged, and the hand-over's (`Call.HoOpen`)
  from the entry's facts (`Call.hoOpen_of_entry`) and its closure's placement (`HandOver.handOver_spec`), and the
  gathered passes' (`GatheredRunSpec`) from their closure's placement and its callees' contracts
  (`Gathered.gathered_spec`, `Gathered.GatheredCallees`), under the entry's facts of the closure's jump table
  (`Call.gaOk_of_entry`) and the linked executable's (`GatheredJtElf`).

The conclusion is `TransformSpecAt` at `TransformEntry`: `transform`'s contract at the entries that meet the facts
`TransformPre` does not state. The trusted `TransformSpec` is NOT established, and nothing consumes it. Each caller
proves the entry's facts: `commit_keeping` (`Commit/X64/Keep/Entry.lean`, `keep_entry`) and the witness
(`Witness/CommitEntry.lean`, `transform_pre_entry`).

A `Line` is `64` bytes aligned to `64` (`lineBytes`): `pcs`'s `finish_grow` (`Std.RawVecInnerFinishGrow`) takes its
`posix_memalign` path, for a new block and for a grown one (`posix_memalign`, `memcpy`, `free`)
(`Runtime.X64.FinishGrowPcs`); `pcs`'s `do_reserve_and_handle` (`Std.AllocGlobal2`) is `lean_vm_core`'s code with
its labels renamed (`Runtime.X64.ReservePcs.pcs_copy`). Its two frames take `ReservePcs.Rf` bytes above the
allocator's `Salloc`.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.TransformJobs ProverAsm.Contract.Commit.TransformFacts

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

/-- **`run_layers`' contract at the deep pass's budget** `deepSr S0 Ss`, from its code, its closures' and `twiddle`'s,
and `memcpy`'s contract with `S0` bytes: `run_layers_spec_df`, whose bounds `S0 + 1688` and `1824` the budget covers.
What its precondition asks of a call (`memcpy`'s GOT slot off the buffer and the source, the stack arguments apart
from the buffer) the deep pass proves at its calls (`Deep.DCtx.Ok.layersPre`, `layersPreD`). -/
theorem runLayersD_placed [Host] {kL kL8 kL4 kL2 kW S0 Ss : Nat} (hpL : Placed AdditiveNttF64RunLayers.code kL)
    (hpL8 : Placed RunLayersClosure2.code kL8) (hpL4 : Placed RunLayersClosure3.code kL4)
    (hpL2 : Placed RunLayersClosure4.code kL2) (hpW : Placed AdditiveNttF64Twiddle.code kW) (hmc : MemcpySpec S0) :
    Deep.RunLayersSpecD (Deep.deepSr S0 Ss) :=
  ProverAsm.Commit.X64.RunLayers.Driver.run_layers_spec_df hpL hpL8 hpL4 hpL2
    (ProverAsm.Commit.X64.twiddle_correct hpW) hmc (by unfold Deep.deepSr Deep.deepSd; omega)
    (by unfold Deep.deepSr Deep.deepSd; omega)

section
variable [Host] {k : Nat}

/-- **`transform` meets its contract at the entries that meet `TransformEntry`** (`TransformSpecAt`), with the gathered
passes' jump table (`gatheredJt`): `transform_spec_ho` with the transpose's closure's contract (`tlmSpec_placed`),
`replicate`'s (`replicateFnSpec_placed`), the hand-over closure's (`handOver_spec`) and the hand-over's entry facts
(`Call.hoOpen_of_entry`) from their code and the entry. `replicate` runs in `transform`'s `S - fsz` bytes, with
`__tls_get_addr`'s `Sr` and the futex wake's `Sw`; `pcs`'s `do_reserve_and_handle` in the closures' `St` and
`deepSc S0 Ss`, above the allocator's `Salloc`; the hand-over's claims in `Ss + 32`; the deep pass's `run_layers`
in `deepSr S0 Ss`, above `memcpy`'s `S0` (`runLayersD_placed`).

The gathered passes' closure (`hpGa`) meets `GatheredRunSpec` with `Sg` bytes of stack from its callees' contracts
(`hga`); `helf`, the offsets of its jump table in the linked executable, is an obligation of the linked-host checks
(F2).

Open premises, each with its owner: `hTD` (the trampoline's part of the deep
pass's linearizable route when the plan fuses rows, lane B); `hT` (the trampoline's part of the hand-over's linearizable
route from the sink's realization, lane A). -/
theorem transform_spec_callees (hk : Placed AdditiveNttF64Transform.code k) {kT kR kF kQ kA kG kD kH : Nat}
    (hpT : Placed TransposeLaneMajorClosure0Closure0.code kT)
    (hpR : Placed ProverX64V3Clmul.Runtime.Register.code kR) (hpF : Placed SourceReplicate.code kF)
    (hpA : Placed ProverX64V3Clmul.Std.AllocGlobal2.code kA)
    (hpG : Placed ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code kG)
    (hpQ : Placed ReplicateClosure1Closure0.code kQ)
    (hpD : Placed ProverX64V3Clmul.Ntt.DeepDeepPassClosure0.code kD)
    (hpH : Placed TwiddlesAdditiveNttF64Closure0.code kH)
    {kL kL8 kL4 kL2 kW : Nat} (hpL : Placed AdditiveNttF64RunLayers.code kL)
    (hpL8 : Placed RunLayersClosure2.code kL8) (hpL4 : Placed RunLayersClosure3.code kL4)
    (hpL2 : Placed RunLayersClosure4.code kL2) (hpW : Placed AdditiveNttF64Twiddle.code kW)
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
    {kGa Scg Srg S0g Swg : Nat} (hpGa : Placed RunClosure0.code kGa)
    (hga : Gathered.GatheredCallees rt Sg cell tb off Scg Srg S0g Swg) (helf : GatheredJtElf)
    (hSg : Sg + drainFrame + 8 + fsz ≤ S)
    {S0 : Nat} (hmcD : MemcpySpec S0)
    (htlsD : TlsGetAddrSpec rt (Deep.deepSc S0 Ss) tb) (hsetD : MemsetSpec (Deep.deepSc S0 Ss))
    (hcxaD : CxaThreadAtexitSpec rt (Deep.deepSrg S0 Ss))
    (hresD : Deep.Sres Salloc ProverAsm.Runtime.X64.ReservePcs.Rf ≤ Deep.deepSc S0 Ss)
    (hdd : DrainSpecRaceFree rt (Deep.deepSd S0 Ss) cell off) (hSdp : Deep.deepSd S0 Ss + drainFrame + 8 + fsz ≤ S)
    (hdlD : DrainSpecLinearizable rt (Deep.deepSd S0 Ss) cell off)
    (hTD : ∀ c, Pre c → c.Of rt S Ss cell tb off → c.plan.fusesRows = true → ∀ x : HoLinW, c.HoLinOk x →
      c.HoRealIn x → ∀ ev tb g st w0 st', c.DpTab ev tb →
        At2 k c.m0 fsz c.Out (c.heap 1022) c1022 (fact c c.pm 1022) g st →
        DispKit.AtDrain dpK k (c.kctx w0) c.dpN (Deep.deepSd S0 Ss) st.data st' →
        c.DpTramp ev tb (Deep.deepSd S0 Ss) x (c.hoRt st.data).1 (c.hoRt st.data).2 st'.data)
    (hdl : DrainSpecLinearizable rt (Ss + 32) cell off) (hrf : DrainSpecRaceFree rt (Ss + 32) cell off)
    (hT : ∀ c, Pre c → c.Of rt S Ss cell tb off → ∀ x : HoLinW, c.HoLinOk x → c.HoRealIn x →
      ∀ g st w0 st', At2 k c.m0 fsz c.Out (c.heap 1231) c1231 (fact c c.pm 1231) g st →
        DispKit.AtDrain hoK k (c.kctx w0) c.hoN (Ss + 32) st.data st' →
        c.HoTramp (Ss + 32) x (c.hoRt st.data).1 (c.hoRt st.data).2 st'.data)
    {Smc : Nat} (hmc : MemcpySpec Smc) (hSmc : Smc + 176 ≤ S - fsz)
    (hdr : DrainSpecRaceFree rt (Replicate.replStack Smc) cell off)
    (hSdr : Replicate.replStack Smc + drainFrame + 176 ≤ S - fsz) (hSrr : Sr + 176 ≤ S - fsz)
    (hSwr : Sw + 176 ≤ S - fsz) :
    ProverAsm.Contract.Commit.TransformSpecAt (TransformEntry Host.exe rt S Ss cell gatheredJt) rt S Ss cell
      tb off := by
  have hrl : Deep.RunLayersSpecD (Deep.deepSr S0 Ss) := runLayersD_placed hpL hpL8 hpL4 hpL2 hpW hmcD
  have hdpF : ∀ c, Pre c → c.Of rt S Ss cell tb off → c.Meets (TransformEntry Host.exe rt S Ss cell gatheredJt) →
      c.plan.fusesRows = true → SegSpec k c.m0 c.Out c.heap (fact c c.pm) AtStop c1022 c1158 :=
    seg_dpF_of_entry hk hpD htlsD hplt hsetD hpR hdf hcxaD hpA hpG hpm hmcA hfree hresD hrl hw hSdp hSw hdlD hdd hTD
  exact transform_spec_ho hk htls hplt hSr hd
    (tlmSpec_placed hpT hpR hpA hpG hdf hmcT hmsT htlsT hplt hcxa hpm hmcA hfree hSA) hw hSd hSw
    hdg (fun _ htb ↦ Gathered.gathered_spec hpGa (htb ▸ hga) helf) hSg hpD htlsD hsetD hpR hdf hcxaD hpA hpG hpm hmcA
    hfree hresD hrl hdd hSdp
    (fun c hp hc ⟨_, _, _, hE⟩ ↦ c.gaOk_of_entry hp (by
      rw [hc.hexe, hc.hrt, hc.hS, hc.hSs, hc.hcell]
      exact hE)) hdpF
    (fun c hp hc ⟨ev, tb', _, hE⟩ ↦ by
      have hE' : c.EntryAt gatheredJt ev tb' := by
        rw [Call.EntryAt, hc.hexe, hc.hrt, hc.hS, hc.hSs, hc.hcell]
        exact hE
      exact c.hoOpen_of_entry hp hc hE' (HandOver.handOver_spec hpH) hw hSw
        (by rw [hc.hrt, hc.hcell, hc.hoff]; exact hdl) (by rw [hc.hrt, hc.hcell, hc.hoff]; exact hrf) (hT c hp hc))
    (replicateFnSpec_placed hpF hpQ htls hplt hSrr hmc hSmc hdr hSdr hw hSwr)

end

#guard_axioms tlmSpec_placed
#guard_axioms replicateFnSpec_placed
#guard_axioms runLayersD_placed
#guard_axioms transform_spec_callees

end

end ProverX64V3Clmul.Ntt.Transform
