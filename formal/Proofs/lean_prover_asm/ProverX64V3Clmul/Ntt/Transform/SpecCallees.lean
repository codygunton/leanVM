module

public import ProverAsm.Commit.X64.RunLayers.Driver.Spec
public import ProverAsm.Commit.X64.TwiddleCorrect
public import ProverX64V3Clmul.Ntt.Transform.ValHoEntry
public import ProverX64V3Clmul.Ntt.HandOver.Spec
public import ProverX64V3Clmul.Ntt.Transpose.Spec
public import ProverX64V3Clmul.Ntt.Replicate.Spec
public import ProverX64V3Clmul.Ntt.ReplicateFn.Proof
public import ProverX64V3Clmul.Ntt.Transpose.ReserveSym
public import ProverX64V3Clmul.Ntt.Transform.ValGaEntry
public import ProverX64V3Clmul.Ntt.Gathered.Callees
public import ProverAsm.Runtime.Mono
public import Bridge.ProverAsm.Statement.Keccak.Contracts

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
  gathered passes' (`GatheredRunSpec`) from their closure's placement and its callees' (`Gathered.gathered_spec`,
  `Gathered.gatheredCallees_placed`), under the entry's facts of the closure's jump table (`Call.gaOk_of_entry`) and the
  linked executable's (`GatheredJtElf`). Every contract of the runtime comes from `RuntimeContracts` with `S0` bytes,
  raised to each callee's budget;
- `TransformStacks`: every stack bound of that theorem. `TransformStacks.of_fits` gives it from `TransformFits`, the
  leaf hash's stack inside the sink's, and the workers' stack, the one number that neither gives.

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

/-- **The stacks of `transform` and its callees fit**: `S` bytes for `transform`, `Ss` for the sink, `S0` for each of
the runtime's functions, `Sw` for a job on a worker's stack. Each `drain` is entered `8 + fsz` bytes below `transform`'s
entry RSP and takes `drainFrame` above its claims' stack:

- a gathered pass's claims take `Gathered.gatheredStack S0`, which holds the transpose's (`S0 + 360`) and `replicate`'s
  (`S0 + 64`) too;
- the deep pass's take `Deep.deepSd S0 Ss`: the sink's `Ss + 160`, or less than a gathered pass's;
- the hand-over's take `Ss + 32`, and `drain`'s contract asks at least the runtime's `S0` of it. -/
structure TransformStacks (S0 S Ss Sw : Nat) : Prop where
  passes : Gathered.gatheredStack S0 + drainFrame + 8 + fsz ≤ S
  sink : Ss + 160 + drainFrame + 8 + fsz ≤ S
  worker : Gathered.gatheredStack S0 ≤ Sw
  workerSink : Ss + 160 ≤ Sw
  runtime : S0 ≤ Ss + 32

/-- **The bounds from `TransformFits`**, a sink whose stack holds the leaf hash's (`leafHashStack`, a part of
`absorb`'s), and workers that give a job the sink's stack and the `160` bytes above it. -/
theorem TransformStacks.of_fits {S0 S Ss Sw : Nat} (hfit : TransformFits S Ss)
    (hSs : ProverAsm.Statement.Keccak.leafHashStack S0 ≤ Ss) (hSw : Ss + 160 ≤ Sw) : TransformStacks S0 S Ss Sw := by
  have h : S0 + 16640 ≤ Ss := by
    refine Nat.le_trans ?_ hSs
    unfold ProverAsm.Statement.Keccak.leafHashStack
    omega
  unfold TransformFits drainFrame at hfit
  refine ⟨?_, ?_, ?_, hSw, by omega⟩ <;> simp only [Gathered.gatheredStack, drainFrame, fsz] <;> omega

section
variable [Host] {k : Nat}

/-- **`transform` meets its contract at the entries that meet `TransformEntry`** (`TransformSpecAt`), with the gathered
passes' jump table (`gatheredJt`): `transform_spec_ho` with the transpose's closure's contract (`tlmSpec_placed`),
`replicate`'s (`replicateFnSpec_placed`), the gathered passes' closure's (`Gathered.gathered_spec`, its callees by
`Gathered.gatheredCallees_placed`), the hand-over closure's (`handOver_spec`) and the hand-over's entry facts
(`Call.hoOpen_of_entry`) from their code and the entry. The runtime's contracts are `hC`'s, `drain`'s at each job's
stack; the stack bounds are `hb`'s.

`helf`, the offsets of the gathered closure's jump table in the linked executable, is an obligation of the linked-host
checks (F2).

Open premises, each with its owner: `hdpF` (the deep pass's segment when the plan fuses rows, lane B); `hT` (the
trampoline's part of the linearizable route from the sink's realization, lane A). -/
theorem transform_spec_callees (hk : Placed AdditiveNttF64Transform.code k) {kT kF kQ kD kH kGa : Nat}
    (hpT : Placed TransposeLaneMajorClosure0Closure0.code kT) (hpF : Placed SourceReplicate.code kF)
    (hpQ : Placed ReplicateClosure1Closure0.code kQ)
    (hpD : Placed ProverX64V3Clmul.Ntt.DeepDeepPassClosure0.code kD)
    (hpH : Placed TwiddlesAdditiveNttF64Closure0.code kH) (hpGa : Placed RunClosure0.code kGa)
    (hpC : Gathered.CalleesPlaced) (hdf : DfKept) {rt : Runtime} {S0 S Ss Sw : Nat} {cell tb : BitVec 64} {off : Nat}
    (hC : RuntimeContracts rt S0 Sw tb cell off) (hb : TransformStacks S0 S Ss Sw) (helf : GatheredJtElf)
    (hdpF : ∀ c, Pre c → c.Of rt S Ss cell tb off → c.Meets (TransformEntry Host.exe rt S Ss cell gatheredJt) →
      c.plan.fusesRows = true → SegSpec k c.m0 c.Out c.heap (fact c c.pm) AtStop c1022 c1158)
    (hT : ∀ c, Pre c → c.Of rt S Ss cell tb off → ∀ x : HoLinW, c.HoLinOk x → c.HoRealIn x →
      ∀ g st w0 st', At2 k c.m0 fsz c.Out (c.heap 1231) c1231 (fact c c.pm 1231) g st →
        DispKit.AtDrain hoK k (c.kctx w0) c.hoN (Ss + 32) st.data st' →
        c.HoTramp (Ss + 32) x (c.hoRt st.data).1 (c.hoRt st.data).2 st'.data) :
    ProverAsm.Contract.Commit.TransformSpecAt (TransformEntry Host.exe rt S Ss cell gatheredJt) rt S Ss cell
      tb off := by
  obtain ⟨b1, b2, b3, b4, b5⟩ := hb
  have hga := Gathered.gatheredCallees_placed hpC hdf hC (Nat.le_refl _)
  obtain ⟨⟨_, hpR⟩, ⟨_, hpA⟩, ⟨_, hpG⟩, -, ⟨_, hpL⟩, ⟨_, hpL8⟩, ⟨_, hpL4⟩, ⟨_, hpL2⟩, ⟨_, hpW⟩⟩ := hpC
  obtain ⟨⟨hmc, -, hms, -, -, -, -, hpm, hfree, hw, htls, hplt, -, hcxa, -⟩, hdrain, -⟩ := hC
  -- the budgets, as numbers
  have g1 : 2384 ≤ Gathered.gatheredStack S0 := Nat.le_max_left _ _
  have g2 : S0 + 2248 ≤ Gathered.gatheredStack S0 := Nat.le_max_right _ _
  have d1 : S0 + 1896 ≤ Deep.deepSd S0 Ss := Nat.le_max_left _ _
  have d2 : Deep.deepSd S0 Ss ≤ max (Gathered.gatheredStack S0) (Ss + 160) := by unfold Deep.deepSd; omega
  have eSc : Deep.deepSc S0 Ss = Deep.deepSd S0 Ss - 160 := rfl
  have eSrg : Deep.deepSrg S0 Ss = Deep.deepSc S0 Ss - 56 := rfl
  have eRf : ProverAsm.Runtime.X64.ReservePcs.Rf = 128 := rfl
  have eT : Transpose.tlmStack (S0 + 128) = S0 + 360 := by simp only [Transpose.tlmStack, Transpose.tlmFrame]; omega
  have eR : Replicate.replStack S0 = S0 + 64 := by simp only [Replicate.replStack, Replicate.replFrame]; omega
  simp only [drainFrame, fsz] at b1 b2
  have hrl : Deep.RunLayersSpecD (Deep.deepSr S0 Ss) := runLayersD_placed hpL hpL8 hpL4 hpL2 hpW hmc
  have h0 : S0 + 8 + fsz ≤ S := by simp only [fsz]; omega
  have hSt : S0 ≤ S0 + 128 := Nat.le_add_right _ _
  exact transform_spec_ho (Sr := S0) (St := S0 + 128) (Sw := S0) (Sg := Gathered.gatheredStack S0) (S0 := S0)
    (Salloc := S0) hk htls hplt (by simp only [fsz]; omega) (hdrain _ (by omega) (by omega)).1
    (tlmSpec_placed hpT hpR hpA hpG hdf (hmc.up hSt) (hms.up hSt) (htls.up hSt) hplt (hcxa.up hSt) hpm hmc hfree
      (by omega)) hw (by simp only [drainFrame, fsz]; omega) h0
    (hdrain _ (by omega) b3).1 (fun _ htb ↦ Gathered.gathered_spec hpGa (htb ▸ hga) helf)
    (by simp only [drainFrame, fsz]; omega) hpD (htls.up (by omega)) (hms.up (by omega)) hpR hdf (hcxa.up (by omega))
    hpA hpG hpm hmc hfree (by simp only [Deep.Sres]; omega) hrl (hdrain _ (by omega) (by omega)).1
    (by simp only [drainFrame, fsz]; omega)
    (fun c hp hc ⟨_, _, _, hE⟩ ↦ c.gaOk_of_entry hp (by
      rw [hc.hexe, hc.hrt, hc.hS, hc.hSs, hc.hcell]
      exact hE)) hdpF
    (fun c hp hc ⟨ev, tb', _, hE⟩ ↦ by
      have hE' : c.EntryAt gatheredJt ev tb' := by
        rw [Call.EntryAt, hc.hexe, hc.hrt, hc.hS, hc.hSs, hc.hcell]
        exact hE
      have hd := hdrain (Ss + 32) b5 (by omega)
      exact c.hoOpen_of_entry hp hc hE' (HandOver.handOver_spec hpH) hw h0
        (by rw [hc.hrt, hc.hcell, hc.hoff]; exact hd.2) (by rw [hc.hrt, hc.hcell, hc.hoff]; exact hd.1) (hT c hp hc))
    (replicateFnSpec_placed hpF hpQ htls hplt (by simp only [fsz]; omega) hmc (by simp only [fsz]; omega)
      (hdrain _ (by omega) (by omega)).1 (by simp only [drainFrame, fsz]; omega) hw (by simp only [fsz]; omega))

end

#guard_axioms tlmSpec_placed
#guard_axioms replicateFnSpec_placed
#guard_axioms runLayersD_placed
#guard_axioms TransformStacks.of_fits
#guard_axioms transform_spec_callees

end

end ProverX64V3Clmul.Ntt.Transform
