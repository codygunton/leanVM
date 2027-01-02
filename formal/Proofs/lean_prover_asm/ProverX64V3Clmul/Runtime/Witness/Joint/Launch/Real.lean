import ProverX64V3Clmul.Runtime.Witness.Joint.Launch.Give
import ProverX64V3Clmul.Runtime.Witness.Joint.SegRunState
import ProverX64V3Clmul.Execute.Frozen.P06.EventsFixed
import ProverX64V3Clmul.Execute.Frozen.P06.EventsAtProve
import ProverAsm.Heavy

/-!
# The call of `segments::run` in a process with two threads

- `Real`: a call of `segments::run` on the witness's heap, its pool set up with two threads, and the facts on the host that the theorems from there on ask;
- **`real_exists`**: there is one on `ColdLib.host2`: the call that `execute_once` makes for a program of one `XOR`, from the built state of `SegCallBuilt.lean`.
-/

namespace ProverX64V3Clmul.Runtime.Witness.Joint.Launch

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.LibcWitness
open ProverAsm.Statement.TranscriptTier (Region InRegions)
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Witness.CallerCall ProverAsm.Witness.CallerProgram
open ProverAsm.Model.End.Repr (shimShape callRepr)
open ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute ProverX64V3Clmul.Execute.ExecOnce ProverX64V3Clmul.Execute.WalkMem ProverX64V3Clmul.Execute.SegRun.Top
open ProverX64V3Clmul.Execute.SegRun.Top.Serial (CallLib LaunchLib)

attribute [local instance high] instLabelsOfHost
attribute [local instance] shimShape

/-- **A call of `segments::run` on the witness's heap**, its pool set up with two threads. `tls`: the calling thread's storage; `off`: `SCRATCH`'s place in it. -/
structure Real [Host] (c : SegRun.Top.Ctx) (tls : BitVec 64) (off Sw : Nat) (P : PoolPlace) (l : Nat → BitVec 64 × Nat) : Prop where
  rt : c.rt = (wrt 1312).withBudget 1312
  stack : c.S = 8000
  threads : c.threads = 2
  start : Leave.StartPre c
  lib : CallLib c tls (tls + addrOf workerIdDtpoffLabel) off (7440 + SegRun.workerFrame)
  launch : LaunchLib c off 7440
  readsOff : ReadsOff c
  site : SiteFor c c.σ0 c.tb0 c.bl0 c.m0.dmem P l
  clear : WordAt c.m0.dmem (itOf c) 1 0
  tls0 : c.σ0.tls 0 = tls
  heap : ∃ hb ≤ 0x10300BD0, HeapInv c.σ0 c.m0.dmem hb
  /-- The image's read-only data is below the heap. -/
  low : ∀ q, InRegions segRunImageRegions q → q.toNat < 0x10000000
  topo : NoWrap (addrOf topologyLabel) 20
  aligned : ∀ q ∈ runRoData, (addrOf q.1).toNat % 16 = 0
  runtime : RuntimeContracts c.rt 1312 Sw tls (tls + addrOf workerIdDtpoffLabel) off
  df : ProverX64V3Clmul.DispKit.LibDf c.rt 1312 tls off
  list : ProverAsm.Contract.Prove.PlacedCode.ListPlaced
  linked : Frozen.P06.EventsLinked Frozen.P06.pinnedFns off
  worker : 7440 + SegRun.workerFrame ≤ Sw

section
variable [Host] {c : SegRun.Top.Ctx} {tls : BitVec 64} {off Sw : Nat} {P : PoolPlace} {l : Nat → BitVec 64 × Nat}

/-- No block that is live at the call has a byte of the image's read-only data. -/
theorem Real.old (R : Real c tls off Sw P l) : ∀ q, InRegions segRunImageRegions q → ∀ b ∈ c.σ0.live, ¬ InRange b.1 b.2 q := fun q hq b hb hin ↦ by
  obtain ⟨_, -, hi⟩ := R.heap
  have h1 := (hi.live b hb).1
  have h2 := (R.start.rt.2.2.1.2.2 b hb).2.1
  have h3 := R.low q hq
  have h4 := (ProverX64V3Clmul.Runtime.inRange_iff h2).1 hin
  have e : heapStart = 0x10000010 := rfl
  omega

end

/-- **There is such a call.** -/
theorem real_exists : ∃ (_ : Host) (c : SegRun.Top.Ctx) (tls : BitVec 64) (off Sw : Nat) (P : PoolPlace) (l : Nat → BitVec 64 × Nat), Real c tls off Sw P l := by
  let _ : Host := ProverAsm.Witness.ColdLib.host2
  obtain ⟨_⟩ := ProverAsm.Witness.WarmProve.end_exists
  obtain ⟨kp, cd, Sw, Q, hT⟩ := call_premises shaped_shim
  obtain ⟨k, ks, ke, km, m1, y, es, E⟩ := exec_premises_of Q
  obtain ⟨t0, j0, -, -, -, hpre, hheap, hrsp, hT'⟩ := ready_of Q E memcpy2 rfl (heapQ ProverAsm.Witness.ColdLib.hostFacts2).1 hT
  obtain ⟨t, j, c, R, H1, r, bl1, tab, -, -, -, -, ⟨L, F, -, hst, -, -, hpool, -, -⟩, -, -, -, -, -, htls, ⟨h1, h2, h3, W, hE⟩, hr, ⟨n1, n2, n3⟩, hh⟩ :=
    seg_call_low_meets E hpre hheap hrsp hT' rfl rfl rfl rfl
  have hu := n3 Q.warm
  obtain ⟨P, l, hS⟩ : ∃ P l, SiteFor c c.σ0 c.tb0 c.bl0 c.m0.dmem P l := by
    rcases hpool.pool hr with h | ⟨I, off', line, hC, -⟩
    · exact h
    · exact absurd hC.cold.once hu
  exact ⟨_, c, _, _, Sw, P, l, {
    rt := h1
    stack := h2
    threads := h3
    start := hst
    lib := L
    launch := F
    readsOff := hr
    site := hS
    clear := hpool.clear hr
    tls0 := htls
    heap := hh
    low := fun q ⟨g, hg, hq⟩ ↦ by
      obtain ⟨r', hr', hq'⟩ := (cov_segImage g hg).byte hq
      have hr2 : r' ∈ proveImage.fixed ∨ r' ∈ execOnly.readOnly := by
        simp only [execImage, Image.fixed, Image.readOnly, Image.loaderWords, Image.add, ProverAsm.Statement.tableRegions, List.map_append, List.mem_append] at hr' ⊢
        simp only [execOnly, List.map_nil, List.not_mem_nil, or_false, false_or] at hr' ⊢
        tauto
      have hr3 : r' ∈ entryImage.fixed := hr2.elim (fun hr ↦ proveAll_sub_entry.fixed (prove_sub_all.fixed hr)) fun hr ↦ List.mem_append_left _ (execOnly_sub_entry.readOnly hr)
      have := ProverAsm.Witness.LaterCall.region_lt ProverAsm.Witness.ColdLib.hostFacts2 (fun l hl ↦ ProverAsm.Witness.ColdLib.windows2 l hl) (List.mem_append_left _ hr3) hq'
      omega
    topo := n1
    aligned := n2
    runtime := h1 ▸ E.runtime.withBudget
    df := h1 ▸ .of_contracts ProverAsm.Witness.ColdLib.dfKept2 E.runtime.withBudget
    list := Q.list
    linked := Frozen.P06.eventsLinked_of Q.list Q.more Q.call.loaded
    worker := E.worker }⟩

#guard_axioms real_exists

end ProverX64V3Clmul.Runtime.Witness.Joint.Launch
