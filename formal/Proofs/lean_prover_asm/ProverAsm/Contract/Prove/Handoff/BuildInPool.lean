module

public import ProverAsm.Contract.Prove.Handoff.ExecutionInCuts
import all ProverAsm.Contract.Prove.Handoff.ExecutionInCuts
import all ProverAsm.Contract.Prove.Handoff.Retained
import ProverAsm.Contract.Prove.Handoff.RetainedAll
import ProverAsm.Contract.Prove.Handoff.WindowRun
import ProverAsm.Contract.Prove.LateBuild
import ProverAsm.Contract.Prove.ColdFinal
import ProverAsm.Bus.X64.Fams.F
import ProverAsm.Heavy

/-!
# The pool at the build's end, in the chain of its cuts (x86-64)

`PoolOn` has a state at 2656 for the pool, with no place in the chain of `BuildInCuts`. Here the pool is at the chain's own state at 2656.

- `PoolUpAt2656`: a pool that is ready, with its placement and `IN_TASK` clear; `RetainedCut.pool`: what the process keeps at 2656 has it, for each start;
- **`build_inPool`** (`BuildInPool`): with a pool at 118, or with one thread, the chain's state at 2656 comes from that pool by one `DispatchRt` with the build's freed blocks (`ProgressCut`); with no
  pool and two threads or more, the chain has the pool that this run set up.

**Not said**: `BuildInPool` is from 118 on; the path of the whole call (`prove_passes`) has `RetainedCut`, so the ready pool, but not the `DispatchRt` from 118.
-/

namespace ProverAsm.Contract.Prove.Handoff

open NativeRustcX64 LeanVM LeanVM.Protocol.Verifier LeanVM.Semantics LeanVM.Extraction LeanVM.Prover
open ProverAsm.Contract.Bus.LayoutDrop (layoutBlocks)
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Build.X64 (GPowTablesAt gPowBlocks gPowTablesLabel)
open ProverAsm.Commit.X64.Ood.Entry (LendOff)
open ProverAsm.Statement.Commit (off)
open ProverAsm.Contract.Prove.PlacedCode (RunCode)
open ProverAsm.Model.End (HeapBlock)
open ProverAsm.Model.End.Repr (shimRepr)
open ProverX64V3Clmul.Shim.ProveExec (hF At69 LayoutPre headRepr_run prove_head)
open ProverX64V3Clmul.DispKit (Runs Can)
open NativeRustc.ElfWitness (Sizes FlatSec)
open ProverAsm.Layout.X64.Build.S4 (WarmCall ColdCall WarmDone ColdDone)
open ProverX64V3Clmul.Runtime (holeRt)
open scoped List

@[expose] public section

/-- **A pool at the build's end**: it is ready, with its placement, and `IN_TASK` is clear. -/
def PoolUpAt2656 [Kraken.Labels] (tb : BitVec 64) (tlsOff : Nat) (m : MachineData) : Prop :=
  ∃ σ T pool wp sc, sc.tbs 0 = tb ∧ sc.off = tlsOff ∧ PoolReady σ T pool wp (tb + addrOf workerIdDtpoffLabel) sc m.dmem ∧
    PoolPlacementAt σ T pool wp (tb + addrOf workerIdDtpoffLabel) sc m.dmem ∧ ProverAsm.Runtime.WordAt m.dmem (tb + addrOf inTaskDtpoffLabel) 1 0

/-- **`BuildInCuts` with the pool's part of the run at its state at 2656.** With a pool at 118, or with one thread: that pool, and at 2656 the runtime after one `DispatchRt` from it
(`ProgressCut`). With no pool and two threads or more: `BuildInCuts`, whose `RetainedCut` has the pool that this run set up (`RetainedCut.pool`). -/
def BuildInPool [Host] (rt : Runtime) (S Si k : Nat) (σ : RtState) (M : BitVec 64 → Prop) (tb : BitVec 64) (tlsOff : Nat) (x : ProverAsm.Statement.Input)
    (pi : BitVec 64) (hold : List (BitVec 64 × Nat)) (a : BuildArgs) (m : MachineData) (L D : List MachineState) : Prop :=
  (∃ T pool wp sc, sc.tbs 0 = tb ∧ sc.off = tlsOff ∧ BuildPreHeld rt S σ T pool wp (tb + addrOf workerIdDtpoffLabel) tb sc proveBuildLoc (onFoot a m) m ∧
    PoolPlacementAt σ T pool wp (tb + addrOf workerIdDtpoffLabel) sc m.dmem ∧
    CutsFills (BuildStop rt k tb tlsOff m) k (fun d ↦ ∃ σw, WindowAt rt S σ σw tb tlsOff a m d)
      (fun d d' ↦ ProverAsm.Statement.Commit.KsAt d'.dmem (stateBase d) (keccakInputsOf a.blocks (shape a).n).toList)
      (WarmCall FailStop (holeRt rt m.dmem) (S - 8) (tb + addrOf workerIdDtpoffLabel) tb tlsOff (k + 2113) a)
      (WarmDone (holeRt rt m.dmem) (S - 8) (tb + addrOf workerIdDtpoffLabel) tb tlsOff (k + 2113) a) FailStop
      (fun w e L C ↦ KeptOn rt S k σ M tb tlsOff x pi hold a m w e L C ∧ ProgressCut rt k σ T pool wp (tb + addrOf workerIdDtpoffLabel) tb sc (onFoot a m) m e) L D) ∨
  (PoolUninit m.dmem ∧ (∃ T, 2 ≤ T ∧ TopologyAt T m.dmem) ∧ BuildInCuts rt S Si k σ M tb tlsOff x pi hold a m L D)

end

public section

variable [Host] {b0 : MachineState} {C0 : List MachineState}

section
variable {rt : Runtime} {S Sr Sd S2 Sm Si k : Nat} {σ : RtState} {tb : BitVec 64} {tlsOff : Nat}
  {x : ProverAsm.Statement.Input} {pi : BitVec 64} {κ : Nat} {img : MemoryImage κ} {steps : Array Step}
  {hold : List (BitVec 64 × Nat)} {a : BuildArgs} {m : MachineData} {M : BitVec 64 → Prop}

/-- **What the process keeps at 2656 has a ready pool.** -/
theorem RetainedCut.pool {cut : MachineData} {e : MachineState} (h : RetainedCut rt S k σ M tb tlsOff x pi hold a m cut e) : PoolUpAt2656 tb tlsOff e.data := by
  obtain ⟨σb, T, pool, wp, sc, _, _, -, -, -, -, P, -⟩ := h.endCut
  obtain ⟨-, -, -, -, h1, h2, -, h3, -, h4, -, h5, -⟩ := P
  exact ⟨σb, T, pool, wp, sc, h1, h2, h3, h4, h5⟩

theorem BuildInPool.cuts {L D : List MachineState} (h : BuildInPool rt S Si k σ M tb tlsOff x pi hold a m L D) : BuildInCuts rt S Si k σ M tb tlsOff x pi hold a m L D := by
  rcases h with ⟨_, _, _, _, -, -, -, -, h⟩ | ⟨-, -, h⟩
  · exact .inl (h.map (fun _ h ↦ h) (fun _ h ↦ h) (fun _ _ h ↦ h) (fun _ _ h ↦ h) (fun _ _ _ h ↦ h) (fun _ h ↦ h) fun _ _ _ _ h ↦ h.1)
  · exact h

/-- The run where a pool is there at 118, or none is needed. -/
private theorem inPool_warm (K : RunCode k) (F : Entry rt S σ tb tlsOff x pi img steps hold a m) (B : ColdLibs rt S Sr Sd S2 Sm Si tb tlsOff)
    (hpow : ProgramPowersAt σ m.dmem) {T : Nat} {pool wp : BitVec 64} {sc : Scratches}
    (W : WarmStart rt S σ tb tlsOff x.prog img steps a T pool wp sc m) (hT : T < 2 ^ 64)
    (hs : ScratchPre T sc ((rspOf m - BitVec.ofNat 64 S, S + 2888) :: (buildReads proveBuildLoc m ++ a.taken ++
      traceBlocks m.dmem (off (proveBuildLoc.exec m) 56) ++ layoutBlocks a.layout m.dmem (proveBuildLoc.layout m) ++
      hold ++ [(proveBuildLoc.program m + 184#64, 32), (pi, 48)])))
    (hb : BlocksOffPool σ pool wp T sc.tbs m.dmem ((rspOf m - BitVec.ofNat 64 S, S + 2888) ::
      (buildReads proveBuildLoc m ++ a.taken ++ traceBlocks m.dmem (off (proveBuildLoc.exec m) 56) ++
      layoutBlocks a.layout m.dmem (proveBuildLoc.layout m) ++ hold ++
      [(proveBuildLoc.program m + 184#64, 32), (pi, 48)])))
    (n6 : ∀ b ∈ layoutBlocks a.layout m.dmem (proveBuildLoc.layout m), b ∉ traceBlocks m.dmem (off (proveBuildLoc.exec m) 56))
    (hR : ReadyState σ tb (tb + addrOf workerIdDtpoffLabel) tlsOff M m.dmem) (hS : MemSafe proveImageAll σ M) :
    Can b0 C0 ⟨m, Host.addrOf (k + 118)⟩ (fun L ↦ BuildInPool rt S Si k σ M tb tlsOff x pi hold a m L (C0 ++ [⟨m, Host.addrOf (k + 118)⟩])) := by
  have htb := W.tbs
  obtain ⟨kt, kj, kR, kL, kn, kc, km, kr, kf, kb, kl, hcb, hcs⟩ := K.build
  obtain ⟨ka, hka⟩ := K.alloc
  have hsub : ∀ {rs : List (BitVec 64 × Nat)},
      (∀ r ∈ rs, r ∈ hold ++ [(proveBuildLoc.program m + 184#64, 32), (pi, 48)]) →
      ∀ r ∈ rs, r ∈ (rspOf m - BitVec.ofNat 64 S, S + 2888) :: (buildReads proveBuildLoc m ++ a.taken ++
        traceBlocks m.dmem (off (proveBuildLoc.exec m) 56) ++ layoutBlocks a.layout m.dmem (proveBuildLoc.layout m) ++
        hold ++ [(proveBuildLoc.program m + 184#64, 32), (pi, 48)]) := fun h r hr ↦ by
    have := h r hr
    simp only [List.mem_cons, List.mem_append] at this ⊢
    tauto
  have hsS := hsub (rs := seedRegions pi m) fun r hr ↦ List.mem_append_right _ hr
  have hsH := hsub (rs := hold) fun r hr ↦ List.mem_append_left _ hr
  have hseed : SeedIn S σ T pool wp tb sc (fiatShamirIv (bytecodeWords x.prog)) (publicInputDigest x.input) pi m := {
    slot := F.seed.1
    iv := F.seed.2.1
    pi := F.seed.2.2
    noWrap := fun r hr ↦ by
      rcases List.mem_cons.mp hr with rfl | hr
      · exact F.seedBounds.1
      · obtain rfl := List.mem_singleton.mp hr
        exact F.seedBounds.2
    off := fun q hq ↦ by
      obtain ⟨h1, h2, h3, h4, h5⟩ := F.seedOff q hq
      refine ⟨⟨h1, h5⟩, fun hx ↦ (W.frame_split hx).elim h2 fun hx ↦
        h3 (ProverAsm.Layout.X64.Build.Back.rsp_frag hx), fun hx ↦ h4 ⟨_, List.mem_append_right _
          (List.mem_map.mpr ⟨(inTaskDtpoffLabel, 1), (by decide +kernel), rfl⟩), hx⟩⟩
    scratch := fun q hq hx ↦ hs q hq (inRegions_sub hx hsS)
    offPool := fun b hbm ↦ hb b (hsS b hbm) }
  have hkeep : Keeps σ T pool wp sc a hold m := ⟨fun b hbm ↦ F.owned b (List.mem_append_right _ hbm), F.holdOff,
    fun q hq hx ↦ hs q hq (inRegions_sub hx hsH), fun b hbm ↦ hb b (hsH b hbm)⟩
  refine (W.chain (b := b0) (C := C0) (K := fun w e L C ↦ KeptOn rt S k σ M tb tlsOff x pi hold a m w e L C ∧ ProgressCut rt k σ T pool wp (tb + addrOf workerIdDtpoffLabel) tb sc (onFoot a m) m e)
    (fun _ _ _ {_ _} hd h ↦ ⟨h.1.anti hd, h.2⟩) F.args.lanesHeld F.spanBound B hcb hka K.fills hcs
    fun cut C stop ⟨σw, hw⟩ hpc hE hQ ↦ ?_).mono fun _ _ h ↦ .inl ⟨T, pool, wp, sc, htb, W.offEq, ⟨W.buildPre, F.args.lanesHeld⟩,
      ⟨W.placed.scratch, W.placed.starts, W.placed.tables, W.placed.buffers⟩, h.map (fun _ h ↦ .inl h.failure)
      (fun _ ⟨σw, hw⟩ ↦ ⟨σw, window_of_state hw W.buildPre htb W.offEq hT F.rows.agrees.blocksSize⟩) (fun _ _ h ↦ h) (fun _ _ h ↦ h) (fun _ _ _ h ↦ h) (fun _ h ↦ h) fun _ _ _ _ h ↦ h⟩
  obtain ⟨σb, lines, hB⟩ := BuildPostRtTabs.toEnd hE.1
  obtain ⟨w, E, t⟩ := WarmStart.endAt W hB hE.2 hQ hseed (F.rate.1 ▸ F.rate.2) hkeep n6
  obtain ⟨σ', lines', _, -, -, -, -, -, hD, -, hit, -, hs', -⟩ := BuildPostRtTabs.toEnd hE.1
  have hp := ProverAsm.Layout.X64.Build.Back.placed_of_build W.buildPre W.placed hD hs'
  exact (kept_on (retained_of_build K B F hpow W hpc E t (W.retained hR hS hB hE.2) (W.stays hR hS hB) htb W.offEq hT hw.stackLe)).mono fun _ _ h ↦
    ⟨h, .inl ⟨hpc, σ', lines', hD, ⟨hp.scratch, hp.starts, hp.tables, hp.buffers⟩, hit⟩⟩

/-- **The build from 118 in one chain, with the pool at 2656**, for every state of the pool and every count of threads. The premises are those of `build_onPath`. -/
theorem build_inPool (K : RunCode k)
    (F : Entry rt S σ tb tlsOff x pi img steps hold a m) (B : ColdLibs rt S Sr Sd S2 Sm Si tb tlsOff)
    (hpow : ProgramPowersAt σ m.dmem) (R : BuildRest S σ tb tlsOff a m) (hR : ReadyState σ tb (tb + addrOf workerIdDtpoffLabel) tlsOff M m.dmem)
    (hS : MemSafe proveImageAll σ M) : Can b0 C0 ⟨m, Host.addrOf (k + 118)⟩ (fun L ↦ BuildInPool rt S Si k σ M tb tlsOff x pi hold a m L (C0 ++ [⟨m, Host.addrOf (k + 118)⟩])) := by
  have n1 := R.window.warm_reads F
  have n2 := R.window.tables_reads F
  have n3 := R.window.layout_taken F
  have n6 := fun b hb ↦ fun h ↦ R.layout b hb (List.mem_append_right _ h)
  have h8 : 8 ≤ S := by have := B.si; omega
  rcases F.dispatch with ⟨T, line, hT, ht, hc, ho⟩ | ⟨T, pool, wp, sc, htb, hoff, hT, hready, hplaces, hplaced, hs, hb⟩
  · by_cases h2 : 2 ≤ T
    · exact (inCuts_two K F B hpow h2 hT ht hc.once hc ho R.link (R.window.image_reads F hc.once ht h2) n2 n3 n6 R.image hR).mono fun _ _ h ↦ .inr ⟨hc.once, ⟨T, h2, ht⟩, h⟩
    obtain ⟨-, -, -, -, -, -, h1⟩ := id ht
    obtain rfl : T = 1 := by omega
    have W := (F.coldStart h8 hpow R.link ht hc ho n1 n2 n3 R.image).one F.link
    exact inPool_warm K F B hpow W hT (scratchPre_cold ho) blocksOffPool_one n6 hR hS
  · obtain ⟨h4, h5⟩ := R.window.pool F htb hoff hready (hb _ (List.mem_cons_of_mem _ (by
      simp only [List.mem_append]
      exact .inl (.inr F.programOwned))))
    exact inPool_warm K F B hpow (F.startAt (cold := none) h8 R.link hpow htb hoff hready hplaces
      ⟨hplaced.1, hplaced.2.1, hplaced.2.2.1, hplaced.2.2.2⟩ hs hb n1 n2 n3 h4 h5 R.image) hT hs hb n6 hR hS

end

end

#guard_axioms RetainedCut.pool
#guard_axioms build_inPool

end ProverAsm.Contract.Prove.Handoff
