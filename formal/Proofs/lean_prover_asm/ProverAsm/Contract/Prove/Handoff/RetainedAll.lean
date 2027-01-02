module

public import ProverAsm.Contract.Prove.Handoff.Retained
import all ProverAsm.Contract.Prove.Handoff.Retained
import all ProverAsm.Contract.Prove.Handoff.PacketRun
import all ProverAsm.Layout.X64.Build.Nested
import ProverAsm.Contract.Prove.Handoff.RetainedBack
import ProverAsm.Contract.Prove.Handoff.WindowRun
import ProverAsm.Contract.Prove.ReadyNames
public import ProverAsm.Contract.Prove.ColdEnv
import ProverAsm.Contract.Prove.ColdFinal
import ProverAsm.Contract.Prove.ColdReturn
import ProverAsm.Contract.Prove.WindowBack
import ProverAsm.Bus.X64.Fams.F
import ProverAsm.Heavy

/-!
# The build's run and the trace's drop, with the memory that the process keeps, for every start

**`packets_retained_all`**: `packets_run` with `RetainedAt` at 2656 and at 2658 (`RetainedCuts`), for a pool that is there, for no pool and one thread, and for a run that sets the
pool up (`retained_two`).

**Open**: its two premises on the statics at the state that the run reaches at 118, the ready state with a memory `M` (`ReadyState`) that is off the runtime, the GOT slots and the
image (`MemSafe`).
-/

namespace ProverAsm.Contract.Prove.Handoff

open NativeRustcX64 LeanVM LeanVM.Protocol.Verifier LeanVM.Semantics LeanVM.Extraction LeanVM.Prover
open ProverAsm.Contract.Bus.LayoutDrop (layoutBlocks)
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Build.X64 (GPowTablesAt gPowBlocks gPowTablesLabel)
open ProverAsm.Statement.Commit (off)
open ProverAsm.Contract.Prove.PlacedCode (RunCode)
open ProverX64V3Clmul

public section

/-- **What the build leaves from a start with no pool and two threads or more**: it is a `WarmStartAt` with `T` threads detected; the window at 1856 is `WindowAt`'s; and at 2656 `RetainedCut`. `G`: the stops, of which nothing is asked. -/
theorem cold_start_ends [Host] {rt : Runtime} {S Sr Sd S2 Sm Si k : Nat} {σ : RtState} {tb : BitVec 64} {tlsOff : Nat}
    {x : ProverAsm.Statement.Input} {pi : BitVec 64} {κ : Nat} {img : MemoryImage κ} {steps : Array Step}
    {hold : List (BitVec 64 × Nat)} {a : BuildArgs} {m : MachineData} (G : MachineState → Prop) (K : RunCode k)
    (F : Entry rt S σ tb tlsOff x pi img steps hold a m) (B : ColdLibsDf rt S Sr Sd S2 Sm Si tb tlsOff)
    (hpow : ProgramPowersAt σ m.dmem)
    {T : Nat} {line : BitVec 64 × Nat} (h2 : 2 ≤ T) (hT : T < 2 ^ 64) (ht : TopologyAt T m.dmem)
    (hc : ColdAt proveImage rt σ tb tlsOff line m)
    (ho : RegionsApart [(scratchCell tb tlsOff, scratchCellBytes), lineBlock line]
      ((rspOf m - BitVec.ofNat 64 S, S + 2888) :: (buildReads proveBuildLoc m ++ a.taken ++
      traceBlocks m.dmem (off (proveBuildLoc.exec m) 56) ++ layoutBlocks a.layout m.dmem (proveBuildLoc.layout m) ++ hold ++
      [(proveBuildLoc.program m + 184#64, 32), (pi, 48)])))
    (hl : BuildLink)
    (n1 : RegionsApart (imageList tb) (buildReads proveBuildLoc m))
    (n2 : RegionsApart (gPowBlocks m.dmem) (buildReads proveBuildLoc m ++ layoutBlocks a.layout m.dmem (proveBuildLoc.layout m)))
    (n3 : RegionsApart (layoutBlocks a.layout m.dmem (proveBuildLoc.layout m)) a.taken)
    (n6 : ∀ b ∈ layoutBlocks a.layout m.dmem (proveBuildLoc.layout m), b ∉ traceBlocks m.dmem (off (proveBuildLoc.exec m) 56))
    (n8 : WideImage S σ tb tlsOff m) {M : BitVec 64 → Prop} (hR : ReadyState σ tb (tb + addrOf workerIdDtpoffLabel) tlsOff M m.dmem) :
    WarmStartAt (some T) rt S σ tb tlsOff x.prog img steps a 1 0#64 0#64 (coldScratch tb tlsOff line) m ∧
    (∀ {cut : MachineData}, (coldCxS G rt S Si tlsOff T k σ tb 0#64 0#64 line x.prog img steps a m).Window cut → (∃ σw, WindowAt rt S σ σw tb tlsOff a m cut) ∧ 8 * frameWord cut 904 ≤ 2 ^ 63 - 8) ∧
    ∀ {cut : MachineData} {stop : MachineState}, 8 * frameWord cut 904 ≤ 2 ^ 63 - 8 → stop.pc = Host.addrOf (k + 2656) → (coldCxS G rt S Si tlsOff T k σ tb 0#64 0#64 line x.prog img steps a m).Ended cut stop.data → RetainedCut rt S k σ M tb tlsOff x pi hold a m cut stop := by
  have W := F.coldStart (by have := B.si; omega) hpow hl ht hc ho (fun q hq ↦ n1 q (warmList_image hq)) n2 n3 n8
  -- the parts of the entry that the end needs, with the hole owned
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
  have hs := scratchPre_cold ho
  have hseed0 : SeedIn S σ 1 0#64 0#64 tb (coldScratch tb tlsOff line)
      (fiatShamirIv (bytecodeWords x.prog)) (publicInputDigest x.input) pi m := {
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
    offPool := blocksOffPool_one }
  have hseed : SeedIn S (ProverX64V3Clmul.Runtime.withHole σ m.dmem) 1 0#64 0#64 tb (coldScratch tb tlsOff line)
      (fiatShamirIv (bytecodeWords x.prog)) (publicInputDigest x.input) pi m := { hseed0 with
    off := fun q hq ↦ by
      obtain ⟨⟨h1, h2⟩, h3⟩ := hseed0.off q hq
      refine ⟨⟨fun ho ↦ ho.elim h1 fun hf ↦ ?_, h2⟩, h3⟩
      have h6 := hseed0.isSome hq
      have h7 := hf.2
      rw [Option.isNone_iff_eq_none] at h7
      rw [h7] at h6
      cases h6
    offPool := blocksOffPool_one }
  have hkeep : Keeps (ProverX64V3Clmul.Runtime.withHole σ m.dmem) 1 0#64 0#64 (coldScratch tb tlsOff line) a hold m :=
    ⟨fun b hbm ↦ F.owned b (List.mem_append_right _ hbm), F.holdOff, fun q hq hx ↦ hs q hq (inRegions_sub hx hsH), blocksOffPool_one⟩
  refine ⟨W, fun hw ↦ ?_, fun hle hpc hE ↦ ?_⟩
  · rcases Cx.Window.back (rt := rt) (σ0 := σ) rfl rfl hw with ⟨σw, w⟩ | ⟨σw, rt₀, σ1, p, wp, sc, i, m1, w, hB, hr, htb, hoff, hn⟩
    · exact ⟨⟨σw, window_of_core w.toWindowCore W.buildPre rfl w.stackNew
        (.inl ⟨T, line, hT, w.topology, w.cold, fun q hq hx ↦ w.scratch q hq hx⟩) F.rows.agrees.blocksSize⟩, w.stackLe⟩
    · exact ⟨⟨σw, window_of_core w.toWindowCore hB hr hn (dispatch_of_state w htb hoff hT) F.rows.agrees.blocksSize⟩, w.stackLe⟩
  · obtain ⟨-, -, -, -, -, -, -, -, -, -, hQ⟩ := id hE
    obtain ⟨σb, T', pool, wp, sc, w, hEnd, t, htb, hoff, rfl, hK, hY⟩ := Cx.Ended.backReady (rt := rt) (σ := σ)
      (c := coldCxS G rt S Si tlsOff T k σ tb 0#64 0#64 line x.prog img steps a m) rfl rfl W.hole_owned n1 F.dispatcher
      hseed (fun q hq ↦ (F.seedOff q hq).2.2.2.1) (F.rate.1 ▸ F.rate.2) hkeep n6 h2 hT hR hQ hE
    exact retained_of_build K B F hpow W hpc hEnd t hK hY htb hoff hT hle ⟨fun _ h ↦ topologyAt_unique ht h, fun hu ↦ absurd hc.once hu⟩

/-- The run with no pool and two threads or more: `run_two`, with the memory that the process keeps. The setup of `POOL` ends in `Ep` only (`hE`). -/
private theorem retained_two [Host] {rt : Runtime} {S Sr Sd S2 Sm Si k : Nat} {σ : RtState} {tb : BitVec 64} {tlsOff : Nat}
    {x : ProverAsm.Statement.Input} {pi : BitVec 64} {κ : Nat} {img : MemoryImage κ} {steps : Array Step}
    {hold : List (BitVec 64 × Nat)} {a : BuildArgs} {m : MachineData} {Ep : MachineState → Prop} (hE : ∀ d, ProverX64V3Clmul.DispKit.PoolInitIn Ep (ProverX64V3Clmul.Runtime.holeRt rt d) Si tb tlsOff) (K : RunCode k)
    (F : Entry rt S σ tb tlsOff x pi img steps hold a m) (B : ColdLibsDf rt S Sr Sd S2 Sm Si tb tlsOff)
    (hpow : ProgramPowersAt σ m.dmem)
    {T : Nat} {line : BitVec 64 × Nat} (h2 : 2 ≤ T) (hT : T < 2 ^ 64) (ht : TopologyAt T m.dmem)
    (hc : ColdAt proveImage rt σ tb tlsOff line m)
    (ho : RegionsApart [(scratchCell tb tlsOff, scratchCellBytes), lineBlock line]
      ((rspOf m - BitVec.ofNat 64 S, S + 2888) :: (buildReads proveBuildLoc m ++ a.taken ++
      traceBlocks m.dmem (off (proveBuildLoc.exec m) 56) ++ layoutBlocks a.layout m.dmem (proveBuildLoc.layout m) ++ hold ++
      [(proveBuildLoc.program m + 184#64, 32), (pi, 48)])))
    (hl : BuildLink)
    (n1 : RegionsApart (imageList tb) (buildReads proveBuildLoc m))
    (n2 : RegionsApart (gPowBlocks m.dmem) (buildReads proveBuildLoc m ++ layoutBlocks a.layout m.dmem (proveBuildLoc.layout m)))
    (n3 : RegionsApart (layoutBlocks a.layout m.dmem (proveBuildLoc.layout m)) a.taken)
    (n6 : ∀ b ∈ layoutBlocks a.layout m.dmem (proveBuildLoc.layout m), b ∉ traceBlocks m.dmem (off (proveBuildLoc.exec m) 56))
    (n8 : WideImage S σ tb tlsOff m) {M : BitVec 64 → Prop} (hR : ReadyState σ tb (tb + addrOf workerIdDtpoffLabel) tlsOff M m.dmem) :
    Eventually (step1 Host.exe) (RetainedCutsOf Ep rt S k σ M tb tlsOff x pi hold a m) ⟨m, Host.addrOf (k + 118)⟩ := by
  obtain ⟨W, hwin, hend⟩ := cold_start_ends (ColdEndStopOf Ep (ProverX64V3Clmul.Runtime.holeRt rt m.dmem) Si tb tlsOff ⟨m, Host.addrOf (k + 118)⟩) K F B hpow h2 hT ht hc ho hl n1 n2 n3 n6 n8 hR
  obtain ⟨kt, kj, kR, kL, kn, kc, km, kr, kf, kb, kl, hcb, hcs⟩ := K.build
  obtain ⟨ka, hka⟩ := K.alloc
  have hfc := K.fills
  -- a stop of the run is one of the build's
  have hstop : ∀ {e}, ColdEndStopOf Ep (ProverX64V3Clmul.Runtime.holeRt rt m.dmem) Si tb tlsOff ⟨m, Host.addrOf (k + 118)⟩ e →
      BuildStopOf Ep rt k tb tlsOff m e := fun he ↦
    he.imp (fun hx ↦ ⟨hx.failure.1, hx.2.2, hx.failure.2⟩) fun he ↦ ⟨hc.once, ⟨T, h2, ht⟩, Si, B.pool, he⟩
  refine (coldCx_run_ends hE W F.args.lanesHeld F.spanBound F.link n1 F.imageOffFrame hc hT F.dispatcher B hcb hka hfc hcs).mono
    fun cut hx ↦ ?_
  rcases hx with hx | ⟨hpc, hw, hx⟩
  · exact .inl (hstop hx)
  obtain ⟨⟨σw, hw⟩, hle⟩ := hwin hw
  refine .inr ⟨hpc, σw, hw, hx.mono fun joined hx ↦ ?_⟩
  refine hx.imp (fun hx ↦ hstop hx) fun ⟨hpc, hks, hx⟩ ↦ ⟨hpc, hks, hx.bind fun mid hx ↦ ?_⟩
  rcases hx with hx | ⟨-, -, hx⟩
  · exact .done _ (.inl (hstop hx))
  exact hx.mono fun stop ⟨hpc, hE⟩ ↦ .inr ⟨hpc, hend hle hpc hE⟩

/-- **The build's run and the trace's drop, with the memory that the process keeps**, for every state of the pool and every count of threads: `packets_run`, and at 2656 and at 2658
the ready state with the memory `WarmMem` of the packet's pool, whose bytes were in `M`, or the runtime's, unmapped or in a live block at 118. The setup of `POOL` ends in `Ep` only (`hE`). -/
theorem packets_retained_all_ends [Host] {rt : Runtime} {S Sr Sd S2 Sm Si k : Nat} {σ : RtState} {tb : BitVec 64} {tlsOff : Nat}
    {x : ProverAsm.Statement.Input} {pi : BitVec 64} {κ : Nat} {img : MemoryImage κ} {steps : Array Step}
    {hold : List (BitVec 64 × Nat)} {a : BuildArgs} {m : MachineData} {M : BitVec 64 → Prop} {Ep : MachineState → Prop} (hE : PoolUninit m.dmem → ∀ d, ProverX64V3Clmul.DispKit.PoolInitIn Ep (ProverX64V3Clmul.Runtime.holeRt rt d) Si tb tlsOff) (K : RunCode k)
    (F : Entry rt S σ tb tlsOff x pi img steps hold a m) (B : ColdLibsDf rt S Sr Sd S2 Sm Si tb tlsOff)
    (hpow : ProgramPowersAt σ m.dmem) (R : BuildRest S σ tb tlsOff a m) (hR : ReadyState σ tb (tb + addrOf workerIdDtpoffLabel) tlsOff M m.dmem)
    (hS : MemSafe proveImageAll σ M) : Eventually (step1 Host.exe) (RetainedCutsOf Ep rt S k σ M tb tlsOff x pi hold a m) ⟨m, Host.addrOf (k + 118)⟩ := by
  by_cases hu : PoolUninit m.dmem ∧ ∃ T, 2 ≤ T ∧ TopologyAt T m.dmem
  swap
  · exact packets_retained K F B hpow R hR hS hu
  obtain ⟨hu, T, h2, ht⟩ := hu
  rcases F.dispatch with ⟨T', line, hT, ht', hc, ho⟩ | ⟨T', pool, wp, sc, -, -, -, hready, -⟩
  · obtain rfl := topologyAt_unique ht ht'
    exact retained_two (hE hu) K F B hpow h2 hT ht hc ho R.link (R.window.image_reads F hc.once ht h2) (R.window.tables_reads F) (R.window.layout_taken F)
      (fun b hb h ↦ R.layout b hb (List.mem_append_right _ h)) R.image hR
  · obtain rfl := topologyAt_unique ht hready.1.1
    exact absurd hu (ready_not_uninit hready h2)

/-- **The build's run and the trace's drop, with the memory that the process keeps**, for every state of the pool and every count of threads: `packets_run`, and at 2656 and at 2658
the ready state with the memory `WarmMem` of the packet's pool, whose bytes were in `M`, or the runtime's, unmapped or in a live block at 118. -/
theorem packets_retained_all [Host] {rt : Runtime} {S Sr Sd S2 Sm Si k : Nat} {σ : RtState} {tb : BitVec 64} {tlsOff : Nat}
    {x : ProverAsm.Statement.Input} {pi : BitVec 64} {κ : Nat} {img : MemoryImage κ} {steps : Array Step}
    {hold : List (BitVec 64 × Nat)} {a : BuildArgs} {m : MachineData} {M : BitVec 64 → Prop} (K : RunCode k)
    (F : Entry rt S σ tb tlsOff x pi img steps hold a m) (B : ColdLibsDf rt S Sr Sd S2 Sm Si tb tlsOff)
    (hpow : ProgramPowersAt σ m.dmem) (R : BuildRest S σ tb tlsOff a m) (hR : ReadyState σ tb (tb + addrOf workerIdDtpoffLabel) tlsOff M m.dmem)
    (hS : MemSafe proveImageAll σ M) : Eventually (step1 Host.exe) (RetainedCuts rt S k σ M tb tlsOff x pi hold a m) ⟨m, Host.addrOf (k + 118)⟩ :=
  packets_retained_all_ends (fun _ _ ↦ (B.df.hole _).from) K F B hpow R hR hS

end

#guard_axioms packets_retained_all
#guard_axioms cold_start_ends

end ProverAsm.Contract.Prove.Handoff
