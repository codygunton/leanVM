module

public import ProverAsm.Contract.Prove.Handoff.Start
public import ProverAsm.Contract.Prove.ColdEnv
public import ProverAsm.Contract.Prove.RunCode
import ProverAsm.Contract.Prove.Handoff.WindowRun
import all ProverAsm.Layout.X64.Build.Nested
import ProverAsm.Contract.Prove.WarmDrop
import ProverAsm.Contract.Prove.WarmBuild
import ProverX64V3Clmul.Shim.Drop.Trace.Spec
import ProverAsm.Contract.Prove.ColdFinal
import ProverAsm.Contract.Prove.WindowBack
import ProverAsm.Contract.Prove.ColdReturn
import ProverAsm.Bus.X64.Fams.F
import ProverAsm.Heavy

/-!
# The build's run to its end and the trace's drop (118 to 2658)

`packets_run`: from the build's start the machine reaches the window (1856), the model's `KECCAK` state in it (2009), the build's end with the model's witness as the commitment's
message (2656), and the return of the trace's drop (2658), each with the state that the next stage takes (`PacketCuts`); or it is at a stop of the build. The cases: a pool that is
there, no pool and one thread, no pool and more. Its premises beside `Entry` are the placed code, the library with its stacks (`ColdLibsDf`), `BuildRest`, and that `TABLES` is built.
-/

namespace ProverAsm.Contract.Prove.Handoff

open NativeRustcX64 LeanVM LeanVM.Protocol.Verifier LeanVM.Semantics LeanVM.Extraction LeanVM.Prover
open ProverAsm.Contract.Bus.LayoutDrop (layoutBlocks)
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Build.X64 (GPowTablesAt gPowBlocks gPowTablesLabel)
open ProverAsm.Contract.Transcript (sizesOf ProveSizes piBytes)
open ProverAsm.Commit.X64.Ood.Entry (LateIn LendOff)
open ProverAsm.Statement.Commit (off)
open ProverAsm.Contract.Prove.PlacedCode (RunCode)
open ProverX64V3Clmul
open ProverAsm.Layout.X64.Build (BuildCode Callees1856)

public section

private theorem sizes_list {n ρ : Nat} {rows : Vector Nat 6} {m : MachineData} (h : ProveSizes n rows ρ m) :
    sizesOf m = ([n] ++ rows.toList ++ [ρ]).map (BitVec.ofNat 64) := by
  have h0 := h.rows 0 (by decide)
  have h1 := h.rows 1 (by decide)
  have h2 := h.rows 2 (by decide)
  have h3 := h.rows 3 (by decide)
  have h4 := h.rows 4 (by decide)
  have h5 := h.rows 5 (by decide)
  have hl : rows.toList = [rows[0], rows[1], rows[2], rows[3], rows[4], rows[5]] := by
    refine List.ext_getElem (by simp) fun i hi _ => ?_
    have hi' : i < 6 := by simpa using hi
    rw [Vector.getElem_toList]
    interval_cases i <;> rfl
  have e : sizesOf m = [frameWord m 2104, frameWord m 2056, frameWord m 2064, frameWord m 2072, frameWord m 2080,
      frameWord m 2088, frameWord m 2096, frameWord m 136].map (BitVec.ofNat 64) := by
    simp only [sizesOf, ProverAsm.Contract.Transcript.sizeSlots, List.map_cons, List.map_nil]
  simp only [Nat.mul_zero, Nat.reduceMul, Nat.reduceAdd] at h0 h1 h2 h3 h4 h5
  rw [e, hl, h0, h1, h2, h3, h4, h5, h.logMem, h.rate]
  simp only [List.cons_append, List.nil_append]

/-- `PacketAt` from the facts of 2656 or of 2658. -/
private theorem packet_of_end [Host] {rt : Runtime} {S : Nat} {σ σ' : RtState} {tb : BitVec 64} {tlsOff : Nat}
    {x : ProverAsm.Statement.Input} {pi : BitVec 64} {κ : Nat} {img : MemoryImage κ} {steps : Array Step}
    {hold bs : List (BitVec 64 × Nat)} {a : BuildArgs} {m m' cut : MachineData} {T : Nat} {pool wp : BitVec 64}
    {sc : Scratches} {w : ProverAsm.Model.Witness.Columns.StackWitness} {Q : BitVec 64 × BitVec 64}
    (F : Entry rt S σ tb tlsOff x pi img steps hold a m) (hp : ProgramPowersAt σ m.dmem)
    (E : EndAt rt S σ σ' T pool wp tb tlsOff sc a w Q (fiatShamirIv (bytecodeWords x.prog)) (publicInputDigest x.input)
      pi hold bs m m') (htb : sc.tbs 0 = tb) (hoff : sc.off = tlsOff) (hT : T < 2 ^ 64)
    (h1 : Q.1.toNat = frameWord cut 904) (h2 : Q.2 = stackBase cut) :
    PacketAt rt S σ' tb tlsOff x pi a hold bs m cut T pool wp sc w m' ∧ ProgramPowersAt σ' m'.dmem ∧
      TablesBuilt m'.dmem := by
  have H := E.state
  have hpow : ProgramPowersAt σ' m'.dmem := ⟨E.tables, hp.2.of_agree fun i hi ↦ E.tablesBytes _
    ⟨_, List.mem_cons_self, by
      have hi : i < 4 := hi
      show InRange (addrOf gPowTablesLabel) 56 (addrOf gPowTablesLabel + BitVec.ofNat 64 48 + BitVec.ofNat 64 i)
      rw [ProverAsm.Runtime.add_ofNat_add]
      exact ProverAsm.Runtime.inRange_add (by omega)⟩⟩
  refine ⟨?_, hpow, E.built⟩
  unfold PacketAt
  dsimp only
  rw [← h1, ← h2]
  have hsz := sizes_list E.sizes
  rw [F.rate.1] at hsz
  have hit := H.inTask
  rw [htb] at hit
  have htl : σ'.tls 0 = tb := E.main.trans F.dispatcher
  have hseed : SeedAt x (proveBuildLoc.program m) pi m' := ⟨E.seedSlot, E.seedIv, E.seedPi⟩
  have hlen : proveCommitLoc.msgLen m' = w.q.toList.length := H.sizes.len
  have hlogN : proveCommitLoc.logN m' = a.layout.shape.mu := E.mu
  have howned : ∀ b ∈ witnessBlocks m'.dmem (proveBuildLoc.witness m) ++
      layoutBlocks a.layout m'.dmem (frameAt m' 1896) ++ gPowBlocks m'.dmem ++ hold, b ∈ σ'.live := by
    intro b hb
    rw [List.mem_append] at hb
    rcases hb with hb | hb
    · exact E.owned b hb
    · exact (E.held b hb).2.2.1
  have ew : proveBuildLoc.witness m' = proveBuildLoc.witness m := by
    unfold proveBuildLoc frameAt
    dsimp only
    rw [E.rsp]
  rw [← ew] at howned
  have hks := H.ks
  have hblk := H.block
  rw [E.msg] at hks hblk
  exact ⟨E.rsp, H.df, H.rt, htl, htb, hoff, hT, H.ready, E.places,
    ⟨E.placed.scratch, E.placed.starts, E.placed.tables, E.placed.buffers⟩, H.frame, hit, fileAt_sub E.file,
        loaderAt_sub E.loader,
    fun r hr ↦ E.image r (append_sub prove_sub_all.all (prove_sub_all.cells tb) hr), H.hole, E.tables, fun _ ↦
        ⟨hpow, E.built, E.tablesSame, E.tablesBytes⟩, E.tablesApart,
    howned,
    fun q ⟨b, hb, hq⟩ ↦ (E.held b hb).2.2.2 q hq, E.msg, E.msgNe, hblk, E.msgCap, E.msgStack, E.msgFrame, E.msgOff,
    hlen, E.msgLen, hks, E.layoutAt, hlogN, E.lanes, H.live, E.regs, E.slots,
    hsz, hseed, E.lateIn⟩

/-- **`EndCut` from the build's end**, for a start with a pool or with none. -/
private theorem end_of_build [Host] {rt rt₀ : Runtime} {S Sr Sd S2 Sm Si k : Nat} {σ σb : RtState} {tb : BitVec 64} {tlsOff : Nat}
    {x : ProverAsm.Statement.Input} {pi : BitVec 64} {κ : Nat} {img : MemoryImage κ} {steps : Array Step}
    {hold : List (BitVec 64 × Nat)} {a : BuildArgs} {m : MachineData} {cold : Option Nat} {T₀ T : Nat} {pool₀ wp₀ pool wp : BitVec 64}
    {sc₀ sc : Scratches} {w : ProverAsm.Model.Witness.Columns.StackWitness} {cut : MachineData} {stop : MachineState}
    (K : RunCode k) (B : ColdLibsDf rt S Sr Sd S2 Sm Si tb tlsOff)
    (F : Entry rt S σ tb tlsOff x pi img steps hold a m) (hpow : ProgramPowersAt σ m.dmem)
    (W : WarmStartAt cold rt₀ S σ tb tlsOff x.prog img steps a T₀ pool₀ wp₀ sc₀ m) (hpc : stop.pc = Host.addrOf (k + 2656))
    (E : EndAt rt S σ σb T pool wp tb tlsOff sc a w (ProverAsm.Layout.X64.Build.stackQ cut) (fiatShamirIv (bytecodeWords x.prog))
      (publicInputDigest x.input) pi hold (traceBlocks stop.data.dmem (frameAt stop.data 536)) m stop.data)
    (t : TraceEnd S σb T pool wp (tb + addrOf workerIdDtpoffLabel) sc a w.q.toList (traceBlocks stop.data.dmem (frameAt stop.data 536)) m
      stop.data)
    (htb : sc.tbs 0 = tb) (hoff : sc.off = tlsOff) (hT : T < 2 ^ 64) (hle : 8 * frameWord cut 904 ≤ 2 ^ 63 - 8) :
    EndCut rt S k tb tlsOff x pi hold a m cut stop := by
  obtain ⟨_, hdropc⟩ := K.dropTrace
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hcb, -⟩ := K.build
  have hL := B.fillL
  have hdrop := ProverX64V3Clmul.Shim.Drop.Trace.dropTrace_nostop (S := Sr + 48) hdropc B.free (Nat.le_refl _)
  obtain ⟨chunk, h0, hbuild⟩ := E.build
  have hfr : ∀ k, frameAt m k = frameAt stop.data k := fun k ↦ by
    unfold frameAt
    rw [E.rsp]
  have e536 : proveBuildLoc.trace m = frameAt stop.data 536 := hfr 536
  have h904 : (ProverAsm.Layout.X64.Build.stackQ cut).1.toNat = frameWord cut 904 := by
    show (BitVec.ofNat 64 (frameWord cut 904)).toNat = _
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨P1, P2⟩ := packet_of_end (cut := cut) F hpow E htb hoff hT h904 rfl
  refine ⟨σb, T, pool, wp, sc, chunk, w, h0, hbuild, ?_⟩
  dsimp only
  rw [e536]
  refine ⟨t.at_, t.same.symm, P1, P2, t.lend, t.regions, ?_⟩
  have hret := E.toReturn t W hcb.main hdrop (by omega)
  obtain ⟨st, pc⟩ := stop
  obtain rfl : pc = _ := hpc
  refine hret.mono fun ret ⟨hpc, σd, hlv, hE2, b1, b2, b3⟩ ↦ .inr ⟨hpc, σd, hlv, ?_⟩
  obtain ⟨P3, P4⟩ := packet_of_end (cut := cut) F hpow hE2 htb hoff hT h904 rfl
  have e2 : frameAt m 1896 = frameAt ret.data 1896 := by
    unfold frameAt
    rw [hE2.rsp]
  refine ⟨P3, P4, b1, ?_, b3⟩
  rw [← e2, ← hfr] at b2
  exact b2

/-- The run where the pool is set up at 118. -/
private theorem run_warm [Host] {Ep : MachineState → Prop} {rt : Runtime} {S Sr Sd S2 Sm Si k : Nat} {σ : RtState} {tb : BitVec 64} {tlsOff : Nat}
    {x : ProverAsm.Statement.Input} {pi : BitVec 64} {κ : Nat} {img : MemoryImage κ} {steps : Array Step}
    {hold : List (BitVec 64 × Nat)} {a : BuildArgs} {m : MachineData} (K : RunCode k)
    (F : Entry rt S σ tb tlsOff x pi img steps hold a m) (B : ColdLibsDf rt S Sr Sd S2 Sm Si tb tlsOff)
    (hpow : ProgramPowersAt σ m.dmem)
    {T : Nat} {pool wp : BitVec 64} {sc : Scratches}
    (htb : sc.tbs 0 = tb) (hoff : sc.off = tlsOff) (hT : T < 2 ^ 64)
    (hready : PoolReady σ T pool wp (tb + addrOf workerIdDtpoffLabel) sc m.dmem)
    (hplaces : 2 ≤ T → PoolPlaces σ T pool wp (tb + addrOf workerIdDtpoffLabel) sc m.dmem)
    (hplaced : PoolPlacementAt σ T pool wp (tb + addrOf workerIdDtpoffLabel) sc m.dmem)
    (hs : ScratchPre T sc ((rspOf m - BitVec.ofNat 64 S, S + 2888) :: (buildReads proveBuildLoc m ++ a.taken ++
      traceBlocks m.dmem (off (proveBuildLoc.exec m) 56) ++ layoutBlocks a.layout m.dmem (proveBuildLoc.layout m) ++
      hold ++ [(proveBuildLoc.program m + 184#64, 32), (pi, 48)])))
    (hb : BlocksOffPool σ pool wp T sc.tbs m.dmem ((rspOf m - BitVec.ofNat 64 S, S + 2888) ::
      (buildReads proveBuildLoc m ++ a.taken ++ traceBlocks m.dmem (off (proveBuildLoc.exec m) 56) ++
      layoutBlocks a.layout m.dmem (proveBuildLoc.layout m) ++ hold ++
      [(proveBuildLoc.program m + 184#64, 32), (pi, 48)])))
    (hl : BuildLink)
    (n1 : RegionsApart (warmList tb) (buildReads proveBuildLoc m))
    (n2 : RegionsApart (gPowBlocks m.dmem) (buildReads proveBuildLoc m ++
      layoutBlocks a.layout m.dmem (proveBuildLoc.layout m)))
    (n3 : RegionsApart (layoutBlocks a.layout m.dmem (proveBuildLoc.layout m)) a.taken)
    (n4 : ∀ i < T, ∀ q, TlsByte sc i q → ¬ InRegions proveImageAll.fixed q)
    (n5 : 2 ≤ T → ProverAsm.Runtime.WordAt m.dmem (onceAddr wp 0) 4 0 →
      RegionsApart [(threadOf m.dmem wp 0, threadBytes)] (buildReads proveBuildLoc m))
    (n6 : ∀ b ∈ layoutBlocks a.layout m.dmem (proveBuildLoc.layout m),
      b ∉ traceBlocks m.dmem (off (proveBuildLoc.exec m) 56))
    (n8 : WideImage S σ tb tlsOff m) :
    Eventually (step1 Host.exe) (PacketCutsOf Ep rt S k σ tb tlsOff x pi hold a m) ⟨m, Host.addrOf (k + 118)⟩ := by
  have W : WarmStart rt S σ tb tlsOff x.prog img steps a T pool wp sc m := F.startAt (cold := none) (by have := B.si; omega) hl hpow htb hoff hready hplaces
    ⟨hplaced.1, hplaced.2.1, hplaced.2.2.1, hplaced.2.2.2⟩ hs hb n1 n2 n3 n4 n5 n8
  obtain ⟨kt, kj, kR, kL, kn, kc, km, kr, kf, kb, kl, hcb, hcs⟩ := K.build
  obtain ⟨ka, hka⟩ := K.alloc
  -- the parts of the entry that the end needs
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
  refine (W.build (S2 := S2) (Sm := Sm) F.args.lanesHeld F.spanBound hcb.main hcb.gPowers hcb.padTail hka hcs hcb.run hcb.lanes
    hcb.counters hcb.memory K.fills B.pad B.malloc B.calloc B.realloc B.aligned B.free B.memset B.tls B.plt B.drain B.budget
    B.claim B.copyM B.linear (htb.symm ▸ B.lone) B.memcpy B.memcpyM B.mem B.fillB B.fillS B.fillD B.fillL).mono fun cut hx ↦ ?_
  rcases hx with hx | ⟨hpc, ⟨σw, hw⟩, hx⟩
  · exact .inl (.inl ⟨hx.failure.1, hx.2.2, hx.failure.2⟩)
  refine .inr ⟨hpc, σw, window_of_state hw W.buildPre htb hoff hT F.rows.agrees.blocksSize, hx.mono fun joined hx ↦ ?_⟩
  refine hx.imp (fun hx ↦ .inl ⟨hx.failure.1, hx.2.2, hx.failure.2⟩) fun ⟨hpc, hks, hx⟩ ↦ ⟨hpc, hks, hx.bind fun mid hx ↦ ?_⟩
  rcases hx with hx | ⟨-, -, hx⟩
  · exact .done _ (.inl (.inl ⟨hx.failure.1, hx.2.2, hx.failure.2⟩))
  refine hx.mono fun stop ⟨hpc, hE, hQ⟩ ↦ .inr ⟨hpc, ?_⟩
  obtain ⟨σb, lines, w, E, t⟩ := W.endAt_of_post hE hQ hseed (F.rate.1 ▸ F.rate.2) hkeep n6
  exact end_of_build K B F hpow W hpc E t htb hoff hT hw.stackLe

/-- The run with no pool and one thread: its start is one with a pool of one thread. -/
private theorem run_one [Host] {Ep : MachineState → Prop} {rt : Runtime} {S Sr Sd S2 Sm Si k : Nat} {σ : RtState} {tb : BitVec 64} {tlsOff : Nat}
    {x : ProverAsm.Statement.Input} {pi : BitVec 64} {κ : Nat} {img : MemoryImage κ} {steps : Array Step}
    {hold : List (BitVec 64 × Nat)} {a : BuildArgs} {m : MachineData} (K : RunCode k)
    (F : Entry rt S σ tb tlsOff x pi img steps hold a m) (B : ColdLibsDf rt S Sr Sd S2 Sm Si tb tlsOff)
    (hpow : ProgramPowersAt σ m.dmem)
    {line : BitVec 64 × Nat} (ht : TopologyAt 1 m.dmem) (hc : ColdAt proveImage rt σ tb tlsOff line m)
    (ho : RegionsApart [(scratchCell tb tlsOff, scratchCellBytes), lineBlock line]
      ((rspOf m - BitVec.ofNat 64 S, S + 2888) :: (buildReads proveBuildLoc m ++ a.taken ++
      traceBlocks m.dmem (off (proveBuildLoc.exec m) 56) ++ layoutBlocks a.layout m.dmem (proveBuildLoc.layout m) ++ hold ++
      [(proveBuildLoc.program m + 184#64, 32), (pi, 48)])))
    (hl : BuildLink)
    (n1 : RegionsApart (warmList tb) (buildReads proveBuildLoc m))
    (n2 : RegionsApart (gPowBlocks m.dmem) (buildReads proveBuildLoc m ++ layoutBlocks a.layout m.dmem (proveBuildLoc.layout m)))
    (n3 : RegionsApart (layoutBlocks a.layout m.dmem (proveBuildLoc.layout m)) a.taken)
    (n6 : ∀ b ∈ layoutBlocks a.layout m.dmem (proveBuildLoc.layout m), b ∉ traceBlocks m.dmem (off (proveBuildLoc.exec m) 56))
    (n8 : WideImage S σ tb tlsOff m) :
    Eventually (step1 Host.exe) (PacketCutsOf Ep rt S k σ tb tlsOff x pi hold a m) ⟨m, Host.addrOf (k + 118)⟩ := by
  have W := (F.coldStart (by have := B.si; omega) hpow hl ht hc ho n1 n2 n3 n8).one F.link
  exact run_warm K F B hpow rfl rfl (by decide) W.ready W.places
    ⟨W.placed.scratch, W.placed.starts, W.placed.tables, W.placed.buffers⟩ (scratchPre_cold ho) blocksOffPool_one hl n1 n2 n3
    W.tlsOffImage W.thread n6 n8

/-- The run with no pool and two threads or more. The setup of `POOL` ends in `Ep` only (`hE`). -/
private theorem run_two [Host] {rt : Runtime} {S Sr Sd S2 Sm Si k : Nat} {σ : RtState} {tb : BitVec 64} {tlsOff : Nat}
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
    (n8 : WideImage S σ tb tlsOff m) :
    Eventually (step1 Host.exe) (PacketCutsOf Ep rt S k σ tb tlsOff x pi hold a m) ⟨m, Host.addrOf (k + 118)⟩ := by
  have W := F.coldStart (by have := B.si; omega) hpow hl ht hc ho (fun q hq ↦ n1 q (warmList_image hq)) n2 n3 n8
  obtain ⟨kt, kj, kR, kL, kn, kc, km, kr, kf, kb, kl, hcb, hcs⟩ := K.build
  obtain ⟨ka, hka⟩ := K.alloc
  have hfc := K.fills
  have E := coldCx_env_ends hE W F.args.lanesHeld F.spanBound F.link n1 F.imageOffFrame hc hT B hcb hfc hcs
  -- a stop of the run is one of the build's
  have hstop : ∀ {e}, ColdEndStopOf Ep (ProverX64V3Clmul.Runtime.holeRt rt m.dmem) Si tb tlsOff ⟨m, Host.addrOf (k + 118)⟩ e →
      BuildStopOf Ep rt k tb tlsOff m e := fun he ↦
    he.imp (fun hx ↦ ⟨hx.failure.1, hx.2.2, hx.failure.2⟩) fun he ↦ ⟨hc.once, ⟨T, h2, ht⟩, Si, B.pool, he⟩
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
  refine (coldCx_run_ends hE W F.args.lanesHeld F.spanBound F.link n1 F.imageOffFrame hc hT F.dispatcher B hcb hka hfc hcs).mono
    fun cut hx ↦ ?_
  rcases hx with hx | ⟨hpc, hw, hx⟩
  · exact .inl (hstop hx)
  have hw' : ∃ σw, WindowAt rt S σ σw tb tlsOff a m cut.data ∧ 8 * frameWord cut.data 904 ≤ 2 ^ 63 - 8 := by
    rcases Cx.Window.back (rt := rt) (σ0 := σ) rfl rfl hw with ⟨σw, w⟩ | ⟨σw, rt₀, σ1, p, wp, sc, i, m1, w, hB, hr, htb, hoff, hn⟩
    · exact ⟨σw, window_of_core w.toWindowCore W.buildPre rfl w.stackNew
        (.inl ⟨T, line, hT, w.topology, w.cold, fun q hq hx ↦ w.scratch q hq hx⟩) F.rows.agrees.blocksSize, w.stackLe⟩
    · exact ⟨σw, window_of_core w.toWindowCore hB hr hn (dispatch_of_state w htb hoff hT) F.rows.agrees.blocksSize, w.stackLe⟩
  obtain ⟨σw, hw', hle⟩ := hw'
  refine .inr ⟨hpc, σw, hw', hx.mono fun joined hx ↦ ?_⟩
  refine hx.imp (fun hx ↦ hstop hx) fun ⟨hpc, hks, hx⟩ ↦ ⟨hpc, hks, hx.bind fun mid hx ↦ ?_⟩
  rcases hx with hx | ⟨-, -, hx⟩
  · exact .done _ (.inl (hstop hx))
  refine hx.mono fun stop ⟨hpc, hE⟩ ↦ .inr ⟨hpc, ?_⟩
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hQ⟩ := id hE
  obtain ⟨σb, T', pool, wp, sc, w, hEnd, t, htb, hoff, rfl, -⟩ := Cx.Ended.back (rt := rt) (σ := σ)
    (c := { coldCxOf Ep rt S Si tlsOff T k σ tb 0#64 0#64 line x.prog img steps a m with
      Stp := ColdEndStopOf Ep (ProverX64V3Clmul.Runtime.holeRt rt m.dmem) Si tb tlsOff ⟨m, Host.addrOf (k + 118)⟩ }) rfl rfl E.start n1 F.dispatcher
    hseed (fun q hq ↦ (F.seedOff q hq).2.2.2.1) (F.rate.1 ▸ F.rate.2) hkeep n6 hQ hE
  exact end_of_build K B F hpow W hpc hEnd t htb hoff hT hle

/-- **The build's run and the trace's drop**: from 118 through the window (1856), the `KECCAK` state (2009) and the build's end (2656) to the drop's return (2658), or to a stop,
for every state of the pool and every count of threads. The setup of `POOL` ends in `Ep` only (`hE`). -/
theorem packets_run_ends [Host] {rt : Runtime} {S Sr Sd S2 Sm Si k : Nat} {σ : RtState} {tb : BitVec 64} {tlsOff : Nat}
    {x : ProverAsm.Statement.Input} {pi : BitVec 64} {κ : Nat} {img : MemoryImage κ} {steps : Array Step}
    {hold : List (BitVec 64 × Nat)} {a : BuildArgs} {m : MachineData} {Ep : MachineState → Prop} (hE : PoolUninit m.dmem → ∀ d, ProverX64V3Clmul.DispKit.PoolInitIn Ep (ProverX64V3Clmul.Runtime.holeRt rt d) Si tb tlsOff) (K : RunCode k)
    (F : Entry rt S σ tb tlsOff x pi img steps hold a m) (B : ColdLibsDf rt S Sr Sd S2 Sm Si tb tlsOff)
    (hpow : ProgramPowersAt σ m.dmem) (R : BuildRest S σ tb tlsOff a m) :
    Eventually (step1 Host.exe) (PacketCutsOf Ep rt S k σ tb tlsOff x pi hold a m) ⟨m, Host.addrOf (k + 118)⟩ := by
  have n1 := R.window.warm_reads F
  have n2 := R.window.tables_reads F
  have n3 := R.window.layout_taken F
  have n6 := fun b hb ↦ fun h ↦ R.layout b hb (List.mem_append_right _ h)
  rcases F.dispatch with ⟨T, line, hT, ht, hc, ho⟩ | ⟨T, pool, wp, sc, htb, hoff, hT, hready, hplaces, hplaced, hs, hb⟩
  · by_cases h2 : 2 ≤ T
    · exact run_two (hE hc.once) K F B hpow h2 hT ht hc ho R.link (R.window.image_reads F hc.once ht h2) n2 n3 n6 R.image
    · obtain ⟨-, -, -, -, -, -, h1⟩ := id ht
      obtain rfl : T = 1 := by omega
      exact run_one K F B hpow ht hc ho R.link n1
        n2 n3 n6 R.image
  · obtain ⟨h4, h5⟩ := R.window.pool F htb hoff hready (hb _ (List.mem_cons_of_mem _ (by
      simp only [List.mem_append]
      exact .inl (.inr F.programOwned))))
    exact run_warm K F B hpow htb hoff hT hready hplaces hplaced hs hb R.link
      n1 n2 n3 h4 h5 n6 R.image

/-- **The build's run and the trace's drop**: from 118 through the window (1856), the `KECCAK` state (2009) and the build's end (2656) to the drop's return (2658), or to a stop,
for every state of the pool and every count of threads. -/
theorem packets_run [Host] {rt : Runtime} {S Sr Sd S2 Sm Si k : Nat} {σ : RtState} {tb : BitVec 64} {tlsOff : Nat}
    {x : ProverAsm.Statement.Input} {pi : BitVec 64} {κ : Nat} {img : MemoryImage κ} {steps : Array Step}
    {hold : List (BitVec 64 × Nat)} {a : BuildArgs} {m : MachineData} (K : RunCode k)
    (F : Entry rt S σ tb tlsOff x pi img steps hold a m) (B : ColdLibsDf rt S Sr Sd S2 Sm Si tb tlsOff)
    (hpow : ProgramPowersAt σ m.dmem) (R : BuildRest S σ tb tlsOff a m) :
    Eventually (step1 Host.exe) (PacketCuts rt S k σ tb tlsOff x pi hold a m) ⟨m, Host.addrOf (k + 118)⟩ :=
  packets_run_ends (fun _ _ ↦ (B.df.hole _).from) K F B hpow R

end

#guard_axioms packets_run

end ProverAsm.Contract.Prove.Handoff
