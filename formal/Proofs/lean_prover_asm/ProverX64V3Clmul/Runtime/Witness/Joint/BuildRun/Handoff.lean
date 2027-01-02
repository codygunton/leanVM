import ProverX64V3Clmul.Runtime.Witness.Joint.BuildRun.Cold
import ProverX64V3Clmul.Runtime.Witness.Joint.FixedTogether
import ProverAsm.Contract.Prove.Handoff.Start
import ProverAsm.Contract.Prove.EntryRest
import ProverAsm.Contract.Prove.RunLibs
import ProverAsm.Heavy

/-!
# P.05: the build with no pool, two threads detected (x86-64)

**`no_pool_premises`**: the premises of the first part of `P05BuildNoPool` at one state at 118 of the model host: the placed code, the library's contracts from the one model library (`ColdLibsDf`), the build's start (`Handoff.Entry`),
`TABLES` built, the clauses beside the caller's (`BuildRest`), no pool, and a `TOPOLOGY` that counts two threads. The state is the one of `Cold.lean`, for the run of `Args.lean` with a row in each table.

**What it does not show**: the premises of the second part (`SetupConditions`), which `Stops.lean` has for the state with a full heap; that a run of the prover comes to this state.
-/

namespace ProverX64V3Clmul.Runtime.Witness.BuildRun.Cold

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime
open ProverAsm.Runtime.LibcWitness hiding pl off
open ProverAsm.Contract.Layout ProverAsm.Contract.Bus.LayoutDrop
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Witness.EntryProve
open ProverAsm.Contract.Prove.Handoff (Entry ProgramPowersAt SeedAt fileAt_sub loaderAt_sub)
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Build.X64
open ProverAsm.Witness.LayoutBuild (rsp ex pg bk wordOf_ws inRange_bound)
open ProverAsm.Witness.EntryLoaded (nat_ofNat)
open ProverAsm.Witness.ColdFill ProverAsm.Witness.LayoutHeap
open ProverAsm.Witness.WarmState (Seed piA)

/-- The bump value before the layout's blocks. -/
local notation "hpL" => (0x10300CF0 : Nat)

/-- The run's input: the program of `Args.lean`, the rate `1`. -/
def inputN (adv : LeanVM.Prover.Exec.Advice) (pi : LeanVM.Semantics.PublicInput) : ProverAsm.Statement.Input := ⟨progN, adv, pi, 1⟩

/-- The transcript's seed of this input. -/
noncomputable def seedN (x : ProverAsm.Statement.Input) : Seed := (LeanVM.Protocol.Verifier.fiatShamirIv (LeanVM.bytecodeWords x.prog), LeanVM.publicInputDigest x.input)

section
variable [Host] {G C : Label → Nat} {S B : Nat} {q : BitVec 64} {σ : RtState} {d : DataMem} {s : Seed}

omit [Host] in
/-- The program's block. -/
theorem program_block : vecBlock (mS s d).dmem (proveBuildLoc.program (mS s d)) 48 = (ins, 384) := by
  have h8 : wordOf (dE s d) (off pg 8) 8 = ins.toNat := wordOf_ws (b := off pg 8) e_pg 1 _ (by decide) (by decide) (by decide) (by decide)
  have h0 : wordOf (dE s d) pg 8 = 8 := wordOf_ws (b := pg) e_pg 0 8 (by decide) (by decide) (by decide) (by decide)
  show (BitVec.ofNat 64 (wordOf (dE s d) (off pg 8) 8), 48 * wordOf (dE s d) pg 8) = _
  rw [h8, h0]
  rfl

omit [Host] in
/-- The span of the run's events. -/
theorem span_eq : argsS.run.span = 24 := rfl

omit [Host] in
/-- The frame's word with the public input's address. -/
theorem seed_word : frameWord (mS s d) 472 = piA.toNat := wordOf_ws (b := off rsp 472) e_fr1 59 piA.toNat (by decide +kernel) (by decide) (by decide +kernel) (by decide)

omit [Host] in
/-- Where the program is. -/
theorem program_eq : proveBuildLoc.program (mS s d) = pg := rfl

omit [Host] in
/-- The arguments' regions, as the build's start lists them. -/
theorem args_eq : buildReads proveBuildLoc (mS s d) ++ argsS.taken ++ traceBlocks (mS s d).dmem (off (proveBuildLoc.exec (mS s d)) 56) = argRegions argsS (mS s d) := by
  rw [argRegions, List.append_assoc]

/-- `TABLES` is the program's. -/
theorem powers_at {top : Nat} (H : GrownTo top G C σ d) (hF : HostFacts G C) : ProgramPowersAt σ (dE s d) := by
  have hT := tablesE (s := s) H hF
  have hpow : ProgramPowersAt σ (dE s d) := ⟨hT.1, by
    have h := hT.1.2
    unfold GPowTablesMem at h
    refine ⟨fun i hi ↦ ?_, hT.2⟩
    rw [show (48#64 : BitVec 64) = BitVec.ofNat 64 48 from rfl, ProverAsm.Runtime.add_ofNat_add]
    exact h.1 (48 + i) (by omega)⟩
  exact hpow

/-- **The build's start holds at this state**, for each input of the program. -/
theorem entry_at {top : Nat} (H : GrownTo top G C σ d) (hF : HostFacts G C) (h8 : 8 ≤ S) (hS : S ≤ 0x40000) {x : ProverAsm.Statement.Input} (hx : x.prog = progN) (hr : x.rho = 1) (hs : s = seedN x) :
    Entry (wrt B) S σ tbP (C scratchDtpoffLabel) x piA imgN stepsN ((ins, 384) :: gPowBlocks (dE s d)) (onFoot argsS (mS s d)) (mS s d) := by
  have F := cold_of_grown (s := s) (B := B) H hF h8 hS
  have hI := F.buildIn
  have hL : (onFoot argsS (mS s d)).LanesHeld := F.lanes
  have hsub : ∀ r ∈ proveImage.fixed ++ proveImage.writable ++ proveImage.cells tbP, r ∈ imageList tbP := fun r hr ↦
    (List.mem_append.1 hr).elim (fun h ↦ List.mem_append_left _ (prove_sub_all.all h)) fun h ↦ List.mem_append_right _ (prove_sub_all.cells tbP h)
  have iv : NativeRustcX64.BytesAt (dE s d) (pg + 184#64) (LeanVM.Protocol.KeccakHash.digestBytes s.1) := e_iv
  have dig : NativeRustcX64.BytesAt (dE s d) piA (ProverAsm.Contract.Transcript.piBytes s.2) := e_pi
  rw [show s.1 = LeanVM.Protocol.Verifier.fiatShamirIv (LeanVM.bytecodeWords x.prog) by rw [hs, seedN]] at iv
  rw [show s.2 = LeanVM.publicInputDigest x.input by rw [hs, seedN]] at dig
  have foot : ∀ {r : BitVec 64 × Nat} {q}, r ∈ argRegions argsS (mS s d) → InRange r.1 r.2 q → (0x200000 ≤ q.toNat ∧ q.toNat < 0x220018) ∨ (0x10100760 ≤ q.toNat ∧ q.toNat < 0x10400000) :=
    fun hr hq ↦ caller_at (List.mem_append_left _ hr) hq
  have holdAt : ∀ {b : BitVec 64 × Nat} {q}, b ∈ (ins, 384) :: gPowBlocks (dE s d) → InRange b.1 b.2 q → (0x10300B70 ≤ q.toNat ∧ q.toNat < 0x10300CF0) ∨ q.toNat < 0x10100030 := fun {b q} hb hq ↦ by
    rcases List.mem_cons.1 hb with rfl | hb
    · have := rgN (A := 0x10300B70) (n := 384) hq (by decide)
      omega
    · rw [blocksE H hF] at hb
      have := buf_at hb hq
      omega
  have seedAt : ∀ {q}, InRegions [(proveBuildLoc.program (mS s d) + 184#64, 32), (piA, 48)] q → 0x2000B8 ≤ q.toNat ∧ q.toNat < 0x202030 := fun {q} ⟨r, hr, hq⟩ ↦ by
    rw [program_eq] at hr
    have h1 := (by decide : ∀ r ∈ ([(pg + 184#64, 32), (piA, 48)] : List (BitVec 64 × Nat)), 0x2000B8 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ 0x202030) r hr
    have := inRange_bound rfl hq (by omega)
    omega
  exact {
    rows := by
      rw [hx]
      exact { F.rows with }
    layout := by
      rw [hx]
      exact F.layout
    admitted := F.admitted
    args := hI.at_ hL _ fun _ _ ↦ rfl
    argsStable := hI.at_ hL
    layoutOff := hI.layoutOff
    counts := hI.rows.counts
    spanBound := by
      show argsS.run.span < 2 ^ 60
      rw [span_eq]
      decide
    bytecodeCounts := hI.rows.counters
    bytecodeCountSize := F.counters.size.trans F.rows.size.symm
    liveIn := F.liveIn
    rate := by
      rw [hr]
      exact ⟨rfl, Nat.le_refl 1, by decide⟩
    seed := by
      unfold SeedAt
      rw [program_eq]
      exact ⟨seed_word, iv, dig⟩
    seedBounds := by
      rw [program_eq]
      show NoWrap (pg + 184#64) 32 ∧ NoWrap piA 48
      unfold NoWrap
      decide
    seedOff := fun q hq ↦ by
      have h1 := seedAt hq
      refine ⟨fun ho ↦ ?_, fun hx ↦ ?_, fun hx ↦ ?_, fun ⟨r, hr, hx⟩ ↦ ?_, fun b hb hx ↦ ?_⟩
      · have := ownE H ho
        omega
      · have := scrS hS hx
        omega
      · have hx : InRange (rspOf (mS s d) - BitVec.ofNat 64 8) (2888 + 8) q := hx
        rw [show rspOf (mS s d) - BitVec.ofNat 64 8 = BitVec.ofNat 64 0xFFFF8 by rw [rspS]; decide] at hx
        have := rgN hx (by decide)
        omega
      · have := ProverAsm.Witness.WarmState.img_at hF (hsub r (by
          simp only [List.mem_append] at hr ⊢
          tauto)) hx
        omega
      · have := liveE H hb hx
        omega
    frame := F.frame
    stackOffLive := F.stackOffLive
    align := F.align
    df := F.df
    runtime := F.runtime
    dispatcher := (F.cold.scratch 0 Nat.one_pos).2.2.2.2.1
    link := F.link'
    file := fileAt_sub F.file
    fillsPlaced := fillRodata_placed F.link.link
    powersConst := ⟨gPowersConst_word F.file, gPowersConst_align F.link.link⟩
    loader := loaderAt_sub F.loader
    image := fun r hr ↦ F.image r (hsub r hr)
    imageOffFrame := fun q ⟨r, hr, hq⟩ ↦ F.imageOffFrame q ⟨r, hsub r hr, hq⟩
    hole := F.hole
    tables := F.tables
    inTask := F.inTask
    owned := fun b hb ↦ by
      rcases List.mem_append.1 hb with hb | hb
      · exact F.owned b hb
      rcases List.mem_cons.1 hb with rfl | hb
      · exact (live_iff H).2 (.inl (.inl (by decide)))
      · exact gPow_live F.tables hb
    holdOff := fun q ⟨b, hb, hq⟩ ⟨r, hr, hx⟩ ↦ by
      have h1 := holdAt hb hq
      have h2 : r.1.toNat + r.2 ≤ 0x10300B70 ∧ 0x10100760 ≤ r.1.toNat := by
        rcases List.mem_append.1 hr with hr | hr
        · exact (by decide : ∀ r ∈ takenA, r.1.toNat + r.2 ≤ 0x10300B70 ∧ 0x10100760 ≤ r.1.toNat) r (taken_eq ▸ hr)
        · exact (by decide : ∀ r ∈ traceA, r.1.toNat + r.2 ≤ 0x10300B70 ∧ 0x10100760 ≤ r.1.toNat) r (trace_eq ▸ hr)
      have := inRange_bound rfl hx (by omega)
      omega
    programOwned := by
      rw [program_block]
      exact List.mem_cons_self
    tablesOwned := fun b hb ↦ List.mem_cons_of_mem _ hb
    frameOff := by
      have h := F.frameOff
      rw [← args_eq] at h
      exact h
    regions := by
      have h := F.regions
      rw [← args_eq] at h
      exact h
    inputsOff := fun p hp ↦ by
      rcases hp with ⟨r, hr, hq⟩ | hq | ⟨b, hb, hq⟩
      · have h1 := foot hr hq
        refine ⟨((F.mine hr).2.2 p hq).own, fun hx ↦ ?_, fun hx ↦ ?_⟩
        · have := scrS hS hx
          omega
        · have := rgN (A := 0x100000) (n := 2888) hx (by decide)
          omega
      · have h1 := rgN (A := 0x100980) (n := 208) hq (by decide)
        refine ⟨fun ho ↦ ?_, fun hx ↦ ?_, fun _ ↦ hq⟩
        · have := ownE H ho
          omega
        · have := scrS hS hx
          omega
      · have h1 := caller_at (List.mem_append_right _ hb) hq
        obtain ⟨hc, hl⟩ := F.layout_live hb
        refine ⟨(F.live_byte hc hl hq).own, fun hx ↦ ?_, fun hx ↦ ?_⟩
        · have := scrS hS hx
          omega
        · have := rgN (A := 0x100000) (n := 2888) hx (by decide)
          omega
    dispatch := .inl ⟨2, scratchEmpty, by decide, topoE H hF, F.cold, fun q ⟨r, hr, hq⟩ ⟨r', hr', hx⟩ ↦ by
      have h2 : (0xC0000 ≤ q.toNat ∧ q.toNat < 0x220018) ∨ (0x10000020 ≤ q.toNat ∧ q.toNat < 0x10400000) := by
        rcases List.mem_cons.1 hr' with rfl | hr'
        · have := frame_at hS hx
          omega
        rcases List.mem_append.1 hr' with hr' | hr'
        · rcases List.mem_append.1 hr' with hr' | hr'
          · have := caller_at (show r' ∈ callerRegions argsS (mS s d) by rw [callerRegions, ← args_eq]; exact hr') hx
            omega
          · rcases List.mem_cons.1 hr' with rfl | hr'
            · have := rgN (A := 0x10300B70) (n := 384) hx (by decide)
              omega
            · rw [blocksE H hF] at hr'
              have := buf_at hr' hx
              omega
        · have := seedAt ⟨r', hr', hx⟩
          omega
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · have := scratchC hF (.inl hq)
        omega
      · exact no_line hq⟩ }

/-- **The clauses beside it hold at this state.** -/
theorem rest_at {top : Nat} (H : GrownTo top G C σ d) (hF : HostFacts G C) (h8 : 8 ≤ S) (hS : S ≤ 0x40000) : BuildRest S σ tbP (C scratchDtpoffLabel) (onFoot argsS (mS s d)) (mS s d) := by
  have F := cold_of_grown (s := s) (B := 0) H hF h8 hS
  have run0 : ∀ {b : BitVec 64 × Nat}, b ∈ argsS.taken ++ traceBlocks (mS s d).dmem (off (proveBuildLoc.exec (mS s d)) 56) → b ∈ runR := fun hb ↦
    (List.mem_append.1 hb).elim taken_sub fun h ↦ trace_sub (trace_eq ▸ h)
  have foot : ∀ {r : BitVec 64 × Nat} {q}, r ∈ argRegions argsS (mS s d) → InRange r.1 r.2 q → (0x200000 ≤ q.toNat ∧ q.toNat < 0x220018) ∨ (0x10100760 ≤ q.toNat ∧ q.toNat < 0x10400000) :=
    fun hr hq ↦ caller_at (List.mem_append_left _ hr) hq
  have noPool : ∀ {T : Nat} {p wp : BitVec 64} {sc : Scratches}, PoolReady σ T p wp (tbP + addrOf workerIdDtpoffLabel) sc (mS s d).dmem → ¬ 2 ≤ T := fun hr h2 ↦
    absurd ((hr.1.2.1 h2).pool.2.1.2.symm.trans F.cold.once.2) (by decide)
  have obj : ∀ {q}, InRegions (callerObjs (mS s d)) q → (0x200000 ≤ q.toNat ∧ q.toNat < 0x220018) ∨ (0x10100760 ≤ q.toNat ∧ q.toNat < 0x10400000) := fun ⟨r, hr, hq⟩ ↦
    foot (List.mem_append_left _ (List.mem_append_left _ (callerObjs_sub r hr))) hq
  exact {
    image := ⟨F.link, F.file, F.loader, F.image, F.imageOffFrame⟩
    link := F.buildLink
    record := fun T p wp sc _ _ hr h2 _ ↦ absurd h2 (noPool hr)
    objs := fun q hq ↦ ⟨fun hx ↦ by
      obtain ⟨r, hr, hx⟩ := warmList_image hx
      have := ProverAsm.Witness.WarmState.img_at hF hr hx
      have := obj hq
      omega, fun ⟨b, hb, hx⟩ ↦ by
      have hb : b ∈ gPowBlocks (dE s d) := hb
      rw [blocksE H hF] at hb
      have := buf_at hb hx
      have := obj hq
      omega⟩
    setup := fun _ T _ _ q ⟨r, hr, hx⟩ hq ↦ by
      have := ProverAsm.Witness.WarmState.img_at hF hr hx
      have := obj hq
      omega
    tables := fun b hb ↦ by
      have hb : b ∈ gPowBlocks (dE s d) := hb
      rw [blocksE H hF] at hb
      have h1 : b.1.toNat < 0x10100030 := (by decide : ∀ b ∈ ([(BitVec.ofNat 64 0x10000020, 0x80000), (BitVec.ofNat 64 0x10080030, 0x80000)] : List (BitVec 64 × Nat)), b.1.toNat < 0x10100030) b hb
      refine ⟨fun e ↦ ?_, fun hx ↦ ?_⟩
      · rw [program_block] at e
        subst e
        exact absurd h1 (by decide)
      · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 (lay_sub hx)
        have := blk_at hc
        simp only [toB] at h1
        rw [nat_ofNat (by omega)] at h1
        omega
    layout := fun b hb hx ↦ by
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 (lay_sub hb)
      have h1 := blk_at hc
      have h2 := runR_at _ (run0 hx)
      simp only [toB] at h2
      rw [nat_ofNat (by omega)] at h2
      omega
    threads := fun T p wp sc _ _ hr i h0 hi ↦ absurd (show 2 ≤ T by omega) (noPool hr) }

end

/-! ## On the host -/

open ProverAsm.Witness.ColdLib ProverAsm.Witness.CallLabels ProverAsm.Witness.PlaceCells ProverAsm.Witness.SeqHost
open ProverAsm.Witness.Place ProverAsm.Witness.Place.All
open ProverAsm.Contract.Prove.PlacedCode

section

attribute [local instance high] host2
attribute [local instance high] instLabelsOfHost

/-- **The premises of the first part of `P05BuildNoPool` hold together**, for each input of the program, with two threads in `TOPOLOGY` and no pool. -/
theorem no_pool_premises (adv : LeanVM.Prover.Exec.Advice) (pi : LeanVM.Semantics.PublicInput) : ∃ (rt : Runtime) (k Sbuild Sr Sd S2 Sm Si : Nat) (σ : RtState) (hold : List (BitVec 64 × Nat)) (a : BuildArgs) (m : MachineData),
    RunCode k ∧ ColdLibsDf rt Sbuild Sr Sd S2 Sm Si tbP offH ∧ rt.budget ≤ Si ∧ Entry rt Sbuild σ tbP offH (inputN adv pi) piA imgN stepsN hold a m ∧ ProgramPowersAt σ m.dmem ∧
      BuildRest Sbuild σ tbP offH a m ∧ PoolUninit m.dmem ∧ TopologyAt 2 m.dmem := by
  obtain ⟨_⟩ := ProverAsm.Witness.WarmProve.end_exists
  obtain ⟨B, Sw, h1, h2, hl, ⟨cd, hp⟩, hdk, hoff, hrc⟩ := ProverAsm.Witness.ColdFill.library_together
  obtain ⟨σ, d, H⟩ := grown hostFacts2
  have hE := entry_at (B := B) (S := B + 124488) H hostFacts2 (by omega) (by omega) (x := inputN adv pi) rfl rfl rfl
  have hR := rest_at (s := seedN (inputN adv pi)) (S := B + 124488) H hostFacts2 (by omega) (by omega)
  have hP := powers_at (s := seedN (inputN adv pi)) H hostFacts2
  have F := cold_of_grown (s := seedN (inputN adv pi)) (B := B) (S := B + 124488) H hostFacts2 (by omega) (by omega)
  have hlib := ColdLibsDf.of_contracts hrc hdk (Nat.le_refl (B + 124488)) h2
  exact ⟨wrt B, cd, _, _, _, _, _, _, σ, _, _, _, runCode hl more2 hp, hlib, Nat.le_add_right _ _, hE, hP, hR, F.cold.once, topoE H hostFacts2⟩

end

#guard_axioms no_pool_premises

end ProverX64V3Clmul.Runtime.Witness.BuildRun.Cold
