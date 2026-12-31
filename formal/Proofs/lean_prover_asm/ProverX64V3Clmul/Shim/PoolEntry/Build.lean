module

public import ProverX64V3Clmul.Shim.PoolEntry.BuildStatement
public import ProverAsm.Contract.Prove.ProgressAt118
public import ProverAsm.Contract.Prove.ProgressTaus
public import ProverAsm.Layout.TableFill.OfPre
import ProverX64V3Clmul.Shim.PoolEntry.Fill
import ProverAsm.Contract.Prove.ProgressLibs
import ProverAsm.Layout.X64.Build.S4.Run
import ProverAsm.Layout.X64.Build.ShapePlaced
import ProverAsm.Layout.X64.Build.PoolStart
import ProverAsm.Layout.X64.Tables.KeccakPadding
import ProverAsm.Layout.TableFill.Spec
import ProverAsm.Bus.X64.Sort.IpnP.Closed
import ProverAsm.Heavy

/-!
# The pool over the build, for each state with what the walk needs

- **`p05_buildProgress_lacks`**: `P05BuildProgress` with `ProgressLacks` as one more fact of the entry. `p05_buildProgress_of`: `P05BuildProgress` itself, if each of its entries has
  `ProgressLacks`;
- `progressLacks_of_run`: the build's start in a call of the prover has it;
- **`no_frozen_entry`**: with no pool and two threads or more, no state has the precondition of `P05BuildProgress`. So it says nothing of the build that sets the pool up;
- **`p05_iff`**: `P05` holds exactly if its clauses on the table fills and on the build's progress do.

**Why `P05BuildProgress` is not proved as it is written.** Its precondition does not give `ProgressLacks`. Two clauses can be seen without a machine: the bounds on the stacks allow `Sw < S + 2728`
(`Progress.sizes_not_enough`), and the clauses on the layout's values allow a table with the height `64` and no placed column (`Progress.bareLayout_shape`), where the walk of the fills
has no bound on the height. The other four are two contracts that say what the sort and the padding leave alone, and two functions that the text does not ask to be placed. This is no proof
that the text is false. A state shows the second (`build_pre_lacks`, `ProverAsm/Witness/BuildLacks.lean`): it has the build's precondition and the pool's placement, and a table with no placed column. **`hLack_false`**: on a host with such a state the premise of
`p05_buildProgress_of` is false. That state's labels are a table of addresses with no code, so no host with the prover's code is shown to have one.
-/

namespace ProverX64V3Clmul.Shim.PoolEntry

open NativeRustcX64 LeanVM LeanVM.Semantics LeanVM.Prover LeanVM.Extraction Wave0.Runtime
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove.PlacedCode (RunCode)
open ProverAsm.Contract.Prove.Progress
open ProverAsm.Contract.Sort (IpnsortHoleSpec)
open ProverAsm.Layout.X64.Build ProverAsm.Layout.TableFill

@[expose] public section

/-- **What the build's walk needs and the precondition of `P05BuildProgress` does not say**: each of the first five tables has a placed column, a worker's stack has a claim's frames above `S`,
the sort and the padding leave the hole alone, and two functions of the `KECCAK` witness are placed. The build's start in a call of the prover has it (`progressLacks_of_run`); the build's precondition alone does not give it (`hLack_false`, `build_pre_lacks`). -/
structure ProgressLacks [Host] (rt : Runtime) (S Sw Ss Sp : Nat) (a : BuildArgs) : Prop where
  tablesPlaced : TablesPlaced a.layout
  claimRoom : S + 2728 ≤ Sw
  sortHole : IpnsortHoleSpec rt Ss
  paddingKept : PaddingKeptSpec rt Sp
  lanesCode : ∃ k, Placed ProverX64V3Clmul.KeccakGkr.Closure1Closure1.code k
  linearCode : ∃ k, Placed ProverX64V3Clmul.Keccak.WitnessXor.code k

end

public section

/-- **The actual run has each clause of `ProgressLacks`**: `Entry` and the placed code are facts of `ProgressStart` and of its premises, and `ProveLibrary` gives the stacks. -/
theorem progressLacks_of_run [Host] {rt : Runtime} {S Sw k : Nat} {σ : RtState} {tb cell : BitVec 64} {tlsOff : Nat} {x : ProverAsm.Statement.Input} {pi : BitVec 64}
    {κ : Nat} {img : MemoryImage κ} {steps : Array Step} {hold : List (BitVec 64 × Nat)} {a : BuildArgs} {m : MachineData} (K : RunCode k)
    (h : RuntimeContracts rt rt.budget Sw tb cell tlsOff) (hSw : rt.budget + 51888 ≤ Sw) (F : Handoff.Entry rt S σ tb tlsOff x pi img steps hold a m) :
    ProgressLacks rt rt.budget Sw 13696 (rt.budget + 512) (onFoot a m) := by
  obtain ⟨kt, kj, kR, kL, kn, kc, km, kr, kf, kb, kl, hcb, hcs⟩ := K.build
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, ⟨⟨_, q1⟩, ⟨_, q2⟩, ⟨_, q3⟩, ⟨_, q4⟩, ⟨_, q5⟩⟩, -⟩ := K.fills
  have hC := contracts_up h.1 (Nat.le_refl _)
  exact {
    tablesPlaced := layoutOf_tablesPlaced F.layout
    claimRoom := by omega
    sortHole := ProverAsm.Bus.X64.Sort.IpnP.ipnsort_hole_closed hcs.sort (Nat.le_refl _)
    paddingKept := ProverAsm.Layout.X64.Tables.paddingSpec q1 q2 q3 q4 q5 hC.2.2.2.2.2.1 (Nat.le_refl _)
    lanesCode := ⟨_, hcb.lanes⟩
    linearCode := ⟨_, hcb.linear⟩ }

section
variable [Host] {rt : Runtime} {S Sw Sbuild : Nat} {tb cell : BitVec 64} {off : Nat}

/-- **The pool over the build, from each entry with `ProgressLacks`.** -/
theorem p05_buildProgress_lacks : P05BuildProgressWith (ProgressLacks rt S Sw) rt S Sw Sbuild tb cell off := by
  intro hbp hrc k Sj Sl Sb Sp Sf SdFill Ss Si S2 Sm hpk hB hS1 hS2 hSi _ _ hcpyM _ _ hSb hSl hSp hSf
    hSs hD1 hD2 hD3 hF1 hF2 hF3 hRA hRes hMem hFCI _ _ _ _ _ _ hBL hNC hPad _ hSort σ T p wp sc a htb hoff m ⟨hpre, hP, L⟩
  have hw := L.claimRoom
  have plB : ∀ {c}, c ∈ BuildBodies → ∃ k, Placed c k := fun hc ↦ hbp _ (List.mem_append_left _ (List.mem_append_right _ hc))
  have hbf : BodiesPlaced (RuntimeBodies ++ FillBodies) := fun c hc ↦ hbp c (by
    simp only [List.mem_append] at hc ⊢
    exact hc.elim (fun h ↦ .inl (.inl h)) .inr)
  obtain ⟨kt, hpT⟩ := plB (c := ProverX64V3Clmul.Pool.Closure0Closure0.code) (by simp [BuildBodies])
  obtain ⟨kj, hpJ⟩ := plB (c := ProverX64V3Clmul.Witness.SplitStackClosure3Closure0.code) (by simp [BuildBodies])
  obtain ⟨kR, hpR⟩ := plB (c := ProverX64V3Clmul.KeccakGkr.RunClosure1Closure0.code) (by simp [BuildBodies])
  obtain ⟨kc, hpC⟩ := plB (c := ProverX64V3Clmul.Witness.Closure5Closure3Closure0.code) (by simp [BuildBodies])
  obtain ⟨km, hpM⟩ := plB (c := ProverX64V3Clmul.Witness.Closure5Closure2.code) (by simp [BuildBodies])
  obtain ⟨kL, hpL⟩ := L.lanesCode
  obtain ⟨kLin, hpLin⟩ := L.linearCode
  have hc : BuildCode k kt kj kR kL kLin kc km := ⟨hpk, hpT, hpJ, hpR, hpL, hpLin, hpC, hpM⟩
  have hz : ProgressSizes rt.budget S Sw Sbuild Sj Sl Sb Sp Sf SdFill Ss Si S2 Sm := {
    runtime := hrc.1.1.1
    reserve := hB.reserve
    setup := hB.setup
    drain := hB.drain
    sort := hB.sort
    padding := hB.padding
    workerRuntime := hB.workerRuntime
    claim := hB.claim
    linear := hB.linear
    inlineClaim := hB.inlineClaim
    laterCopy := hB.laterCopy
    fillClaim := hB.fillClaim
    fillDrain := hB.fillDrain
    fillLibc := hB.fillLibc
    fillSetup := hB.fillSetup
    jobLow := hS1
    jobHigh := hS2
    setupLow := hSi
    blockLanes := hSb
    lanes := hSl
    pad := hSp
    fill := hSf
    fillLow := hD1
    fillHigh := hD2
    fillJob := hD3
    fillRuntime := hF1
    fillInit := hF2
    fillPool := hF3 }
  have hfs : FillsSpecOn rt Sf cell tb sc.off AtStop := by
    rw [hoff]
    exact fun v kind hk σ T pool wp sc a ho hst m he ↦
      fillClause_placed hbf hrc hD1 hD2 hF1 hF3 hMem hk (hFCI kind).claimAt σ T pool wp sc a ho hst stopsOk_atStop m he
  obtain ⟨Sr, Sd, S2', hs, h1, h2, h3, h4⟩ := hz.stacks hw
  have hC := contracts_up hrc.1 h1
  have hf : FillsRun AtStop (rt.withBudget S) Sbuild k T p wp cell tb sc :=
    S4.fills_run (Sr := Sr) (Sp := Sp) hpk hs.lib hSf hC.2.2.2.2.2.2.2.2.1 hNC hSp L.paddingKept (fillsSpecOn_withBudget hfs)
  refine (build_run hc hs (buildLibs_of_contracts hrc hMem hRA hRes hBL htb hoff h1 h2 h3 h4 L.sortHole hf)
    hC.2.2.2.2.2.2.2.2.2.2.2.1 hC.2.2.1 hC.1 hcpyM (buildPreAt_withBudget.2 hpre.held.1) (tausFit_of_buildPre hpre L.tablesPlaced) hpre.held.2).mono fun st hx ↦ ?_
  rcases hx with hx | ⟨hpc, hq⟩
  · exact .inr hx
  refine .inl ⟨hpc, ?_⟩
  obtain ⟨σ', _, -, -, -, -, -, ⟨lines, hd, -, -⟩, -, hit, -, hso, -⟩ := hq
  have h := ProverAsm.Layout.X64.Build.Back.placed_of_build hpre.held.1 ⟨hP.scratch, hP.starts, hP.tables, hP.buffers⟩ hd hso
  exact ⟨σ', lines, hd, ⟨h.scratch, h.starts, h.tables, h.buffers⟩, hit⟩

/-- With as many bytes of stack as there are addresses, a contract of the sort asks nothing. -/
private theorem sort_huge (rt : Runtime) : IpnsortSpec rt (2 ^ 64) := fun _ _ m h ↦ absurd h.1.1.1 (Nat.not_le.2 (rspOf m).isLt)

private theorem padding_huge (rt : Runtime) : PaddingSpec rt (2 ^ 64) := fun _ _ _ _ m h ↦ absurd h.1.1.1 (Nat.not_le.2 (rspOf m).isLt)

/-- **The premise of `p05_buildProgress_of` is false** on a host with a state that has the build's precondition and the pool's placement, but a table with no placed column. -/
theorem hLack_false {rt : Runtime} {S Sw : Nat} {tb cell : BitVec 64} {off Sb : Nat} {σ : RtState} {T : Nat} {p wp : BitVec 64} {sc : Scratches} {a : BuildArgs} {m : MachineData} (h1 : sc.tbs 0 = tb) (h2 : sc.off = off)
    (hb : BuildPre rt Sb σ T p wp cell tb sc proveBuildLoc a m) (hP : PoolPlacement σ T p wp cell sc m.dmem) (hn : ¬ TablesPlaced a.layout) :
    ¬ ∀ Ss Sp σ T p wp (sc : Scratches) a m, IpnsortSpec rt Ss → PaddingSpec rt Sp → sc.tbs 0 = tb → sc.off = off →
      BuildPre rt Sb σ T p wp cell tb sc proveBuildLoc a m → PoolPlacement σ T p wp cell sc m.dmem → ProgressLacks rt S Sw Ss Sp a :=
  fun h ↦ hn (h _ _ σ T p wp sc a m (sort_huge rt) (padding_huge rt) h1 h2 hb hP).tablesPlaced

/-- **`P05BuildProgress`, if each of its entries has `ProgressLacks`.** The premise is false on a host with a state as in `hLack_false`. -/
theorem p05_buildProgress_of
    (hLack : ∀ Ss Sp σ T p wp (sc : Scratches) a m, IpnsortSpec rt Ss → PaddingSpec rt Sp → sc.tbs 0 = tb → sc.off = off →
      BuildPre rt Sbuild σ T p wp cell tb sc proveBuildLoc a m → PoolPlacement σ T p wp cell sc m.dmem → ProgressLacks rt S Sw Ss Sp a) :
    P05BuildProgress rt S Sw Sbuild tb cell off :=
  fun h1 h2 k Sj Sl Sb Sp Sf SdFill Ss Si S2 Sm a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 hPad a35 hSort
    σ T p wp sc a htb hoff m ⟨hpre, hP⟩ ↦
  p05_buildProgress_lacks h1 h2 k Sj Sl Sb Sp Sf SdFill Ss Si S2 Sm a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 hPad a35 hSort
    σ T p wp sc a htb hoff m ⟨hpre, hP, hLack Ss Sp σ T p wp sc a m hSort hPad htb hoff hpre hP⟩

/-- **`P05` is its two clauses on the table fills and on the build's progress**: the other ten hold for each state (`p05Rest`). -/
theorem p05_iff : P05 rt S Sw tb cell off ↔ (S ≤ Sw → cell = tb + addrOf workerIdDtpoffLabel → ScratchDtpoff off → RuntimeContracts rt S Sw tb cell off →
    (∀ Sf Sd, P05TableFillReturn rt S Sw Sf Sd cell tb off) ∧ ∀ Sbuild, S + 8 ≤ Sbuild → P05BuildProgress rt S Sw Sbuild tb cell off) := by
  refine ⟨fun h a b c d ↦ ?_, fun h a b c d ↦ ?_⟩
  · obtain ⟨-, -, -, -, -, -, -, -, -, -, h1, h2⟩ := h a b c d
    exact ⟨h1, h2⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := p05Rest a b c d
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h a b c d⟩

end

/-- **The other starts are not in the frozen statement**: with no pool and two threads or more, no state has the frozen entry. -/
theorem no_frozen_entry [Kraken.Labels] {rt : Runtime} {S T T' : Nat} {σ : RtState} {p wp cell tb : BitVec 64} {sc : Scratches} {a : BuildArgs} {m : MachineData}
    (hu : PoolUninit m.dmem) (hT : 2 ≤ T) (ht : TopologyAt T m.dmem) : ¬ BuildPre rt S σ T' p wp cell tb sc proveBuildLoc a m := fun h ↦ by
  obtain ⟨-, -, -, -, hr, -⟩ := h
  obtain rfl := topology_one ht hr.1.1
  exact ready_not_uninit hr hT hu

end

end ProverX64V3Clmul.Shim.PoolEntry

#guard_axioms ProverX64V3Clmul.Shim.PoolEntry.progressLacks_of_run
#guard_axioms ProverX64V3Clmul.Shim.PoolEntry.p05_buildProgress_lacks
#guard_axioms ProverX64V3Clmul.Shim.PoolEntry.p05_buildProgress_of
#guard_axioms ProverX64V3Clmul.Shim.PoolEntry.p05_iff
#guard_axioms ProverX64V3Clmul.Shim.PoolEntry.hLack_false
#guard_axioms ProverX64V3Clmul.Shim.PoolEntry.no_frozen_entry
