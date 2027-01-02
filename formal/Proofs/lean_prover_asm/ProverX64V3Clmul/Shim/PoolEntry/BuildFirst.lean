module

public import ProverX64V3Clmul.Shim.PoolEntry.FrozenFixed
public import ProverX64V3Clmul.Execute.ExecOnce.BuildFirst
import ProverX64V3Clmul.Shim.PoolEntry.Build
import ProverX64V3Clmul.Shim.PoolEntry.Fill
import ProverX64V3Clmul.Shim.PoolEntry.FillInTask
import ProverAsm.Contract.Prove.ProgressTaus
import ProverAsm.Contract.Prove.ProgressLibs
import ProverAsm.Layout.X64.Build.S4.Run
import ProverAsm.Layout.X64.Build.CalleesAlloc
import ProverAsm.Layout.TableFill.Spec
import ProverAsm.Layout.TableFill.Keccak.Claim
import ProverAsm.Heavy

/-!
# The pool over the build, with the first arrival at each cut (x86-64)

**`p05_buildProgress_first`** (`P05BuildProgressFirst`): the clause `P05BuildProgressFixed` of P.05 on one execution. From a state at 118 of `prove_execution` with its precondition, the execution comes to 1856, from there to 2009, and from there to 2656, each at the **first** place at its address, or a stop comes no later
(`FirstCuts`). At 2656 it has the clause's result. So a run that is at 2656 without the result, and that stops later, does not meet it.

**The premises**: those of `P05BuildProgressFixed`, but its contracts are asked at the three hosts with data at a cut (`BuildContracts`), not at the first host: a call of the library, of `__rust_alloc`, of `reserve`, of `block_lanes_into` or of `n_committed_columns` does not come to the cut before it ends. The code of the other functions is placed at these hosts too, which is proved.

**Conditions not shown together**: no state is shown to have these premises at once, with one thread or with more. For `P05BuildProgressFixed` itself one is shown with one thread (`build_together`).

**Not here**: the build with no pool (`P05BuildNoPool`). For its run to 2656 `build_first` says the same, with `RetainedCut` at 2656; its calls of the six fills are not in it.
-/

namespace ProverX64V3Clmul.Shim.PoolEntry

open NativeRustcX64 NativeRustcX64.Sym Wave0.Runtime Frozen.P05
open ProverAsm.Statement ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove.Progress
open ProverAsm.Contract.Prove.EntryImage (joinedAt_mask at2_mask pd_mask buildPreAt_mask tlsByte_mask)
open ProverAsm.Layout.X64.Build ProverAsm.Layout.X64.Build.T ProverAsm.Layout.TableFill
open ProverX64V3Clmul.DispKit ProverX64V3Clmul.Execute.ExecOnce
open ProverX64V3Clmul.Prove (CpuProveExecution.code)

@[expose] public section

/-- The functions that the build runs, beside `prove_execution`: the lists of `P05BuildProgressFixed`. -/
def buildAll : List (List Directive) := RuntimeBodies ++ BuildBodies ++ FillBodies ++ FillBodiesMore ++ BuildBodiesMore

/-- **The contracts that the build's clause takes**, for the stacks `S`, `Sw`, `Sb`, `Sm`. -/
structure BuildContracts [Host] (rt : Runtime) (S Sw Sb Sm : Nat) (tb cell : BitVec 64) (off : Nat) : Prop where
  runtime : RuntimeContracts rt S Sw tb cell off
  copy : MemcpySpec rt Sm
  alloc : RustAllocSpec rt S
  reserve : ReserveS FailStop rt S
  memory : MemSpecs rt rt.budget
  lanes : BlockLanesS FailStop rt Sb
  committed : NCommittedSpec

/-- **The result of the build's clause** at the end `m'` of a build from `m`: the pool after one dispatch, its placement, and `IN_TASK` clear. -/
def BuildKept [Host] (rt : Runtime) (σ : RtState) (T : Nat) (p wp cell tb : BitVec 64) (sc : Scratches) (a : BuildArgs) (m m' : MachineData) : Prop :=
  ∃ σ' lines, DispatchRt rt σ σ' p wp cell T sc a.taken lines m m' ∧ PoolPlacement σ' T p wp cell { sc with lines := lines } m'.dmem ∧ WordAt m'.dmem (tb + addrOf inTaskDtpoffLabel) 1 0

/-- **The pool over the build on one execution `r`**, which is at 118 at the place `i1`: the cuts at 1856, 2009 and 2656, each at the first place at its address from the last one on, or a stop no later; at 2656 the result (`BuildKept`). A stop is a failed allocation (`FailStop`), and only where the arguments do not
refute the build's panics (`¬ StopFacts`) any stop entry. -/
def P05BuildProgressFirst [H : Host] (rt : Runtime) (S Sw Sbuild : Nat) (tb cell : BitVec 64) (off : Nat) : Prop :=
  BodiesPlaced buildAll → rt.budget ≤ S →
  ∀ k Sj Sl Sb Sp Sf SdFill Ss Si S2 Sm, Placed CpuProveExecution.code k →
    BuildFullBudget rt Sbuild S Sj Si Ss S2 Sm → S ≤ Sj → Sj ≤ Sw → S ≤ Si →
    Sb + 8 ≤ Sbuild → Sl + 8 ≤ Sbuild → Sp + 8 ≤ Sbuild → Sf + 8 ≤ Sbuild → Ss + 8 ≤ Sbuild →
    S ≤ SdFill → SdFill ≤ Sw → rt.budget + 4312 ≤ SdFill →
    S + 72464 ≤ Sf → Si + 72464 ≤ Sf → 72464 + SdFill + drainFrame ≤ Sf →
    S + 2728 ≤ Sw → ClaimStack rt SdFill → 13696 ≤ Ss → S + 512 ≤ Sp →
    (∀ n ∈ [1856, 2009, 2656], @BuildContracts (cutHost H (k + n)) rt S Sw Sb Sm tb cell off) →
    ∀ σ T p wp (sc : Scratches) a, sc.tbs 0 = tb → sc.off = off →
      ∀ m, BuildPreHeld rt Sbuild σ T p wp cell tb sc proveBuildLoc a m → PoolPlacement σ T p wp cell sc m.dmem → TausFit a.layout →
        ∀ r : Nat → MachineState, Trace r → (r 0).data.fsBase = Host.tp → ∀ i1, r i1 = ⟨m, Host.addrOf (k + 118)⟩ →
          FirstCuts r (Host.addrOf (k + 1856)) (Host.addrOf (k + 2009)) (Host.addrOf (k + 2656)) (fun st ↦ FailStop st ∨ (AtStop st ∧ ¬ StopFacts a)) (fun _ ↦ True) (fun _ _ ↦ True)
            (fun _ st ↦ BuildKept rt σ T p wp cell tb sc a m st.data) i1

end

private theorem all_apart : (buildAll.all fun F ↦ apart F CpuProveExecution.code) = true := by decide +kernel

public section

/-! ## The three stretches at any host -/

section
variable [Host] {Stp : MachineState → Prop} {rt : Runtime} {S Sw Sbuild Sb Sm Ss Sr Sd S2 : Nat} {tb cell : BitVec 64} {off k e : Nat} {σ : RtState} {T : Nat} {p wp : BitVec 64} {sc : Scratches} {a : BuildArgs} {m : MachineData}
  {kt kj kR kL kLin kc km : Nat}

/-- The contracts of `BuildContracts` at the stacks of the walk. -/
private structure Lib (Stp : MachineState → Prop) (rt : Runtime) (Sr Ss Sd : Nat) (tb cell : BitVec 64) (off : Nat) : Prop where
  malloc : MallocSpec rt Sr
  tls : TlsGetAddrSpec rt Sr tb
  plt : PltJmp "__tls_get_addr"
  drain : DrainSpecMachine rt Sd cell off
  lone : LoneLib rt tb
  alloc : RustAllocSpec rt Sr
  free : FreeSpec rt Sr
  reserve : ReserveS Stp rt Sr
  sort : SortS Stp rt Ss
  memset : MemsetSpec rt Sr
  memcpy : MemcpySpec rt Sr
  lanes : BlockLanesS Stp rt Sr

private theorem lib_of (C : BuildContracts rt S Sw Sb Sm tb cell off) (hst : ∀ s, FailStop s → Stp s) (hb : BodiesPlaced buildAll) (hSs : 13696 ≤ Ss) (h1 : S ≤ Sr) (h2 : Sb ≤ Sr) (h3 : S ≤ Sd) (h4 : Sd ≤ Sw) :
    Lib Stp (rt.withBudget S) Sr Ss Sd tb cell off := by
  have hC := contracts_up C.runtime.1 h1
  have hRes : ReserveS Stp rt S := fun σ v m hm ↦ (C.reserve σ v m hm).mono fun _ h ↦ h.imp_right (hst _)
  have hBL : BlockLanesS Stp rt Sb := fun σ d m hm ↦ (C.lanes σ d m hm).mono fun _ h ↦ h.imp_right (hst _)
  have pl : ∀ {c}, c ∈ BuildBodiesMore → ∃ k, Placed c k := fun hc ↦ hb _ (List.mem_append_right _ hc)
  obtain ⟨c1, -, c2, -, hmal, -, -, -, hfree, -, htls, hplt, -⟩ := hC
  exact {
    malloc := hmal
    tls := htls
    plt := hplt
    drain := C.runtime.withBudget.2.1 Sd h3 h4
    lone := loneLib_of_memSpecs C.runtime C.memory
    alloc := rustAllocSpec_up C.alloc h1
    free := hfree
    reserve := hRes.up h1
    sort := .of_placed ⟨pl (by simp [BuildBodiesMore]), pl (by simp [BuildBodiesMore]), pl (by simp [BuildBodiesMore]), pl (by simp [BuildBodiesMore]), pl (by simp [BuildBodiesMore])⟩ hSs
    memset := c2
    memcpy := c1
    lanes := hBL.up h2 }

private theorem code_of (hp : PlacedBut e CpuProveExecution.code k) (hb : BodiesPlaced buildAll) : ∃ kt kj kR kL kLin kc km, BuildCodeBut e k kt kj kR kL kLin kc km := by
  have pl : ∀ {c}, c ∈ buildAll → ∃ k, Placed c k := fun hc ↦ hb _ hc
  obtain ⟨kt, h1⟩ := pl (c := ProverX64V3Clmul.Pool.Closure0Closure0.code) (by simp [buildAll, BuildBodies])
  obtain ⟨kj, h2⟩ := pl (c := ProverX64V3Clmul.Witness.SplitStackClosure3Closure0.code) (by simp [buildAll, BuildBodies])
  obtain ⟨kR, h3⟩ := pl (c := ProverX64V3Clmul.KeccakGkr.RunClosure1Closure0.code) (by simp [buildAll, BuildBodies])
  obtain ⟨kL, h4⟩ := pl (c := ProverX64V3Clmul.KeccakGkr.Closure1Closure1.code) (by simp [buildAll, BuildBodiesMore])
  obtain ⟨kLin, h5⟩ := pl (c := ProverX64V3Clmul.Keccak.WitnessXor.code) (by simp [buildAll, BuildBodiesMore])
  obtain ⟨kc, h6⟩ := pl (c := ProverX64V3Clmul.Witness.Closure5Closure3Closure0.code) (by simp [buildAll, BuildBodies])
  obtain ⟨km, h7⟩ := pl (c := ProverX64V3Clmul.Witness.Closure5Closure2.code) (by simp [buildAll, BuildBodies])
  exact ⟨kt, kj, kR, kL, kLin, kc, km, hp, h1, h2, h3, h4, h5, h6, h7⟩

/-- 1856 in the run from `m`, where the memory's length is a power of two. -/
private def X18 (rt : Runtime) (Sbuild k : Nat) (σ : RtState) (T : Nat) (p wp cell tb : BitVec 64) (sc : Scratches) (a : BuildArgs) (m : MachineData) (s : MachineState) : Prop :=
  (∃ κ, a.mem.len = 2 ^ κ) ∧ ∃ g, AtT k m S3.c1856 (S3.PD none rt Sbuild σ T p wp cell sc a k tb m) g s

/-- 2009 in that run, from `s` at 1856. -/
private def X20 (rt : Runtime) (Sbuild k : Nat) (σ : RtState) (T : Nat) (p wp cell tb : BitVec 64) (sc : Scratches) (a : BuildArgs) (m : MachineData) (s e : MachineState) : Prop :=
  (∃ κ, a.mem.len = 2 ^ κ) ∧ ∃ g, JoinedAt none rt Sbuild σ T p wp cell sc a k tb m g s e

private theorem to1856 [hst : StopOk Stp a] (hc : BuildCodeBut 1856 k kt kj kR kL kLin kc km) (hs : BuildStacks (rt.withBudget S) Sbuild Sr Ss Sd S2 Sm) (L : Lib Stp (rt.withBudget S) Sr Ss Sd tb cell sc.off)
    (h : BuildPreHeld rt Sbuild σ T p wp cell tb sc proveBuildLoc a m) :
    Eventually (step1 Host.exe) (fun s ↦ X18 (rt.withBudget S) Sbuild k σ T p wp cell tb sc a m s ∨ Stp s) ⟨m, Host.addrOf (k + 118)⟩ := by
  have h1 := hs.budget
  have h2 := hs.claim
  have h3 := hs.lib
  by_cases hκ : ∃ κ, a.mem.len = 2 ^ κ
  · exact (build_1856 (Stp := Stp) hc.main hc.gPowers hc.padTail ((buildPreAt_withBudget (b := S)).2 h.1) hs.lib hs.sort L.malloc L.tls L.plt L.drain (by omega) hs.drain L.alloc L.free L.reserve L.sort L.memset L.lanes).mono
      fun _ h ↦ h.imp_left (⟨hκ, ·⟩)
  · exact (start_stop hc.main h.1 (by omega) hκ).mono fun _ hx ↦ .inr (hst.panic.elim (fun hf ↦ absurd hf.memLen hκ) fun hs ↦ hs _ hx)

private theorem to2009 [StopOk Stp a] (hc : BuildCodeBut 2010 k kt kj kR kL kLin kc km) (hs : BuildStacks (rt.withBudget S) Sbuild Sr Ss Sd S2 Sm) (L : Lib Stp (rt.withBudget S) Sr Ss Sd tb cell sc.off) (htb : sc.tbs 0 = tb)
    (h : BuildPreHeld rt Sbuild σ T p wp cell tb sc proveBuildLoc a m) {s : MachineState} (hX : X18 (rt.withBudget S) Sbuild k σ T p wp cell tb sc a m s) :
    Eventually (step1 Host.exe) (fun e ↦ Stp e ∨ e.pc = Host.addrOf (k + 2009) ∧ True ∧ X20 (rt.withBudget S) Sbuild k σ T p wp cell tb sc a m s e) s := by
  obtain ⟨hκ, g, hA⟩ := hX
  exact (site_2009 (Stp := Stp) hc.main hc.run hc.lanes hc.linear ((buildPreAt_withBudget (b := S)).2 h.1) h.2 L.drain hs.budget hs.claim hs.job hs.linear (htb ▸ L.lone) hA).mono fun _ hx ↦ hx.imp_right fun hJ ↦ by
    have hJ' := hJ
    obtain ⟨_, _, _, _, -, -, -, -, h9⟩ := hJ
    exact ⟨h9.pc, trivial, hκ, g, hJ'⟩

private theorem to2656 [StopOk Stp a] (hc : BuildCodeBut 2656 k kt kj kR kL kLin kc km) (hs : BuildStacks (rt.withBudget S) Sbuild Sr Ss Sd S2 Sm) (L : Lib Stp (rt.withBudget S) Sr Ss Sd tb cell sc.off)
    (hcpy : MemcpySpec rt Sm) (hf : FillsRun Stp (rt.withBudget S) Sbuild k T p wp cell tb sc) (h : BuildPreHeld rt Sbuild σ T p wp cell tb sc proveBuildLoc a m) (hP : PoolPlacement σ T p wp cell sc m.dmem) (hτ : TausFit a.layout)
    {s e : MachineState} (hX : X20 (rt.withBudget S) Sbuild k σ T p wp cell tb sc a m s e) :
    Eventually (step1 Host.exe) (fun st ↦ Stp st ∨ st.pc = Host.addrOf (k + 2656) ∧ BuildKept rt σ T p wp cell tb sc a m st.data) e := by
  have h1 := hs.budget
  have h2 := hs.claim
  obtain ⟨⟨κ, hκ⟩, g, hJ⟩ := hX
  refine (run_2009 (Stp := Stp) (Q := (g 94, g 95)) hc.main hc.counters hc.memory ((buildPreAt_withBudget (b := S)).2 h.1) h.2 L.drain (by omega) hs.drain hs.lib hs.copy L.free L.memcpy hcpy hκ hτ hf (.inr ⟨g, s, rfl, hJ⟩)).bind fun _ hx ↦
    hx.elim (fun hx ↦ .done _ (.inl hx)) fun hx ↦ hx.2.2.mono fun _ ⟨hpc, hq, _⟩ ↦ .inr ⟨hpc, ?_⟩
  obtain ⟨σ', _, -, -, -, -, -, ⟨lines, hd, -, -⟩, -, hit, -, hso, -⟩ := hq
  have h := Back.placed_of_build h.1 ⟨hP.scratch, hP.starts, hP.tables, hP.buffers⟩ hd hso
  exact ⟨σ', lines, hd, ⟨h.scratch, h.starts, h.tables, h.buffers⟩, hit⟩

/-- The walk of the fills at a host where `prove_execution` is placed but for 2656. -/
private theorem fills_of {Sp Sf SdFill : Nat} (hp : PlacedBut 2656 CpuProveExecution.code k) (C : BuildContracts rt S Sw Sb Sm tb cell sc.off) (hb : BodiesPlaced buildAll) (L : Lib Stp (rt.withBudget S) Sr Ss Sd tb cell sc.off)
    (hSr : Sr + 8 ≤ Sbuild) (hSp : Sp + 8 ≤ Sbuild) (hSf : Sf + 8 ≤ Sbuild) (h1 : S ≤ SdFill) (h2 : SdFill ≤ Sw) (h3 : S + 72464 ≤ Sf) (h4 : 72464 + SdFill + drainFrame ≤ Sf) (hcs : ClaimStack rt SdFill) (hSp2 : S + 512 ≤ Sp) :
    FillsRun Stp (rt.withBudget S) Sbuild k T p wp cell tb sc := by
  have hbf₀ : BodiesPlaced FillBodies := fun c hc ↦ hb c (by simp only [buildAll, List.mem_append]; exact .inl (.inl (.inr hc)))
  have hkf : BodiesPlaced FillBodiesMore := fun c hc ↦ hb c (by simp only [buildAll, List.mem_append]; exact .inl (.inr hc))
  have hbf : BodiesPlaced (RuntimeBodies ++ FillBodies) := fun c hc ↦ hb c (by
    simp only [buildAll, List.mem_append] at hc ⊢
    exact hc.elim (fun h ↦ .inl (.inl (.inl (.inl h)))) fun h ↦ .inl (.inl (.inr h)))
  have hpk := paddingKept_placed C.runtime (fun c hc ↦ hb c (List.mem_append_right _ (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl <;> simp [BuildBodiesMore]))) hSp2
  have hfs : FillsSpecOn rt Sf cell tb sc.off Stp := by
    intro v kind hk σ T pool wp sc a ho hst m he
    obtain ⟨Stp', hok, hst', hs⟩ := hst.dispatch
    exact (fillClause_placed hbf C.runtime h1 h2 h3 h4 C.memory hk
      ((fillClaimS_placed hbf₀ (hkf _ (List.mem_singleton_self _)) hcs.1 hcs.2 kind).claimAt Stp') σ T pool wp sc a ho hst' hok m he).mono fun _ h ↦ h.imp_right (hs _)
  exact S4.fills_run (Sr := Sr) (Sp := Sp) hp hSr hSf L.free C.committed hSp hpk (fillsSpecOn_withBudget hfs)

end

/-! ## The same facts at each host -/

section
variable [H : Host] {n : Nat} {rt : Runtime} {S Sw Sbuild Sb Sm : Nat} {tb cell : BitVec 64} {off k : Nat} {σ : RtState} {T : Nat} {p wp : BitVec 64} {sc : Scratches} {a : BuildArgs} {m : MachineData}

private theorem x18_cut : @X18 (cutHost H n) = @X18 H := by
  funext x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12
  unfold X18
  simp only [AtT, at2_mask, pd_mask]

private theorem x20_cut : @X20 (cutHost H n) = @X20 H := by
  funext x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13
  unfold X20
  simp only [joinedAt_mask]

private theorem stopOk_cut : @StopOk (cutHost H n) = @StopOk H := by
  have hf : @FailStop (cutHost H n) = @FailStop H := by
    funext st
    unfold FailStop
    rw [mask_inst]
    rfl
  have hs : @AtStop (@instLabelsOfHost (cutHost H n)) = @AtStop (@instLabelsOfHost H) := congrArg @AtStop mask_inst
  funext x0 x1
  refine propext ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨h1, h2⟩ := h
    rw [hf] at h1
    rw [hs] at h2
    exact ⟨h1, h2⟩
  · obtain ⟨h1, h2⟩ := h
    refine @StopOk.mk (cutHost H n) _ _ ?_ ?_
    · rw [hf]; exact h1
    · rw [hs]; exact h2

private theorem preHeld_cut : @BuildPreHeld (cutHost H n) = @BuildPreHeld H := by
  delta BuildPreHeld
  simp only [buildPreAt_mask]

/-- `h` is the goal, but for the host (cut or not) at which the labels are taken. -/
local macro "field_cut" h:ident : tactic =>
  `(tactic| first | exact $h | (rw [mask_inst] at $h:ident; exact $h) | (rw [mask_inst]; exact $h))

private theorem placement_cut : @PoolPlacement (cutHost H n) = @PoolPlacement H := by
  funext x0 x1 x2 x3 x4 x5 x6
  refine propext ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := h
    simp only [tlsByte_mask] at h3
    exact ⟨by field_cut h1, by field_cut h2, by field_cut h3, by field_cut h4⟩
  · obtain ⟨h1, h2, h3, h4⟩ := h
    exact @PoolPlacement.mk (cutHost H n) _ _ _ _ _ _ _ (by field_cut h1) (by field_cut h2) (by simp only [tlsByte_mask]; field_cut h3) (by field_cut h4)

private theorem kept_cut : @BuildKept (cutHost H n) = @BuildKept H := by
  delta BuildKept
  simp only [placement_cut]
  rw [mask_inst]

private theorem bodies_cut (hc : Placed CpuProveExecution.code k) (hs : siteOk CpuProveExecution.code n = true) (hb : BodiesPlaced buildAll) : @BodiesPlaced (cutHost H (k + n)) buildAll := fun c h ↦
  (hb c h).imp fun _ ↦ placed_cut hc hs (List.all_eq_true.1 all_apart c h)

end

/-! ## Each stretch at its host, said at the first host -/

section
variable {H H' : Host} {Stp : MachineState → Prop} {rt : Runtime} {S Sw Sbuild Sb Sm Ss Sr Sd S2 : Nat} {tb cell : BitVec 64} {off k : Nat} {σ : RtState} {T : Nat} {p wp : BitVec 64} {sc : Scratches} {a : BuildArgs} {m : MachineData}

private theorem first1856 (hH : H' = cutHost H (k + 1856)) (hst : @StopOk H Stp a) (hp : @Placed H CpuProveExecution.code k) (hb : @BodiesPlaced H buildAll) (C : BuildContracts rt S Sw Sb Sm tb cell sc.off)
    (hs : BuildStacks (rt.withBudget S) Sbuild Sr Ss Sd S2 Sm) (hSs : 13696 ≤ Ss) (h1 : S ≤ Sr) (h2 : Sb ≤ Sr) (h3 : S ≤ Sd) (h4 : Sd ≤ Sw) (h : @BuildPreHeld H rt Sbuild σ T p wp cell tb sc proveBuildLoc a m) (hN : ∀ x, x = @Host.addrOf H (k + 1856) → ¬ H.library.entry x) (hb0 : m.fsBase = H.tp) :
    @FirstAt H (· = @Host.addrOf H (k + 1856)) (fun s ↦ @X18 H (rt.withBudget S) Sbuild k σ T p wp cell tb sc a m s ∨ Stp s) ⟨m, @Host.addrOf H (k + 118)⟩ := by
  have hst' : StopOk Stp a := by rw [hH, @stopOk_cut H _]; exact hst
  have hb' : BodiesPlaced buildAll := hH ▸ @bodies_cut H _ _ hp cut_sites.1 hb
  obtain ⟨_, _, _, _, _, _, _, hc⟩ := code_of ((@execution_cuts H H' k hp).1 hH) hb'
  have r := to1856 (Stp := Stp) hc hs (lib_of C hst'.fail hb' hSs h1 h2 h3 h4) (σ := σ) (T := T) (p := p) (wp := wp) (a := a) (m := m) (by rw [hH, @preHeld_cut H _]; exact h)
  subst hH
  simp only [mask_addrOf, x18_cut] at r
  exact (@firstAt_iff H _ _ _ hN hb0).2 r

private theorem first2009 (hH : H' = cutHost H (k + 2009)) (hst : @StopOk H Stp a) (hp : @Placed H CpuProveExecution.code k) (hb : @BodiesPlaced H buildAll) (C : BuildContracts rt S Sw Sb Sm tb cell sc.off)
    (hs : BuildStacks (rt.withBudget S) Sbuild Sr Ss Sd S2 Sm) (hSs : 13696 ≤ Ss) (h1 : S ≤ Sr) (h2 : Sb ≤ Sr) (h3 : S ≤ Sd) (h4 : Sd ≤ Sw) (htb : sc.tbs 0 = tb) (h : @BuildPreHeld H rt Sbuild σ T p wp cell tb sc proveBuildLoc a m)
    {s : MachineState} (hX : @X18 H (rt.withBudget S) Sbuild k σ T p wp cell tb sc a m s) (hN : ∀ x, x = @Host.addrOf H (k + 2009) → ¬ H.library.entry x) (hb0 : s.data.fsBase = H.tp) :
    @FirstAt H (· = @Host.addrOf H (k + 2009)) (fun e ↦ Stp e ∨ e.pc = @Host.addrOf H (k + 2009) ∧ True ∧ @X20 H (rt.withBudget S) Sbuild k σ T p wp cell tb sc a m s e) s := by
  have hst' : StopOk Stp a := by rw [hH, @stopOk_cut H _]; exact hst
  have hb' : BodiesPlaced buildAll := hH ▸ @bodies_cut H _ _ hp cut_sites.2.1 hb
  obtain ⟨_, _, _, _, _, _, _, hc⟩ := code_of ((@execution_cuts H H' k hp).2.1 hH) hb'
  have r := to2009 (Stp := Stp) hc hs (lib_of C hst'.fail hb' hSs h1 h2 h3 h4) htb (σ := σ) (T := T) (p := p) (wp := wp) (a := a) (m := m) (s := s) (by rw [hH, @preHeld_cut H _]; exact h) (by rw [hH, @x18_cut H _]; exact hX)
  subst hH
  simp only [mask_addrOf, x20_cut] at r
  exact (@firstAt_iff H _ _ _ hN hb0).2 r

private theorem first2656 {Sp Sf SdFill : Nat} (hH : H' = cutHost H (k + 2656)) (hst : @StopOk H Stp a) (hp : @Placed H CpuProveExecution.code k) (hb : @BodiesPlaced H buildAll) (C : BuildContracts rt S Sw Sb Sm tb cell sc.off)
    (hs : BuildStacks (rt.withBudget S) Sbuild Sr Ss Sd S2 Sm) (hSs : 13696 ≤ Ss) (h1 : S ≤ Sr) (h2 : Sb ≤ Sr) (h3 : S ≤ Sd) (h4 : Sd ≤ Sw)
    (hSp : Sp + 8 ≤ Sbuild) (hSf : Sf + 8 ≤ Sbuild) (f1 : S ≤ SdFill) (f2 : SdFill ≤ Sw) (f3 : S + 72464 ≤ Sf) (f4 : 72464 + SdFill + drainFrame ≤ Sf) (hcs : ClaimStack rt SdFill) (hSp2 : S + 512 ≤ Sp)
    (h : @BuildPreHeld H rt Sbuild σ T p wp cell tb sc proveBuildLoc a m) (hP : @PoolPlacement H σ T p wp cell sc m.dmem) (hτ : TausFit a.layout)
    {s e : MachineState} (hX : @X20 H (rt.withBudget S) Sbuild k σ T p wp cell tb sc a m s e) (hN : ∀ x, x = @Host.addrOf H (k + 2656) → ¬ H.library.entry x) (hb0 : e.data.fsBase = H.tp) :
    @FirstAt H (· = @Host.addrOf H (k + 2656)) (fun st ↦ Stp st ∨ st.pc = @Host.addrOf H (k + 2656) ∧ @BuildKept H rt σ T p wp cell tb sc a m st.data) e := by
  have hst' : StopOk Stp a := by rw [hH, @stopOk_cut H _]; exact hst
  have hb' : BodiesPlaced buildAll := hH ▸ @bodies_cut H _ _ hp cut_sites.2.2 hb
  have hp' := (@execution_cuts H H' k hp).2.2 hH
  obtain ⟨_, _, _, _, _, _, _, hc⟩ := code_of hp' hb'
  have L := lib_of C hst'.fail hb' hSs h1 h2 h3 h4
  have r := to2656 (Stp := Stp) hc hs L C.copy (fills_of hp' C hb' L hs.lib hSp hSf f1 f2 f3 f4 hcs hSp2) (σ := σ) (T := T) (p := p) (wp := wp) (a := a) (m := m) (s := s) (e := e)
    (by rw [hH, @preHeld_cut H _]; exact h) (by rw [hH, @placement_cut H _]; exact hP) hτ (by rw [hH, @x20_cut H _]; exact hX)
  subst hH
  simp only [mask_addrOf, kept_cut] at r
  exact (@firstAt_iff H _ _ _ hN hb0).2 r

end

/-! ## One execution -/

/-- **The pool over the build on one execution, with the first arrival at each cut.** -/
theorem p05_buildProgress_first [H : Host] {rt : Runtime} {S Sw Sbuild : Nat} {tb cell : BitVec 64} {off : Nat} : P05BuildProgressFirst rt S Sw Sbuild tb cell off := by
  intro hb hrt k Sj Sl Sb Sp Sf SdFill Ss Si S2 Sm hpk hB hS1 hS2 hSi hSb hSl hSp hSf hSs hD1 hD2 hD3 hF1 hF2 hF3 hroom hcs hSs2 hSp2 C σ T p wp sc a htb hoff m h hP hτ r hr hbase i1 hs
  subst hoff
  have hst : StopOk (fun st ↦ FailStop st ∨ (AtStop st ∧ ¬ StopFacts a)) a := ⟨fun _ h ↦ .inl h, (Classical.em _).imp_right fun hf _ h ↦ .inr ⟨h, hf⟩⟩
  have hz : ProgressSizes rt.budget S Sw Sbuild Sj Sl Sb Sp Sf SdFill Ss Si S2 Sm := {
    runtime := hrt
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
  obtain ⟨Sr, Sd, S2', hk, h1, h2, h3, h4⟩ := hz.stacks hroom
  exact firstCuts_of (X := X18 (rt.withBudget S) Sbuild k σ T p wp cell tb sc a m) (Y := X20 (rt.withBudget S) Sbuild k σ T p wp cell tb sc a m) (E' := fun _ st ↦ BuildKept rt σ T p wp cell tb sc a m st.data) hr hbase hs
    (first1856 rfl hst hpk hb (C 1856 (by simp)) hk hSs2 h1 h2 h3 h4 h (cuts_noLib hpk 1856 (by simp)) (by have h := (hr.base i1).trans hbase; rw [hs] at h; exact h)) (fun s hbs hX ↦ first2009 rfl hst hpk hb (C 2009 (by simp)) hk hSs2 h1 h2 h3 h4 htb h hX (cuts_noLib hpk 2009 (by simp)) hbs)
    (fun s e hbs hX ↦ first2656 rfl hst hpk hb (C 2656 (by simp)) hk hSs2 h1 h2 h3 h4 hSp hSf hD1 hD2 hF1 hF3 hcs hSp2 h hP hτ hX (cuts_noLib hpk 2656 (by simp)) hbs) (fun _ _ h ↦ h) (fun _ ⟨_, _, h⟩ ↦ ⟨h.pc, trivial⟩) fun _ _ _ _ h ↦ h

end

end ProverX64V3Clmul.Shim.PoolEntry

#guard_axioms ProverX64V3Clmul.Shim.PoolEntry.p05_buildProgress_first
