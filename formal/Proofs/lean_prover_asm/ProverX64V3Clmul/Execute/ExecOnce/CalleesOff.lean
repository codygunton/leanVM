module

public import ProverX64V3Clmul.Execute.ExecOnce.LibraryOff
public import ProverX64V3Clmul.Execute.ExecOnce.CallPublication
import ProverAsm.Contract.Prove.RunLibs
import ProverX64V3Clmul.Execute.ExecOnce.OnceLimit
import ProverX64V3Clmul.Execute.ExecOnce.ProveRun
import ProverX64V3Clmul.Execute.ExecOnce.ProveRunOwn
import ProverX64V3Clmul.Execute.ExecOnce.ExecPlacedOf
import ProverX64V3Clmul.Shim.ExecuteWith
import ProverAsm.Heavy

/-!
# The callees of the publication, by steps that are not in our functions nor at a stop entry (x86-64)

**HELD: `LibraryOff` is not approved** (its module's docstring).

`callees_off`: the contracts of `execute_with`, `memcpy` and `layout_of` that the publication uses (`CalleeRuns`), by steps that start neither in the functions `fs` nor at a stop entry (`OffStep`). No walk is made again: each callee's theorem holds for every host. Here it is taken at the host with `fs` and the stop entries masked,
and its run there is a run of the real host with no step from them (`eventually_unmask`). So the callee's return address, which is in `fs`, is not passed either: the return that the contract names is the first arrival at it.

- `OffStep s0 fs ls`: such a step. From a state that no run from `s0` reaches it is any step at all, so nothing is said of it;
- `Runs.unmask`, `ownEnd_unmask`, `setupStop_unmask`: runs and ends at the masked host are runs and ends at the real one;
- **`setupsEnd_off`**: the ends of the two setups on an execution, at the masked host.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement (Input ValidInput)
open ProverAsm.Model.End (HeapBlock EntryTypes)
open ProverAsm.Model.End.Repr (shimRepr)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Orch (Callees)
open ProverAsm.Model.Trace (Emit)
open ProverAsm.Contract.Prove
open ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced runCode)
open ProverAsm.Contract.Prove.Handoff (LayoutOwn)
open NativeRustc.ElfWitness (Sizes FlatSec)
open ProverX64V3Clmul.DispKit
open ProverX64V3Clmul.Execute.SegRun.Top (segRunCode)
open ProverAsm.Contract.Bus.Callees (layoutOfLabel)

@[expose] public section

/-- **A machine step that starts neither in the functions `fs` nor at an entry of `ls`**, or any step from a state that no run from `s0` reaches. -/
def OffStep [Host] (s0 : MachineState) (fs : List (Nat × List Directive)) (ls : List Label) (s : MachineState) (P : MachineState → Prop) : Prop := ¬ Runs Host.exe s0 s ∨ stepOff (AtBad (Closed fs ls)) s P

end

public section

section
variable [H : Host] {M : Nat → Prop} [DecidablePred M]

/-- **A run of the masked host is a run of the real one.** -/
theorem Runs.unmask {R : MachineState → Prop} {a b : MachineState} (h : RunsBy (@Host.exe (H.mask M)) R a b) : RunsBy Host.exe R a b := by
  induction h with
  | refl a => exact .refl a
  | @step a b c h1 h2 h3 _ ih =>
    obtain ⟨Q, hQ⟩ := h2
    rcases step_mask hQ with ⟨-, -, h⟩ | hs
    · obtain rfl : b = a := h3 _ (h (· = a) rfl)
      exact ih
    · exact .step h1 ⟨Q, hs.2⟩ (fun Q' h' ↦ h3 Q' (stepOff.mask ⟨hs.1, h'⟩)) ih

/-- An end of a call of `t`, with its possible runs at the masked host, is one at the real host. -/
theorem ownEnd_unmask {γ : Type _} {t : Nat → MachineState} {e : Int64} {P : γ → MachineData → Prop} {Q : γ → MachineData → MachineData → Prop} {F : Nat → γ → Nat → Prop} {E : MachineState → Prop} {q : MachineState}
    (h : @OwnEnd (H.mask M) γ t e P Q F E q) : OwnEnd t e P Q F E q := by
  cases h with
  | own h1 h2 h3 h4 h5 => exact .own h1 h2 h3 h4 h5
  | other h1 h2 h3 h4 h5 => exact .other h1 h2 h3 h4 (Runs.unmask h5)

/-- A setup's end after a call at `s1`, at the masked host, is one from `s0` at the real host. -/
theorem setupStop_unmask {Et Ep : MachineState → Prop} {rt : Runtime} {tb : BitVec 64} {off : Nat} {s0 s1 st : MachineState} (hT : ∀ S, rt.budget ≤ S → TopologyInitSpec rt S tb) (hP : ∀ S, rt.budget ≤ S → PoolInitSpec rt S tb off) (h0 : Runs Host.exe s0 s1)
    (h : @SetupStopOf (H.mask M) Et Ep rt tb off s1 st) : SetupStopOf Et Ep rt tb off s0 st := by
  rcases h with ⟨S, hS, -, σ, h1, m, h2, h3, h4⟩ | ⟨S, hS, -, σ, T, h1, m, h2, h3, h4⟩
  · rw [mask_inst] at h2 h3 h4
    exact .inl ⟨S, hS, hT S hS, σ, h1, m, h2, h0.trans (Runs.unmask h3), Runs.unmask h4⟩
  · rw [mask_inst] at h2 h3 h4
    exact .inr ⟨S, hS, hP S hS, σ, T, h1, m, h2, h0.trans (Runs.unmask h3), Runs.unmask h4⟩

/-- **The two setups end at the masked host only in calls that `t` makes**, or off `t`. `t` is an execution of the real host. `hT'`, `hP'`: their contracts at the masked host. -/
theorem setupsEnd_off {t : Nat → MachineState} {rt : Runtime} {tb : BitVec 64} {off : Nat} (ht : Trace t) (hdk : DfKept) (hT : ∀ S, rt.budget ≤ S → TopologyInitSpec rt S tb) (hP : ∀ S, rt.budget ≤ S → PoolInitSpec rt S tb off)
    (hT' : ∀ S, rt.budget ≤ S → @TopologyInitSpec (H.mask M) rt S tb) (hP' : ∀ S, rt.budget ≤ S → @PoolInitSpec (H.mask M) rt S tb off) :
    @SetupsEnd (H.mask M) (OrOff (TopoOwn t rt tb) t) (OrOff (PoolOwn t rt tb off) t) rt tb off := by
  refine @SetupsEnd.mk (H.mask M) _ _ _ _ _ ?_ ?_
  · intro S Rd hS hRd _ _ σ m hm
    rw [mask_inst] at hRd hm ⊢
    have h : ∀ g : { S : Nat // rt.budget ≤ S } × RtState, CallOrStop AtStop (Kraken.label! topologyInitLabel) (TopoInitPre rt g.1.1 (fun σ m ↦ TopoSetupIn g.1.1 σ tb m) g.2)
        (fun m m' ↦ (∃ σ' T, TopoInitPost rt g.1.1 (InStatics (topoStatics tb)) g.2 m m' σ' T) ∧ m'.df = false) := fun g ↦ TopoInitIn.of_spec hdk (hT _ g.1.2) (fun _ _ h ↦ h) (fun _ h ↦ h) g.2
    have h' : ∀ g : { S : Nat // rt.budget ≤ S } × RtState, @CallOrStop (H.mask M) AtStop (Kraken.label! topologyInitLabel) (TopoInitPre rt g.1.1 (fun σ m ↦ TopoSetupIn g.1.1 σ tb m) g.2)
        (fun m m' ↦ (∃ σ' T, TopoInitPost rt g.1.1 (InStatics (topoStatics tb)) g.2 m m' σ' T) ∧ m'.df = false) := fun g ↦ by
      have := @TopoInitIn.of_spec (H.mask M) hdk.mask rt g.1.1 tb (hT' _ g.1.2) _ _ (fun _ _ h ↦ h) (fun _ h ↦ h) g.2
      rw [mask_inst] at this
      exact this
    exact (@callOrStop_own (H.mask M) _ t _ _ _ _ _ h' (fun p g h1 h2 ↦ noReturn_of ht h h1 h2) (⟨S, hS⟩, σ) m
      ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2.1, hm.2.2.2.2.2.2.1, hRd σ m hm⟩).monoR fun _ h ↦ h.imp_right (·.imp_left ownEnd_unmask)
  · intro S hS _ _ σ T m hm
    rw [mask_inst] at hm ⊢
    have h : ∀ g : { S : Nat // rt.budget ≤ S } × RtState × Nat, CallOrStop AtStop (Kraken.label! poolInitLabel) (PoolInitPre rt g.1.1 g.2.1 g.2.2 tb off)
        (fun m m' ↦ (∃ σ' p wp, PoolInitPost rt g.1.1 off g.2.1 g.2.2 m m' σ' p wp) ∧ m'.df = false) := fun g ↦ PoolInitIn.of_spec hdk (hP _ g.1.2) g.2.1 g.2.2
    have h' : ∀ g : { S : Nat // rt.budget ≤ S } × RtState × Nat, @CallOrStop (H.mask M) AtStop (Kraken.label! poolInitLabel) (PoolInitPre rt g.1.1 g.2.1 g.2.2 tb off)
        (fun m m' ↦ (∃ σ' p wp, PoolInitPost rt g.1.1 off g.2.1 g.2.2 m m' σ' p wp) ∧ m'.df = false) := fun g ↦ by
      have := @PoolInitIn.of_spec (H.mask M) hdk.mask rt g.1.1 off tb (hP' _ g.1.2) g.2.1 g.2.2
      rw [mask_inst] at this
      exact this
    exact (@callOrStop_own (H.mask M) _ t _ _ _ _ _ h' (fun p g h1 h2 ↦ noReturn_of ht h h1 h2) (⟨S, hS⟩, σ, T) m hm).monoR fun _ h ↦ h.imp_right (·.imp_left ownEnd_unmask)

end

section
variable [H : Host] {fs : List (Nat × List Directive)} {b : ProverX64V3Clmul.Shim.Ctx} {x : Input} {tb : BitVec 64} {off Sw S Sc ke : Nat} {Block : Type} {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr} {Et Ep : MachineState → Prop}

omit H in
private theorem exec_mem {F : List Directive} (i : Nat) (h : execBodies[i]? = some F) : F ∈ callBodies := List.mem_append_left _ (List.mem_append_left _ (List.mem_of_getElem? h))

omit H in
private theorem layout_mem {F : List Directive} (i : Nat) (h : layoutBodies[i]? = some F) : F ∈ callBodies := List.mem_append_right _ (List.mem_of_getElem? h)

/-- The executor's image is loaded at the masked host. -/
private theorem loaded_shut (hf : Shuts fs) (hs : LabelsAlone stopLabels) {Z : BitVec 64 → Prop} {σ0 : RtState} {m0 : MachineData} {tb : BitVec 64} {off : Nat} (h : ExecLoaded Z σ0 m0 tb off) :
    @ExecLoaded (H.mask (AtBad (Closed fs stopLabels))) Z σ0 m0 tb off := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, c1, c2, c3, c4, c5⟩ := h
  have m : ∀ {F : List Directive} {k : Nat}, F ∈ callBodies → Placed F k → @Placed (H.mask (AtBad (Closed fs stopLabels))) F k := placed_shut hf hs
  refine @ExecLoaded.mk (H.mask (AtBad (Closed fs stopLabels))) Z σ0 m0 tb off ?_ ?_ ?_ ?_ ?_ h6 ?_ ?_ (@WorkerPlaced.mk (H.mask (AtBad (Closed fs stopLabels))) (c1.imp fun _ ↦ m (exec_mem 6 rfl))
    (c2.imp fun _ ↦ m (exec_mem 7 rfl)) (c3.imp fun _ ↦ m (exec_mem 8 rfl)) (c4.imp fun _ ↦ m (exec_mem 9 rfl)) (c5.imp fun _ ↦ m (exec_mem 10 rfl)))
  all_goals rwa [mask_inst]

/-- The code of `layout_of` is placed at the masked host. -/
private theorem layoutCode_shut (hf : Shuts fs) (hs : LabelsAlone stopLabels) (h : LayoutCode) : @LayoutCode (H.mask (AtBad (Closed fs stopLabels))) := by
  have m : ∀ {F : List Directive} {k : Nat}, F ∈ callBodies → Placed F k → @Placed (H.mask (AtBad (Closed fs stopLabels))) F k := placed_shut hf hs
  obtain ⟨h0, ⟨l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, l24, l25, l26, l27, l28, l29, l30, l31, l32⟩, ⟨t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19, t20, t21, t22, t23, t24, t25, t26, t27, t28, t29, t30, t31, t32, t33, t34, t35, t36, ⟨f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12⟩⟩⟩ := h
  exact @LayoutCode.mk (H.mask (AtBad (Closed fs stopLabels))) (h0.imp fun _ ↦ m (layout_mem 0 rfl))
    (@ProverAsm.Bus.X64.LayoutOf.Tail.End.PlacedL.mk (H.mask (AtBad (Closed fs stopLabels))) (l0.imp fun _ ↦ m (layout_mem 1 rfl)) (l1.imp fun _ ↦ m (layout_mem 2 rfl)) (l2.imp fun _ ↦ m (layout_mem 3 rfl)) (l3.imp fun _ ↦ m (layout_mem 4 rfl)) (l4.imp fun _ ↦ m (layout_mem 5 rfl)) (l5.imp fun _ ↦ m (layout_mem 6 rfl)) (l6.imp fun _ ↦ m (layout_mem 7 rfl)) (l7.imp fun _ ↦ m (layout_mem 8 rfl)) (l8.imp fun _ ↦ m (layout_mem 9 rfl)) (l9.imp fun _ ↦ m (layout_mem 10 rfl)) (l10.imp fun _ ↦ m (layout_mem 11 rfl)) (l11.imp fun _ ↦ m (layout_mem 12 rfl)) (l12.imp fun _ ↦ m (layout_mem 13 rfl)) (l13.imp fun _ ↦ m (layout_mem 14 rfl)) (l14.imp fun _ ↦ m (layout_mem 15 rfl)) (l15.imp fun _ ↦ m (layout_mem 16 rfl)) (l16.imp fun _ ↦ m (layout_mem 17 rfl)) (l17.imp fun _ ↦ m (layout_mem 18 rfl)) (l18.imp fun _ ↦ m (layout_mem 19 rfl)) (l19.imp fun _ ↦ m (layout_mem 20 rfl)) (l20.imp fun _ ↦ m (layout_mem 21 rfl)) (l21.imp fun _ ↦ m (layout_mem 22 rfl)) (l22.imp fun _ ↦ m (layout_mem 23 rfl)) (l23.imp fun _ ↦ m (layout_mem 24 rfl)) (l24.imp fun _ ↦ m (layout_mem 25 rfl)) (l25.imp fun _ ↦ m (layout_mem 26 rfl)) (l26.imp fun _ ↦ m (layout_mem 27 rfl)) (l27.imp fun _ ↦ m (layout_mem 28 rfl)) (l28.imp fun _ ↦ m (layout_mem 29 rfl)) (l29.imp fun _ ↦ m (layout_mem 30 rfl)) (l30.imp fun _ ↦ m (layout_mem 31 rfl)) (l31.imp fun _ ↦ m (layout_mem 32 rfl)) (l32.imp fun _ ↦ m (layout_mem 33 rfl)))
    (@ProverAsm.Bus.X64.LayoutTables.PlacedT.mk (H.mask (AtBad (Closed fs stopLabels))) (t0.imp fun _ ↦ m (layout_mem 34 rfl)) (t1.imp fun _ ↦ m (layout_mem 35 rfl)) (t2.imp fun _ ↦ m (layout_mem 36 rfl)) (t3.imp fun _ ↦ m (layout_mem 37 rfl)) (t4.imp fun _ ↦ m (layout_mem 38 rfl)) (t5.imp fun _ ↦ m (layout_mem 39 rfl)) (t6.imp fun _ ↦ m (layout_mem 40 rfl)) (t7.imp fun _ ↦ m (layout_mem 41 rfl)) (t8.imp fun _ ↦ m (layout_mem 42 rfl)) (t9.imp fun _ ↦ m (layout_mem 23 rfl)) (t10.imp fun _ ↦ m (layout_mem 43 rfl)) (t11.imp fun _ ↦ m (layout_mem 44 rfl)) (t12.imp fun _ ↦ m (layout_mem 45 rfl)) (t13.imp fun _ ↦ m (layout_mem 46 rfl)) (t14.imp fun _ ↦ m (layout_mem 47 rfl)) (t15.imp fun _ ↦ m (layout_mem 48 rfl)) (t16.imp fun _ ↦ m (layout_mem 49 rfl)) (t17.imp fun _ ↦ m (layout_mem 50 rfl)) (t18.imp fun _ ↦ m (layout_mem 51 rfl)) (t19.imp fun _ ↦ m (layout_mem 52 rfl)) (t20.imp fun _ ↦ m (layout_mem 53 rfl)) (t21.imp fun _ ↦ m (layout_mem 54 rfl)) (t22.imp fun _ ↦ m (layout_mem 55 rfl)) (t23.imp fun _ ↦ m (layout_mem 56 rfl)) (t24.imp fun _ ↦ m (layout_mem 57 rfl)) (t25.imp fun _ ↦ m (layout_mem 58 rfl)) (t26.imp fun _ ↦ m (layout_mem 59 rfl)) (t27.imp fun _ ↦ m (layout_mem 60 rfl)) (t28.imp fun _ ↦ m (layout_mem 61 rfl)) (t29.imp fun _ ↦ m (layout_mem 62 rfl)) (t30.imp fun _ ↦ m (layout_mem 63 rfl)) (t31.imp fun _ ↦ m (layout_mem 64 rfl)) (t32.imp fun _ ↦ m (layout_mem 65 rfl)) (t33.imp fun _ ↦ m (layout_mem 66 rfl)) (t34.imp fun _ ↦ m (layout_mem 4 rfl)) (t35.imp fun _ ↦ m (layout_mem 5 rfl)) (t36.imp fun _ ↦ m (layout_mem 67 rfl))
      (@ProverAsm.Runtime.X64.Fmt.FmtPlaced.mk (H.mask (AtBad (Closed fs stopLabels))) (f0.imp fun _ ↦ m (layout_mem 68 rfl)) (f1.imp fun _ ↦ m (layout_mem 69 rfl)) (f2.imp fun _ ↦ m (layout_mem 70 rfl)) (f3.imp fun _ ↦ m (layout_mem 71 rfl)) (f4.imp fun _ ↦ m (layout_mem 72 rfl)) (f5.imp fun _ ↦ m (layout_mem 73 rfl)) (f6.imp fun _ ↦ m (layout_mem 74 rfl)) (f7.imp fun _ ↦ m (layout_mem 75 rfl)) (f8.imp fun _ ↦ m (layout_mem 76 rfl)) (f9.imp fun _ ↦ m (layout_mem 77 rfl)) (f10.imp fun _ ↦ m (layout_mem 78 rfl)) (f11.imp fun _ ↦ m (layout_mem 79 rfl)) (f12.imp fun _ ↦ m (layout_mem 80 rfl))))

/-- **The callees' contracts by steps that are neither in the functions `fs` nor at a stop entry**, on the execution `r` (see the module's docstring). The premises are those of `callees_exe`, with the library's contracts at the masked host in the place of those at the real one (`lib`), and that no other label of the loaded
program is at the address of a stop entry (`hs`). -/
theorem callees_off
    -- No instruction's hints look at more than `2 ^ 30 - 8` cells.
    (hf : ProverAsm.Model.Segments.eventsFit x.adv = true)
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hke : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code ke)
    -- The linked file.
    (L : BuildRunLink) (E : LayoutSecs szs secs sp sq sv)
    -- The library and the stacks, and the library's steps. NOT APPROVED: `lib`, a new clause on the library.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb (tb + addrOf workerIdDtpoffLabel) off) (hfs : Shuts fs) (hs : LabelsAlone stopLabels) (lib : LibraryOff fs stopLabels b.rt b.rt.budget Sw tb off)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    (hv : ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4) {r : Nat → MachineState} (s0 : MachineState)
    -- The call of `cpu::prove`.
    {Hm : DataMem → BitVec 64 → Prop} {σ : RtState} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {m : MachineData} (A : AtProve b tb (tb + addrOf workerIdDtpoffLabel) off Hm x σ program bl m) (hap : ProverX64V3Clmul.Shim.ProgramApart bl m)
    (hld : ExecLoaded (fun p ↦ callMine b.S m p ∨ HeldMem σ (Hm m.dmem) p) σ m tb off)
    (hN : PoolUninit m.dmem → @SetupsEnd (H.mask (AtBad (Closed fs stopLabels))) (OrOff Et r) (OrOff Ep r) b.rt tb off) {y : WalkState GPow} {es : List Emit} {m1 : ProverAsm.Model.Execute.Mem GPow} (hser : SerialRun x program m1 y es) :
    CalleeRuns (OffStep s0 fs stopLabels) Block (fun st ↦ AllocAbort st ∨ SetupStopOf (OrOff Et r) (OrOff Ep r) b.rt tb off s0 st) ke b x tb off Hm σ program m y es := by
  have b1 := B.build
  have b2 := B.once
  have b3 := B.layout
  have hS : execStack b = b.S - 3968 := rfl
  have K := runCode hl hm hke
  have pl : ∀ {F : List Directive} {k : Nat}, F ∈ callBodies → Placed F k → @Placed (H.mask (AtBad (Closed fs stopLabels))) F k := placed_shut hfs hs
  have lib1 : @RuntimeContracts (H.mask (AtBad (Closed fs stopLabels))) b.rt b.rt.budget Sw tb (tb + @addrOf (@instLabelsOfHost (H.mask (AtBad (Closed fs stopLabels)))) workerIdDtpoffLabel) off := by rw [mask_inst]; exact lib.contracts
  have up : ∀ {S'}, b.rt.budget ≤ S' → @MemcpySpec (H.mask (AtBad (Closed fs stopLabels))) S' := fun h ↦ (@contracts_up (H.mask (AtBad (Closed fs stopLabels))) _ _ _ _ _ _ lib1.1 h).1
  have hT : ∀ S, b.rt.budget ≤ S → TopologyInitSpec b.rt S tb := fun S hS ↦ by obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := contracts_up B.contracts.1 hS; exact h
  have hP : ∀ S, b.rt.budget ≤ S → PoolInitSpec b.rt S tb off := fun S hS ↦ by obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h⟩ := contracts_up B.contracts.1 hS; exact h
  -- a run at the masked host, as steps of `OffStep`
  have out : ∀ {P : MachineState → Prop} {s : MachineState}, Eventually (step1 (@Host.exe (H.mask (AtBad (Closed fs stopLabels))))) P s → Eventually (OffStep s0 fs stopLabels) P s := fun h ↦ (eventually_unmask h).of_imp fun _ _ ↦ .inr
  refine ⟨fun C hC ↦ ?_, fun m' hm' ↦ ?_, fun d g m' hm' ↦ ?_⟩
  · -- `execute_with`
    intro σ' H' program' bl' m' hm'
    by_cases hr0 : Runs Host.exe s0 ⟨m', Kraken.label! ProverAsm.Contract.Prove.executeWithLabel⟩
    swap
    · exact .step _ (fun _ ↦ False) (.inl hr0) fun _ h ↦ h.elim
    obtain ⟨⟨_, hpl⟩, ⟨_, hps⟩, ⟨_, hkm⟩, hvar, hget⟩ := execFns_of_listPlaced hl hm
    obtain ⟨_, hkx⟩ := K.executeWith
    obtain ⟨c1, c2, c3⟩ := @execCode_of_inventory (H.mask (AtBad (Closed fs stopLabels))) ((onceCode ++ segRunCode ++ extraCode).map fun F ↦ (("" : Kraken.Label), F)) (by rw [List.map_map]; exact fun F hF ↦ List.mem_map.2 ⟨F, hF, rfl⟩) fun f hf ↦ by
      obtain ⟨F, hF, rfl⟩ := List.mem_map.1 hf
      obtain ⟨g, hg, rfl⟩ := List.mem_map.1 (execCode_sub hF)
      obtain ⟨k, hk⟩ := hl g hg
      exact ⟨k, pl (List.mem_append_left _ (List.mem_append_right _ hF)) hk⟩
    have hs1 := publish_start A.pre A.shared hap hρ L.path
    have hs1' : @PublishStart (@instLabelsOfHost (H.mask (AtBad (Closed fs stopLabels)))) b.rt tb off b.S x program bl x.rho σ (Hm m.dmem) m := by rw [mask_inst]; exact hs1
    have h := executor_any (H := (H.mask (AtBad (Closed fs stopLabels)))) (Block := Block) (Et := OrOff Et r) (Ep := OrOff Ep r) hf (pl (exec_mem 0 rfl) hkx) (pl (exec_mem 1 rfl) hpl) (pl (exec_mem 2 rfl) hps) (pl (exec_mem 3 rfl) hkm) (hvar.imp fun _ ↦ pl (exec_mem 4 rfl)) (hget.imp fun _ ↦ pl (exec_mem 5 rfl)) c1 c2 c3 hs1' (loaded_shut hfs hs hld) A.made hv
      lib1 B.df.mask lib.profile h1 h2 h3 (show S + segRunFrame + frameSize + 672 ≤ b.S - 1024 by omega) ⟨m', Kraken.label! ProverAsm.Contract.Prove.executeWithLabel⟩ (by rw [mask_inst]; exact hN) hser hC σ' H' program' bl' m' (by rw [mask_inst]; exact hm')
    rw [mask_inst] at h
    have h' := @eventually_tied (@Host.exe (H.mask (AtBad (Closed fs stopLabels)))) _ _ (fun st ↦ AllocAbort st ∨ @SetupStopOf (H.mask (AtBad (Closed fs stopLabels))) (OrOff Et r) (OrOff Ep r) b.rt tb off ⟨m', Kraken.label! ProverAsm.Contract.Prove.executeWithLabel⟩ st) h
    exact Eventually.monoR (out h') fun _ ↦ Or.imp_right (·.imp_right (setupStop_unmask hT hP hr0))
  · -- `memcpy`
    have h := up (S' := b.S - 1024) (by omega) m' hm'
    rw [mask_inst] at h
    exact out h
  · -- `layout_of`
    have hc := layoutCode_shut hfs hs K.layout
    have E' : @LayoutSecs (@instLabelsOfHost (H.mask (AtBad (Closed fs stopLabels)))) szs secs sp sq sv := by rw [mask_inst]; exact E
    have D := @LayoutCall.mk (H.mask (AtBad (Closed fs stopLabels))) b.rt (execStack b) (b.rt.budget + 176) szs secs sp sq sv hc (@LayoutLib.of_contracts (H.mask (AtBad (Closed fs stopLabels))) _ _ _ _ _ _ lib1.1 (Nat.le_add_right _ 176)) E' (by omega) (by omega) (by omega) (by omega)
    have h := @layoutOf_placed_alloc (H.mask (AtBad (Closed fs stopLabels))) _ _ _ _ _ _ _ _ D g _ _ _ m' (by rw [mask_inst]; exact hm'.1)
    rw [mask_inst] at h
    exact out h

end

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.setupsEnd_off
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.callees_off
