module

public import ProverX64V3Clmul.Execute.ExecOnce.BuildBeside
public import ProverX64V3Clmul.Execute.ExecOnce.FaultProve
public import ProverX64V3Clmul.Runtime.Trace
public import Bridge.ProverX64V3Clmul.Code.Witness.TableFill
public import Bridge.ProverX64V3Clmul.Code.Witness.TableFill2
public import Bridge.ProverX64V3Clmul.Code.Witness.TableFill3
public import Bridge.ProverX64V3Clmul.Code.Witness.TableFill4
public import Bridge.ProverX64V3Clmul.Code.Witness.TableFill5
import ProverAsm.Contract.Prove.RunLibs
import ProverAsm.Contract.Prove.Handoff.FaultPublish
import ProverAsm.Contract.Prove.Handoff.LateUnwritten
import ProverAsm.Contract.Prove.Handoff.FromProve
import ProverAsm.Contract.Prove.PublishCaller
import ProverX64V3Clmul.Execute.ExecOnce.LateProve
import ProverX64V3Clmul.Execute.ExecOnce.OnceFaultIn
import ProverX64V3Clmul.Execute.ExecOnce.OnceTied
import ProverX64V3Clmul.Execute.SegRun.Top.Prep.JoinStopLeast
import ProverX64V3Clmul.Execute.SegRun.Top.Prep.SegDispatch
import ProverX64V3Clmul.Runtime.BodyOff
import ProverX64V3Clmul.Shim.Spec
import ProverX64V3Clmul.Shim.DecodeOp.Leaf
import ProverX64V3Clmul.Shim.Drop.Prog.Spec
import Bridge.ProverX64V3Clmul.Code.Prove.LeanvmProverPinDecodeOp
import all ProverAsm.Contract.Prove.HoldEntry
import all ProverAsm.Contract.Prove.HoldStarted
import all ProverX64V3Clmul.Execute.ExecOnce.FaultProve
import ProverAsm.Heavy

/-!
# An input on which the executor fails makes no build (x86-64)

Prove in a legal call, on a valid input on which the statement's executor fails, one execution of it:

- **`fail_no_build`**: from Prove's entry to its return or to a stop entry, the calling thread is at no instruction of the build: not at 118 of `cpu::prove_execution`, where the build starts, nor
  anywhere in that function from its directive 69 on, nor in a fill of a table (`buildFns`);
- **`fail_no_build_call`**: the same from Prove's call of `cpu::prove` on, with no premise on `start`.

**Why a premise on the library is needed** (`LibraryNoBuild`). The contracts say where a call of the library ends, not which addresses it passes. A `memcpy` that meets its contract can pass the code of
another function (`memcpySpec_passes`). So the theorem can not follow from the contracts as they are. The premise is the same contracts at the host where the code of the build is data (`closedHost`),
where no step can start in it. In words: a library call, while it runs, executes no instruction of the build. `drain`, `Once::call` and the two setups are among these contracts, and for `fail_no_build`
the contract of `start` too. No real library is shown to meet it. The `_libDf` forms take `LibraryNoBuildDf`, with `LibDf` at that host in the place of `DfKept`; `LibraryNoBuild` gives it on a
host where every step keeps the direction flag (`LibraryNoBuild.toDf`).

**No walk is made again.** The theorems on the prover's code hold for each host. They are taken at `closedHost`: each function on the way is placed there, as it has no label in common with the build
(`build_beside`), and of `prove_execution` only its first 69 directives are used.

**Not said**: a rate that is not taken (status 16); status 18, where the executor halts and the call passes 69; what a worker's thread does; that a stop entry is a failed allocation.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement (Input ValidInput)
open ProverAsm.Statement.TranscriptTier (InRegions)
open ProverAsm.Model.End (HeapBlock EntryTypes)
open ProverAsm.Model.End.Repr (shimRepr)
open ProverAsm.Model.Execute (ExecError WalkState)
open ProverAsm.Model.Hints (GPow)
open LeanVM.Prover
open ProverAsm.Contract.Prove
open ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Contract.Prove.Handoff (isa_placed fault_bytes CpuFaultReturn CpuLateReturn publish_fault)
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced runCode)
open ProverX64V3Clmul.DispKit
open ProverX64V3Clmul.Execute.SegRun.Top.Prep (allocAbort_ok joinStop_ok)
open ProverX64V3Clmul.Hints (GPowHdr)
open ProverX64V3Clmul.Shim (cpuProveLabel EntryBase EntryHyp JumpTableAt RunOk callProve)
open ProverX64V3Clmul.Shim.StartK (startWrites)

@[expose] public section

/-- **The code of the build**: `prove_execution`, placed at `ke`, from its directive 69 on, and the five fills, placed at `k1` to `k5`. -/
def buildFns (ke k1 k2 k3 k4 k5 : Nat) : List (Nat × List Directive) := [(ke + 69, ProverX64V3Clmul.Prove.CpuProveExecution.code.drop 69), (k1, ProverX64V3Clmul.Witness.TableFill.code), (k2, ProverX64V3Clmul.Witness.TableFill2.code), (k3, ProverX64V3Clmul.Witness.TableFill3.code),
  (k4, ProverX64V3Clmul.Witness.TableFill4.code), (k5, ProverX64V3Clmul.Witness.TableFill5.code)]

/-- The six functions are placed. -/
structure BuildPlaced [Host] (ke k1 k2 k3 k4 k5 : Nat) : Prop where
  exec : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code ke
  fill1 : Placed ProverX64V3Clmul.Witness.TableFill.code k1
  fill2 : Placed ProverX64V3Clmul.Witness.TableFill2.code k2
  fill3 : Placed ProverX64V3Clmul.Witness.TableFill3.code k3
  fill4 : Placed ProverX64V3Clmul.Witness.TableFill4.code k4
  fill5 : Placed ProverX64V3Clmul.Witness.TableFill5.code k5

/-- **The host with the code of the functions `fs` replaced by data.** No step starts there. -/
@[reducible] noncomputable def closedHost [H : Host] (fs : List (Nat × List Directive)) : Host := H.mask (AtBad (InFns fs))

/-- **The library makes no build**: it has its contracts, and `DBG_PROF` is not set, also at the host where the code of the build is data. So a library call, while it runs, executes no instruction of it. -/
structure LibraryNoBuild [Host] (ke k1 k2 k3 k4 k5 : Nat) (rt : Runtime) (Sw : Nat) (tb : BitVec 64) (off : Nat) : Prop where
  contracts : @RuntimeContracts (closedHost (buildFns ke k1 k2 k3 k4 k5)) rt rt.budget Sw tb (tb + addrOf workerIdDtpoffLabel) off
  profile : @GetenvDbgProfSpec (closedHost (buildFns ke k1 k2 k3 k4 k5)) rt rt.budget

/-- **The library makes no build, with the direction flag** (`LibDf`) at that host: `LibraryNoBuild`, and `bcmp` and the two setups, called with the flag clear, return with it
clear there. An assumption on the process. -/
structure LibraryNoBuildDf [Host] (ke k1 k2 k3 k4 k5 : Nat) (rt : Runtime) (Sw : Nat) (tb : BitVec 64) (off : Nat) : Prop extends LibraryNoBuild ke k1 k2 k3 k4 k5 rt Sw tb off where
  df : @LibDf (closedHost (buildFns ke k1 k2 k3 k4 k5)) rt rt.budget tb off

/-- **`start` makes no build**: its contract at that host. It allows no refused request for random bytes. -/
abbrev StartNoBuild [Host] (ke k1 k2 k3 k4 k5 : Nat) (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (x : Input) (R : BitVec 64 → Prop) : Prop :=
  @StartEnds (closedHost (buildFns ke k1 k2 k3 k4 k5)) (@AllocAbort (@instLabelsOfHost (closedHost (buildFns ke k1 k2 k3 k4 k5)))) shimRepr b tb x R

/-- **The code on the way of an input on which the executor fails**, with Prove at `k` and `prove_execution` at `ke`, of which only the 69 directives before the layout are asked. -/
structure WayPlaced [Host] (k ke : Nat) : Prop where
  way : ∀ F ∈ wayBodies, ∃ i, Placed F i
  prove : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code k
  head : Placed (ProverX64V3Clmul.Prove.CpuProveExecution.code.take 69) ke

end

public section

theorem closed_inst [H : Host] {fs : List (Nat × List Directive)} : @instLabelsOfHost (closedHost fs) = @instLabelsOfHost H := mask_inst

/-- **`LibraryNoBuild` gives `LibraryNoBuildDf`**, on a host where every step keeps the direction flag. -/
theorem LibraryNoBuild.toDf [Host] {ke k1 k2 k3 k4 k5 Sw off : Nat} {rt : Runtime} {tb : BitVec 64} (lib : LibraryNoBuild ke k1 k2 k3 k4 k5 rt Sw tb off) (hk : DfKept) :
    LibraryNoBuildDf ke k1 k2 k3 k4 k5 rt Sw tb off :=
  ⟨lib, @LibDf.of_contracts (closedHost (buildFns ke k1 k2 k3 k4 k5)) _ _ _ _ _ _ hk.mask lib.contracts⟩

section
variable [Host] {k ke : Nat}

theorem WayPlaced.at_ (W : WayPlaced k ke) (n : Nat) {F : List Directive} (h : wayBodies[n]? = some F) : ∃ i, Placed F i := W.way F (List.mem_of_getElem? h)

theorem WayPlaced.back (W : WayPlaced k ke) (n : Nat) {F : List Directive} (h : backBodies[n]? = some F) : ∃ i, Placed F i :=
  W.way F (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_of_getElem? h))))

theorem WayPlaced.exec (W : WayPlaced k ke) : OnceCode ∧ SegRun.Top.SegRunPlaced ∧ ExtraPlaced :=
  execCode_of_inventory (fns := (onceCode ++ SegRun.Top.segRunCode ++ extraCode).map fun F ↦ (("" : Kraken.Label), F)) (by rw [List.map_map]; exact fun F hF ↦ List.mem_map.2 ⟨F, hF, rfl⟩) fun f hf ↦ by
    obtain ⟨F, hF, rfl⟩ := List.mem_map.1 hf
    exact W.way F (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _ hF))))

/-- It is placed, where the ingested functions are in the program. -/
theorem wayPlaced_of_list (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code k) (hke : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code ke) : WayPlaced k ke where
  way F hF := by
    have K := runCode hl hm hke
    obtain ⟨h1, h2, h3, h4, h5⟩ := execFns_of_listPlaced hl hm
    rcases List.mem_cons.1 hF with rfl | hF
    · exact K.cpuProve
    rcases List.mem_cons.1 hF with rfl | hF
    · exact K.dropTrace
    rcases List.mem_append.1 hF with hF | hF
    · rcases List.mem_append.1 hF with hF | hF
      · simp only [execBodies, List.mem_cons, List.not_mem_nil, or_false] at hF
        rcases hF with rfl | rfl | rfl | rfl | rfl | rfl
        exacts [K.executeWith, h1, h2, h3, h4, h5]
      · obtain ⟨g, hg, rfl⟩ := List.mem_map.1 (execCode_sub hF)
        exact hl g hg
    · simp only [backBodies, List.mem_cons, List.not_mem_nil, or_false] at hF
      rcases hF with rfl | rfl | rfl
      exacts [⟨_, hp⟩, isa_placed hl 31 rfl, isa_placed hl 19 rfl]
  prove := hp
  head := hke.take 69

end

end

/-! ## The host with the build closed -/

section
variable [H : Host] {tb : BitVec 64} {off : Nat} {ke k1 k2 k3 k4 k5 : Nat}

private theorem mem_build (h : BuildPlaced ke k1 k2 k3 k4 k5) {G : Nat × List Directive} (hG : G ∈ buildFns ke k1 k2 k3 k4 k5) : G = (ke + 69, ProverX64V3Clmul.Prove.CpuProveExecution.code.drop 69) ∨ G.2 ∈ fillBodies ∧ Placed G.2 G.1 := by
  rcases List.mem_cons.1 hG with rfl | hG
  · exact .inl rfl
  refine .inr ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hG
  rcases hG with rfl | rfl | rfl | rfl | rfl
  · exact ⟨by simp [fillBodies], h.fill1⟩
  · exact ⟨by simp [fillBodies], h.fill2⟩
  · exact ⟨by simp [fillBodies], h.fill3⟩
  · exact ⟨by simp [fillBodies], h.fill4⟩
  · exact ⟨by simp [fillBodies], h.fill5⟩

/-- **A function beside the build is placed at the host with the code of the build masked.** -/
theorem placed_beside (hb : BuildPlaced ke k1 k2 k3 k4 k5) {F : List Directive} {i : Nat} (hF : ∀ G ∈ ProverX64V3Clmul.Prove.CpuProveExecution.code :: fillBodies, apart F G = true) (h : Placed F i) : @Placed (closedHost (buildFns ke k1 k2 k3 k4 k5)) F i :=
  h.mask fun j hj hz hc ↦ by
    obtain ⟨G, hG, n, hn, hz', e⟩ := hc
    rcases mem_build hb hG with rfl | ⟨h1, h2⟩
    · dsimp only at hn hz' e
      rw [List.length_drop] at hn
      rw [Nat.add_assoc] at hz' e
      exact off_of_apart h hb.exec (hF _ List.mem_cons_self) (by omega) j hj (addr_unique hz hz' e)
    · exact off_of_apart h h2 (hF _ (List.mem_cons_of_mem _ h1)) hn j hj (addr_unique hz hz' e)

/-- A function on the way is placed there. -/
private theorem placed_open (hb : BuildPlaced ke k1 k2 k3 k4 k5) {F : List Directive} {i : Nat} (hF : F ∈ wayBodies) (h : Placed F i) : @Placed (closedHost (buildFns ke k1 k2 k3 k4 k5)) F i :=
  placed_beside hb (fun _ hG ↦ build_beside hF hG) h

/-- The first 69 directives of `prove_execution` stay there. -/
private theorem head_open (hb : BuildPlaced ke k1 k2 k3 k4 k5) : @Placed (closedHost (buildFns ke k1 k2 k3 k4 k5)) (ProverX64V3Clmul.Prove.CpuProveExecution.code.take 69) ke :=
  (hb.exec.take 69).mask fun j hj hz hc ↦ by
    rw [List.length_take] at hj
    obtain ⟨G, hG, n, hn, hz', e⟩ := hc
    rcases mem_build hb hG with rfl | ⟨h1, h2⟩
    · have := addr_unique hz hz' e
      dsimp only at this
      omega
    · exact off_of_apart hb.exec h2 (exec_beside h1) hn j (by omega) (addr_unique hz hz' e)

omit H in
private theorem extra_mem {F : List Directive} (i : Nat) (h : extraCode[i]? = some F) : F ∈ wayBodies :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_of_getElem? h)))))

/-- The executor's image is loaded at that host. -/
private theorem loaded_open (hb : BuildPlaced ke k1 k2 k3 k4 k5) {Z : BitVec 64 → Prop} {σ0 : RtState} {m0 : MachineData} (h : ExecLoaded Z σ0 m0 tb off) : @ExecLoaded (closedHost (buildFns ke k1 k2 k3 k4 k5)) Z σ0 m0 tb off := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, c1, c2, c3, c4, c5⟩ := h
  refine @ExecLoaded.mk (closedHost (buildFns ke k1 k2 k3 k4 k5)) Z σ0 m0 tb off ?_ ?_ ?_ ?_ ?_ h6 ?_ ?_ (@WorkerPlaced.mk (closedHost (buildFns ke k1 k2 k3 k4 k5)) (c1.imp fun _ ↦ placed_open hb (extra_mem 0 rfl))
    (c2.imp fun _ ↦ placed_open hb (extra_mem 1 rfl)) (c3.imp fun _ ↦ placed_open hb (extra_mem 2 rfl)) (c4.imp fun _ ↦ placed_open hb (extra_mem 3 rfl)) (c5.imp fun _ ↦ placed_open hb (extra_mem 4 rfl)))
  all_goals rwa [closed_inst]

/-- The code on the way is placed there. -/
private theorem way_open (hb : BuildPlaced ke k1 k2 k3 k4 k5) {k : Nat} (W : WayPlaced k ke) : @WayPlaced (closedHost (buildFns ke k1 k2 k3 k4 k5)) k ke :=
  @WayPlaced.mk (closedHost (buildFns ke k1 k2 k3 k4 k5)) _ _ (fun F hF ↦ (W.way F hF).imp fun _ ↦ placed_open hb hF)
    (placed_open hb (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self))) W.prove) (head_open hb)

end

section
variable [H : Host] {N : Nat → Prop} [DecidablePred N] {b : ProverX64V3Clmul.Shim.Ctx} {x : Input} {R M : BitVec 64 → Prop} {tb cell : BitVec 64} {off : Nat} {t : Option GPowHdr}

private theorem jumpTable_mask : @JumpTableAt (H.mask N) = @JumpTableAt H := by
  funext d k
  unfold JumpTableAt
  rw [mask_inst]
  simp only [mask_addrOf]

private theorem decodeTable_mask : @ProverX64V3Clmul.Shim.DecodeOp.TableAt (H.mask N) = @ProverX64V3Clmul.Shim.DecodeOp.TableAt H := by
  funext d k
  unfold ProverX64V3Clmul.Shim.DecodeOp.TableAt ProverX64V3Clmul.Shim.DecodeOp.tab
  rw [mask_inst]
  simp only [mask_addrOf]

private theorem envAt_mask (c : Cut) : @Cut.envAt (H.mask N) c = @Cut.envAt H c := by
  funext k g d
  unfold Cut.envAt
  simp only [mask_addrOf]

/-- No directive is data. -/
private def noData (F : List Directive) : Bool := F.all fun
  | .byteArray _ => false
  | _ => true

/-- **Code with no data in it that is placed at a masked host is placed at the first one.** -/
private theorem placed_unmask {F : List Directive} {k : Nat} (hF : noData F = true) (h : @Placed (H.mask N) F k) : Placed F k := by
  refine ⟨List.isInfixAt_iff_getElem?.2 fun i hi ↦ ?_, fun j hj ↦ ?_⟩
  · have h1 : (H.mask N).prog[k + i]? = some F[i] := List.isInfixAt_iff_getElem?.1 h.1 i hi
    rw [show (H.mask N).prog[k + i]? = _ from maskProg_getElem? (k + i)] at h1
    obtain ⟨d, hd, e⟩ := Option.map_eq_some_iff.1 h1
    unfold maskAt at e
    split at e
    · have hn := List.all_eq_true.1 hF F[i] (List.getElem_mem hi)
      rw [← e] at hn
      exact Bool.noConfusion (show false = true from hn)
    · rw [hd, e]
  · have h2 := h.2 j hj
    revert h2
    cases F[j] with
    | label l =>
      intro h2
      show Host.prog.findIdx? _ = _
      have h2 : (H.mask N).prog.findIdx? (· = .label l) = some (k + j) := h2
      rw [List.findIdx?_eq_some_iff_getElem] at h2 ⊢
      obtain ⟨hl, h3, h4⟩ := h2
      have hlen : (H.mask N).prog.length = Host.prog.length := maskProg_length
      have e : ∀ i (hi : i < Host.prog.length) (hi' : i < (H.mask N).prog.length), decide ((H.mask N).prog[i] = .label l) = decide (Host.prog[i] = .label l) := fun i hi hi' ↦ by
        have h5 : (H.mask N).prog[i] = maskAt N (Host.layout.size i) i Host.prog[i] := by
          have h6 : (H.mask N).prog[i]? = _ := maskProg_getElem? i
          rw [List.getElem?_eq_getElem hi', List.getElem?_eq_getElem hi, Option.map_some] at h6
          exact Option.some.inj h6
        have h7 := mask_label (M := N) i _ l (List.getElem?_eq_getElem hi)
        rw [h5]
        exact Bool.eq_iff_iff.2 (by rw [decide_eq_true_iff, decide_eq_true_iff, ← Kraken.Directive.isLabel_iff, ← Kraken.Directive.isLabel_iff, h7])
      refine ⟨hlen ▸ hl, (e _ (hlen ▸ hl) hl).symm.trans h3, fun i hi ↦ ?_⟩
      exact fun h8 ↦ h4 i hi ((e i (Nat.lt_trans hi (hlen ▸ hl)) (Nat.lt_trans hi hl)).trans h8)
    | _ => exact fun _ ↦ trivial

omit H in
private theorem decode_noData : noData ProverX64V3Clmul.Prove.LeanvmProverPinDecodeOp.code = true := by decide +kernel

private theorem statics_mask {σ : RtState} {d : DataMem} (h : ProverX64V3Clmul.Shim.StaticsContent σ d) : @ProverX64V3Clmul.Shim.StaticsContent (H.mask N) σ d := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, fun k hk ↦ ?_, ?_, ?_, ?_, ?_⟩
  case refine_8 =>
    rw [decodeTable_mask]
    exact a8 k (placed_unmask decode_noData hk)
  · rewrite [mask_inst]; exact a1
  · rewrite [mask_inst]; exact a2
  · rewrite [mask_inst]; exact a3
  · rewrite [mask_inst]; exact a4
  · rewrite [mask_inst]; exact a5
  · rewrite [mask_inst]; exact a6
  · rewrite [mask_inst]; exact a7
  · rewrite [mask_inst]; exact a9
  · rewrite [mask_inst]; exact a10
  · rewrite [mask_inst]; exact a11
  · rewrite [mask_inst]; exact a12

private theorem at2_mask {k : Nat} {m0 : MachineData} {fsz : Nat} {Out : BitVec 64 → Prop} {Hp : (Nat → BitVec 64) → BitVec 64 → Prop} {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st : MachineState} {rel : Option (BitVec 64 → Prop)} (h : At2 k m0 fsz Out Hp c P g st rel) : @At2 (H.mask N) k m0 fsz Out Hp c P g st rel := by
  refine @At2.mk (H.mask N) _ _ _ _ _ _ _ _ _ _ ?_ h.fixed ?_ ?_ h.kept ?_ h.outer h.born h.p
  · rw [mask_addrOf]; exact h.pc
  · rw [envAt_mask]; exact h.wf
  · rw [envAt_mask, mask_inst]; exact h.m
  · rw [envAt_mask]; exact h.frame

private theorem base_mask (h : EntryBase b x R) : @EntryBase (H.mask N) b x R := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17⟩ := h
  refine @EntryBase.mk (H.mask N) _ _ _ a1 a2 a3 a4 a5 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ a15 ?_ ?_
  · rw [jumpTable_mask]; exact a6
  all_goals rwa [mask_inst]

private theorem hyp_mask (h : EntryHyp b x R) : @EntryHyp (H.mask N) b x R := by
  refine @EntryHyp.mk (H.mask N) _ _ _ (base_mask h.toEntryBase) (by rw [mask_inst]; exact h.rt) ?_
  obtain ⟨h1, gb, h2, h3, h4⟩ := h.statics
  refine ⟨statics_mask h1, gb, fun d' hd ↦ statics_mask (h2 d' (by rwa [mask_inst] at hd)), ?_, ?_⟩
  all_goals rwa [mask_inst]

/-- **A legal call is legal at each masked host.** -/
private theorem legalCall_mask (I : LegalCall b x R tb cell off M t) : @LegalCall (H.mask N) b x R tb cell off M t := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ := I
  refine @LegalCall.mk (H.mask N) _ _ _ _ _ _ _ _ (hyp_mask a1) ?_ a3 ?_ ?_ a6 ?_ a8 ?_ ?_ a11 a12
  all_goals rwa [mask_inst]

private theorem frame_mask {PR : ProverAsm.Model.End.ProgramRepr} {σ : RtState} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {st : MachineState} (h : CallFrame PR b x σ program bl st) :
    @CallFrame (H.mask N) PR b x σ program bl st := by
  obtain ⟨r, g, s, e1, e2, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  refine ⟨r, g, s, e1, e2, ?_, at2_mask h2, h3, h4, h5, h6, ?_, ?_, ?_, h10⟩
  · rwa [mask_inst]
  · rw [envAt_mask, mask_inst]; exact h7
  · obtain ⟨c1, c2⟩ := h8
    refine ⟨?_, ?_⟩
    · rwa [mask_inst]
    · rwa [mask_addrOf]
  · rwa [mask_inst]

private theorem restart_mask {σ' : RtState} {L : List HeapBlock} {m1 m : MachineData} {d : DataMem} (h : Restart b tb σ' L m1 m d) : @Restart (H.mask N) b tb σ' L m1 m d := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9⟩ := h
  refine @Restart.mk (H.mask N) _ _ _ _ _ _ _ c1 c2 ?_ ?_ c5 ?_ c7 c8 c9
  all_goals rwa [mask_inst]

private theorem restarted_mask {PR : ProverAsm.Model.End.ProgramRepr} {σ' : RtState} {m1 m : MachineData} {L : List HeapBlock} {d : DataMem} (Z : Restarted PR b tb cell off x R M t σ' m1 m L d) :
    @Restarted (H.mask N) PR b tb cell off x R M t σ' m1 m L d := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ := Z
  refine @Restarted.mk (H.mask N) _ _ _ _ _ _ _ _ _ _ _ _ _ _ (restart_mask a1) a2 ?_ ?_ (base_mask a5) ?_ ?_ ?_ ?_ ?_ a11 ?_
  all_goals rwa [mask_inst]

/-- **What is known at the call of `cpu::prove` is known at each masked host.** -/
private theorem known_mask {σ : RtState} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {st : MachineState} (K : CallKnown b tb off x R M t σ program bl st)
    (hld : @ExecLoaded (H.mask N) (fun p ↦ callMine b.S st.data p ∨ HeldMem σ (callMem tb M t st.data.dmem) p) σ st.data tb off) : @CallKnown (H.mask N) ProverAsm.Model.End.Repr.shimShape b tb off x R M t σ program bl st := by
  obtain ⟨⟨a1, a2, a3, a4⟩, h2, -, h4, σ', m1, m, L, d, Z, z1, z2, z3, z4⟩ := K
  refine ⟨@AtProve.mk ProverAsm.Model.End.Repr.shimShape (H.mask N) _ _ _ _ _ _ _ _ _ _ a1 ?_ ?_ ?_, ?_, ?_, ?_, σ', m1, m, L, d, (by rw [mask_inst]; exact restarted_mask Z), ?_, ?_, z3, frame_mask z4⟩
  all_goals rwa [mask_inst]

end

section
variable [Host] {t : Nat → MachineState} {M : Nat → Prop} {P : MachineState → Prop} {s : MachineState}

/-- **An execution comes to what each run comes to, and before that it is at no masked address**, if no run steps from one. -/
theorem off_along_trace (ht : Trace t) (h : Eventually (stepOff M) P s) : ∀ {i : Nat}, t i = s → ∃ n, i ≤ n ∧ P (t n) ∧ ∀ j, i ≤ j → j < n → ¬ ExitAt M (t j).pc := by
  induction h with
  | done s h => exact fun {i} hi ↦ ⟨i, Nat.le_refl _, hi ▸ h, fun j h1 h2 ↦ absurd h1 (Nat.not_le.2 h2)⟩
  | step s mid hs _ ih =>
    intro i hi
    subst hi
    obtain ⟨-, h⟩ := (ht i).resolve_right fun h ↦ h.1 ⟨_, hs.2⟩
    obtain ⟨n, h1, h2, h3⟩ := ih _ (h mid hs.2) rfl
    refine ⟨n, Nat.le_of_succ_le h1, h2, fun j h4 h5 ↦ ?_⟩
    rcases Nat.eq_or_lt_of_le h4 with rfl | h4
    · exact hs.1
    · exact h3 j h4 h5

end

public section

section
variable [H : Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : Input} {R M : BitVec 64 → Prop} {tb : BitVec 64} {off Sw S Sc : Nat} {t : Option GPowHdr}

/-- **From the call of `cpu::prove` on an input on which the executor fails to Prove's return, or to a stop entry**, on any host.
`LibDf` stands for `DfKept`: only `bcmp` and the two setups return with the direction flag clear. An assumption on the process. -/
theorem back_any_libDf {ke pc : Nat} {f : Exec.Fault} (W : WayPlaced b.k ke)
    (hpath : addrOf ProverAsm.Runtime.hrkPathError ≠ 0) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    (B : ProveLibraryDf b.rt b.S Sw (S + segRunFrame + frameSize) tb (tb + addrOf workerIdDtpoffLabel) off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    (I : LegalCall b x R tb (tb + addrOf workerIdDtpoffLabel) off M t) (hv : ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4) (hx : x.execution = .error (pc, f))
    {σ : RtState} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {m : MachineData}
    (K : CallKnown b tb off x R M t σ program bl ⟨m, Kraken.label! cpuProveLabel⟩) :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf b.m0 ∧ rspOf st.data = rspOf b.m0 + 8#64) ∨ AtStop st) ⟨m, Kraken.label! cpuProveLabel⟩ := by
  obtain ⟨c1, c2, c3⟩ := W.exec
  obtain ⟨_, hkp⟩ := W.at_ 0 rfl
  obtain ⟨_, hkx⟩ := W.at_ 2 rfl
  obtain ⟨_, hpl⟩ := W.at_ 3 rfl
  obtain ⟨_, hps⟩ := W.at_ 4 rfl
  obtain ⟨_, hkm⟩ := W.at_ 5 rfl
  have hvar := W.at_ 6 rfl
  have hget := W.at_ 7 rfl
  obtain ⟨_, hkd⟩ := W.back 1 rfl
  obtain ⟨_, hkq⟩ := W.back 2 rfl
  have hp := W.prove
  have hs := publish_start K.1.pre K.1.shared K.2.1 hρ hpath
  obtain ⟨A, -, hld, a9, σ', m1', m0', L', d', Z, hM, hup, hnew, hfr⟩ := K
  have b1 := B.build
  have b2 := B.once
  have hlib := contracts_up B.contracts.1 (show b.rt.budget ≤ b.S - 1024 by omega)
  have hlib' := contracts_up B.contracts.1 (show b.rt.budget ≤ b.S by omega)
  have hlib0 := contracts_up B.contracts.1 (Nat.le_refl _)
  have hdrop : ∀ rt, FreeSpec rt b.rt.budget → ProverX64V3Clmul.Shim.ProgramDropSpec shimRepr rt b.S := fun rt hf ↦ ProverX64V3Clmul.Shim.Drop.Prog.programDrop_spec (S := b.S) shimRepr hkd hkq hf (by omega)
  have henv := envLookup_once hvar hget hge hs B.contracts h1 h3
  -- a run that fails
  have fails {e : ExecError} (hf : RunFails x program e) : Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf b.m0 ∧ rspOf st.data = rspOf b.m0 + 8#64) ∨ AtStop st) ⟨m, Kraken.label! cpuProveLabel⟩ := by
    have once := once_tied_fault_closed (Block := Unit) hpl hps hkm c1 c2 c3 hs hld A.made hv hf B.contracts B.df henv h1 h2 h3 ⟨m, Kraken.label! cpuProveLabel⟩
    have hcpu := publish_fault hkp hkx A hs once hlib.1 hlib.2.2.2.2.2.2.2.2.1 (by omega) (by omega)
    have hret := fault_from_call I hxo hpath hp hlib'.2.2.2.2.2.2.2.2.1 hlib0.2.2.2.2.2.2.2.2.1 hdrop hlib'.1 hρ Z hM hup hnew hfr A hld a9 hcpu
    exact (eventually_tied hret).mono fun _ h ↦ h.imp (fun h ↦ ⟨h.1.1, h.1.2.1⟩) fun h ↦ h.elim ProverX64V3Clmul.Shim.atStop_of_atAllocFailure fun h ↦ h.elim (·.setupStop.1) fun h ↦ joinStop_ok.1 _ h.1
  rcases faultRun_of_fails hv A.made hx with ⟨m1, y, es, hser, hne, -⟩ | hl | ⟨m1, err, hf, -, -⟩
  · -- the run halts, with a noted read
    have hu : (serialExec (Block := Unit) program y es).unconstrainedReads ≠ [] := fun h ↦ hne (Array.toList_eq_nil_iff.1 h)
    have once := once_tied (Block := Unit) hpl hps hkm c1 c2 c3 hs hld A.made hv hser B.contracts B.df henv h1 h2 h3 ⟨m, Kraken.label! cpuProveLabel⟩
    have hcpu := Handoff.publish_unwritten ⟨W.head, W.at_ 1 rfl⟩ B hkp hkx A hs once hlib.1 (by omega) hu
    have hret := late_from_call I hxo hpath hp hlib'.2.2.2.2.2.2.2.2.1 hlib0.2.2.2.2.2.2.2.2.1 hdrop hlib'.1 hρ Z hM hup hnew hfr A hs hld a9 hcpu
    exact (eventually_tied hret).mono fun _ h ↦ h.imp (fun h ↦ ⟨h.2.1.1, h.2.1.2.1⟩) fun h ↦ h.elim (allocAbort_ok.1 _) fun h ↦ h.elim (·.setupStop.1) fun h ↦ joinStop_ok.1 _ h.1
  · exact fails (.inr ⟨hl, rfl⟩)
  · exact fails (.inl ⟨m1, hf⟩)

/-- `back_any_libDf`, on a host where every step keeps the direction flag. -/
theorem back_any {ke pc : Nat} {f : Exec.Fault} (W : WayPlaced b.k ke)
    (hpath : addrOf ProverAsm.Runtime.hrkPathError ≠ 0) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb (tb + addrOf workerIdDtpoffLabel) off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    (I : LegalCall b x R tb (tb + addrOf workerIdDtpoffLabel) off M t) (hv : ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4) (hx : x.execution = .error (pc, f))
    {σ : RtState} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {m : MachineData}
    (K : CallKnown b tb off x R M t σ program bl ⟨m, Kraken.label! cpuProveLabel⟩) :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf b.m0 ∧ rspOf st.data = rspOf b.m0 + 8#64) ∨ AtStop st) ⟨m, Kraken.label! cpuProveLabel⟩ :=
  back_any_libDf W hpath hxo B.toDf hge h1 h2 h3 I hv hρ hx K

/-- **From Prove's entry on an input on which the executor fails to its return, or to a stop entry**, on any host.
`LibDf` stands for `DfKept`: only `bcmp` and the two setups return with the direction flag clear. An assumption on the process. -/
theorem entry_any_libDf {ke pc : Nat} {f : Exec.Fault} (W : WayPlaced b.k ke) (hpath : addrOf ProverAsm.Runtime.hrkPathError ≠ 0) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    (B : ProveLibraryDf b.rt b.S Sw (S + segRunFrame + frameSize) tb (tb + addrOf workerIdDtpoffLabel) off) (hge : GetenvDbgProfSpec b.rt b.rt.budget) (hstart : StartEnds ProverX64V3Clmul.Runtime.AllocAbort shimRepr b tb x R)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    (I : LegalCall b x R tb (tb + addrOf workerIdDtpoffLabel) off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4) (hx : x.execution = .error (pc, f)) :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf b.m0 ∧ rspOf st.data = rspOf b.m0 + 8#64) ∨ AtStop st) ⟨b.m0, Host.addrOf b.k⟩ := by
  obtain ⟨_, hkd⟩ := W.back 1 rfl
  obtain ⟨_, hkh⟩ := W.back 2 rfl
  refine (prove_to_call_of (C₀ := faultCallees (Block := Unit) ⟨0, .outOfMemory⟩) hkd hkh W.exec.2.2 W.prove hpath hlk hxo B I hMx hstart).bind fun st ⟨h, _⟩ ↦ ?_
  rcases h with (h | h) | ⟨hpc, σ, program, bl, C⟩
  · exact .done _ (.inl ⟨h.ret.1, h.ret.2.1⟩)
  · exact .done _ (.inr (allocAbort_ok.1 _ h))
  · obtain ⟨m, pc'⟩ := st
    obtain rfl : pc' = _ := hpc
    exact back_any_libDf W hpath hxo B hge h1 h2 h3 I hv hρ hx C

/-- `entry_any_libDf`, on a host where every step keeps the direction flag. -/
theorem entry_any {ke pc : Nat} {f : Exec.Fault} (W : WayPlaced b.k ke) (hpath : addrOf ProverAsm.Runtime.hrkPathError ≠ 0) (hlk : ExecLink) (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb (tb + addrOf workerIdDtpoffLabel) off) (hge : GetenvDbgProfSpec b.rt b.rt.budget) (hstart : StartEnds ProverX64V3Clmul.Runtime.AllocAbort shimRepr b tb x R)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    (I : LegalCall b x R tb (tb + addrOf workerIdDtpoffLabel) off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4) (hx : x.execution = .error (pc, f)) :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf b.m0 ∧ rspOf st.data = rspOf b.m0 + 8#64) ∨ AtStop st) ⟨b.m0, Host.addrOf b.k⟩ :=
  entry_any_libDf W hpath hlk hxo B.toDf hge hstart h1 h2 h3 I hMx hv hρ hx

variable {ke k1 k2 k3 k4 k5 : Nat}

/-- The library, with the direction flag and the stacks, at the host with the build closed. -/
private theorem library_open (B : ProveLibraryDf b.rt b.S Sw (S + segRunFrame + frameSize) tb (tb + addrOf workerIdDtpoffLabel) off) (lib : LibraryNoBuildDf ke k1 k2 k3 k4 k5 b.rt Sw tb off) :
    @ProveLibraryDf (closedHost (buildFns ke k1 k2 k3 k4 k5)) b.rt b.S Sw (S + segRunFrame + frameSize) tb (tb + addrOf workerIdDtpoffLabel) off :=
  @ProveLibraryDf.mk (closedHost (buildFns ke k1 k2 k3 k4 k5)) _ _ _ _ _ _ _ lib.contracts lib.df B.build B.layout B.once B.worker

/-- **From Prove's call of `cpu::prove`, by steps that do not start in the build.**
`LibDf` stands for `DfKept`: only `bcmp` and the two setups return with the direction flag clear. An assumption on the process. -/
theorem fail_off_call_libDf
    -- The placed code, and the linked file.
    (hl : ListPlaced) (hm : MorePlaced) {pc : Nat} {f : Exec.Fault} (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hb : BuildPlaced ke k1 k2 k3 k4 k5) (L : BuildRunLink)
    (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `lib`: a library call, while it runs, executes no instruction of the build.
    (B : ProveLibraryDf b.rt b.S Sw (S + segRunFrame + frameSize) tb (tb + addrOf workerIdDtpoffLabel) off) (lib : LibraryNoBuildDf ke k1 k2 k3 k4 k5 b.rt Sw tb off)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The legal call of Prove, on an input on which the statement's executor fails, at its call of `cpu::prove`.
    (I : LegalCall b x R tb (tb + addrOf workerIdDtpoffLabel) off M t) (hv : ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4) (hx : x.execution = .error (pc, f))
    {σ : RtState} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {m : MachineData} (C : CallKnown b tb off x R M t σ program bl ⟨m, Kraken.label! cpuProveLabel⟩) :
    Eventually (stepOff (AtBad (InFns (buildFns ke k1 k2 k3 k4 k5)))) (fun st ↦ (st.pc = retOf b.m0 ∧ rspOf st.data = rspOf b.m0 + 8#64) ∨ AtStop st) ⟨m, Kraken.label! cpuProveLabel⟩ := by
  have I' : @LegalCall (closedHost (buildFns ke k1 k2 k3 k4 k5)) b x R tb (tb + @addrOf (@instLabelsOfHost (closedHost (buildFns ke k1 k2 k3 k4 k5))) workerIdDtpoffLabel) off M t := by
    rw [closed_inst]; exact legalCall_mask I
  have C' : @CallKnown (closedHost (buildFns ke k1 k2 k3 k4 k5)) ProverAsm.Model.End.Repr.shimShape b tb off x R M t σ program bl ⟨m, @Kraken.Labels.label! (@instLabelsOfHost (closedHost (buildFns ke k1 k2 k3 k4 k5))) cpuProveLabel⟩ := by
    rw [closed_inst]; exact known_mask C (loaded_open hb C.2.2.1)
  have hpath' : @addrOf (@instLabelsOfHost (closedHost (buildFns ke k1 k2 k3 k4 k5))) ProverAsm.Runtime.hrkPathError ≠ 0 := by rw [closed_inst]; exact L.path
  have hxo' : @ExecOnlyAt (@instLabelsOfHost (closedHost (buildFns ke k1 k2 k3 k4 k5))) b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0 := by rw [closed_inst]; exact hxo
  have B' : @ProveLibraryDf (closedHost (buildFns ke k1 k2 k3 k4 k5)) b.rt b.S Sw (S + segRunFrame + frameSize) tb (tb + @addrOf (@instLabelsOfHost (closedHost (buildFns ke k1 k2 k3 k4 k5))) workerIdDtpoffLabel) off := by
    rw [closed_inst]; exact library_open B lib
  have h := back_any_libDf (H := closedHost (buildFns ke k1 k2 k3 k4 k5)) (way_open hb (wayPlaced_of_list hl hm hp hb.exec)) hpath' hxo' B' lib.profile h1 h2 h3 I' hv hρ hx C'
  rw [closed_inst] at h
  exact eventually_unmask h

/-- `fail_off_call_libDf`, on a host where every step keeps the direction flag. -/
theorem fail_off_call
    -- The placed code, and the linked file.
    (hl : ListPlaced) (hm : MorePlaced) {pc : Nat} {f : Exec.Fault} (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hb : BuildPlaced ke k1 k2 k3 k4 k5) (L : BuildRunLink)
    (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `lib`: a library call, while it runs, executes no instruction of the build.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb (tb + addrOf workerIdDtpoffLabel) off) (lib : LibraryNoBuild ke k1 k2 k3 k4 k5 b.rt Sw tb off)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The legal call of Prove, on an input on which the statement's executor fails, at its call of `cpu::prove`.
    (I : LegalCall b x R tb (tb + addrOf workerIdDtpoffLabel) off M t) (hv : ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4) (hx : x.execution = .error (pc, f))
    {σ : RtState} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {m : MachineData} (C : CallKnown b tb off x R M t σ program bl ⟨m, Kraken.label! cpuProveLabel⟩) :
    Eventually (stepOff (AtBad (InFns (buildFns ke k1 k2 k3 k4 k5)))) (fun st ↦ (st.pc = retOf b.m0 ∧ rspOf st.data = rspOf b.m0 + 8#64) ∨ AtStop st) ⟨m, Kraken.label! cpuProveLabel⟩ :=
  fail_off_call_libDf hl hm hp hb L hxo B.toDf (lib.toDf B.df) h1 h2 h3 I hv hρ hx C

/-- **From Prove's entry, by steps that do not start in the build.**
`LibDf` stands for `DfKept`: only `bcmp` and the two setups return with the direction flag clear. An assumption on the process. -/
theorem fail_off_entry_libDf
    -- The placed code, and the linked file.
    (hl : ListPlaced) (hm : MorePlaced) {pc : Nat} {f : Exec.Fault} (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hb : BuildPlaced ke k1 k2 k3 k4 k5) (L : BuildRunLink) (hlk : ExecLink)
    (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library, `start` and the stacks. `lib`, `hstart`: a call of these, while it runs, executes no instruction of the build.
    (B : ProveLibraryDf b.rt b.S Sw (S + segRunFrame + frameSize) tb (tb + addrOf workerIdDtpoffLabel) off) (lib : LibraryNoBuildDf ke k1 k2 k3 k4 k5 b.rt Sw tb off) (hstart : StartNoBuild ke k1 k2 k3 k4 k5 b tb x R)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The legal call of Prove, on an input on which the statement's executor fails. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb (tb + addrOf workerIdDtpoffLabel) off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4) (hx : x.execution = .error (pc, f)) :
    Eventually (stepOff (AtBad (InFns (buildFns ke k1 k2 k3 k4 k5)))) (fun st ↦ (st.pc = retOf b.m0 ∧ rspOf st.data = rspOf b.m0 + 8#64) ∨ AtStop st) ⟨b.m0, Host.addrOf b.k⟩ := by
  have I' : @LegalCall (closedHost (buildFns ke k1 k2 k3 k4 k5)) b x R tb (tb + @addrOf (@instLabelsOfHost (closedHost (buildFns ke k1 k2 k3 k4 k5))) workerIdDtpoffLabel) off M t := by
    rw [closed_inst]; exact legalCall_mask I
  have hpath' : @addrOf (@instLabelsOfHost (closedHost (buildFns ke k1 k2 k3 k4 k5))) ProverAsm.Runtime.hrkPathError ≠ 0 := by rw [closed_inst]; exact L.path
  have hxo' : @ExecOnlyAt (@instLabelsOfHost (closedHost (buildFns ke k1 k2 k3 k4 k5))) b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0 := by rw [closed_inst]; exact hxo
  have hlk' : @ExecLink (@instLabelsOfHost (closedHost (buildFns ke k1 k2 k3 k4 k5))) := by rw [closed_inst]; exact hlk
  have B' : @ProveLibraryDf (closedHost (buildFns ke k1 k2 k3 k4 k5)) b.rt b.S Sw (S + segRunFrame + frameSize) tb (tb + @addrOf (@instLabelsOfHost (closedHost (buildFns ke k1 k2 k3 k4 k5))) workerIdDtpoffLabel) off := by
    rw [closed_inst]; exact library_open B lib
  have hMx' : ∀ q, M q → ¬ InRegions (@Image.readOnly (@instLabelsOfHost (closedHost (buildFns ke k1 k2 k3 k4 k5))) execOnly) q := by rw [closed_inst]; exact hMx
  have h := entry_any_libDf (H := closedHost (buildFns ke k1 k2 k3 k4 k5)) (way_open hb (wayPlaced_of_list hl hm hp hb.exec)) hpath' hlk' hxo' B' lib.profile hstart h1 h2 h3 I' hMx' hv hρ hx
  rw [closed_inst, mask_addrOf] at h
  exact eventually_unmask h

/-- `fail_off_entry_libDf`, on a host where every step keeps the direction flag. -/
theorem fail_off_entry
    -- The placed code, and the linked file.
    (hl : ListPlaced) (hm : MorePlaced) {pc : Nat} {f : Exec.Fault} (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hb : BuildPlaced ke k1 k2 k3 k4 k5) (L : BuildRunLink) (hlk : ExecLink)
    (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library, `start` and the stacks. `lib`, `hstart`: a call of these, while it runs, executes no instruction of the build.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb (tb + addrOf workerIdDtpoffLabel) off) (lib : LibraryNoBuild ke k1 k2 k3 k4 k5 b.rt Sw tb off) (hstart : StartNoBuild ke k1 k2 k3 k4 k5 b tb x R)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The legal call of Prove, on an input on which the statement's executor fails. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb (tb + addrOf workerIdDtpoffLabel) off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4) (hx : x.execution = .error (pc, f)) :
    Eventually (stepOff (AtBad (InFns (buildFns ke k1 k2 k3 k4 k5)))) (fun st ↦ (st.pc = retOf b.m0 ∧ rspOf st.data = rspOf b.m0 + 8#64) ∨ AtStop st) ⟨b.m0, Host.addrOf b.k⟩ :=
  fail_off_entry_libDf hl hm hp hb L hlk hxo B.toDf (lib.toDf B.df) hstart h1 h2 h3 I hMx hv hρ hx

end

section
variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : Input} {R M : BitVec 64 → Prop} {tb : BitVec 64} {off Sw S Sc : Nat} {t : Option GPowHdr} {ke k1 k2 k3 k4 k5 : Nat} {T : Nat → MachineState}

/-- **The build's start at 118 is an instruction of the build.** -/
theorem build_start (hb : BuildPlaced ke k1 k2 k3 k4 k5) : InFns (buildFns ke k1 k2 k3 k4 k5) (Host.addrOf (ke + 118)) := by
  obtain ⟨p, h1, _, h3, h4, h5⟩ := site_in (i := 118) (G := ProverX64V3Clmul.Prove.CpuProveExecution.code) (by decide +kernel) hb.exec
  have e : ke + 69 + (p - 69) = ke + p := by omega
  refine ⟨_, List.mem_cons_self, p - 69, ?_, ?_, ?_⟩
  · dsimp only
    rw [List.length_drop]
    omega
  · dsimp only
    rwa [e]
  · dsimp only
    rw [e, h5]

/-- Steps that do not start in the build, on one execution. -/
private theorem along {P : MachineState → Prop} {s : MachineState} {c : Nat} (hb : BuildPlaced ke k1 k2 k3 k4 k5) (ht : Trace T) (h : Eventually (stepOff (AtBad (InFns (buildFns ke k1 k2 k3 k4 k5)))) P s) (hc : T c = s) :
    ∃ n, c ≤ n ∧ P (T n) ∧ ∀ j, c ≤ j → j < n → ¬ InFns (buildFns ke k1 k2 k3 k4 k5) (T j).pc ∧ (T j).pc ≠ Host.addrOf (ke + 118) := by
  obtain ⟨n, g1, g2, g3⟩ := off_along_trace ht h hc
  have key : ∀ j, c ≤ j → j < n → ¬ InFns (buildFns ke k1 k2 k3 k4 k5) (T j).pc := fun j h4 h5 h ↦ g3 j h4 h5 fun k _ e _ ↦ by
    show InFns (buildFns ke k1 k2 k3 k4 k5) (Host.addrOf k)
    rwa [e]
  exact ⟨n, g1, g2, fun j h4 h5 ↦ ⟨key j h4 h5, fun e ↦ key j h4 h5 (e ▸ build_start hb)⟩⟩

/-- **From Prove's call of `cpu::prove` on, one execution on an input on which the executor fails makes no build**: Prove is at that call at the place `c` of the execution `T`. The execution comes to
Prove's return or to a stop entry, and before that the calling thread is at no instruction of the build, so not at 118.
`LibDf` stands for `DfKept`: only `bcmp` and the two setups return with the direction flag clear. An assumption on the process. -/
theorem fail_no_build_call_libDf
    -- The placed code, and the linked file.
    (hl : ListPlaced) (hm : MorePlaced) {pc : Nat} {f : Exec.Fault} (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hb : BuildPlaced ke k1 k2 k3 k4 k5) (L : BuildRunLink)
    (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `lib`: a library call, while it runs, executes no instruction of the build.
    (B : ProveLibraryDf b.rt b.S Sw (S + segRunFrame + frameSize) tb (tb + addrOf workerIdDtpoffLabel) off) (lib : LibraryNoBuildDf ke k1 k2 k3 k4 k5 b.rt Sw tb off)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The legal call of Prove, on an input on which the statement's executor fails, at its call of `cpu::prove`.
    (I : LegalCall b x R tb (tb + addrOf workerIdDtpoffLabel) off M t) (hv : ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4) (hx : x.execution = .error (pc, f))
    {σ : RtState} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {m : MachineData} (C : CallKnown b tb off x R M t σ program bl ⟨m, Kraken.label! cpuProveLabel⟩)
    -- `T` is one execution.
    (ht : Trace T) {c : Nat} (hc : T c = ⟨m, Kraken.label! cpuProveLabel⟩) :
    ∃ n, c ≤ n ∧ (((T n).pc = retOf b.m0 ∧ rspOf (T n).data = rspOf b.m0 + 8#64) ∨ AtStop (T n)) ∧
      ∀ j, c ≤ j → j < n → ¬ InFns (buildFns ke k1 k2 k3 k4 k5) (T j).pc ∧ (T j).pc ≠ Host.addrOf (ke + 118) :=
  along hb ht (fail_off_call_libDf hl hm hp hb L hxo B lib h1 h2 h3 I hv hρ hx C) hc

/-- `fail_no_build_call_libDf`, on a host where every step keeps the direction flag. -/
theorem fail_no_build_call
    -- The placed code, and the linked file.
    (hl : ListPlaced) (hm : MorePlaced) {pc : Nat} {f : Exec.Fault} (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hb : BuildPlaced ke k1 k2 k3 k4 k5) (L : BuildRunLink)
    (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library and the stacks. `lib`: a library call, while it runs, executes no instruction of the build.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb (tb + addrOf workerIdDtpoffLabel) off) (lib : LibraryNoBuild ke k1 k2 k3 k4 k5 b.rt Sw tb off)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The legal call of Prove, on an input on which the statement's executor fails, at its call of `cpu::prove`.
    (I : LegalCall b x R tb (tb + addrOf workerIdDtpoffLabel) off M t) (hv : ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4) (hx : x.execution = .error (pc, f))
    {σ : RtState} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {m : MachineData} (C : CallKnown b tb off x R M t σ program bl ⟨m, Kraken.label! cpuProveLabel⟩)
    -- `T` is one execution.
    (ht : Trace T) {c : Nat} (hc : T c = ⟨m, Kraken.label! cpuProveLabel⟩) :
    ∃ n, c ≤ n ∧ (((T n).pc = retOf b.m0 ∧ rspOf (T n).data = rspOf b.m0 + 8#64) ∨ AtStop (T n)) ∧
      ∀ j, c ≤ j → j < n → ¬ InFns (buildFns ke k1 k2 k3 k4 k5) (T j).pc ∧ (T j).pc ≠ Host.addrOf (ke + 118) :=
  fail_no_build_call_libDf hl hm hp hb L hxo B.toDf (lib.toDf B.df) h1 h2 h3 I hv hρ hx C ht hc

/-- **One execution of Prove on an input on which the executor fails makes no build**: from Prove's entry it comes to Prove's return or to a stop entry, and before that the calling thread is at no
instruction of the build, so not at 118.
`LibDf` stands for `DfKept`: only `bcmp` and the two setups return with the direction flag clear. An assumption on the process. -/
theorem fail_no_build_libDf
    -- The placed code, and the linked file.
    (hl : ListPlaced) (hm : MorePlaced) {pc : Nat} {f : Exec.Fault} (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hb : BuildPlaced ke k1 k2 k3 k4 k5) (L : BuildRunLink) (hlk : ExecLink)
    (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library, `start` and the stacks. `lib`, `hstart`: a call of these, while it runs, executes no instruction of the build.
    (B : ProveLibraryDf b.rt b.S Sw (S + segRunFrame + frameSize) tb (tb + addrOf workerIdDtpoffLabel) off) (lib : LibraryNoBuildDf ke k1 k2 k3 k4 k5 b.rt Sw tb off) (hstart : StartNoBuild ke k1 k2 k3 k4 k5 b tb x R)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The legal call of Prove, on an input on which the statement's executor fails. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb (tb + addrOf workerIdDtpoffLabel) off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4) (hx : x.execution = .error (pc, f))
    -- `T` is one execution from Prove's entry.
    (ht : Trace T) (h0 : T 0 = ⟨b.m0, Host.addrOf b.k⟩) :
    ∃ n, (((T n).pc = retOf b.m0 ∧ rspOf (T n).data = rspOf b.m0 + 8#64) ∨ AtStop (T n)) ∧
      ∀ j < n, ¬ InFns (buildFns ke k1 k2 k3 k4 k5) (T j).pc ∧ (T j).pc ≠ Host.addrOf (ke + 118) :=
  let ⟨n, _, h, hj⟩ := along hb ht (fail_off_entry_libDf hl hm hp hb L hlk hxo B lib hstart h1 h2 h3 I hMx hv hρ hx) h0
  ⟨n, h, fun j ↦ hj j (Nat.zero_le _)⟩

/-- `fail_no_build_libDf`, on a host where every step keeps the direction flag. -/
theorem fail_no_build
    -- The placed code, and the linked file.
    (hl : ListPlaced) (hm : MorePlaced) {pc : Nat} {f : Exec.Fault} (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k) (hb : BuildPlaced ke k1 k2 k3 k4 k5) (L : BuildRunLink) (hlk : ExecLink)
    (hxo : ExecOnlyAt b.σ₀ tb (ProverX64V3Clmul.Shim.frameSize + b.S) 1 R b.buf b.cap b.m0)
    -- The library, `start` and the stacks. `lib`, `hstart`: a call of these, while it runs, executes no instruction of the build.
    (B : ProveLibrary b.rt b.S Sw (S + segRunFrame + frameSize) tb (tb + addrOf workerIdDtpoffLabel) off) (lib : LibraryNoBuild ke k1 k2 k3 k4 k5 b.rt Sw tb off) (hstart : StartNoBuild ke k1 k2 k3 k4 k5 b tb x R)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- The legal call of Prove, on an input on which the statement's executor fails. `hMx`: the memory of an earlier call.
    (I : LegalCall b x R tb (tb + addrOf workerIdDtpoffLabel) off M t) (hMx : ∀ q, M q → ¬ InRegions execOnly.readOnly q) (hv : ValidInput x) (hρ : 1 ≤ x.rho ∧ x.rho ≤ 4) (hx : x.execution = .error (pc, f))
    -- `T` is one execution from Prove's entry.
    (ht : Trace T) (h0 : T 0 = ⟨b.m0, Host.addrOf b.k⟩) :
    ∃ n, (((T n).pc = retOf b.m0 ∧ rspOf (T n).data = rspOf b.m0 + 8#64) ∨ AtStop (T n)) ∧
      ∀ j < n, ¬ InFns (buildFns ke k1 k2 k3 k4 k5) (T j).pc ∧ (T j).pc ≠ Host.addrOf (ke + 118) :=
  fail_no_build_libDf hl hm hp hb L hlk hxo B.toDf (lib.toDf B.df) hstart h1 h2 h3 I hMx hv hρ hx ht h0

end

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.fail_no_build
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.fail_no_build_call
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.fail_no_build_libDf
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.fail_no_build_call_libDf
