module

public import ProverAsm.Contract.Prove.HoldWarm
public import ProverAsm.Contract.Prove.HoldStages
public import ProverAsm.Contract.Layout.Build
public import ProverAsm.Commit.X64.Ood.Entry.Chain
public import ProverX64V3Clmul.Shim.ProveExec.Link
public import ProverX64V3Clmul.Shim.ProveExec.Seg
import ProverAsm.Heavy

/-!
# `cpu::prove_execution` from its entry to the commitment and `ood_sample`

**The warm call only** (`WarmStart`, `HoldWarm.lean`): an earlier call has set the pool up. The process's first call is
NOT covered.

`prove_execution_to_build` chains the stages from the entry to directive 2656, and `prove_execution_to_ood` goes on to
3748. Each stage is a theorem of its own or a premise here:

| directives | stage | what is used |
| --- | --- | --- |
| 0 to 69 | the head | `prove_head`, `At69.layoutPre` |
| 69 to 118 | `layout_of`, the stack's size | `layoutOfFrag_held` |
| 118 to 2656 | `layout::build` | the premise `BuildStage` |
| 2656 to 3748 | the trace's drop to `ood_sample` | `commit_chain` |

`FrontLinks` has the two links that are premises: `build`, that the state at 118 is one that the build starts from, and
`commit`, that the state at 2656 is one that `commit_chain` starts from.

**The ends are conditional.** A run may also end in `AtStop`, any stop entry of the program. So nothing here says that a
stop is an allocation's failure, and nothing here gives `Returns`.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Layout ProverAsm.Contract.Bus.Callees
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Build.X64 (gPowTablesLabel GPowTablesAt)
open ProverAsm.Commit.X64.Ood.Entry (OodStart OodEntry LendOff LateIn startLoc commitRoot commit_chain)
open ProverAsm.Contract.Transcript (announced announcedBytes sizesOf)
open ProverAsm.Commit.X64.Keep (ImageSource commitCode jobStack commitStack)
open ProverAsm.Commit.X64.Absorb (CodePlaced)
open ProverX64V3Clmul.Shim (EntryHyp frameSize)
open ProverX64V3Clmul.Shim.ProveExec (hF At69 LayoutPre HeadRepr prove_head headPre_of)
open ProverAsm.Model.End (HeapBlock)
open LeanVM.Prover LeanVM.Protocol LeanVM.Parameters

@[expose] public section

/-! ## The states at the stages' ends -/

section
variable [Kraken.Labels] {rt : Runtime} {S T : Nat} {σ σ' : RtState} {pool wp cell tb : BitVec 64} {sc : Scratches}
  {m m' : MachineData}

/-- **What a warm call has at directive 118**, where `layout::build` starts, for Prove's entry `m`: the pool and
`TABLES` ready, the dispatcher in no task, the hole unmapped, the image's bytes as at the entry. -/
structure WarmAt (m : MachineData) (S : Nat) (σ : RtState) (T : Nat) (pool wp cell tb : BitVec 64) (sc : Scratches)
    (m1 : MachineData) : Prop where
  ready : PoolReady σ T pool wp cell sc m1.dmem
  tables : GPowTablesAt σ m1.dmem
  inTask : ProverAsm.Runtime.WordAt m1.dmem (tb + addrOf inTaskDtpoffLabel) 1 0
  hole : HoleUnmapped m1.dmem
  image : HeldTo m S σ T sc m1

/-- **The state at 118**: `d` is the state at 69 and `m1` the state here, `mx` the entry of `prove_execution` with the
runtime at `σ`, and the runtime here at `σ1`. -/
structure At118 (rt : Runtime) (m : MachineData) (S : Nat) (σ : RtState) (T : Nat) (pool wp cell tb : BitVec 64)
    (sc : Scratches) (mx d : MachineData) (σ1 : RtState) (m1 : MachineData) : Prop where
  head : At69 mx d
  layout : LayoutOfFragOkAt rt S σ σ1 d m1
  warm : WarmAt m S σ1 T pool wp cell tb sc m1

/-- `BuildPost` for `prove_execution`, with its state `σ'` and the scratches' new lines `lines'` named. -/
def BuildEnd (rt : Runtime) (S : Nat) (σ σ' : RtState) (T : Nat) (pool wp cell tb : BitVec 64) (sc : Scratches)
    (lines' : Nat → BitVec 64 × Nat) (a : BuildArgs) (m m' : MachineData) : Prop :=
  let loc := proveBuildLoc
  ∃ chunk, 0 < chunk ∧ rspOf m' = rspOf m ∧ m'.df = false ∧ RegsAt loc.regs m m' ∧ SlotsAt (loc.slots m) m'.dmem ∧
    DispatchRt rt σ σ' pool wp cell T sc a.taken lines' m m' ∧ Kept m.dmem m'.dmem ∧
    ProverAsm.Runtime.WordAt m'.dmem (tb + addrOf inTaskDtpoffLabel) 1 0 ∧ GPowTablesAt σ' m'.dmem ∧
    SameOutside m.dmem m'.dmem (fun p ↦ DispatchMem S σ pool wp T sc m p ∨ InRange (tb + addrOf inTaskDtpoffLabel) 1 p ∨
      InRegions (loc.frame m) p ∨ InRegions a.taken p ∨ InRange (addrOf gPowTablesLabel) 56 p) ∧
    (∀ b ∈ witnessBlocks m'.dmem (loc.witness m), Fresh S σ σ' m m' b.1 b.2) ∧
    TraceAt m'.dmem (loc.trace m) a.trace a.bytecodeCount a.counts ∧
    (∀ b ∈ traceBlocks m'.dmem (loc.trace m), b ∈ σ'.live) ∧
    Regions σ' m' S ((loc.trace m, 224) :: traceBlocks m'.dmem (loc.trace m)) ∧
    ∀ w, ProverAsm.Model.Witness.Columns.build chunk a.fill a.run a.stackLayout = some w →
      ProverAsm.Statement.WitnessAt (fun _ ↦ True) m'.dmem (loc.witness m) w.q.toList
        (w.words.toList.map (·.toList)) (w.inputs.toList.map (·.toList)) (fun d p ↦ LayoutAt d p a.layout)
        a.mem.len.log2 (ProverAsm.Model.Witness.Columns.nStepsLog a.trace.keccak.size)
        LeanVM.Protocol.Verifier.keccakDepth a.trace.keccak.size

/-- **The state at 2656**, where `commit_chain` starts, with its premises on the state but for the image's: the
commitment's and `ood_sample`'s preconditions but for what the transcript's start gives, the trace that the code is
about to drop, what it reads until 3267, and the message not at address 0. -/
structure At2656 (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches)
    (msg : List K) (iv pi : Digest256) (p : BitVec 64) (len : Nat) (w : BitVec 64) (m : MachineData) : Prop where
  commit : CommitPre rt S σ T pool wp cell sc startLoc msg m
  start : OodStart S σ T pool wp cell sc msg m
  trace : ∃ tr bc n, TraceAt m.dmem (frameAt m 536) tr bc n
  regions : Regions σ m S ((frameAt m 536, 224) :: traceBlocks m.dmem (frameAt m 536))
  lend : LendOff σ S T pool wp cell sc msg (traceBlocks m.dmem (frameAt m 536)) m
  late : LateIn S σ (traceBlocks m.dmem (frameAt m 536)) iv pi p len w m
  msgNe : proveCommitLoc.msg m ≠ 0

/-- **The end of `ood_sample`** (3748), as `commit_chain` gives it, for the program's IV `iv` and the public input `pi`:
`m2` is the state at 2656, whose frame has the sizes that the transcript announces, and `m3` the state at 3267, where
the commitment starts. -/
def AtOod (rt : Runtime) (S T : Nat) (pool wp cell : BitVec 64) (sc : Scratches) (iv pi : Digest256)
    (m' : MachineData) : Prop :=
  ∃ lines msg m2 σ3 m3 pv,
    let sc := { sc with lines := lines }
    let sponge := announced (ProverAsm.Statement.Transcript.seeded iv pi) (sizesOf m2)
    let proof := announcedBytes (sizesOf m2)
    CommitPre rt S σ3 T pool wp cell sc proveCommitLoc msg m3 ∧
    OodEntry S σ3 T pool wp cell sc msg sponge proof pv 8 m3 ∧ ∃ σ' lines' buf cap m4,
      OodPre rt S σ' T pool wp cell { sc with lines := lines' } proveOodLoc
        (ProverAsm.Statement.TranscriptTier.rootObserved sponge (commitRoot m3 msg))
        (proof ++ LeanVM.Protocol.KeccakHash.digestBytes (commitRoot m3 msg)) buf cap msg m4 ∧
      OodPost rt S σ' T pool wp cell { sc with lines := lines' } proveOodLoc
        (ProverAsm.Statement.TranscriptTier.rootObserved sponge (commitRoot m3 msg))
        (proof ++ LeanVM.Protocol.KeccakHash.digestBytes (commitRoot m3 msg)) buf cap msg m4 m'

omit [Kraken.Labels] in
/-- A slot of the frame is in the frame. -/
theorem inFrag_slot {o n i : Nat} (h : o + n ≤ 2888) (hi : i < n) :
    Fragment.InFrag m 2888 (frameAt m o + BitVec.ofNat 64 i) := by
  have h1 := ProverAsm.Runtime.inRange_add (a := Fragment.fragBase m) (show o + i + 8 < 2888 + 8 by omega)
  rw [Fragment.fragBase_add m (by omega), Nat.add_sub_cancel] at h1
  show InRange _ _ (rspOf m + BitVec.ofNat 64 o + BitVec.ofNat 64 i)
  rw [ProverAsm.Runtime.add_ofNat_add]
  exact h1

/-- **`HeldTo` at the build's end.** -/
theorem HeldTo.buildEnd {σ0 : RtState} {off n unit : Nat} {R : BitVec 64 → Prop} {buf : BitVec 64} {cap : Nat}
    {m0 m1 : MachineData} {a : BuildArgs} {lines' : Nat → BitVec 64 × Nat}
    (h : CallImage proveImage σ0 tb off n unit R buf cap m) (hR : HeldTo m S σ T sc m0)
    (hP : PoolReady σ T pool wp cell sc m0.dmem) (ht : ∀ b ∈ a.taken, b ∈ σ.live)
    (hB : BuildEnd rt S σ σ' T pool wp cell tb sc lines' a m0 m1) : HeldTo m S σ' T { sc with lines := lines' } m1 := by
  obtain ⟨chunk, -, hr, -, -, -, hrt, -, -, -, hs, -⟩ := hB
  refine hR.build h hP ht (W := fun q ↦ InRange (tb + addrOf inTaskDtpoffLabel) 1 q ∨
    InRegions (proveBuildLoc.frame m0) q ∨ InRange (addrOf gPowTablesLabel) 56 q) (fun q hq hx ↦ ?_) hrt
    (hs.mono fun q hx ↦ ?_) hr
  · obtain ⟨r, hr, hin⟩ := id hq
    rcases hx with hx | ⟨s, hs, hx⟩ | hx
    · exact h.held.cellsOff r (List.mem_append_left _ hr) _
        (List.mem_map.mpr ⟨(inTaskDtpoffLabel, 1), (by decide +kernel), rfl⟩) q hin hx
    · obtain ⟨i, hi, rfl⟩ := range_offset hx
      refine (hR.stack _ hq).2 ?_
      simp only [proveBuildLoc, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl
      · exact inFrag_slot (o := 0) (n := 472) (by decide) hi
      · exact inFrag_slot (o := 480) (n := 2408) (by decide) hi
    · exact h.link.off r hr (addrOf gPowTablesLabel, 56)
        (List.mem_map.mpr ⟨(gPowTablesLabel, 56), (by decide +kernel), rfl⟩) q hin hx
  · rcases hx with hx | hx | hx | hx | hx
    · exact .inl hx
    · exact .inr (.inr (.inl hx))
    · exact .inr (.inr (.inr (.inl hx)))
    · exact .inr (.inl hx)
    · exact .inr (.inr (.inr (.inr hx)))

end

section
variable [Host] {rt : Runtime} {S T k : Nat} {pool wp cell tb : BitVec 64} {sc : Scratches}

/-- **`layout::build`'s contract** as this file takes it: `BuildSpec`'s conclusion for one pool. `BuildPre` asks
`PoolReady`, so it is the warm pool's. A build that also sets a cold pool up can replace it. `HoleKept` is asked beside
`BuildPost`, which does not have it. -/
def BuildStage (rt : Runtime) (S T k : Nat) (pool wp cell tb : BitVec 64) (sc : Scratches) : Prop :=
  ∀ σ a, FragmentOrStop (Host.addrOf (k + 118)) (Host.addrOf (k + 2656))
    (BuildPre rt S σ T pool wp cell tb sc proveBuildLoc a)
    (fun m m' ↦ BuildPost rt S σ T pool wp cell tb sc proveBuildLoc a m m' ∧ HoleKept m m')

/-- **The two links between the stages that are premises**, for the entry `mx` of `prove_execution` with the runtime at
`σ` and Prove's entry `m`. `Known` is what the caller knows of the build's arguments besides `BuildPre`: that they are
the execution's, so that the model's `build` has a result.

- `build`: the state at 118 is one that the build starts from, at some arguments;
- `commit`: the state at 2656 is one that `commit_chain` starts from, `iv` the program's IV and `pi` the public
  input. -/
structure FrontLinks (rt : Runtime) (m : MachineData) (S T : Nat) (pool wp cell tb : BitVec 64) (sc : Scratches)
    (σ : RtState) (mx : MachineData) (iv pi : Digest256) (Known : BuildArgs → Prop) : Prop where
  build : ∀ d σ1 m1, At118 rt m S σ T pool wp cell tb sc mx d σ1 m1 →
    ∃ a, Known a ∧ BuildPre rt S σ1 T pool wp cell tb sc proveBuildLoc a m1
  commit : ∀ d σ1 m1 a σ2 lines' m2, At118 rt m S σ T pool wp cell tb sc mx d σ1 m1 → Known a →
    BuildPre rt S σ1 T pool wp cell tb sc proveBuildLoc a m1 → BuildEnd rt S σ1 σ2 T pool wp cell tb sc lines' a m1 m2 →
    HeldTo m S σ2 T { sc with lines := lines' } m2 → HoleUnmapped m2.dmem →
    ∃ msg p len w, At2656 rt S σ2 T pool wp cell { sc with lines := lines' } msg iv pi p len w m2

/-! ## The front: the entry to 118 -/

variable {b : ProverX64V3Clmul.Shim.Ctx} {off : Nat} {R : BitVec 64 → Prop}

/-- **`HeldTo` before the first dispatch**, from the warm set held at `prove_execution`'s entry `mx` and here. -/
theorem WarmStart.heldTo (W : WarmStart b R tb off T pool wp cell sc) {σx σ1 : RtState} {mx m1 : MachineData} {Sx : Nat}
    (hx : HeldAt (WarmStart.set b tb T pool wp sc) Sx σx mx)
    (h : ProverAsm.Runtime.Held (WarmStart.set b tb T pool wp sc) σ1 m1.dmem)
    (hs : ∀ q, scratch m1 S q ∨ Fragment.InFrag m1 2888 q → scratchRet mx Sx q) : HeldTo b.m0 S σ1 T sc m1 :=
  .of_at hx h rfl (fun _ hq ↦ ⟨.inr (.inl (.inl hq)), hole_isSome W.hole (fixedByte_isSome W.image hq)⟩)
    (fun b hb _ hq ↦ (warmFlat_off W.image W.poolReady (.inl hq)).2.2 b (mem_warm.mp hb).1) hs W.cells

/-- **`WarmAt`** before the first dispatch. -/
theorem WarmStart.at (W : WarmStart b R tb off T pool wp cell sc) (hT : GPowTablesAt b.σ₀ b.m0.dmem)
    (hla : LiveApart b.σ₀ b.m0.dmem) {σ1 : RtState} {m1 : MachineData}
    (h : ProverAsm.Runtime.Held (WarmStart.set b tb T pool wp sc) σ1 m1.dmem) (hla1 : LiveApart σ1 m1.dmem)
    (hR : HeldTo b.m0 S σ1 T sc m1) : WarmAt b.m0 S σ1 T pool wp cell tb sc m1 where
  ready := poolReady_held hla W.poolReady (warmHold_held W.image hla W.poolReady W.hole) h hla1
  tables := gPowTables_held hT W.image W.poolReady rfl hla h
  inTask := W.inTask.of_agree fun _ hi ↦ h.same _ (.inr (.inl (.inr (.inr (.inl (ProverAsm.Runtime.inRange_add hi))))))
  hole q hq := by
    rw [h.same q (.inl hq)]
    exact h.hole q (.inl hq) hq
  image := hR

variable {Trace Block : Type} {PR : ProverAsm.Model.End.ProgramRepr}
  {C : ProverAsm.Model.Orch.Callees (ProverAsm.Model.End.EntryTypes Trace Block)} {XR : ExecRepr Trace Block}
  {x : ProverAsm.Statement.Input} {program : ProverAsm.Model.Shim.Program} {bl ebl kbl : List HeapBlock}
  {e : ProverAsm.Model.Orch.Execution (ProverAsm.Model.End.EntryTypes Trace Block)} {ks : ProverAsm.Model.Orch.Blocks}
  {ρ : Nat} {σ : RtState} {mx : MachineData}

/-- **The set is held at 69**, for a call of the code after it with its own stack. -/
theorem heldAt_69 {H : HoldSet} {Sc : Nat} {a : ProverX64V3Clmul.Shim.ProveExec.RunMem} {B : BitVec 64 → Nat}
    (h : ProverX64V3Clmul.Shim.ProveExec.HeadPre rt Sc σ a B mx) (hH : HeldAt H (Sc + hF.P + 8) σ mx) {d : MachineData}
    (hA : At69 mx d) : HeldAt H (Sc + 8) σ d := by
  refine hH.inner (hH.toHeld.frame hA.same fun q hq hx ↦ hH.stack q hq
    (ProverX64V3Clmul.Shim.ProveExec.scratch_ret (ProverX64V3Clmul.Shim.ProveExec.frame_in h.run hx))) fun q hq ↦ ?_
  refine hA.stack h rfl (Nat.le_refl _) ?_
  have hn := ProverX64V3Clmul.Shim.ProveExec.rsp_num h.run hA.rsp
  have hT := h.run.T
  have htop := h.run.top
  have hP : hF.P = 2936 := rfl
  have e1 := Fragment.sub_toNat (x := rspOf d) (n := Sc + 8) (by omega)
  have e2 := Fragment.sub_toNat (x := rspOf d) (n := 8) (by omega)
  unfold scratchRet at hq
  unfold scratch
  rw [NativeRustcX64.Sym.inRange_iff (by omega)] at hq ⊢
  rw [NativeRustcX64.Sym.inRange_iff (by omega)]
  omega

/-- **The error exits before the build**: the return of a run with unconstrained reads; or directive 112, on the path
that returns `WitnessOutOfRange`, with `H` held. -/
def FrontErr (H : HoldSet) (C : ProverAsm.Model.Orch.Callees (ProverAsm.Model.End.EntryTypes Trace Block))
    (rt : Runtime) (S k : Nat) (σ : RtState) (x : ProverAsm.Statement.Input) (program : ProverAsm.Model.Shim.Program)
    (e : ProverAsm.Model.Orch.Execution (ProverAsm.Model.End.EntryTypes Trace Block)) (ks : ProverAsm.Model.Orch.Blocks)
    (ebl kbl : List HeapBlock) (ρ : Nat) (mx : MachineData) (st : MachineState) : Prop :=
  (e.unconstrainedReads ≠ [] ∧ st.pc = retOf mx ∧ rspOf st.data = rspOf mx + 8#64 ∧ HoleKept mx st.data ∧
    ProveExecutionFreedPost C rt (S + hF.P + 8) σ x program e ks ebl kbl ρ mx st.data) ∨
  (st.pc = Host.addrOf (k + 112) ∧ ∃ d, At69 mx d ∧ LayoutOfFragHeldErr H rt (S + 8) σ d st.data)

/-- **From the entry of `prove_execution` to directive 118**, with the warm set held at the entry. `hL` is what
`LayoutPre` asks of the caller beside the function's precondition. -/
theorem front_run (W : WarmStart b R tb off T pool wp cell sc) (hT : GPowTablesAt b.σ₀ b.m0.dmem)
    (hla : LiveApart b.σ₀ b.m0.dmem) (hp : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k) {k2 Sf Sl : Nat}
    (hp2 : Placed ProverX64V3Clmul.Shim.Drop.Trace.code1.code k2) (hdk : NativeRustcX64.DfKept)
    (hSf : Sf + 48 ≤ S) (hfree : FreeSpec rt Sf) (hX : HeadRepr XR) (hSl : Sl ≤ S)
    (hlo : LayoutOfSpec (rt.hold (WarmStart.set b tb T pool wp sc)) Sl)
    (h : ProveExecutionHeldPre (WarmStart.set b tb T pool wp sc) PR XR rt (S + hF.P + 8) σ x program bl e ks ebl kbl ρ
      mx)
    (hL : LayoutPre (S + hF.P + 8) σ mx) :
    Eventually (step1 Host.exe) (fun st ↦
      (st.pc = Host.addrOf (k + 118) ∧ ∃ d σ1, At118 rt b.m0 (S + 8) σ T pool wp cell tb sc mx d σ1 st.data) ∨
      FrontErr (WarmStart.set b tb T pool wp sc) C rt S k σ x program e ks ebl kbl ρ mx st ∨ AtStop st)
      ⟨mx, Host.addrOf k⟩ := by
  obtain ⟨hpre, hH, hO, -⟩ := h
  obtain ⟨a, B, hh, -, -⟩ := headPre_of hX hpre
  refine Eventually.bind (prove_head hp hp2 hdk hSf hfree C hX hpre) fun st hs ↦ ?_
  obtain ⟨d, pc⟩ := st
  rcases hs with ⟨-, hpc, hA⟩ | hs
  swap
  · exact .done _ (.inr (.inl (.inl hs)))
  obtain rfl : pc = _ := hpc
  dsimp only at hA
  have hstk : ∀ {q}, Fragment.InFrag d 2888 q → ¬ (WarmStart.set b tb T pool wp sc).F q := fun hq hf ↦
    hH.stack _ hf (hA.stack hh rfl (Nat.zero_le _) (.inr hq))
  have hex : execAt d = reg mx .rdx := by
    show BitVec.ofNat 64 (wordOf d.dmem (rspOf d + BitVec.ofNat 64 192) 8) = _
    rw [hA.exec, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hsi : reg d .rsi = reg mx .rsi := hA.args .rsi (by simp)
  refine (layoutOfFrag_held hp (by omega) hlo (hA.layoutPre hh hL) (heldAt_69 hh hH hA)
    (fun i hi ↦ hstk (inRange_offset hi)) fun r hr i hi hf ↦ ?_).mono fun st hs ↦ ?_
  · have hr' : r = (frameAt d 2432, 208) ∨ r = (frameAt d 480, 48) ∨ r = (reg d .r14, 16) ∨
        r = (Statement.Commit.off (reg d .rsi) 16, 8) ∨ r = (Statement.Commit.off (execAt d) 24, 224) := by
      simpa [proveLayoutOfLoc, execReads] using hr
    rcases hr' with rfl | rfl | rfl | rfl | rfl
    · exact hstk (inFrag_slot (o := 2432) (n := 208) (by decide) hi) hf
    · exact hstk (inFrag_slot (o := 480) (n := 48) (by decide) hi) hf
    · dsimp only at hi hf
      rw [hA.r14] at hf
      exact hO.range (b := (reg mx .rdi, 296)) (by simp) _ hf (inRange_offset (by omega))
    · dsimp only at hi hf
      rw [hsi, Statement.Commit.off, Statement.Commit.off, ProverAsm.Runtime.add_ofNat_add] at hf
      exact hO.range (b := (reg mx .rsi, 216)) (by simp) _ hf (inRange_offset (by omega))
    · dsimp only at hi hf
      rw [hex, Statement.Commit.off, Statement.Commit.off, ProverAsm.Runtime.add_ofNat_add] at hf
      exact hO.range (b := (reg mx .rdx, 296)) (by simp) _ hf (inRange_offset (by omega))
  · rcases hs with ⟨hpc, σ1, hok, hH1⟩ | ⟨hpc, he⟩ | hs
    · obtain ⟨bs, hrt, hr⟩ := id hok
      exact .inl ⟨hpc, d, σ1, hA, hok, W.at hT hla hH1 hrt.2.1.2.1
        (W.heldTo hH hH1 fun q hq ↦ hA.stack hh hrt.1 (Nat.le_refl _) hq)⟩
    · exact .inr (.inl (.inr ⟨hpc, d, hA, he⟩))
    · exact .inr (.inr hs)

/-! ## The whole -/

theorem _root_.ProverAsm.Contract.Layout.BuildPost.toEnd {a : BuildArgs} {m1 m2 : MachineData}
    (h : BuildPost rt S σ T pool wp cell tb sc proveBuildLoc a m1 m2) :
    ∃ σ' lines', BuildEnd rt S σ σ' T pool wp cell tb sc lines' a m1 m2 := by
  obtain ⟨σ', chunk, h1, h2, h3, h4, h5, ⟨lines', h6⟩, h7⟩ := h
  exact ⟨σ', lines', chunk, h1, h2, h3, h4, h5, h6, h7⟩

/-- **`prove_execution` from its entry to the build's end (2656), for a warm call**: the machine reaches 2656 with
`At2656`, for some runtime, lines and arguments of the frame, and the image's bytes as at Prove's entry; or an error
exit before the build (`FrontErr`); or a stop entry.

Premises that no theorem of the package gives: `W` and `hT` (the state that an earlier call and the loader left), `hX`
(the representation of a run), `hL` (`LayoutPre`), `hbuild` (the build's contract) and `links`. -/
theorem prove_execution_to_build (W : WarmStart b R tb off T pool wp cell sc)
    (hT : GPowTablesAt b.σ₀ b.m0.dmem) (hla : LiveApart b.σ₀ b.m0.dmem)
    (hp : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k) {k2 Sf Sl : Nat}
    (hp2 : Placed ProverX64V3Clmul.Shim.Drop.Trace.code1.code k2) (hdk : NativeRustcX64.DfKept)
    (hSf : Sf + 48 ≤ S) (hfree : FreeSpec rt Sf) (hSl : Sl ≤ S)
    (hlo : LayoutOfSpec (rt.hold (WarmStart.set b tb T pool wp sc)) Sl) (hX : HeadRepr XR)
    (hbuild : BuildStage rt (S + 8) T k pool wp cell tb sc) {iv pi : Digest256} {Known : BuildArgs → Prop}
    (links : FrontLinks rt b.m0 (S + 8) T pool wp cell tb sc σ mx iv pi Known)
    (h : ProveExecutionHeldPre (WarmStart.set b tb T pool wp sc) PR XR rt (S + hF.P + 8) σ x program bl e ks ebl kbl ρ
      mx)
    (hL : LayoutPre (S + hF.P + 8) σ mx) :
    Eventually (step1 Host.exe) (fun st ↦
      (st.pc = Host.addrOf (k + 2656) ∧ ∃ σ2 lines msg p len w,
        At2656 rt (S + 8) σ2 T pool wp cell { sc with lines := lines } msg iv pi p len w st.data ∧
        HeldTo b.m0 (S + 8) σ2 T { sc with lines := lines } st.data) ∨
      FrontErr (WarmStart.set b tb T pool wp sc) C rt S k σ x program e ks ebl kbl ρ mx st ∨ AtStop st)
      ⟨mx, Host.addrOf k⟩ := by
  refine Eventually.bind (front_run (C := C) W hT hla hp hp2 hdk hSf hfree hX hSl hlo h hL) fun st hs ↦ ?_
  rcases hs with ⟨hpc, d, σ1, h1⟩ | hs
  swap
  · exact .done _ (.inr hs)
  obtain ⟨m1, pc⟩ := st
  obtain rfl : pc = _ := hpc
  dsimp only at h1
  obtain ⟨a, hk, hB⟩ := links.build d σ1 m1 h1
  refine (hbuild σ1 a m1 hB).mono fun st hs ↦ ?_
  rcases hs with ⟨hpc, hq, hh⟩ | hs
  swap
  · exact .inr (.inr hs)
  obtain ⟨σ2, lines', hE⟩ := hq.toEnd
  have hlive : ∀ b ∈ a.taken, b ∈ σ1.live := fun b hb ↦
    hB.2.2.2.2.2.2.2.2.2.2.2.2.1 b (List.mem_append_left _ hb)
  have hR := h1.warm.image.buildEnd W.image h1.warm.ready hlive hE
  obtain ⟨msg, p, len, w, hA⟩ := links.commit d σ1 m1 a σ2 lines' st.data h1 hk hB hE hR
    fun q hx ↦ hh q hx (h1.warm.hole q hx)
  exact .inl ⟨hpc, σ2, lines', msg, p, len, w, hA, hR⟩

/-- **`prove_execution` from its entry to the end of `ood_sample` (3748), for a warm call.** The premises are those of
`prove_execution_to_build`, the runtime's contracts, and `bcmp`'s with the direction flag. -/
theorem prove_execution_to_ood (hP : CodePlaced commitCode) (W : WarmStart b R tb off T pool wp cell sc)
    (hT : GPowTablesAt b.σ₀ b.m0.dmem) (hla : LiveApart b.σ₀ b.m0.dmem)
    (hp : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k) {k2 Sf Sl S0 Sw : Nat}
    (hp2 : Placed ProverX64V3Clmul.Shim.Drop.Trace.code1.code k2) (hdk : NativeRustcX64.DfKept)
    (hSf : Sf + 48 ≤ S) (hfree : FreeSpec rt Sf) (hSl : Sl ≤ S)
    (hlo : LayoutOfSpec (rt.hold (WarmStart.set b tb T pool wp sc)) Sl) (hX : HeadRepr XR)
    (hbuild : BuildStage rt (S + 8) T k pool wp cell tb sc) {iv pi : Digest256} {Known : BuildArgs → Prop}
    (links : FrontLinks rt b.m0 (S + 8) T pool wp cell tb sc σ mx iv pi Known)
    (hR : RuntimeContracts rt S0 Sw tb cell off) (hSw : jobStack S0 ≤ Sw) (hS : commitStack S0 ≤ S + 8)
    (hbc : ProverAsm.Runtime.BcmpSpecDf S0)
    (h : ProveExecutionHeldPre (WarmStart.set b tb T pool wp sc) PR XR rt (S + hF.P + 8) σ x program bl e ks ebl kbl ρ
      mx)
    (hL : LayoutPre (S + hF.P + 8) σ mx) :
    Eventually (step1 Host.exe) (fun st ↦
      (st.pc = Host.addrOf (k + 3748) ∧ AtOod rt (S + 8) T pool wp cell sc iv pi st.data) ∨
      FrontErr (WarmStart.set b tb T pool wp sc) C rt S k σ x program e ks ebl kbl ρ mx st ∨ AtStop st)
      ⟨mx, Host.addrOf k⟩ := by
  refine Eventually.bind (prove_execution_to_build (C := C) W hT hla hp hp2 hdk hSf hfree hSl hlo hX hbuild links h hL)
    fun st hs ↦ ?_
  rcases hs with ⟨hpc, σ2, lines, msg, p, len, w, hA, hH⟩ | hs
  swap
  · exact .done _ (.inr hs)
  obtain ⟨m2, pc⟩ := st
  obtain rfl : pc = _ := hpc
  dsimp only at hA hH
  have hdrop : DropTraceSpec rt (Sf + 48) :=
    ProverX64V3Clmul.Shim.Drop.Trace.dropTrace_spec hp2 hdk hfree (Nat.le_refl _)
  have hcell : cell = tb + addrOf workerIdDtpoffLabel := by
    rw [← W.tbs]
    exact W.poolReady.1.2.2.2.2.1
  refine (commit_chain (sc := { sc with lines := lines }) hP hp hR hbc hdrop hSw hS (by omega) W.tbs W.offEq hA.commit
    hA.start hA.trace hA.regions hA.lend hA.late (imageSource_of_held W.image hH W.tbs W.offEq hcell) hA.msgNe).mono
    fun st hs ↦ ?_
  rcases hs with ⟨hpc, σ3, m3, pv, -, -, -, hc, ho, hq⟩ | hs
  · exact .inl ⟨hpc, lines, msg, m2, σ3, m3, pv, hc, ho, hq⟩
  · exact .inr (.inr hs)

end

end

#guard_axioms HeldTo.buildEnd
#guard_axioms front_run
#guard_axioms prove_execution_to_build
#guard_axioms prove_execution_to_ood

end ProverAsm.Contract.Prove.EntryImage

-- rebuild
