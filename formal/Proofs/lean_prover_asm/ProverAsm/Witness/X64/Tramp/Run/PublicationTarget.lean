import ProverAsm.Witness.X64.BlockLanes.Spec
import ProverAsm.Witness.X64.Tramp.Run.Visit
import ProverAsm.Runtime.X64.BuildStage
import ProverAsm.Heavy

/-!
# C9.03: the blocks are written before they are published
-/

namespace Deployment.C9.Target

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime

private abbrev Writer := ProverAsm.Witness.X64.Tramp.Run.Ctx

/-- The writer's claim is at its call of `linear`, with the state and `u` of its frame as the arguments. -/
private def WriterLinearCall [Host] (k kLin : Nat) (st : MachineState) : Prop :=
  ∃ i < ProverAsm.Witness.X64.Tramp.runCode.length,
    ProverAsm.Witness.X64.Tramp.runCode[i - 5]? = some (.label ".LRunClosure1Closure0_60") ∧
    st.pc = Host.addrOf (k + i) ∧ reg st.data .rdi =
      BitVec.ofNat 64 (wordOf st.data.dmem (rspOf st.data) 8) ∧
    reg st.data .rsi = BitVec.ofNat 64 (wordOf st.data.dmem (rspOf st.data + 8#64) 8) ∧
    step1 Host.exe st (fun entered ↦ entered.pc = Host.addrOf kLin ∧
      rspOf entered.data = rspOf st.data - 8#64 ∧ retOf entered.data = Host.addrOf (k + i + 1))

/-- The fence at the end of task `g`, which blocks with inputs and padding blocks both reach. The task's number is at RSP+112. Blocks with inputs
also pass an earlier fence, before they free their scratch. -/
private def BlockFence [Host] (k g : Nat) (st : MachineState) : Prop :=
  ∃ i < ProverAsm.Witness.X64.Tramp.runCode.length,
    ProverAsm.Witness.X64.Tramp.runCode[i - 3]? = some (.label ".LRunClosure1Closure0_3") ∧
    ProverAsm.Witness.X64.Tramp.runCode[i]? = some (.instr (.regular .W64 .W64 (.fence .s))) ∧
    st.pc = Host.addrOf (k + i) ∧ WordAt st.data.dmem (rspOf st.data + 112#64) 8 g ∧
    step1 Host.exe st (fun e ↦ e.pc = Host.addrOf (k + i + 1))

/-- **C9.03: the blocks' code.** First, `block_lanes_into` returns as its contract says, with and without a slot, or is at `raw_vec::handle_error` after its `malloc`
or one of its `calloc`s answered `0` in the run from its entry (`blStage`, which does not say at which return address).
Second, a claim `x` of the `run` job, alone on its thread (`LonePre`) and by the program's own steps, as `JobOk` asks it: it returns with `RunPost`
(`Go`), and for each of its tasks it passes the task's store fence before it returns, and calls `linear` before the fence when the task has inputs
and there is a round (`depth < 24`; the prover has `depth = 12`, `keccakDepth`). The thread model joins the claims. Each run may stop where one of the claim's two `calloc`s failed (`ClaimNull (runCalls k)`), and nowhere else. -/
def BlockLanesBeforePublication [Host] (rt : Runtime) (S : Nat) : Prop :=
  (∀ k kL kLin S', Placed ProverX64V3Clmul.KeccakGkr.WitnessBlockLanesInto.code k →
    Placed ProverX64V3Clmul.KeccakGkr.Closure0Closure1.code kL → Placed ProverX64V3Clmul.Keccak.WitnessXor.code kLin →
    MallocSpec rt S' → CallocSpec rt S' → FreeSpec rt S' → MemcpySpec rt S' → S' + 1400 ≤ S →
    ProverAsm.Statement.Keccak.linearStack ≤ S' → 744 ≤ S' →
    ∀ σ depth slot m, ProverAsm.Contract.KeccakGkr.BlockLanesPre rt S σ depth slot m →
      let entry : MachineState := ⟨m, Kraken.label! ProverAsm.Contract.Layout.blockLanesIntoLabel⟩
      Eventually (step1 Host.exe) (fun e ↦ (e.pc = retOf m ∧ rspOf e.data = rspOf m + 8#64 ∧
        ProverAsm.Contract.KeccakGkr.BlockLanesPost rt S σ depth slot m e.data) ∨ ∃ r, StageStop (blStage r) entry e) entry) ∧
    (∀ k kLin tb (x : Writer) (σ0 : RtState) (cs K : List (BitVec 64 × Nat)), x.rt = rt → x.S = S →
      Placed ProverAsm.Witness.X64.Tramp.runCode k →
      Placed ProverX64V3Clmul.Keccak.WitnessXor.code kLin →
      ProverAsm.Witness.X64.Tramp.Run.Ok x →
      ProverAsm.Witness.X64.Lanes.LanesSpec x.rt x.S' →
      ProverAsm.Witness.X64.Linear.LinearSpecIn →
      LoneLib rt tb → LonePre rt S σ0 x.R x.W cs K x.m0 →
      let Failed := ClaimNull (ProverAsm.Witness.X64.Tramp.Run.runCalls k)
      ProverAsm.Witness.X64.Tramp.Run.Go x tb Failed (ProverAsm.Witness.X64.Tramp.Run.segs x x.start)
        [] ⟨x.m0, Host.addrOf k⟩ ∧
      ∀ g, x.start ≤ g → g < x.stop →
        let finish := fun fenced : MachineState ↦ Failed fenced ∨
          BlockFence k g fenced ∧
          Eventually (step1 Host.exe) (fun e ↦ Failed e ∨
            e.pc = retOf x.m0 ∧ rspOf e.data = rspOf x.m0 + 8#64 ∧
            ProverAsm.Witness.X64.Tramp.Run.RunPost x e.data) fenced
        Eventually (step1 Host.exe) finish ⟨x.m0, Host.addrOf k⟩ ∧
        (g < x.written → x.depth < 24 → Eventually (step1 Host.exe) (fun lin ↦ Failed lin ∨
          WordAt lin.data.dmem (rspOf lin.data + 112#64) 8 g ∧
          WriterLinearCall k kLin lin ∧ Eventually (step1 Host.exe) finish lin)
          ⟨x.m0, Host.addrOf k⟩))

theorem BlockLanesBeforePublication_holds [Host] {rt : Runtime} {S : Nat} : BlockLanesBeforePublication rt S := by
  refine ⟨fun k kL kLin S' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 σ depth slot m hm ↦
    (ProverAsm.Witness.X64.BlockLanes.Into.blockLanes_named h1 h2 h4 h5 h6 (ProverAsm.Witness.X64.Linear.linear_spec h3) h8 h9 h10
      (fun _ ↦ h7) σ depth m hm).mono fun _ h ↦ h.imp_right fun ⟨hf, r, ha⟩ ↦ ⟨r, ha.elim (fun ha ↦ .lib List.mem_cons_self hf ha)
        fun ha ↦ .lib (List.mem_cons_of_mem _ List.mem_cons_self) hf ha⟩, ?_⟩
  intro k kLin tb x σ0 cs K hrt hS hp hkL hx hls hlin L h0
  subst hrt hS
  refine ⟨ProverAsm.Witness.X64.Tramp.Run.run_go (fun _ h ↦ h) hp hx hls hlin, fun g h1 h2 ↦ ?_⟩
  obtain ⟨hf, hl⟩ := (ProverAsm.Witness.X64.Tramp.Run.run_visits L h0 hp hx hls hlin).2 g h1 h2
  have fence : ∀ s, ProverAsm.Witness.X64.Tramp.Run.FenceOf k g s → BlockFence k g s := fun s ⟨a, b, c⟩ ↦
    ⟨37, by decide +kernel, by decide +kernel, by decide +kernel, a, b, c⟩
  refine ⟨hf.monoR fun _ h ↦ h.imp_right fun h ↦ ⟨fence _ h.1, h.2⟩, fun h3 h4 ↦ (hl h3 h4).monoR fun s h ↦ h.imp_right ?_⟩
  rintro ⟨⟨a, b, c, d, e⟩, h⟩
  refine ⟨a, ⟨591, by decide +kernel, by decide +kernel, b, c, d, step1_mono e fun _ h ↦ ⟨h.1.trans ?_, h.2⟩⟩,
    h.monoR fun _ h ↦ h.imp_right fun h ↦ ⟨fence _ h.1, h.2⟩⟩
  exact hkL.label (j := 0) rfl

#guard_axioms BlockLanesBeforePublication_holds

end Deployment.C9.Target
