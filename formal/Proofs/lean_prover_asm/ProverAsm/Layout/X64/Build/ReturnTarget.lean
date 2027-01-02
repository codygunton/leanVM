import ProverAsm.Layout.X64.Build.FirstPowersTarget
import ProverAsm.Layout.X64.Build.S4.FillCallTarget
import ProverAsm.Contract.Prove.WarmBuild
import ProverAsm.Contract.Prove.RunRows
import ProverAsm.Contract.Prove.RunLibs
import ProverAsm.Contract.Prove.RunCode
import ProverAsm.Heavy

/-!
# C7.08: the build's return, with a witness that exists

`WitnessBuildReturn`: from the build's start (directive 118 of `prove_execution`) the run comes to 2656 with the model's `build` a witness `w` of the run
at the layout (for the chunk size of the return itself) and the `Witness` in memory holding it, or it stops at a failed allocation (`FailStop`).
`WitnessBuildReturn_holds` proves it from `WarmStart.build` (the run), `RunRows.build` (the witness exists) and the library's contracts (`BuildCalls`).

The start is `WarmStart`, which has `BuildPre` and the facts that tie the arguments `a` to an execution of a program (`RunRows`, `layout`, `admitted`):
`BuildPre` alone says nothing of the model's `build`, which is none where the Rust's `assert!`s fail and where a slot is left unwritten (`build_none_mu`,
`build_none_blocks`). `FillStack` with `Sf + 8 ≤ S` is the stack for the tables' fills (`S4.fills_run_of`).
-/

namespace Deployment.C7.Target

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Contract.Layout ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Layout.X64.Build ProverAsm.Contract.Prove
open LeanVM.Prover LeanVM.Semantics LeanVM.Extraction LeanVM
local notation "code" => ProverX64V3Clmul.Prove.CpuProveExecution.code

/-- C7.08, `cpu/layout.rs::build` until 2656, for a ready pool. With the start's facts `WarmStart` (it has `BuildPre` and the tie of the arguments to the execution `prog`, `img`, `steps`),
the library's contracts and the stacks (`BuildCalls`, `BuildStack`, `FillStack`), the run comes to 2656 in a state where the model's `build` of the run
at the layout (`a.run`, `a.stackLayout`, with the tables' columns `a.fill`) is a witness `w` for the chunk size of the return, and the `Witness` holds `w`
(`BuildPost`, the dispatches `DispatchRt`, `WitnessAt`); or to a failed allocation (`FailStop`). `StopFacts` refutes the panics. -/
def WitnessBuildReturn [Host] (rt : Runtime) (S Sw Sf : Nat) (pool wp cell tb : BitVec 64) : Prop :=
  ∀ k, Placed code k → ∀ σ T sc a, BuildCalls rt Sw tb cell sc.off → BuildStack rt S → Sf + 8 ≤ S → FillStack rt Sf Sw →
    StopFacts a → a.LanesHeld → ∀ (prog : LeanIsaProgram) {κ : Nat} (img : MemoryImage κ) (steps : Array Step) m,
    WarmStart rt S σ tb sc.off prog img steps a T pool wp sc m →
    Eventually (step1 Host.exe)
      (fun st ↦ (st.pc = Host.addrOf (k + 2656) ∧
        ∃ σ' chunk w, 0 < chunk ∧ ProverAsm.Model.Witness.Columns.build chunk a.fill a.run a.stackLayout = some w ∧
          BuildPost rt S σ T pool wp cell tb sc proveBuildLoc a m st.data ∧
          (∃ lines, DispatchRt rt σ σ' pool wp cell T sc a.taken lines m st.data) ∧
          ProverAsm.Statement.WitnessAt (fun _ ↦ True) st.data.dmem (proveBuildLoc.witness m) w.q.toList
            (w.words.toList.map (·.toList)) (w.inputs.toList.map (·.toList))
            (fun d p ↦ ProverAsm.Contract.Bus.Callees.LayoutAt d p a.layout) a.mem.len.log2 (ProverAsm.Model.Witness.Columns.nStepsLog a.trace.keccak.size)
            LeanVM.Protocol.Verifier.keccakDepth a.trace.keccak.size) ∨ FailStop st)
      ⟨m, Host.addrOf (k + 118)⟩

theorem WitnessBuildReturn_holds [Host] (rt : Runtime) (S Sw Sf : Nat) (pool wp cell tb : BitVec 64) :
    WitnessBuildReturn rt S Sw Sf pool wp cell tb := by
  intro k hp σ T sc a B BS hSf FS hf hL prog κ img steps m F
  obtain rfl : cell = tb + addrOf workerIdDtpoffLabel := B.contracts.1.2.1
  have K := ProverAsm.Contract.Prove.PlacedCode.runCode B.code.list B.code.more hp
  obtain ⟨kt, kj, kR, kL, kn, kc, km, kr, kf, kb, kl, hcode, hcs⟩ := K.build
  obtain ⟨ka, hpA⟩ := K.alloc
  have hl := loneLib_of_contracts B.contracts.1 B.df.bcmp
  have hm := MemSpecs.of_contracts B.contracts.1 B.df.bcmp
  obtain ⟨hSr, Sd, hSdw, hSd, -, -, -, -, hfB, hfS⟩ := FS
  have e1 : ProverAsm.Statement.Keccak.linearStack = 40984 := rfl
  have e2 : drainFrame = 128 := rfl
  have h1 := fillRoom1 hfB
  have h2 := fillRoom2 hfS
  have hs := BS.lanes
  obtain ⟨hmain, hpT, hpJ, hpR, hpL, -, hpC, hpM⟩ := hcode
  have hb := B.worker
  have hpad : max rt.budget ProverAsm.Statement.Keccak.linearStack + 1408 ≤ S := by omega
  have hbud : rt.budget ≤ max rt.budget 39656 := Nat.le_max_left _ _
  have hS2 : max rt.budget 39656 + 2728 ≤ Sd := by omega
  have hSm : rt.budget + 488 ≤ S := by omega
  have hlin : ProverAsm.Statement.Keccak.linearStack ≤ max rt.budget 39656 + 1328 := by
    have := Nat.le_max_right rt.budget 39656
    rw [e1]
    omega
  have hfd : 72464 + Sd + drainFrame + 8 ≤ S := by omega
  have hfl : rt.budget + 72464 + 8 ≤ S := by omega
  have hdr := B.drain Sd (by omega) hSdw
  have hlo : LoneLib rt (sc.tbs 0) := by rw [F.tbs]; exact B.lone
  refine (F.build (Sr := rt.budget) (Sd := Sd) (S2 := max rt.budget 39656) (Sm := rt.budget) hL hf.span hmain hpT hpJ hpA hcs hpR hpL hpC hpM K.fills
    hpad hl.malloc hl.calloc hl.realloc hl.memalign hl.free hm.fill hl.tls hl.plt hdr hbud hS2 hSm hlin hlo hm.copy hm.copy hm h1 h2 hfd hfl).bind fun cut hcut ↦ ?_
  rcases hcut with hcut | ⟨-, -, hcut⟩
  · exact .done _ (.inr hcut)
  refine hcut.bind fun st hst ↦ ?_
  rcases hst with hst | ⟨-, -, hst⟩
  · exact .done _ (.inr hst)
  refine hst.bind fun mid hmid ↦ ?_
  rcases hmid with hmid | ⟨-, -, hmid⟩
  · exact .done _ (.inr hmid)
  refine hmid.mono fun e ⟨hpc, hpost, _⟩ ↦ .inl ⟨hpc, ?_⟩
  have hq := hpost.1.toPost
  obtain ⟨σ', chunk, hc, _, _, _, _, ⟨lines, hd, _⟩, _, _, _, _, _, _, _, _, _, _, hW⟩ := id hq
  obtain ⟨L, w, -, -, hw, -⟩ := F.rows.build F.layout hc
  exact ⟨σ', chunk, w, hc, hw, ⟨hq, hpost.2⟩, ⟨lines, hd⟩, hW w hw⟩

#guard_axioms WitnessBuildReturn_holds

end Deployment.C7.Target
