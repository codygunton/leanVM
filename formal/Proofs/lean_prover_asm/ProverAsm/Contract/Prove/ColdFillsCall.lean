module

public import ProverAsm.Contract.Prove.ColdEnv
import ProverAsm.Heavy

/-!
# The table fills with the pool's setup named, for the prover's build (x86-64)

**`coldCx_fills_call`**: beside `coldCx_fills_ends` (`Cx.Fills`), the fills' contract that names the call and the return of the setup of `POOL`, if a fill makes one (`ColdFillsSpecBy`). `Cx.Fills` stays as it is: a theorem that needs the named form takes it as a premise of its own.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Contract.Layout
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Build.X64
open ProverAsm.Layout.X64.Build ProverAsm.Layout.X64.Build.Back ProverAsm.Layout.X64.Build.T
    ProverAsm.Layout.X64.Build.S3
open ProverAsm.Layout.X64.Tables ProverAsm.Layout.TableFill
open ProverX64V3Clmul.Runtime
open LeanVM.Prover LeanVM.Semantics LeanVM.Extraction LeanVM

public section

variable [Host] {rt : Runtime} {S Sr Sd S2 Sm Si : Nat} {σ : RtState} {tb : BitVec 64} {off n : Nat} {prog
    : LeanIsaProgram}
  {κ : Nat} {img : MemoryImage κ} {steps : Array Step} {a : BuildArgs} {pool wp : BitVec 64} {line : BitVec 64 × Nat}
      {m : MachineData}
  {cd kt kj ka kr kf kb kl kn kR kL kc km : Nat}

/-- **The contract of the table fills with no pool, with the setup's call named**, for the prover's build. The setup of `POOL` ends in `Ep` only (`hE`). -/
theorem coldCx_fills_call {Ep : MachineState → Prop} (hE : ∀ d, ProverX64V3Clmul.DispKit.PoolInitIn Ep (ProverX64V3Clmul.Runtime.holeRt rt d) Si tb off) (C : ColdLibs rt S Sr Sd S2 Sm Si tb off) (hfc : S4.FillsCode) :
    ColdFillsSpecBy (coldCxOf Ep rt S Si off n cd σ tb pool wp line prog img steps a m).rt (S - 8) Si (tb + addrOf workerIdDtpoffLabel) tb off (Disp.PlAt tb off) (coldCxOf Ep rt S Si off n cd σ tb pool wp line prog img steps a m).Stp := by
  have h1 := C.fillB
  have h2 := C.fillS
  have h3 := C.fillD
  have h4 := C.fillL
  have h5 := C.fillI
  have e2 : drainFrame = 128 := rfl
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := fill_claims (B := (holeRt rt m.dmem).budget) (Sd := Sd) h1 h2
  obtain ⟨⟨_, pS⟩, ⟨_, pD⟩, ⟨_, pJ⟩, ⟨_, pK⟩, ⟨_, pA⟩, ⟨_, tS⟩, ⟨_, tD⟩, ⟨_, tJ⟩, ⟨_, tA⟩, ⟨_, tK⟩, ⟨_, pP⟩, ⟨_, pC⟩, ⟨_, pI⟩, ⟨_, pF⟩, -, -⟩ := hfc
  have hK := keccak_claim (rt := holeRt rt m.dmem) (Sd := Sd) tK pC pP b5 b6 b7
  exact cold_fills_spec_call pS pD pJ pK pA tS tD tJ tA pC pI pF (Sr := Sr) (Sd := Sd) (by omega) (by omega) b1 b2 b3 b4 C.memcpy (tls_get_addr_hole C.tls) C.plt C.mem (drainSpec_hole C.drain) hK
    (by show 72464 + Si ≤ S - 8; omega) C.si8 (poolUp_ends hE m.dmem _) fun _ _ _ _ _ _ h ↦ h.scratch

end

end ProverAsm.Contract.Prove.EntryImage

#guard_axioms ProverAsm.Contract.Prove.EntryImage.coldCx_fills_call
