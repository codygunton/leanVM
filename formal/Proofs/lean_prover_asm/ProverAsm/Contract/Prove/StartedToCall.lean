module

public import ProverAsm.Contract.Prove.HoldStarted

/-!
# From `start`'s return in Prove to the call of `cpu::prove` (x86-64)

`prove_to_cpu_prove_blocks` gives the call of `cpu::prove` from Prove's entry. So it does not say that the call comes after `start`'s return, which `entry_started` gives from the same entry.
**`started_to_cpu_prove`**: from the state at `start`'s return (`StartReturned`, `HoldStarted.lean`) the run reaches `cpu::prove`'s call, or Prove's return (`ReturnK`). It is
`started_to_call` without the frame of the call.
-/

namespace ProverAsm.Contract.Prove

set_option linter.unusedSectionVars false

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Model.End
open ProverAsm.Statement LeanVM LeanVM.Prover ProverAsm.Model.Orch ProverX64V3Clmul.Shim
open ProverAsm.Statement.TranscriptTier (InRegions)
open ProverAsm.Statement.Build.X64 (gPowTablesLabel gPowBlocks GPowTablesAt)
open ProverX64V3Clmul.Shim.StartK (StartSpecK StartPreK StartPostK StartLeaves startWrites startBlocks keysCell)
open EntryImage

public section

variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : Input} {R : BitVec 64 → Prop} {tb : BitVec 64} {off : Nat}

/-- **From `start`'s return to `cpu::prove`'s call**, in a representation `PR'` that the return selects (`hsw`, as in `prove_to_cpu_prove_blocks`). -/
theorem started_to_cpu_prove {Trace Block : Type} {PR : ProgramRepr} {C : Callees (EntryTypes Trace Block)}
    {cell : BitVec 64} {M : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr} (he : EntryHyp b x R)
    {X : BitVec 64 → Prop} (hX : ExtraAt X tb b.σ₀ (frameSize + b.S) 1 R b.buf b.cap b.m0)
    (himg : CallImage proveImageAll b.σ₀ tb off (frameSize + b.S) 1 R b.buf b.cap b.m0) (hh : HoleUnmapped b.m0.dmem)
    (hr : ReadyCall b.σ₀ tb cell off M t b.m0.dmem) (hs : MemSafe proveImageAll b.σ₀ M)
    (hm : ∀ p, M p → (b.m0.dmem.get? p).isSome)
    (hcw : cell = tb + addrOf workerIdDtpoffLabel) (hR : ∀ p, R p → ¬ InHole p)
    (hcall : ∀ q, HeldMem b.σ₀ (sharedMem tb M t) q → ¬ CallByte (frameSize + b.S) 1 R b.buf b.cap b.m0 q)
    (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k)
    (hkeys : ∀ p, M p → ¬ InRange (keysCell tb) 24 p) (hRm : ∀ p, R p → (b.m0.dmem.get? p).isSome)
    {G : ProgramRepr → List HeapBlock → Prop}
    (hsw : ∀ σ1 m1 σ' d, StartPost PR x b.outp b.res σ1 m1 σ' d → LiveApart σ' d → ∃ PR', ProgramDropSpec PR' b.rt b.S ∧ G PR' σ'.live ∧
      ∀ σ2 m2, StartPost PR x b.outp b.res σ2 m2 σ' d → StartPost PR' x b.outp b.res σ2 m2 σ' d)
    (hstk : StackOffLive b.σ₀ (b.base - BitVec.ofNat 64 b.S) (b.S + frameSize + 8)) (hfree : FreeSpec b.rt b.S)
    {st : MachineState} (hst : StartReturned PR b tb x st) :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = Kraken.label! cpuProveLabel ∧
      ∃ PR' σ program bl, G PR' σ.live ∧ StartProgram x program ∧ CpuProvePreGot PR' b.rt b.S σ x program bl x.rho st.data ∧
        SharedCall PR' tb cell off b.σ₀ b.m0 (sharedMem tb (withTables M st.data.dmem) t) b.S σ program bl st.data ∧
        ProverAsm.Runtime.WordAt st.data.dmem (addrOf gPowTablesLabel + 48#64) 4 0 ∧ OffFrame b σ.live ∧
        AtSlots b st.data ∧ ProgramApart bl st.data ∧ ExtraKept X b.m0.dmem b.S σ st.data ∧
        EntryBlocks b (sharedMem tb M t) (sharedMem tb (withTables M st.data.dmem) t) σ st.data) ∨ ReturnK C b tb x st)
      st :=
  (started_to_call he hX himg hh hr hs hm hcw hR hcall hp hkeys hRm hsw hstk hfree hst).mono fun _ ↦ Or.imp_left fun ⟨hpc, PR', σ, program, bl, a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, _⟩ ↦ ⟨hpc, PR', σ, program, bl, a0, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩

end

#guard_axioms started_to_cpu_prove

end ProverAsm.Contract.Prove
