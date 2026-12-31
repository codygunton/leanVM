module

public import ProverAsm.Runtime.RegsIn
public import ProverX64V3Clmul.Pool.GPowers.Fill
public import Elf.X64.Sym.Cfg.Acc
public import Elf.X64.Sym.WalkIn
public import ProverAsm.Runtime.X64.CallRule

/-!
# A claim's instructions and calls as steps of a confined walk

- `Eventually.runIn`: a run of the prover's code within `Rd` and `Wr` is a run of `RunStepIn`;
- `block_none`: a block of instructions without memory accesses;
- `memset_in`, `memcpy_in`: a call of the C library's `memset` or `memcpy` is one step of it.
-/

namespace ProverAsm.Layout.X64.Build.Jobs

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime

public section

variable [Host] {rt : Runtime} {Rd Wr : BitVec 64 → Prop}

/-- A confined run of instructions is a run of a claim's steps. -/
theorem _root_.Eventually.runIn {P : MachineState → Prop} {st : MachineState} (h : Eventually (step1Acc Rd Wr Host.exe)
    P st) :
    Eventually (RunStepIn Host.exe rt.loose Rd Wr) P st :=
  Eventually.of_imp (fun _ _ h ↦ .inl (step1Acc_iff.mp h)) h

/-- **A block without memory accesses**, from any state, within any `Rd` and `Wr`: its registers, memory and the
direction flag kept, and where it goes. -/
theorem block_none {ds : List Directive} {K : Nat} {S' : SState} {x : Exit} (hk : ds.IsInfixAt Host.prog K)
    (hx : exec ds ProverX64V3Clmul.Pool.GPowers.noneS = some (S', x)) (hnc : ∀ l, x ≠ .call l) (hmem : S'.mem = [])
    {st : MachineState}
    (hpc : st.pc = Host.addrOf K) :
    Eventually (step1Acc Rd Wr Host.exe) (fun s ↦ (∀ r v, S'.reg r = some v → reg s.data r = v.eval
        (Env.ofMachine st.data [])) ∧
      s.data.dmem = st.data.dmem ∧ s.data.df = st.data.df ∧ PcOk (Env.ofMachine st.data []) x
          (Host.addrOf (K + ds.length)) s) st :=
  exec_atIn hk hx (Env.wf_nil st.data).toWFRo (EnvIn.of trivial) (fun l h ↦ absurd h (hnc l)) hpc (match_nil st.data)
    fun _ hm hp ↦ .done _ ⟨fun r v h ↦ hm.regs r v h, hm.dmem_eq (Env.wf_nil st.data) hmem, hm.df, hp⟩

/-- **A call of `memset`, one step** within `Rd` and `Wr`, which hold its destination and its stack. -/
theorem memset_in {S : Nat} (hb : rt.budget ≤ S) :
    SpecR (RunStepIn Host.exe rt.loose Rd Wr) (Kraken.label! "memset")
      (fun m ↦ MemsetPre m ∧ StackOk m S ∧ CallRule m ∧ (∀ q, scratchRet m S q → Rd q) ∧
        ∀ q, InRange (reg m .rdi) (reg m .rdx).toNat q ∨ scratch m S q → Wr q)
      (fun m m' ↦ UpToScratch S MemsetPost m m' ∧ m'.df = false) :=
  fun _ ⟨h1, h2, h3, h4, h5⟩ ↦
    .step _ _ (.inr (.inr (.inr (.inl ⟨S, hb, rfl, h1, h2, ProverAsm.Runtime.DataRule.loose h3, h4, h5, fun _ h ↦ h⟩)))) fun _ h ↦ .done _ h

/-- **A call of `memcpy`, one step** within `Rd` and `Wr`, which hold its strings and its stack. -/
theorem memcpy_in {S : Nat} (hb : rt.budget ≤ S) :
    SpecR (RunStepIn Host.exe rt.loose Rd Wr) (Kraken.label! "memcpy")
      (fun m ↦ MemcpyPre m ∧ StackOk m S ∧ CallRule m ∧
        (∀ q, InRange (reg m .rsi) (reg m .rdx).toNat q ∨ scratchRet m S q → Rd q) ∧
        ∀ q, InRange (reg m .rdi) (reg m .rdx).toNat q ∨ scratch m S q → Wr q)
      (fun m m' ↦ UpToScratch S MemcpyPost m m' ∧ m'.df = false) :=
  fun _ ⟨h1, h2, h3, h4, h5⟩ ↦
    .step _ _ (.inr (.inl ⟨S, hb, rfl, h1, h2, ProverAsm.Runtime.DataRule.loose h3, h4, h5, fun _ h ↦ h⟩)) fun _ h ↦ .done _ h

end

end ProverAsm.Layout.X64.Build.Jobs
