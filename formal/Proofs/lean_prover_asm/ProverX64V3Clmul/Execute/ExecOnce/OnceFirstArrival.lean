module

public import ProverX64V3Clmul.Shim.OnceFirst
public import ProverX64V3Clmul.Execute.ExecOnce.PublishThroughSecond
import ProverAsm.Heavy

/-!
# The first arrival at `execute_once` on each execution (x86-64)

**`first_once_of`**: an execution that is at `cpu::prove`'s call, with its precondition and the shared memory there, comes to `execute_with`'s call and from there to the first call of `execute_once`, with its precondition. Each state before is
at an instruction of `cpu::prove` or of `execute_with`, so none is inside a call, and none is at `execute_once`'s first address: this is the first arrival there after `cpu::prove`'s call.

**Not said**: anything of the states before `cpu::prove`'s call, or of those after the arrival.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Prove ProverAsm.Contract.Layout ProverAsm.Model.End ProverAsm.Statement
open ProverAsm.Model.End.Repr (shimRepr)
open ProverX64V3Clmul.Shim
open ProverX64V3Clmul.Shim.CpuProve (AtWith)
open ProverX64V3Clmul.Shim.ExecuteWith (AtFirstOnce)
open ProverX64V3Clmul.DispKit

@[expose] public section

/-- **In the execution `r` the place `n` is the first after `c` at `execute_once`'s first address.** `w`: the call of `execute_with`. From `c` on and before `w` each state is at one of the directives 0 to 22 of `cpu::prove`, placed at `kp`; from `w` on and before `n` each is
at one of the directives 0 to 18 of `execute_with`, placed at `kw`. -/
structure FirstOnce [Host] (r : Nat → MachineState) (kp kw c w n : Nat) : Prop where
  lt_with : c < w
  lt_once : w < n
  inProve : ∀ i, c ≤ i → i < w → InBody kp 23 (r i).pc
  inWith : ∀ i, w ≤ i → i < n → InBody kw 19 (r i).pc
  first : ∀ i, c ≤ i → i < n → (r i).pc ≠ Kraken.label! executeOnceLabel

end

public section

variable [Host] {rt : Runtime} {S Sc So : Nat} {σ0 : RtState} {m0 : MachineData} {H0 : BitVec 64 → Prop} {x : ProverAsm.Statement.Input} {program : ProverAsm.Model.Shim.Program}
  {bl : List HeapBlock} {ρ : Nat} {kp kw kn c : Nat} {r : Nat → MachineState}

/-- **The first arrival at `execute_once` after `cpu::prove`'s call**, on each execution, with the precondition of the call there. The premises are those of `to_second_once` up to its first call. -/
theorem first_once_of {V : ExecVocab} {Z : BitVec 64 → Prop} {PR : ProgramRepr} (hp : Placed ProverX64V3Clmul.Prove.CpuProve.code kp) (hw : Placed ProverX64V3Clmul.Execute.ExecuteExecuteWith.code kw)
    (hn : Placed ProverX64V3Clmul.Execute.ExecuteExecuteOnce.code kn) (hρ : 1 ≤ ρ ∧ ρ ≤ 4) (hpre : CpuProvePreGot PR rt S σ0 x program bl ρ m0)
    (hsh : SharedAt V S σ0 H0 [(reg m0 .rdi, 296), (reg m0 .rsi, 216), (reg m0 .r8, 48)] m0)
    (hin : InputsOff PR H0 (fun _ ↦ False) S σ0 program bl m0) (hu : HoleUnmapped m0.dmem) (hl : ∀ q, scratchRet m0 S q → ∀ b ∈ σ0.live, ¬ InRange b.1 b.2 q)
    (hZ : ∀ q, scratchRet m0 S q → Z q)
    (hO : ∀ q, (∃ o ∈ [(reg m0 .rdi, 296), (reg m0 .rsi, 216), (reg m0 .r8, 48)], InRange o.1 o.2 q) → Z q) (hSo : So + 672 ≤ Sc) (hS : Sc + 1024 ≤ S)
    (hr : Trace r) (hc : r c = ⟨m0, Kraken.label! cpuProveLabel⟩) :
    ∃ w n, FirstOnce r kp kw c w n ∧ AtWith kp m0 (r w) ∧ AtFirstOnce kw (r w).data (r n) ∧ ExecuteOncePre V (fun p ↦ Z p ∨ HeldMem σ0 H0 p) σ0 m0 PR rt So σ0 H0 x program bl true (r n).data := by
  obtain rfl : (reg m0 .r9).toNat = ρ := hpre.2.2.2.2.2.2.2.2.2.1
  obtain ⟨o1, o2⟩ := once_off hp hw hn
  obtain ⟨n1, n2⟩ := calls_ne hp hw hn
  -- `cpu::prove`'s stretch
  rw [show Kraken.label! cpuProveLabel = Host.addrOf kp from hp.label (j := 0) rfl] at hc
  obtain ⟨w, hcw, hA, hP⟩ := along_on (with_called_on hp (show 1024 ≤ S by omega) hρ hpre) hr hc
  have hwpc : (r w).pc = Host.addrOf kw := hA.pc.trans (hw.label (j := 0) rfl)
  have ne1 : c ≠ w := fun e ↦ n1 (by rw [← hwpc, ← e, hc])
  -- `execute_with`'s
  have hI := (with_in hA hρ hpre hsh hin hu hl hZ hO hS).1
  obtain ⟨n, hwn, hO', hW⟩ := along_on (once_called_on hw (show 672 ≤ Sc by omega) hI) hr (show r w = ⟨(r w).data, Host.addrOf kw⟩ by rw [← hwpc])
  have ne2 : w ≠ n := fun e ↦ n2 (by rw [← hwpc, e]; exact hO'.pc)
  refine ⟨w, n, ⟨by omega, by omega, hP, hW, fun i h1 h2 e ↦ ?_⟩, hA, hO', hO'.own hA hρ hpre hsh hin hu hl hZ hO hSo hS⟩
  rcases Nat.lt_or_ge i w with h3 | h3
  · exact o1 (e ▸ hP i h1 h3)
  · exact o2 (e ▸ hW i h3 h2)

end

end ProverAsm.Contract.Prove.EntryImage

#guard_axioms ProverAsm.Contract.Prove.EntryImage.first_once_of
