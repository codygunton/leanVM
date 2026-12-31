module

public import ProverX64V3Clmul.Shim.NewVec
public import ProverX64V3Clmul.Execute.ExecOnce.OnceFirstArrival
import ProverAsm.Heavy

/-!
# The lanes' `Vec` at the first arrival at `execute_once` (x86-64)

- **`first_once_vec`**: at the first arrival at `execute_once` after `cpu::prove`'s call the lanes' `Vec` has capacity 0, pointer 8 and length 0 (`VecHdrAt`), on each execution;
- `FirstOnce.same`: this first arrival is one place of the execution.

A second call of `execute_once`, after a first one with the result `None`, may have a `Vec` with a buffer: nothing is said of it.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Prove ProverAsm.Contract.Layout ProverAsm.Model.End ProverAsm.Statement
open ProverX64V3Clmul.Shim
open ProverX64V3Clmul.DispKit

public section

variable [Host] {rt : Runtime} {S Sc So : Nat} {σ0 : RtState} {m0 : MachineData} {H0 : BitVec 64 → Prop} {x : ProverAsm.Statement.Input} {program : ProverAsm.Model.Shim.Program}
  {bl : List HeapBlock} {ρ : Nat} {kp kw kn c w n w' n' : Nat} {r : Nat → MachineState}

/-- **One place**: two first arrivals after the same call of `cpu::prove` are at the same place. -/
theorem FirstOnce.same (h : FirstOnce r kp kw c w n) (h' : FirstOnce r kp kw c w' n') (hn : (r n).pc = Kraken.label! executeOnceLabel) (hn' : (r n').pc = Kraken.label! executeOnceLabel) : n = n' := by
  rcases Nat.lt_trichotomy n n' with h1 | h1 | h1
  · exact absurd hn (h'.first n (Nat.le_of_lt (Nat.lt_trans h.lt_with h.lt_once)) h1)
  · exact h1
  · exact absurd hn' (h.first n' (Nat.le_of_lt (Nat.lt_trans h'.lt_with h'.lt_once)) h1)

/-- **At the first arrival at `execute_once` after `cpu::prove`'s call the lanes' `Vec` is new.** The premises are those of `first_once_of`. -/
theorem first_once_vec {V : ExecVocab} {Z : BitVec 64 → Prop} {PR : ProgramRepr} (hp : Placed ProverX64V3Clmul.Prove.CpuProve.code kp) (hw : Placed ProverX64V3Clmul.Execute.ExecuteExecuteWith.code kw)
    (hn : Placed ProverX64V3Clmul.Execute.ExecuteExecuteOnce.code kn) (hρ : 1 ≤ ρ ∧ ρ ≤ 4) (hpre : CpuProvePreGot PR rt S σ0 x program bl ρ m0)
    (hsh : SharedAt V S σ0 H0 [(reg m0 .rdi, 296), (reg m0 .rsi, 216), (reg m0 .r8, 48)] m0)
    (hin : InputsOff PR H0 (fun _ ↦ False) S σ0 program bl m0) (hu : HoleUnmapped m0.dmem) (hl : ∀ q, scratchRet m0 S q → ∀ b ∈ σ0.live, ¬ InRange b.1 b.2 q)
    (hZ : ∀ q, scratchRet m0 S q → Z q)
    (hO : ∀ q, (∃ o ∈ [(reg m0 .rdi, 296), (reg m0 .rsi, 216), (reg m0 .r8, 48)], InRange o.1 o.2 q) → Z q) (hSo : So + 672 ≤ Sc) (hS : Sc + 1024 ≤ S)
    (hr : Trace r) (hc : r c = ⟨m0, Kraken.label! cpuProveLabel⟩) (hF : FirstOnce r kp kw c w n) (hnp : (r n).pc = Kraken.label! executeOnceLabel) :
    ProverAsm.Statement.TranscriptTier.VecHdrAt (r n).data.dmem (reg (r n).data .r9) ⟨0, 8⟩ 0 := by
  obtain ⟨w', n', hF', hA, hO', h⟩ := first_once_of (So := So) hp hw hn hρ hpre hsh hin hu hl hZ hO hSo hS hr hc
  obtain rfl := hF'.same hF hO'.pc hnp
  obtain rfl : (reg m0 .r9).toNat = ρ := hpre.2.2.2.2.2.2.2.2.2.1
  obtain ⟨n0, n1, n2⟩ := hO'.newVec (show 672 ≤ Sc by omega) (with_in hA hρ hpre hsh hin hu hl hZ hO hS).1 hA.newVec
  have hm := (h.objs (reg (r n').data .r9, 24) (by simp [onceWr])).1
  have wd : ∀ k < 3, WordAt (r n').data.dmem (reg (r n').data .r9 + BitVec.ofNat 64 (8 * k)) 8 (fieldOf (r n').data.dmem (reg (r n').data .r9) k) := fun k hk ↦
    ⟨fun i hi ↦ by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hm _ (by show 8 * k + i < 24; omega), rfl⟩
  have w0 := wd 0 (by decide)
  have w1 := wd 1 (by decide)
  have w2 := wd 2 (by decide)
  rw [n0, show reg (r n').data .r9 + BitVec.ofNat 64 (8 * 0) = reg (r n').data .r9 from BitVec.add_zero _] at w0
  rw [n1] at w1
  rw [n2] at w2
  exact ⟨w0, w1, w2, Nat.le_refl _⟩

end

end ProverAsm.Contract.Prove.EntryImage

#guard_axioms ProverAsm.Contract.Prove.EntryImage.first_once_vec
