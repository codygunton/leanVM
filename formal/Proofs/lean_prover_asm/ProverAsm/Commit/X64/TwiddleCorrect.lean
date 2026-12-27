module

public import ProverAsm.Commit.X64.Twiddle
public import ProverAsm.Commit.X64.TwiddleSlow
public import ProverAsm.Heavy

/-!
# `AdditiveNttF64::twiddle` meets its contract (x86-64)

**`twiddle_correct`**: rustc's `twiddle(&self, layer, block)`, placed anywhere in the program, meets
`TwiddleSpec`'s contract: below `2^24` by `twiddle_fast`, from `2^24` on by `twiddle_slow`. `twiddle_run`
is the same for any step relation that has the steps within the bytes that `twiddle` uses (`TwIn`).
-/

namespace ProverAsm.Commit.X64

open NativeRustcX64 ProverX64V3Clmul.Ntt.AdditiveNttF64Twiddle
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64

public section

/-- **`twiddle` from its entry under any step relation `tr`** that has every step within the bytes that `twiddle`
uses. -/
theorem twiddle_run [Host] {k : Nat} (hp : Placed code k) {dim layer block : Nat}
    {tr : MachineState → (MachineState → Prop) → Prop}
    {Rd Wr : BitVec 64 → Prop} {m : MachineData} (hpre : TwiddlePre dim layer block m)
    (hC : ∀ ev tb, NttAt m.dmem (reg m .rdi) ev tb dim → TwIn tr Rd Wr m dim ev tb) :
    Eventually tr (fun st => st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧
      TwiddlePost dim layer block m st.data) ⟨m, Kraken.label! twiddleLabel⟩ := by
  by_cases h24 : block < 2 ^ 24
  · exact Twiddle.twiddle_fast hp h24 hpre hC
  · exact TwiddleSlow.twiddle_slow hp (by omega) hpre hC

/-- **`twiddle` meets its contract.** -/
theorem twiddle_correct [Host] {k : Nat} (hp : Placed code k) : TwiddleSpec := fun _ _ _ _ hpre =>
  twiddle_run hp hpre fun _ _ _ => .all

end

#guard_axioms twiddle_run
#guard_axioms twiddle_correct

end ProverAsm.Commit.X64
