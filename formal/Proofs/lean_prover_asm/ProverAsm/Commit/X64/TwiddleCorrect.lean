module

public import ProverAsm.Commit.X64.Twiddle
public import ProverAsm.Commit.X64.TwiddleSlow
public import ProverAsm.Heavy

/-!
# `AdditiveNttF64::twiddle` meets its contract (x86-64)

**`twiddle_correct`**: rustc's `twiddle(&self, layer, block)`, placed anywhere in the program, meets
`TwiddleSpec`'s contract: below `2^24` by `twiddle_fast`, from `2^24` on by `twiddle_slow`.
**`twiddle_in`**: the same under any step relation that takes every step within what `twiddle` accesses.
-/

namespace ProverAsm.Commit.X64

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Ntt.AdditiveNttF64Twiddle
open ProverAsm.Statement.Commit.X64

public section

/-- **`twiddle` meets its contract.** -/
theorem twiddle_correct [Host] {k : Nat} (hp : Placed code k) : TwiddleSpec := fun dim layer block m hpre => by
  by_cases h24 : block < 2 ^ 24
  · exact Twiddle.twiddle_fast hp h24 m hpre
  · exact TwiddleSlow.twiddle_slow hp (by omega) m hpre

/-- **`twiddle` meets its contract as a call of a run under `tr`**, a step relation that takes every step within `Rd`
and `Wr`. -/
theorem twiddle_in [Host] {k : Nat} (hp : Placed code k) {tr : StepRel} {Rd Wr : BitVec 64 → Prop}
    (hlift : ∀ s P, step1Acc Rd Wr Host.exe s P → tr s P) : TwiddleIn tr Rd Wr :=
  fun dim layer block m ⟨hpre, hrd, hwr⟩ => by
    let hU : TwiddleRun tr dim m := ⟨Rd, Wr, hlift, hrd, hwr⟩
    by_cases h24 : block < 2 ^ 24
    · exact Twiddle.twiddle_fastR hp h24 hpre
    · exact TwiddleSlow.twiddle_slowR hp (by omega) hpre

end

#guard_axioms twiddle_correct
#guard_axioms twiddle_in

end ProverAsm.Commit.X64
