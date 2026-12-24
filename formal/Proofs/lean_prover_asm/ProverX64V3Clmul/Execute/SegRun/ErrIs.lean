module

public import ProverX64V3Clmul.Execute.SegRun.Worker.Contract
public import ProverX64V3Clmul.Execute.SegWalk.Op

/-!
# Which error a walk's error is (x86-64)

`ErrIs d a e`: the error at `a` (`ErrAt`'s address: its site's `String` at `0`) is `e`, by the two
words the end statement reads: its fault's variant at word `3` (the `u32` at `24`, `faultTag`,
`enum Fault`'s order) and its `pc` at word `12` (the `u32` at `96`). These are
`Model.End.ResultAt`'s `.execution` fields (`fieldOf d a 3`, `fieldOf d a 12`, `faultIdx`).
-/

namespace ProverX64V3Clmul.Execute.SegRun

open NativeRustcX64 ProverAsm.Runtime

@[expose] public section

/-- **The error at `a` is `e`**: its fault's variant at word `3` and its `pc` at word `12`, each a
`u32`, as `cpu::prove`'s result carries them. -/
def ErrIs (d : DataMem) (a : BitVec 64) (e : ProverAsm.Model.Execute.ExecError) : Prop :=
  wordOf d (a + BitVec.ofNat 64 (8 * 3)) 8 % 2 ^ 32 = SegWalk.faultTag e.fault ∧
    wordOf d (a + BitVec.ofNat 64 (8 * 12)) 8 % 2 ^ 32 = e.pc

end

end ProverX64V3Clmul.Execute.SegRun
