module

public import ProverX64V3Clmul.Execute.WalkMem.Witness.Host

-- `SegRun.segJtTargets`' labels (`s!".LSegmentsSegment_{n}"`), reduced by the kernel.
import all Init.Data.Repr

/-!
# The witness host's `walk::<Segment>` jump tables reach their targets

`segJt_val`: each entry of `walk::<Segment>`'s jump tables reaches its target's label, as
`HostJt`'s `jt_val` for `walk::<Mem>`'s.
-/

@[expose] public section

namespace ProverX64V3Clmul.Execute.WalkMem.Witness

open NativeRustcX64 NativeRustcX64.BinaryBridge ProverAsm.Runtime ProverAsm.Runtime.LibcWitness
open ProverX64V3Clmul.Hints ProverX64V3Clmul.Execute

/-- Each target is its label's directive in the code. -/
theorem segJt_label : ∀ t < 2, ∀ j < (SegRun.segJtTargets t).length,
    spec.codeFns[4].2[segJtTarget t j]? =
      some (Kraken.Directive.label ((SegRun.segJtTargets t).getD j "")) := by
  decide +kernel

/-- Each entry's offset from its table reaches its target's address. -/
theorem segJt_arith : ∀ t < 2, ∀ j < (SegRun.segJtTargets t).length,
    BitVec.ofNat 64 (roAddr (22 + t)) + (segJtVal t j).signExtend 64 =
      (Int64.ofNat (segJtAddr t j)).toBitVec := by
  decide +kernel

/-- Each of `walk::<Segment>`'s entries reaches its target's label from its table. -/
theorem segJt_val (t : Nat) (ht : t < 2) (j : Nat) (hj : j < (SegRun.segJtTargets t).length) :
    BitVec.ofNat 64 (roAddr (22 + t)) + (segJtVal t j).signExtend 64 =
      (Kraken.label! ((SegRun.segJtTargets t).getD j "")).toBitVec := by
  obtain ⟨k, hP, hA⟩ :=
    X64ElfLayout.structuralOk_addrOf spec lay lay_structuralOk (i := 4) (by decide)
  have hl := segJt_label t ht j hj
  have hle : segJtTarget t j ≤ spec.codeFns[4].2.length :=
    Nat.le_of_lt (List.getElem?_eq_some_iff.mp hl).1
  rw [(Placed.label hP hl).trans (hA _ hle)]
  exact segJt_arith t ht j hj

end ProverX64V3Clmul.Execute.WalkMem.Witness

end
