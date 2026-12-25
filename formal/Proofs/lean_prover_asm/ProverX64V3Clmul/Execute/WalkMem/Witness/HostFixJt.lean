module

public import ProverX64V3Clmul.Execute.WalkMem.Witness.Host

/-!
# The witness host's fixups' jump table reaches its targets

`fixJt_val`: each entry of `finish`'s fixups' jump table (`fixupsJT`) reaches its arm's label in
the fixups' trampoline (`fixupsArm`): the target is the label's directive (`fixJt_label`) and the
entry's offset reaches its address (`fixJt_arith`), both by the kernel.
-/

@[expose] public section

namespace ProverX64V3Clmul.Execute.WalkMem.Witness

open NativeRustcX64 NativeRustcX64.BinaryBridge ProverAsm.Runtime ProverAsm.Runtime.LibcWitness
open ProverX64V3Clmul.Hints ProverX64V3Clmul.Execute

/-- Each target is its arm's label's directive in the code. -/
theorem fixJt_label : ∀ i < 6,
    spec.codeFns[6].2[fixJtTarget i]? = some (Kraken.Directive.label (fixupsArm i)) := by
  decide +kernel

/-- Each entry's offset from the table reaches its target's address. -/
theorem fixJt_arith : ∀ i < 6,
    (fixJtVal i).signExtend 64 + BitVec.ofNat 64 (srAddr 3) =
      (Int64.ofNat (fixJtAddr i)).toBitVec := by
  decide +kernel

/-- Each entry reaches its arm's label from the table. -/
theorem fixJt_val (i : Nat) (hi : i < 6) :
    (fixJtVal i).signExtend 64 + BitVec.ofNat 64 (srAddr 3) =
      (Kraken.label! (fixupsArm i)).toBitVec := by
  obtain ⟨k, hP, hA⟩ :=
    X64ElfLayout.structuralOk_addrOf spec lay lay_structuralOk (i := 6) (by decide)
  have hl := fixJt_label i hi
  have hle : fixJtTarget i ≤ spec.codeFns[6].2.length :=
    Nat.le_of_lt (List.getElem?_eq_some_iff.mp hl).1
  rw [(Placed.label hP hl).trans (hA _ hle)]
  exact fixJt_arith i hi

end ProverX64V3Clmul.Execute.WalkMem.Witness

end
