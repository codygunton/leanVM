module

public import ProverX64V3Clmul.Execute.WalkMem.Witness.Host

/-!
# The witness host's jump tables reach their targets

`jt_val`: each entry of `walk::<Mem>`'s jump tables reaches its target's label: the target is the
label's directive (`jt_label`) and the entry's offset reaches its address (`jt_arith`), both by the
kernel.
-/

@[expose] public section

namespace ProverX64V3Clmul.Execute.WalkMem.Witness

open NativeRustcX64 NativeRustcX64.BinaryBridge ProverAsm.Runtime ProverAsm.Runtime.LibcWitness
open ProverX64V3Clmul.Hints ProverX64V3Clmul.Execute

/-- Each target is its label's directive in the code. -/
theorem jt_label : ∀ t < 3, ∀ j < jtSize t,
    spec.codeFns[3].2[jtTarget t j]? = some (Kraken.Directive.label (jtTgt t j)) := by
  decide +kernel

/-- Each entry's offset from its table reaches its target's address. -/
theorem jt_arith : ∀ t < 3, ∀ j < jtSize t,
    BitVec.ofNat 64 (roAddr t) + (jtVal t j).signExtend 64 = (Int64.ofNat (jtAddr t j)).toBitVec := by
  decide +kernel

/-- Each entry reaches its target's label from its table. -/
theorem jt_val (t : Nat) (ht : t < 3) (j : Nat) (hj : j < jtSize t) :
    BitVec.ofNat 64 (roAddr t) + (jtVal t j).signExtend 64 = (Kraken.label! (jtTgt t j)).toBitVec := by
  obtain ⟨k, hP, hA⟩ :=
    X64ElfLayout.structuralOk_addrOf spec lay lay_structuralOk (i := 3) (by decide)
  have hl := jt_label t ht j hj
  have hle : jtTarget t j ≤ spec.codeFns[3].2.length :=
    Nat.le_of_lt (List.getElem?_eq_some_iff.mp hl).1
  rw [(Placed.label hP hl).trans (hA _ hle)]
  exact jt_arith t ht j hj

end ProverX64V3Clmul.Execute.WalkMem.Witness

end
