module

public import ProverAsm.Bus.X64.LayoutTables.Limb.Spec
public import ProverAsm.Bus.X64.LayoutTables.AddScaled.Spec
public import ProverAsm.Bus.X64.LayoutTables.FormAdd.Spec
public import ProverAsm.Bus.X64.LayoutTables.EMul.Exit
public import ProverAsm.Bus.X64.LayoutTables.Clmul.Exit
public import ProverAsm.Bus.X64.LayoutOf.DyingNext.Spec
public import ProverAsm.Bus.X64.LayoutTables.VC.Spec
public import ProverAsm.Heavy

/-!
# `limb` meets its contract with the runtime's contracts only

`keccakLimb_spec_rt` is `keccakLimb_spec` with the contract of `<Form as Add>::add` built from its code placed
(`formAdd_spec`), those of its callees `add_scaled`, `dying_next`, `<E as Mul>::mul` and `clmul` built the same way,
and `value_column`'s from its code and its jump table's ELF facts (`valueColumn_spec`). The hypotheses that stay are the
runtime's contracts (`malloc`, `free`, `memcpy` and `memmove`), `layout_limb`'s, `ValueColumnJtElf`, and the code of
each function placed.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Limb

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverX64V3Clmul.Verifier.FlushesKeccakClosure6

set_option Elab.async false

@[expose] public section

section
variable [Host] {k : Nat} {rt : Runtime} {Sr So : Nat}

/-- **`limb` meets its contract** for `So`, given the code of `limb`, `add`, `add_scaled`, `dying_next`,
`<E as Mul>::mul`, `clmul` and `value_column` placed, the runtime's contracts for stacks within `Sr ≥ 176`
(`Sr ≤ So + 64`), `value_column`'s jump table's ELF facts and `layout_limb`'s contract for `So`. -/
theorem keccakLimb_spec_rt (hp : Placed code k) {ks kfa kdn ke kcm : Nat}
    (hps : Placed ProverX64V3Clmul.Verifier.FormAddScaled.code ks)
    (hpfa : Placed ProverX64V3Clmul.Verifier.AddAdd.code kfa)
    (hpdn : Placed ProverX64V3Clmul.Verifier.FieldEDyingNext.code kdn)
    (hpe : Placed ProverX64V3Clmul.Verifier.MulMul.code ke)
    (hpcm : Placed ProverX64V3Clmul.Verifier.FieldClmul.code kcm)
    {kv : Nat} (hpv : Placed ProverX64V3Clmul.Verifier.LayoutValueColumn.code kv) (helf : ValueColumnJtElf)
    (hmal : MallocSpec rt Sr) (hfree : FreeSpec rt Sr) (hcpy : MemcpySpec Sr) (hmm : MemmoveSpec Sr)
    (hR : 176 ≤ Sr) (hSr : Sr ≤ So + 64) (hll : LayoutLimbSpec rt So) : KeccakLimbSpec rt So := by
  have hmul : EMulSpec Sr :=
    EMul.emul_spec hpe (Clmul.clmul_spec hpcm (show 48 ≤ Sr - 128 by omega)) (show Sr - 128 + 128 ≤ Sr by omega)
  have hads : AddScaledSpec rt Sr := AddScaled.add_scaled_spec hps hmal hcpy hmm hfree hmul
  have hadd : FormAddSpec rt Sr :=
    FormAdd.formAdd_spec hpfa hads (LayoutOf.DyingNext.dyingNext_spec hpdn hfree le_rfl) hfree
  exact keccakLimb_spec hp (VC.valueColumn_spec (S := So + 560) hpv helf) le_rfl hmal (by omega) hll hadd hSr

end

#guard_axioms keccakLimb_spec_rt

end

end ProverAsm.Bus.X64.LayoutTables.Limb
