module

public import ProverX64V3Clmul.Shim.ProgramNew.Contract
public import Bridge.ProverX64V3Clmul.Code.Isa.ProgramNew
import ProverAsm.Heavy

/-!
# The targets of `Program::new`'s jump tables are in its code

`jumpTables_code`: each target that `jumpTables` names is a label of the ingested `Program::new`. So where that code is
placed, the target's address is the label's (`jumpTables_placed`): no target is a label that only the statement has.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew

open NativeRustcX64

public section

/-- **Each target of the jump tables is a label of `Program::new`'s code.** -/
theorem jumpTables_code :
    ∀ t ∈ jumpTables, ∀ l ∈ t.2, ∃ j : Nat, Isa.ProgramNew.code[j]? = some (Kraken.Directive.label l) := by
  have h {l : Label} {j : Nat} (e : Isa.ProgramNew.code[j]? = some (Kraken.Directive.label l)) :
      ∃ j : Nat, Isa.ProgramNew.code[j]? = some (Kraken.Directive.label l) := ⟨j, e⟩
  have nil {α : Type} {p : α → Prop} : ∀ a ∈ ([] : List α), p a := fun _ h ↦ absurd h List.not_mem_nil
  refine List.forall_mem_cons.mpr ⟨?_, List.forall_mem_cons.mpr ⟨?_, nil⟩⟩
  · exact List.forall_mem_cons.mpr ⟨h Isa.ProgramNew.label_19_at,
      List.forall_mem_cons.mpr ⟨h Isa.ProgramNew.label_27_at,
      List.forall_mem_cons.mpr ⟨h Isa.ProgramNew.label_34_at,
      List.forall_mem_cons.mpr ⟨h Isa.ProgramNew.label_39_at,
      List.forall_mem_cons.mpr ⟨h Isa.ProgramNew.label_46_at,
      List.forall_mem_cons.mpr ⟨h Isa.ProgramNew.label_53_at, nil⟩⟩⟩⟩⟩⟩
  · exact List.forall_mem_cons.mpr ⟨h Isa.ProgramNew.label_102_at,
      List.forall_mem_cons.mpr ⟨h Isa.ProgramNew.label_102_at,
      List.forall_mem_cons.mpr ⟨h Isa.ProgramNew.label_104_at,
      List.forall_mem_cons.mpr ⟨h Isa.ProgramNew.label_126_at,
      List.forall_mem_cons.mpr ⟨h Isa.ProgramNew.label_102_at,
      List.forall_mem_cons.mpr ⟨h Isa.ProgramNew.label_121_at, nil⟩⟩⟩⟩⟩⟩

/-- **Where `Program::new` is placed, each target's address is the address of its label in the code.** -/
theorem jumpTables_placed [Host] {k : Nat} (hp : Placed Isa.ProgramNew.code k) :
    ∀ t ∈ jumpTables, ∀ l ∈ t.2, ∃ j : Nat, Isa.ProgramNew.code[j]? = some (Kraken.Directive.label l) ∧
      Kraken.label! l = Host.addrOf (k + j) :=
  fun t ht l hl ↦ (jumpTables_code t ht l hl).elim fun j h ↦ ⟨j, h, hp.label h⟩

end

end ProverX64V3Clmul.Shim.ProgramNew

#guard_axioms ProverX64V3Clmul.Shim.ProgramNew.jumpTables_placed
