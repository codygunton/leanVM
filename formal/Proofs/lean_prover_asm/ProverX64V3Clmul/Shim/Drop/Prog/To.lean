module

public import ProverX64V3Clmul.Shim.Drop.Prog.Spec
public import ProverX64V3Clmul.Shim.Tail
import ProverX64V3Clmul.Shim.StartK.Steps
import ProverAsm.Heavy

/-!
# The `Program` drop meets `ProgramDropTo`

`programDrop_to`: no block of the program is live after the drop, and each other live block was live before (`programDrop_live`).
-/

namespace ProverX64V3Clmul.Shim.Drop.Prog

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Calib
open ProverX64V3Clmul.KeccakGkr ProverAsm.Model.End

public section

/-- **The program's drop gives all of the program's blocks back**, and no block is new. -/
theorem programDrop_to [Host] {k kh : Nat} {rt : Runtime} {S Sf : Nat} (PR : ProverAsm.Model.End.ProgramRepr)
    (hp : Placed ProverX64V3Clmul.Isa.ProgramProgramProgram.code k)
    (hph : Placed Isa.IsaRHintHashMap.code kh) (hdk : DfKept) (hfree : FreeSpec rt Sf) (hS : Sf + 176 ≤ S)
    (O : HeapBlock → Prop) : ProgramDropTo PR rt S O := fun σ p bl m hm ↦
  (programDrop_live PR hp hph hdk hfree hS σ p bl m hm).mono fun _ ⟨h1, h2, ⟨σ', h3, h5⟩, h4⟩ ↦
    ⟨h1, h2, ⟨σ', h3, fun b hb ↦ .inl (by
      rw [h5] at hb
      exact ⟨StartK.mem_of_mem_eraseAll hb, fun h ↦ StartK.not_mem_eraseAll (live_nodup hm.1.2.2.1) h hb⟩)⟩, h4⟩

end

end ProverX64V3Clmul.Shim.Drop.Prog

#guard_axioms ProverX64V3Clmul.Shim.Drop.Prog.programDrop_to
