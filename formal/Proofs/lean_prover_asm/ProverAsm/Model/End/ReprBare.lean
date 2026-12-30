module

public import ProverAsm.Model.End.Repr
public import ProverX64V3Clmul.Execute.WalkMem.BareAt
import ProverAsm.Model.End.ReprLaws
import ProverAsm.Heavy

/-!
# The pinned build's program has no functions and no lines

`start` passes `Vec::new()` for `fn_ranges` and `src_lines`, so `shimRepr` lays out a program with neither (`BareAt`).
-/

namespace ProverAsm.Model.End.Repr

open NativeRustcX64 ProverAsm.Runtime

/-- **A program laid out by the pinned build has no function ranges and no source lines.** -/
public theorem shimRepr_bare {d : DataMem} {a : BitVec 64} {p : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} (h : shimRepr.programAt d a p bl) :
    ProverX64V3Clmul.Execute.WalkMem.BareAt d a := by
  obtain ⟨⟨bs, hlen, hbs, hp⟩, -, -⟩ := h
  obtain ⟨-, ⟨-, -, -, h40, -, h64, -⟩, -, -⟩ := hp
  exact ⟨h40 ▸ slot_word hbs (o := 40) (n := 8) (by omega), h64 ▸ slot_word hbs (o := 64) (n := 8) (by omega)⟩

end ProverAsm.Model.End.Repr

#guard_axioms ProverAsm.Model.End.Repr.shimRepr_bare
