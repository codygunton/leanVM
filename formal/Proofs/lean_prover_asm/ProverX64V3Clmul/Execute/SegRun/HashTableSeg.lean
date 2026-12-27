module

public import ProverAsm.Model.HashTable.Insert

/-!
# The generic table as the segments' overlay table

`ProverAsm.Model.Segments.RawTable` is the `Nat`-keyed, `Fold`-hashed table the fixups' lookup
reads, with a weaker `Rep` (no counts, no shape). `RawTable.toSeg` and `Rep.toSeg`: a generic table
holding a map under `foldHash` is one there.
-/

namespace ProverAsm.Runtime.HashTable

@[expose] public section

namespace RawTable

variable {V : Type}

/-- The table as the segments' `RawTable` (no `growth_left`). -/
def toSeg (t : RawTable Nat V) : ProverAsm.Model.Segments.RawTable V :=
  ⟨t.mask, t.items, t.ctrl, t.key, t.val⟩

end RawTable

end

end ProverAsm.Runtime.HashTable
