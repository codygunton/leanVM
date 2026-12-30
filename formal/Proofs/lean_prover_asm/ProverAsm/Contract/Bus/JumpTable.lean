module

public import Bridge.ProverAsm.Statement.Runtime.Tls
public import ProverX64V3Clmul.Shim.RelJt

/-!
# `push_terms`' jump table

`push_terms` jumps on a coordinate's discriminant through a relative table, `.LJTI383_0`, which a contract whose
code reads it assumes as `ProverX64V3Clmul.Shim.RelJtAt`: its label, its targets, and its
region among the read-only data.
-/

@[expose] public section

namespace ProverAsm.Contract.Bus

open NativeRustcX64 ProverAsm.Runtime

variable [Kraken.Labels]

/-- A jump table's region: `4` bytes an entry. -/
def jumpTableRegion (jt : Label) (arms : List Label) : BitVec 64 × Nat := (addrOf jt, 4 * arms.length)

/-- `push_terms`' jump table, on the coordinate's discriminant. -/
def pushTermsJT : Label := ".LJTI383_0"

/-- The jump table's targets, by the discriminant (`Const`, `Col`, `Scaled`, `Prod`, `Index`, `Public`, `Sum`):
`.LBB383_11`, `.LBB383_1`, `.LBB383_2`, `.LBB383_3`, `.LBB383_4`, `.LBB383_7`, `.LBB383_8` of the pinned assembly, as
the ingested code names them. -/
def pushTermsArms : List Label :=
  [".LLeafPushTerms_11", ".LLeafPushTerms_1", ".LLeafPushTerms_2", ".LLeafPushTerms_3", ".LLeafPushTerms_4",
    ".LLeafPushTerms_7", ".LLeafPushTerms_8"]

end ProverAsm.Contract.Bus

end
