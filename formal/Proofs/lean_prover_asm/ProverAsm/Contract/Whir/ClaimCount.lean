module

public import ProverAsm.Model.Orch.Model
import ProverAsm.Heavy

/-!
# The opening gets at most `maxStackedClaims` claims

`OpenPre` asks that the claims, the ring claim among them, are at most `maxStackedClaims`: the opening panics with more. The prover makes them by `finishClaims`: the bus's claims, one for each
committed column of a table that is not virtual, and three for the public input. Only the number of the bus's claims is not fixed by the tables.
-/

public section

namespace ProverAsm.Contract.Whir

open LeanVM.Parameters LeanVM.Protocol.Verifier
open ProverAsm.Model.Orch

variable {T : Types}

/-- The claims on the tables' columns: one for each that is not virtual, whatever the sumcheck's values are. -/
theorem tableColumnClaimsOf_length (tables : List TableClaims) : (tableColumnClaimsOf tables).length = (tableColumnClaimsOf []).length := by
  simp only [tableColumnClaimsOf, List.length_flatMap, List.length_map]

/-- **The claims of `finish_claims`, the out-of-domain claim and the ring claim are at most `maxStackedClaims`**, for the bus's claims, at most `5`. -/
theorem finishClaims_count (l : Layout T) {bus : List ProverAsm.Model.Orch.ColumnClaim} (hb : bus.length ≤ 5) (tables : List TableClaims) (rPi : E) (pi : E × E) :
    ((finishClaims l bus tables rPi pi).length + 1) + 1 ≤ maxStackedClaims := by
  have h : (tableColumnClaimsOf []).length ≤ 300 := by decide +kernel
  simp only [finishClaims, slotClaims, List.length_map, List.length_append, tableColumnClaimsOf_length tables, bindPiClaim, maxStackedClaims, List.length_cons, List.length_nil]
  omega

end ProverAsm.Contract.Whir
