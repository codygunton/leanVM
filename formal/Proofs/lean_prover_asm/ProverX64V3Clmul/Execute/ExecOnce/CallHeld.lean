module

public import ProverX64V3Clmul.Execute.ExecOnce.RowsHeld
public import ProverX64V3Clmul.Execute.ExecOnce.CallObjs
import ProverAsm.Heavy

/-!
# The walk's kit's rows at 1229 (x86-64)

`rowsHeld_call`: the empty `RowSet` and the caller's empty `Vec<Lanes>` hold no row and no lane state: the clause `hK`
of `objs_call`, for the kit's laws `rowsHeld`.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (VecHdr VecHdrAt)
open ProverX64V3Clmul.Execute.WalkMem

public section

theorem rowsHeld_call {d : DataMem} {rw la : BitVec 64} {hk : VecHdr} (hr : RowSetAt d rw noRows)
    (hv : VecHdrAt d la hk 0) : rowsHeld.Held d rw la [] #[] (hk.block lanesBytes) := by
  rw [rowsHeld_held]
  refine ⟨noRows, hk, by rw [noRows_blocks, List.nil_append], ⟨rfl, fun j hj ↦ ⟨?_, fun i fs h ↦ ?_⟩⟩, hv,
    fun j hj ↦ absurd hj (Nat.not_lt_zero _)⟩
  · have hl : j < noRows.length := hj
    obtain ⟨n, h1, h2, h3, h4⟩ := hr.2 j hl
    have e : noRows[j] = ⟨⟨0, 8⟩, []⟩ := List.getElem_replicate ..
    have et : tableHdr noRows j = noRows[j] := by
      unfold tableHdr
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl, Option.getD_some]
    have hn : n = 0 := by
      rw [e] at h3
      have h3' : 0 = (n + chunkRows - 1) / chunkRows := h3
      unfold chunkRows at h3'
      omega
    subst hn
    rw [et]
    exact ⟨h1, h2, h3, h4⟩
  · have h' : ([] : List (List (Nat × Nat × Nat)))[i]? = some fs := h
    rw [List.getElem?_nil] at h'
    cases h'

#guard_axioms rowsHeld_call

end

end ProverX64V3Clmul.Execute.ExecOnce
