module

public import ProverAsm.Bus.X64.Sort.IpnKey.Key

/-!
# `(usize, F192)` elements

The 32-byte elements of `transpose_forward_ntt_sparse_ext`'s `nonzeros.sort_unstable_by_key(|&(p, _)| p)`
(`UsizeEAt`), ordered by their key, the `usize` at `0` (`ueKey`). `small_sort_general<(usize, F192)>` sorts them.
-/

namespace ProverAsm.Bus.X64.Sort

open ProverAsm.Statement.Commit ProverAsm.Contract.Sort IpnKey

@[expose] public section

/-- An element: `(usize, F192)`. -/
abbrev TE := Nat × LeanVM.Parameters.E

/-- The elements: `(usize, F192)`, by the `usize`. -/
def ueKey : KeyElem TE 32 0 where
  dflt := default
  At := UsizeEAt
  key x := x.1
  moves := usizeEAt_moves
  keyAt _ a _ h := by rw [off, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact h.1
  mapped := usizeEAt_mapped
  hko := by decide

end

end ProverAsm.Bus.X64.Sort
