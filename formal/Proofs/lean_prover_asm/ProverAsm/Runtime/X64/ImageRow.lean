module

public import ProverAsm.Runtime.X64.FileFast
public import ProverAsm.Runtime.X64.KeyName

/-! # The rows of an image's objects, as the objects -/

namespace ProverAsm.Runtime.X64

@[expose] public section

def tabF (r : Nat × List UInt8) : Kraken.Label × List UInt8 := (strK r.1, r.2)
def partF (r : Nat × Nat × List UInt8) : Kraken.Label × Nat × List UInt8 := (strK r.1, r.2)
def slotF (r : Nat × Nat × Nat) : Kraken.Label × Nat × Kraken.Label := (strK r.1, r.2.1, strK r.2.2)
def jumpF (r : Nat × List Nat) : Kraken.Label × List Kraken.Label := (strK r.1, r.2.map strK)
def cellF (r : Nat × Nat) : Kraken.Label × Nat := (strK r.1, r.2)

end

public section

/-- A list is its pieces of `s` elements: the piece `i`, and the rest. -/
theorem piece {α β : Type} {F : β → α} {L : List α} {s i : Nat} {r rs : List β} (h : (L.drop (i * s)).take s = r.map F)
    (h' : L.drop ((i + 1) * s) = rs.map F) : L.drop (i * s) = (r ++ rs).map F := by
  rw [List.map_append, ← h, ← h', Nat.succ_mul, ← List.drop_drop, List.take_append_drop]

/-- A test of a list, from the tests of its two parts. -/
theorem all_pieces {α : Type} {p : α → Bool} {a b : List α} (h : a.all p = true) (h' : b.all p = true) : (a ++ b).all p = true := by
  rw [List.all_append, h, h']
  rfl

end

end ProverAsm.Runtime.X64
