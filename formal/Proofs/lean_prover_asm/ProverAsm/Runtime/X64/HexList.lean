module

public import Mathlib.Init

/-!
# Lists as one hexadecimal number

A generated literal with many small numbers is quicker to read as one number: the elaborator makes one node in the place of one for each element. The
digits have the list's order. The rest of the list does not depend on an evaluated element, so the kernel holds no chain of shifts.
-/

namespace ProverAsm.Runtime.X64

@[expose] public section

/-- The last `n` hexadecimal digits of `x`. -/
def hexL (x : Nat) : Nat → List Nat
  | 0 => []
  | n + 1 => Nat.land (Nat.shiftRight x (Nat.mul 4 n)) 15 :: hexL x n

/-- The last `n` bytes of `x`. -/
def hexB (x : Nat) : Nat → List UInt8
  | 0 => []
  | n + 1 => UInt8.ofNat (Nat.land (Nat.shiftRight x (Nat.mul 8 n)) 255) :: hexB x n

end

end ProverAsm.Runtime.X64
