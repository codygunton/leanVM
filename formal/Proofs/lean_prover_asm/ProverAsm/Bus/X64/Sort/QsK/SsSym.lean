module

public import Elf.X64.Sym.Cfg.Cut2

/-!
# The small sort inlined in a quicksort: the terms its checks name

The small sorts' edges (`QsK.SsUU`, `QsK.SsRng`) are checked by the kernel to give the ghosts a list states
(`gsOk`, read back by `sv_of_gsOk`), in the terms below.
-/

namespace ProverAsm.Bus.X64.Sort.QsK.Ss

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- `σ` gives the ghosts `l`. -/
def gsOk (σ : List (Nat × Sym)) (l : List (Nat × Sym)) : Bool := l.all fun q => sv σ q.1 == q.2

theorem sv_of_gsOk {σ l : List (Nat × Sym)} (h : gsOk σ l = true) {j : Nat} {x : Sym} (hj : (j, x) ∈ l) :
    sv σ j = x := by
  have := List.all_eq_true.mp h _ hj
  simpa using this

/-- `x + c`. -/
abbrev addL (x : Sym) (c : Nat) : Sym := .bin .add .W64 x (.lit c)

/-- `c + x`. -/
abbrev addC (c : Nat) (x : Sym) : Sym := .bin .add .W64 (.lit c) x

/-- `16 x` of `x`'s low 32 bits. -/
abbrev sh4w (x : Sym) : Sym := .bin .shl .W32 (.un .trunc .W32 x) (.lit 4)

/-- Word `w` of an element at byte `o` of region `r`. -/
abbrev ldw (r o w : Nat) : Sym := .load r (o + 8 * w) 8

/-- The bytes the `sort8_stable` calls write, in a frame of `F` bytes: from the scratch, `824` below the entry's
RSP, to the frame's top. -/
def clim8 (F : Nat) : List (Nat × Nat × Nat) := [(0, F - 824, F - 48)]

/-- Word `w` of the element at byte `o` plus the index `i` of region `r`. -/
def kx (r o : Nat) (i : Sym) (w : Nat) : Sym := .loadx r (o + 8 * w) i 8

/-- Word `w` of the element at region `x`'s base if `c`, else at `y`'s. -/
abbrev selW (c : SBool) (x y w : Nat) : Sym := .ite c (ldw x 0 w) (ldw y 0 w)

/-- `tmp`'s words, ghosts 26 and 27. -/
abbrev tmpS (w : Nat) : Sym := if w = 0 then .var 26 else .var 27

/-- The ghosts the cuts keep. -/
abbrev idG (l : List Nat) : List (Nat × Sym) := l.map fun j => (j, .var j)

/-- `-16`, `-32`. -/
abbrev m16 : Nat := 2 ^ 64 - 16
abbrev m32 : Nat := 2 ^ 64 - 32

end

end ProverAsm.Bus.X64.Sort.QsK.Ss
