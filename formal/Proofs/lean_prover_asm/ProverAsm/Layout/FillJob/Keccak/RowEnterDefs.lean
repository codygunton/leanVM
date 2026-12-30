module

public import ProverAsm.Layout.FillJob.Keccak.BlockCuts

/-!
# `KECCAK`'s rows: the ghosts of an edge into the rows' head

The addresses of row `x`'s chunk header, of the row and of the trace's `KECCAK` rows, as an edge into the head gives
them to the base ghosts of regions 22, 23 and 21 (`enG`). `row_enter` evaluates them.
-/

namespace ProverAsm.Layout.FillJob.Keccak

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- The chunk header's address: the chunks' buffer `b`, the row `x` of the block. -/
def enCh (b x : Sym) : Sym :=
  let h := Sym.bin .shr .W64 (.bin .add .W64 x (.var 1083)) (.lit 14)
  .bin .add .W64 b (.bin .mul .W64 (.bin .add .W64 h (.bin .mul .W64 h (.lit 2))) (.lit 8))

/-- The word at `8` past the address `a`, in no region of the cut before. -/
def enLd (a : Sym) : Sym := .loadx 0 8 (.bin .sub .W64 a (.var 17)) 8

/-- The row's address: the chunk's buffer `b`, the row `x` of the block. -/
def enRw (b x : Sym) : Sym :=
  .bin .add .W64 b (.bin .mul .W64 (.bin .and .W32 (.bin .add .W64 x (.var 1083)) (.lit 16383)) (.lit 176))

/-- The trace's `KECCAK` rows' address. -/
def enRa : Sym := .bin .add .W64 (.var 42) (.lit 160)

/-- **The new ghosts of an edge into the head**: the row `x`, the chunks' buffer `cb`. -/
def enG (cb x : Sym) : List (Nat × Sym) := [(50, x), (25, enCh cb x), (26, enRw (enLd (enCh cb x)) x)]

end

end ProverAsm.Layout.FillJob.Keccak
