module

public import ProverX64V3Clmul.Execute.PlaceValue.WalkSet
public meta import ProverX64V3Clmul.Execute.PlaceValue.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Execute.KeccakPlaceValue
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `place_value` (x86-64): the walks of the cell `6`

`walks6`: the walks from the cuts of the cell `6` (`o = 12`, `2` cells) and their checks
(`OkAll`), decided by the kernel here, in the walks' own module.
-/

namespace ProverX64V3Clmul.Execute.PlaceValue

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.KeccakPlaceValue

set_option Elab.async false

sym_walk wEnt6 := run code (jumpTable code) cuts 0 (entryC 6).S
sym_walk wAllocA6 := run code (jumpTable code) cuts 24 (allocA 6).S
sym_walk wCpy6 := run code (jumpTable code) cuts 31 (cpy 6).S
sym_walk wBytes6 := run code (jumpTable code) cuts 32 (bytesC 6).S
sym_walk wAllocB6 := run code (jumpTable code) cuts 302 (allocB 6).S
sym_walk wCopy6 := run code (jumpTable code) cuts 304 (copyC 6).S
sym_walk wTail6 := run code (jumpTable code) cuts 357 (tailC 6).S

public section

theorem ok6 : OkAll 6 wEnt6.S0 wAllocA6.S1 wCpy6.S0 wBytes6.S0 wAllocB6.S1 wCopy6.S0
    wTail6.S0 := by
  unfold OkAll; decide +kernel

/-- The walks of the cell `6`. -/
@[expose] def walks6 : WalkSet 6 :=
  ⟨wEnt6.S0, wAllocA6.S0, wAllocA6.S1, wCpy6.S0, wBytes6.S0, wAllocB6.S0, wAllocB6.S1,
    wCopy6.S0, wTail6.S0, wEnt6, wAllocA6, wCpy6, wBytes6, wAllocB6, wCopy6, wTail6, ok6⟩

end

end ProverX64V3Clmul.Execute.PlaceValue
