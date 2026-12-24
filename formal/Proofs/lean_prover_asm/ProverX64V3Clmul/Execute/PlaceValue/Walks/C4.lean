module

public import ProverX64V3Clmul.Execute.PlaceValue.WalkSet
public meta import ProverX64V3Clmul.Execute.PlaceValue.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Execute.KeccakPlaceValue
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `place_value` (x86-64): the walks of the cell `4`

`walks4`: the walks from the cuts of the cell `4` (`o = 8`, `2` cells) and their checks
(`OkAll`), decided by the kernel here, in the walks' own module.
-/

namespace ProverX64V3Clmul.Execute.PlaceValue

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.KeccakPlaceValue

set_option Elab.async false

sym_walk wEnt4 := run code (jumpTable code) cuts 0 (entryC 4).S
sym_walk wAllocA4 := run code (jumpTable code) cuts 24 (allocA 4).S
sym_walk wCpy4 := run code (jumpTable code) cuts 31 (cpy 4).S
sym_walk wBytes4 := run code (jumpTable code) cuts 32 (bytesC 4).S
sym_walk wAllocB4 := run code (jumpTable code) cuts 302 (allocB 4).S
sym_walk wCopy4 := run code (jumpTable code) cuts 304 (copyC 4).S
sym_walk wTail4 := run code (jumpTable code) cuts 357 (tailC 4).S

public section

theorem ok4 : OkAll 4 wEnt4.S0 wAllocA4.S1 wCpy4.S0 wBytes4.S0 wAllocB4.S1 wCopy4.S0
    wTail4.S0 := by
  unfold OkAll; decide +kernel

/-- The walks of the cell `4`. -/
@[expose] def walks4 : WalkSet 4 :=
  ⟨wEnt4.S0, wAllocA4.S0, wAllocA4.S1, wCpy4.S0, wBytes4.S0, wAllocB4.S0, wAllocB4.S1,
    wCopy4.S0, wTail4.S0, wEnt4, wAllocA4, wCpy4, wBytes4, wAllocB4, wCopy4, wTail4, ok4⟩

end

end ProverX64V3Clmul.Execute.PlaceValue
