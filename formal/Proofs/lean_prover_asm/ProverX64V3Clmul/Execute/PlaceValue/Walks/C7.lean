module

public import ProverX64V3Clmul.Execute.PlaceValue.WalkSet
public meta import ProverX64V3Clmul.Execute.PlaceValue.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Execute.KeccakPlaceValue
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `place_value` (x86-64): the walks of the cell `7`

`walks7`: the walks from the cuts of the cell `7` (`o = 14`, `3` cells) and their checks
(`OkAll`), decided by the kernel here, in the walks' own module.
-/

namespace ProverX64V3Clmul.Execute.PlaceValue

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.KeccakPlaceValue

set_option Elab.async false

sym_walk wEnt7 := run code (jumpTable code) cuts 0 (entryC 7).S
sym_walk wAllocA7 := run code (jumpTable code) cuts 24 (allocA 7).S
sym_walk wCpy7 := run code (jumpTable code) cuts 31 (cpy 7).S
sym_walk wBytes7 := run code (jumpTable code) cuts 32 (bytesC 7).S
sym_walk wAllocB7 := run code (jumpTable code) cuts 302 (allocB 7).S
sym_walk wCopy7 := run code (jumpTable code) cuts 304 (copyC 7).S
sym_walk wTail7 := run code (jumpTable code) cuts 357 (tailC 7).S

public section

theorem ok7 : OkAll 7 wEnt7.S0 wAllocA7.S1 wCpy7.S0 wBytes7.S0 wAllocB7.S1 wCopy7.S0
    wTail7.S0 := by
  unfold OkAll; decide +kernel

/-- The walks of the cell `7`. -/
@[expose] def walks7 : WalkSet 7 :=
  ⟨wEnt7.S0, wAllocA7.S0, wAllocA7.S1, wCpy7.S0, wBytes7.S0, wAllocB7.S0, wAllocB7.S1,
    wCopy7.S0, wTail7.S0, wEnt7, wAllocA7, wCpy7, wBytes7, wAllocB7, wCopy7, wTail7, ok7⟩

end

end ProverX64V3Clmul.Execute.PlaceValue
