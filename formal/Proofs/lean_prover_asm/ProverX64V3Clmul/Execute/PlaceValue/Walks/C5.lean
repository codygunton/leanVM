module

public import ProverX64V3Clmul.Execute.PlaceValue.WalkSet
public meta import ProverX64V3Clmul.Execute.PlaceValue.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Execute.KeccakPlaceValue
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `place_value` (x86-64): the walks of the cell `5`

`walks5`: the walks from the cuts of the cell `5` (`o = 10`, `2` cells) and their checks
(`OkAll`), decided by the kernel here, in the walks' own module.
-/

namespace ProverX64V3Clmul.Execute.PlaceValue

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.KeccakPlaceValue

set_option Elab.async false

sym_walk wEnt5 := run code (jumpTable code) cuts 0 (entryC 5).S
sym_walk wAllocA5 := run code (jumpTable code) cuts 24 (allocA 5).S
sym_walk wCpy5 := run code (jumpTable code) cuts 31 (cpy 5).S
sym_walk wBytes5 := run code (jumpTable code) cuts 32 (bytesC 5).S
sym_walk wAllocB5 := run code (jumpTable code) cuts 302 (allocB 5).S
sym_walk wCopy5 := run code (jumpTable code) cuts 304 (copyC 5).S
sym_walk wTail5 := run code (jumpTable code) cuts 357 (tailC 5).S

public section

theorem ok5 : OkAll 5 wEnt5.S0 wAllocA5.S1 wCpy5.S0 wBytes5.S0 wAllocB5.S1 wCopy5.S0
    wTail5.S0 := by
  unfold OkAll; decide +kernel

/-- The walks of the cell `5`. -/
@[expose] def walks5 : WalkSet 5 :=
  ⟨wEnt5.S0, wAllocA5.S0, wAllocA5.S1, wCpy5.S0, wBytes5.S0, wAllocB5.S0, wAllocB5.S1,
    wCopy5.S0, wTail5.S0, wEnt5, wAllocA5, wCpy5, wBytes5, wAllocB5, wCopy5, wTail5, ok5⟩

end

end ProverX64V3Clmul.Execute.PlaceValue
