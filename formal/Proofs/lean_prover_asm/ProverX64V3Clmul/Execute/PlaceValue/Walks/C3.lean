module

public import ProverX64V3Clmul.Execute.PlaceValue.WalkSet
public meta import ProverX64V3Clmul.Execute.PlaceValue.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Execute.KeccakPlaceValue
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `place_value` (x86-64): the walks of the cell `3`

`walks3`: the walks from the cuts of the cell `3` (`o = 6`, `2` cells) and their checks
(`OkAll`), decided by the kernel here, in the walks' own module.
-/

namespace ProverX64V3Clmul.Execute.PlaceValue

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.KeccakPlaceValue

set_option Elab.async false

sym_walk wEnt3 := run code (jumpTable code) cuts 0 (entryC 3).S
sym_walk wAllocA3 := run code (jumpTable code) cuts 24 (allocA 3).S
sym_walk wCpy3 := run code (jumpTable code) cuts 31 (cpy 3).S
sym_walk wBytes3 := run code (jumpTable code) cuts 32 (bytesC 3).S
sym_walk wAllocB3 := run code (jumpTable code) cuts 302 (allocB 3).S
sym_walk wCopy3 := run code (jumpTable code) cuts 304 (copyC 3).S
sym_walk wTail3 := run code (jumpTable code) cuts 357 (tailC 3).S

public section

theorem ok3 : OkAll 3 wEnt3.S0 wAllocA3.S1 wCpy3.S0 wBytes3.S0 wAllocB3.S1 wCopy3.S0
    wTail3.S0 := by
  unfold OkAll; decide +kernel

/-- The walks of the cell `3`. -/
@[expose] def walks3 : WalkSet 3 :=
  ⟨wEnt3.S0, wAllocA3.S0, wAllocA3.S1, wCpy3.S0, wBytes3.S0, wAllocB3.S0, wAllocB3.S1,
    wCopy3.S0, wTail3.S0, wEnt3, wAllocA3, wCpy3, wBytes3, wAllocB3, wCopy3, wTail3, ok3⟩

end

end ProverX64V3Clmul.Execute.PlaceValue
