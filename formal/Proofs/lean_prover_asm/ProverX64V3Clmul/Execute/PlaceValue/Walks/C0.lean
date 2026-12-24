module

public import ProverX64V3Clmul.Execute.PlaceValue.WalkSet
public meta import ProverX64V3Clmul.Execute.PlaceValue.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Execute.KeccakPlaceValue
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `place_value` (x86-64): the walks of the cell `0`

`walks0`: the walks from the cuts of the cell `0` (`o = 0`, `2` cells) and their checks
(`OkAll`), decided by the kernel here, in the walks' own module.
-/

namespace ProverX64V3Clmul.Execute.PlaceValue

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.KeccakPlaceValue

set_option Elab.async false

sym_walk wEnt0 := run code (jumpTable code) cuts 0 (entryC 0).S
sym_walk wAllocA0 := run code (jumpTable code) cuts 24 (allocA 0).S
sym_walk wCpy0 := run code (jumpTable code) cuts 31 (cpy 0).S
sym_walk wBytes0 := run code (jumpTable code) cuts 32 (bytesC 0).S
sym_walk wAllocB0 := run code (jumpTable code) cuts 302 (allocB 0).S
sym_walk wCopy0 := run code (jumpTable code) cuts 304 (copyC 0).S
sym_walk wTail0 := run code (jumpTable code) cuts 357 (tailC 0).S

public section

theorem ok0 : OkAll 0 wEnt0.S0 wAllocA0.S1 wCpy0.S0 wBytes0.S0 wAllocB0.S1 wCopy0.S0
    wTail0.S0 := by
  unfold OkAll; decide +kernel

/-- The walks of the cell `0`. -/
@[expose] def walks0 : WalkSet 0 :=
  ⟨wEnt0.S0, wAllocA0.S0, wAllocA0.S1, wCpy0.S0, wBytes0.S0, wAllocB0.S0, wAllocB0.S1,
    wCopy0.S0, wTail0.S0, wEnt0, wAllocA0, wCpy0, wBytes0, wAllocB0, wCopy0, wTail0, ok0⟩

end

end ProverX64V3Clmul.Execute.PlaceValue
