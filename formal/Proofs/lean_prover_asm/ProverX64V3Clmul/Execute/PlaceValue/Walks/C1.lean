module

public import ProverX64V3Clmul.Execute.PlaceValue.WalkSet
public meta import ProverX64V3Clmul.Execute.PlaceValue.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Execute.KeccakPlaceValue
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `place_value` (x86-64): the walks of the cell `1`

`walks1`: the walks from the cuts of the cell `1` (`o = 2`, `2` cells) and their checks
(`OkAll`), decided by the kernel here, in the walks' own module.
-/

namespace ProverX64V3Clmul.Execute.PlaceValue

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.KeccakPlaceValue

set_option Elab.async false

sym_walk wEnt1 := run code (jumpTable code) cuts 0 (entryC 1).S
sym_walk wAllocA1 := run code (jumpTable code) cuts 24 (allocA 1).S
sym_walk wCpy1 := run code (jumpTable code) cuts 31 (cpy 1).S
sym_walk wBytes1 := run code (jumpTable code) cuts 32 (bytesC 1).S
sym_walk wAllocB1 := run code (jumpTable code) cuts 302 (allocB 1).S
sym_walk wCopy1 := run code (jumpTable code) cuts 304 (copyC 1).S
sym_walk wTail1 := run code (jumpTable code) cuts 357 (tailC 1).S

public section

theorem ok1 : OkAll 1 wEnt1.S0 wAllocA1.S1 wCpy1.S0 wBytes1.S0 wAllocB1.S1 wCopy1.S0
    wTail1.S0 := by
  unfold OkAll; decide +kernel

/-- The walks of the cell `1`. -/
@[expose] def walks1 : WalkSet 1 :=
  ⟨wEnt1.S0, wAllocA1.S0, wAllocA1.S1, wCpy1.S0, wBytes1.S0, wAllocB1.S0, wAllocB1.S1,
    wCopy1.S0, wTail1.S0, wEnt1, wAllocA1, wCpy1, wBytes1, wAllocB1, wCopy1, wTail1, ok1⟩

end

end ProverX64V3Clmul.Execute.PlaceValue
