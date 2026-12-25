module

public import ProverX64V3Clmul.Execute.PlaceValue.WalkSet
public meta import ProverX64V3Clmul.Execute.PlaceValue.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Execute.KeccakPlaceValue
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `place_value` (x86-64): the walks of the cell `2`

`walks2`: the walks from the cuts of the cell `2` (`o = 4`, `2` cells) and their checks
(`OkAll`), decided by the kernel here, in the walks' own module.
-/

namespace ProverX64V3Clmul.Execute.PlaceValue

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.KeccakPlaceValue

set_option Elab.async false

sym_walk wEnt2 := run code (jumpTable code) cuts 0 (entryC 2).S
sym_walk wAllocA2 := run code (jumpTable code) cuts 24 (allocA 2).S
sym_walk wCpy2 := run code (jumpTable code) cuts 31 (cpy 2).S
sym_walk wBytes2 := run code (jumpTable code) cuts 32 (bytesC 2).S
sym_walk wAllocB2 := run code (jumpTable code) cuts 302 (allocB 2).S
sym_walk wCopy2 := run code (jumpTable code) cuts 304 (copyC 2).S
sym_walk wTail2 := run code (jumpTable code) cuts 357 (tailC 2).S

public section

theorem ok2 : OkAll 2 wEnt2.S0 wAllocA2.S1 wCpy2.S0 wBytes2.S0 wAllocB2.S1 wCopy2.S0
    wTail2.S0 := by
  unfold OkAll; decide +kernel

/-- The walks of the cell `2`. -/
@[expose] def walks2 : WalkSet 2 :=
  ⟨wEnt2.S0, wAllocA2.S0, wAllocA2.S1, wCpy2.S0, wBytes2.S0, wAllocB2.S0, wAllocB2.S1,
    wCopy2.S0, wTail2.S0, wEnt2, wAllocA2, wCpy2, wBytes2, wAllocB2, wCopy2, wTail2, ok2⟩

end

end ProverX64V3Clmul.Execute.PlaceValue
