module

public import ProverAsm.Layout.FillJob.Keccak.RowCuts
public import ProverAsm.Layout.FillJob.Keccak.RowStore
public import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.EdgeFast
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Layout.FillJob.Keccak.RowCuts

/-!
# `KECCAK`'s block closure: the rows' walks, the column stores

One walk from each of these cuts of `Keccak.RowCuts`. Each ends at cuts, at the calls of `clmul`, `memcpy` (through
the GOT) and `OnceLock::initialize`, or at the panics' calls.

Then each walk passes its check of `Keccak.RowStore`.

Part 3 of 4 of `ProverAsm.Layout.FillJob.Keccak.RowWalksStore`, split so that the parts build side by side; `ProverAsm.Layout.FillJob.Keccak.RowWalksStore` imports them.
-/

namespace ProverAsm.Layout.FillJob.Keccak

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Layout.FillJob.Block (pOf)

set_option Elab.async false

@[expose] public section

sym_walk wrS16 := run code jt cuts rS16.i rS16.S
sym_walk wrS17 := run code jt cuts rS17.i rS17.S
sym_walk wrS18 := run code jt cuts rS18.i rS18.S
sym_walk wrS19 := run code jt cuts rS19.i rS19.S
sym_walk wrS20 := run code jt cuts rS20.i rS20.S
sym_walk wrS21 := run code jt cuts rS21.i rS21.S
sym_walk wrS22 := run code jt cuts rS22.i rS22.S
sym_walk wrS23 := run code jt cuts rS23.i rS23.S
sym_walk wrS24 := run code jt cuts rS24.i rS24.S
theorem st_S16 : StChk rS16 rS17 [] (colL 65) 65 (stVs 65) := ⟨_, wrS16, by decide +kernel⟩
theorem st_S17 : StChk rS17 rS18 [] (colL 69) 69 (stVs 69) := ⟨_, wrS17, by decide +kernel⟩
theorem st_S18 : StChk rS18 rS19 [] (colL 73) 73 (stVs 73) := ⟨_, wrS18, by decide +kernel⟩
theorem st_S19 : StChk rS19 rS20 [] (colL 77) 77 (stVs 77) := ⟨_, wrS19, by decide +kernel⟩
theorem st_S20 : StChk rS20 rS21 [] (colL 81) 81 (stVs 81) := ⟨_, wrS20, by decide +kernel⟩
theorem st_S21 : StChk rS21 rS22 [] (colL 85) 85 (stVs 85) := ⟨_, wrS21, by decide +kernel⟩
theorem st_S22 : StChk rS22 rS23 [] (colL 89) 89 (stVs 89) := ⟨_, wrS22, by decide +kernel⟩
theorem st_S23 : StChk rS23 rS24 [] (colL 93) 93 (stVs 93) := ⟨_, wrS23, by decide +kernel⟩
theorem st_S24 : StChk rS24 rS25 [] (colL 97) 97 (stVs 97) := ⟨_, wrS24, by decide +kernel⟩

end

end ProverAsm.Layout.FillJob.Keccak
