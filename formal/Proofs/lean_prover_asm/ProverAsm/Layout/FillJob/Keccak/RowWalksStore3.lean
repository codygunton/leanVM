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

Part 4 of 4 of `ProverAsm.Layout.FillJob.Keccak.RowWalksStore`, split so that the parts build side by side; `ProverAsm.Layout.FillJob.Keccak.RowWalksStore` imports them.
-/

namespace ProverAsm.Layout.FillJob.Keccak

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Layout.FillJob.Block (pOf)

set_option Elab.async false

@[expose] public section

sym_walk wrS25 := run code jt cuts rS25.i rS25.S
sym_walk wrS26 := run code jt cuts rS26.i rS26.S
sym_walk wrS27 := run code jt cuts rS27.i rS27.S
sym_walk wrS28 := run code jt cuts rS28.i rS28.S
sym_walk wrS29 := run code jt cuts rS29.i rS29.S
sym_walk wrS30 := run code jt cuts rS30.i rS30.S
sym_walk wrS31 := run code jt cuts rS31.i rS31.S
sym_walk wrS32 := run code jt cuts rS32.i rS32.S
sym_walk wrS33 := run code jt cuts rS33.i rS33.S
theorem st_S25 : StChk rS25 rS26 [] (colL 101) 101 (stVs 101) := ⟨_, wrS25, by decide +kernel⟩
theorem st_S26 : StChk rS26 rS27 [] (colL 105) 105 (stVs 105) := ⟨_, wrS26, by decide +kernel⟩
theorem st_S27 : StChk rS27 rS28 [] (colL 109) 109 (stVs 109) := ⟨_, wrS27, by decide +kernel⟩
theorem st_S28 : StChk rS28 rS29 [] (colL 113) 113 (stVs 113) := ⟨_, wrS28, by decide +kernel⟩
theorem st_S29 : StChk rS29 rS30 [] (colL 117) 117 (stVs 117) := ⟨_, wrS29, by decide +kernel⟩
theorem st_S30 : StChk rS30 rS31 [] (colL 121) 121 (stVs 121) := ⟨_, wrS30, by decide +kernel⟩
theorem st_S31 : StChk rS31 rS32 [] (colL 125) 125 (stVs 125) := ⟨_, wrS31, by decide +kernel⟩
theorem st_S32 : StChk rS32 rS33 [] (colL 129) 129 (stVs 129) := ⟨_, wrS32, by decide +kernel⟩
theorem st_S33 : LastChk rS33 := ⟨_, wrS33, by decide +kernel⟩

end

end ProverAsm.Layout.FillJob.Keccak
