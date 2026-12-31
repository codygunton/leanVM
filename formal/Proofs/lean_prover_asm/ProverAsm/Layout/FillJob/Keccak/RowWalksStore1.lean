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

Part 2 of 4 of `ProverAsm.Layout.FillJob.Keccak.RowWalksStore`, split so that the parts build side by side; `ProverAsm.Layout.FillJob.Keccak.RowWalksStore` imports them.
-/

namespace ProverAsm.Layout.FillJob.Keccak

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Layout.FillJob.Block (pOf)

set_option Elab.async false

@[expose] public section

sym_walk wrS8 := run code jt cuts rS8.i rS8.S
sym_walk wrS9 := run code jt cuts rS9.i rS9.S
sym_walk wrS10 := run code jt cuts rS10.i rS10.S
sym_walk wrS11 := run code jt cuts rS11.i rS11.S
sym_walk wrS12 := run code jt cuts rS12.i rS12.S
sym_walk wrS13 := run code jt cuts rS13.i rS13.S
sym_walk wrS14 := run code jt cuts rS14.i rS14.S
sym_walk wrS15 := run code jt cuts rS15.i rS15.S
theorem st_S8 : StChk rS8 rS9 [] (colL 33) 33 (stVs 33) := ⟨_, wrS8, by decide +kernel⟩
theorem st_S9 : StChk rS9 rS10 [] (colL 37) 37 (stVs 37) := ⟨_, wrS9, by decide +kernel⟩
theorem st_S10 : StChk rS10 rS11 [] (colL 41) 41 (stVs 41) := ⟨_, wrS10, by decide +kernel⟩
theorem st_S11 : StChk rS11 rS12 [] (colL 45) 45 (stVs 45) := ⟨_, wrS11, by decide +kernel⟩
theorem st_S12 : StChk rS12 rS13 [] (colL 49) 49 (stVs 49) := ⟨_, wrS12, by decide +kernel⟩
theorem st_S13 : StChk rS13 rS14 [] (colL 53) 53 (stVs 53) := ⟨_, wrS13, by decide +kernel⟩
theorem st_S14 : StChk rS14 rS15 [] (colL 57) 57 (stVs 57) := ⟨_, wrS14, by decide +kernel⟩
theorem st_S15 : StChk rS15 rS16 [] (colL 61) 61 (stVs 61) := ⟨_, wrS15, by decide +kernel⟩

end

end ProverAsm.Layout.FillJob.Keccak
