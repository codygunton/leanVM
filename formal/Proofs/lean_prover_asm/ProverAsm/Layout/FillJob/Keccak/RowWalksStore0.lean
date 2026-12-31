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

Part 1 of 4 of `ProverAsm.Layout.FillJob.Keccak.RowWalksStore`, split so that the parts build side by side; `ProverAsm.Layout.FillJob.Keccak.RowWalksStore` imports them.
-/

namespace ProverAsm.Layout.FillJob.Keccak

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Layout.FillJob.Block (pOf)

set_option Elab.async false

@[expose] public section

sym_walk wrC3 := run code jt cuts rC3.i rC3.S
sym_walk wrS0 := run code jt cuts rS0.i rS0.S
sym_walk wrS1 := run code jt cuts rS1.i rS1.S
sym_walk wrS2 := run code jt cuts rS2.i rS2.S
sym_walk wrS3 := run code jt cuts rS3.i rS3.S
sym_walk wrS4 := run code jt cuts rS4.i rS4.S
sym_walk wrS5 := run code jt cuts rS5.i rS5.S
sym_walk wrS6 := run code jt cuts rS6.i rS6.S
sym_walk wrS7 := run code jt cuts rS7.i rS7.S
theorem st_C3 : StChk rC3 rS0 c3T [] 0 [.var 1056] := ⟨_, wrC3, by decide +kernel⟩
theorem st_S0 : StChk rS0 rS1 [] (colL 1) 1 (stVs 1) := ⟨_, wrS0, by decide +kernel⟩
theorem st_S1 : StChk rS1 rS2 [] (colL 5) 5 (stVs 5) := ⟨_, wrS1, by decide +kernel⟩
theorem st_S2 : StChk rS2 rS3 [] (colL 9) 9 (stVs 9) := ⟨_, wrS2, by decide +kernel⟩
theorem st_S3 : StChk rS3 rS4 [] (colL 13) 13 (stVs 13) := ⟨_, wrS3, by decide +kernel⟩
theorem st_S4 : StChk rS4 rS5 [] (colL 17) 17 (stVs 17) := ⟨_, wrS4, by decide +kernel⟩
theorem st_S5 : StChk rS5 rS6 [] (colL 21) 21 (stVs 21) := ⟨_, wrS5, by decide +kernel⟩
theorem st_S6 : StChk rS6 rS7 [] (colL 25) 25 (stVs 25) := ⟨_, wrS6, by decide +kernel⟩
theorem st_S7 : StChk rS7 rS8 [] (colL 29) 29 (stVs 29) := ⟨_, wrS7, by decide +kernel⟩

end

end ProverAsm.Layout.FillJob.Keccak
