module

public import ProverAsm.Layout.FillJob.Keccak.RowWalksWinG
public import ProverAsm.Layout.FillJob.Keccak.RowWalksWinI
public import ProverAsm.Layout.FillJob.Keccak.RowCuts
public import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.EdgeFast
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Layout.FillJob.Keccak.RowCuts

/-!
# `KECCAK`'s block closure: the rows' walks, the windows, the `memcpy`s' returns

One walk from each of these cuts of `Keccak.RowCuts`. Each ends at cuts, at the calls of `clmul`, `memcpy` (through
the GOT) and `OnceLock::initialize`, or at the panics' calls. The `r[]` `g_at`s' walks are
`RowWalksWinG`'s (the loads of `gpow[i]`) and `RowWalksWinI`'s (`OnceLock::initialize`'s returns).

Then each leaf at a cut, an edge (`edgeOk2`), checked here with the walks' states (`edge_A_B_j`, `j` the leaf's
state), under the ghosts `kσ` gives, in the fast form (`edgeOk2_of_edgeOkF`).
-/

namespace ProverAsm.Layout.FillJob.Keccak

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Layout.FillJob.Block (pOf)

set_option Elab.async false

@[expose] public section

sym_walk wrWin := run code jt cuts rWin.i rWin.S
sym_walk wrWi := run code jt cuts rWi.i (withWin rWi.S)
sym_walk wrWo := run code jt cuts rWo.i (withWin rWo.S)
sym_walk wrC2 := run code jt cuts rC2.i rC2.S

/-! ## The edges: each leaf at a cut, under the ghosts `kσ` gives (`Keccak.RowCuts`) -/

theorem edge_rWin_rWi_0 : edgeOk2 (kσ rWin rWi wrWin.S0) rWin rWi (pOf edgeCap rWin rWi) wrWin.S0 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem edge_rWi_rWo_0 : edgeOk2 (kσ rWi rWo wrWi.S0) rWi rWo (pOf edgeCap rWi rWo) wrWi.S0 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem edge_rC2_rGq0_0 : edgeOk2 (kσ rC2 rGq0 wrC2.S0) rC2 rGq0 (pOf edgeCap rC2 rGq0) wrC2.S0 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem edge_rC2_rGq0_3 : edgeOk2 (kσ rC2 rGq0 wrC2.S3) rC2 rGq0 (pOf edgeCap rC2 rGq0) wrC2.S3 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)
theorem edge_rC2_rTq0_6 : edgeOk2 (kσ rC2 rTq0 wrC2.S6) rC2 rTq0 (pOf edgeCap rC2 rTq0) wrC2.S6 dirtyAll = true :=
  edgeOk2_of_edgeOkF (k0 := 18) (by decide +kernel)

end

end ProverAsm.Layout.FillJob.Keccak
