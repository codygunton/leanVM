module

public import ProverAsm.Layout.X64.Build.D1InlineCuts
public import Elf.X64.Sym.Cfg.Call2
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Layout.X64.Build.D1InlineCuts
public meta import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution

/-!
# `g_powers`' dispatch (D1): the head's walks and edge checks

- `wT` from `cT`: `IN_TASK` set (else `panic_fmt`, 1296), to `cD`, where `.LCPI325_0` becomes a region (`cDb`: its
  words and the statics' are the edge's facts, not the leaf's).
- `wD` from `cD`: the inline path (377, two leaves: fewer than `4097` words, fewer than two threads), or the
  publication (230).
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Prove.CpuProveExecution

set_option Elab.async false

@[expose] public section

sym_walk wT := run code jt cutsD cT.i cT.S
sym_walk wD := run code jt cutsD cD.i cD.S

/-- `cT` to `cD`: the constant's base, its label. -/
def σTD : List (Nat × Sym) := [(87, .label ".LCPI325_0")]

/-- `cT`'s walk's writes: the frame, `IN_TASK`. -/
def limT : List (Nat × Nat × Nat) := dirtyF ++ [(4, 0, 1)]

/-- The stop call's leaf (`panic_fmt` at 1296): RSP as at the start. -/
theorem stopsD_rsp : wT.S0.reg .rsp = some (.ptr 0 8) := by
  decide +kernel

/-- **`IN_TASK` set, to `cD`**: the constant new. -/
theorem wT_d_ok : edgeOk2 σTD cT cDb rLcpi0 wT.S1 limT = true ∧
    (cT.dirty ++ limT).all (covered σTD [] cT cDb) = true := by
  decide +kernel

/-- The inline path's edge's ghosts: task `0`. -/
def σDI : List (Nat × Sym) := [(93, .lit 0)]

/-- **The inline path**: fewer than `4097` words, or fewer than two threads, to the tasks' loop at task `0`; it writes
only the frame. -/
theorem wD_i_ok : edgeOk2 σDI cD c377 rD wD.S0 dirtyF = true ∧ (dirtyFD ++ dirtyF).all (covered σDI [] cD c377) = true :=
    by
  decide +kernel

/-- **The publication's start**: it writes only the frame. -/
theorem wD_p_ok : edgeOk2 [] cD cP rD wD.S1 dirtyF = true ∧ (dirtyFD ++ dirtyF).all (covered [] [] cD cP) = true := by
  decide +kernel

end

end ProverAsm.Layout.X64.Build
