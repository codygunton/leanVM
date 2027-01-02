module

public import ProverX64V3Clmul.Whir.LanesDot.Cuts
public import Bridge.ProverX64V3Clmul.Code.Whir.WhirLanesDot
public import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Whir.LanesDot.Cuts
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.Whir.WhirLanesDot

/-!
# `whir_lanes::dot`: its walks (x86-64)
-/

namespace ProverX64V3Clmul.Whir.LanesDot

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Whir.WhirLanesDot

set_option Elab.async false

public section

sym_walk_shared wE := run WhirLanesDot.code (jumpTable WhirLanesDot.code) cuts entry.i entry.S
sym_walk_shared w23 := run WhirLanesDot.code (jumpTable WhirLanesDot.code) cuts c23.i c23.S
sym_walk_shared w50 := run WhirLanesDot.code (jumpTable WhirLanesDot.code) cuts m50.i m50.S
sym_walk_shared w74 := run WhirLanesDot.code (jumpTable WhirLanesDot.code) cuts m74.i m74.S
sym_walk_shared w98 := run WhirLanesDot.code (jumpTable WhirLanesDot.code) cuts m98.i m98.S
sym_walk_shared w122 := run WhirLanesDot.code (jumpTable WhirLanesDot.code) cuts m122.i m122.S
sym_walk_shared w151 := run WhirLanesDot.code (jumpTable WhirLanesDot.code) cuts c151.i c151.S
sym_walk_shared w167 := run WhirLanesDot.code (jumpTable WhirLanesDot.code) cuts c167.i c167.S
sym_walk_shared t0 := run WhirLanesDot.code (jumpTable WhirLanesDot.code) cuts (tc 0).i (tc 0).S
sym_walk_shared t1 := run WhirLanesDot.code (jumpTable WhirLanesDot.code) cuts (tc 1).i (tc 1).S
sym_walk_shared t2 := run WhirLanesDot.code (jumpTable WhirLanesDot.code) cuts (tc 2).i (tc 2).S
sym_walk_shared t3 := run WhirLanesDot.code (jumpTable WhirLanesDot.code) cuts (tc 3).i (tc 3).S
sym_walk_shared t4 := run WhirLanesDot.code (jumpTable WhirLanesDot.code) cuts (tc 4).i (tc 4).S
sym_walk_shared t5 := run WhirLanesDot.code (jumpTable WhirLanesDot.code) cuts (tc 5).i (tc 5).S
sym_walk_shared t6 := run WhirLanesDot.code (jumpTable WhirLanesDot.code) cuts (tc 6).i (tc 6).S
sym_walk_shared w404 := run WhirLanesDot.code (jumpTable WhirLanesDot.code) cuts c404.i c404.S

end

end ProverX64V3Clmul.Whir.LanesDot
