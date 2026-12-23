module

public import ProverAsm.Bus.X64.Sort.QsK.SsRng.Picks
public import ProverAsm.Bus.X64.Sort.QsK.Edges
public import Elf.X64.Sym.Cfg.Call2
public import Bridge.ProverX64V3Clmul.Code.Bus.Closure10Closure2Closure05
public import Elf.X64.Sym.WalkCmd
public import ProverAsm.Bus.X64.Sort.QsK.SsSym
public import ProverAsm.Bus.X64.Sort.SmallP.Mem
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Sort.QsK.SsRng.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Bus.Closure10Closure2Closure05

/-!
# `quicksort<Range<usize>>`'s small sort: its walks and their checks

Each cut's walk (`sym_walk`) and, by the kernel on the walks' states, each edge's check (`edgeOk2`), the
`sort8_stable` calls' (`callOk2`, the callee writing the frame below its pushes, `clim8`) and the returns'
(`exitOk`); the ghosts each edge gives (`gsOk`). The edges `top285 → s8`, `top388 → s2` and `topRp → rp` run no code: they place the born regions of
the cut the frame's top reaches. The leaves at the panic block (`panicI`) have no check: the facts rule them out.
-/

namespace ProverAsm.Bus.X64.Sort.QsK.SsRng

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Bus.Closure10Closure2Closure05
open ProverAsm.Bus.X64.Sort.QsK.Ss
open ProverAsm.Bus.X64.Sort.SmallP (cpB)

set_option Elab.async false

@[expose] public section

sym_walk wSs := run code rngJt cutsS (ss rng).i (ss rng).S

sym_walk w26 := run code rngJt cutsS c26.i c26.S

sym_walk w34 := run code rngJt cutsS c34.i c34.S

sym_walk wS8 := run code rngJt cutsS s8.i s8.S

sym_walk wQ1 := run code rngJt cutsS q1.i q1.S

sym_walk wQ2 := run code rngJt cutsS q2.i q2.S

sym_walk wS2 := run code rngJt cutsS s2.i s2.S

sym_walk wLp := run code rngJt cutsS lp.i lp.S

sym_walk wLa := run code rngJt cutsS la.i la.S

sym_walk wLb := run code rngJt cutsS lb.i lb.S

sym_walk wLz := run code rngJt cutsS lz.i lz.S

sym_walk wRp := run code rngJt cutsS rp.i rp.S

sym_walk wRa := run code rngJt cutsS ra.i ra.S

sym_walk wRb := run code rngJt cutsS rb.i rb.S

sym_walk wRz := run code rngJt cutsS rz.i rz.S

sym_walk wMg := run code rngJt cutsS mg.i mg.S

sym_walk wOd := run code rngJt cutsS od.i od.S

/-! ## The checks, by the kernel on the walks' states -/

theorem okSsT388 : edgeOk2 (σOf t388 wSs.S1) (ss rng) t388 1 wSs.S1 (limOf (ss rng)) = true := by decide +kernel

theorem okSsT285 : edgeOk2 (σOf t285 wSs.S1) (ss rng) t285 1 wSs.S1 (limOf (ss rng)) = true := by decide +kernel

theorem okSsRet : exitOk rng.F (ss rng).toCut wSs.S0 (.var 16) (limOf (ss rng)) = true := by decide +kernel

theorem okSs26 : callOk2 (σOf c26 wSs.S2) [] [] (ss rng) c26 1 wSs.S2 (limOf (ss rng)) (clim8 rng.F) [] = true := by
  decide +kernel

theorem ok2634 : callOk2 (σOf c34 w26.S0) [] [] c26 c34 1 w26.S0 (limOf c26) (clim8 rng.F) [] = true := by
  decide +kernel

theorem ok34Lp : edgeOk2 (σOf tLp w34.S0) c34 tLp 1 w34.S0 (limOf c34) = true := by decide +kernel

theorem ok34Rp : edgeOk2 (σOf tRp w34.S0) c34 tRp 1 w34.S0 (limOf c34) = true := by decide +kernel

theorem okTS2 : edgeOk2 (σOf s2 top388.S) top388 s2 1 top388.S [] = true := by decide +kernel

theorem okTS8 : edgeOk2 (σOf s8 top285.S) top285 s8 1 top285.S [] = true := by decide +kernel

theorem okTRp : edgeOk2 (σOf rp topRp.S) topRp rp 1 topRp.S [] = true := by decide +kernel

theorem okS8Q1 : edgeOk2 (σOf q1 wS8.S0) s8 q1 1 wS8.S0 (limOf s8) = true := by decide +kernel

theorem okQ1Q2 : edgeOk2 (σOf q2 wQ1.S0) q1 q2 1 wQ1.S0 (limOf q1) = true := by decide +kernel

theorem okQ2Lp : edgeOk2 (σOf lp wQ2.S0) q2 lp 1 wQ2.S0 (limOf q2) = true := by decide +kernel

theorem okQ2Rp : edgeOk2 (σOf rp wQ2.S0) q2 rp 1 wQ2.S0 (limOf q2) = true := by decide +kernel

theorem okS2Rp : edgeOk2 (σOf rp wS2.S0) s2 rp 1 wS2.S0 (limOf s2) = true := by decide +kernel

theorem okS2Lp : edgeOk2 (σOf lp wS2.S0) s2 lp 1 wS2.S0 (limOf s2) = true := by decide +kernel

theorem okLpLa : edgeOk2 (σOf la wLp.S0) lp la 1 wLp.S0 (limOf lp) = true := by decide +kernel

theorem okLaRp : edgeOk2 (σOf rp wLa.S0) la rp 1 wLa.S0 (limOf la) = true := by decide +kernel

theorem okLaLa : edgeOk2 (σOf la wLa.S0) la la 1 wLa.S0 (limOf la) = true := by decide +kernel

theorem okLaLb : edgeOk2 (σOf lb wLa.S1) la lb 1 wLa.S1 (limOf la) = true := by decide +kernel

theorem okLbLz : edgeOk2 (σOf lz wLb.S0) lb lz 1 wLb.S0 (limOf lb) = true := by decide +kernel

theorem okLbLb : edgeOk2 (σOf lb wLb.S1) lb lb 1 wLb.S1 (limOf lb) = true := by decide +kernel

theorem okLbRp : edgeOk2 (σOf rp wLb.S2) lb rp 1 wLb.S2 (limOf lb) = true := by decide +kernel

theorem okLbLa : edgeOk2 (σOf la wLb.S2) lb la 1 wLb.S2 (limOf lb) = true := by decide +kernel

theorem okLzRp : edgeOk2 (σOf rp wLz.S0) lz rp 1 wLz.S0 (limOf lz) = true := by decide +kernel

theorem okLzLa : edgeOk2 (σOf la wLz.S0) lz la 1 wLz.S0 (limOf lz) = true := by decide +kernel

theorem okRpMg : edgeOk2 (σOf mg wRp.S0) rp mg 1 wRp.S0 (limOf rp) = true := by decide +kernel

theorem okRpRa : edgeOk2 (σOf ra wRp.S1) rp ra 1 wRp.S1 (limOf rp) = true := by decide +kernel

theorem okRaMg : edgeOk2 (σOf mg wRa.S0) ra mg 1 wRa.S0 (limOf ra) = true := by decide +kernel

theorem okRaRa : edgeOk2 (σOf ra wRa.S1) ra ra 1 wRa.S1 (limOf ra) = true := by decide +kernel

theorem okRaRb : edgeOk2 (σOf rb wRa.S2) ra rb 1 wRa.S2 (limOf ra) = true := by decide +kernel

theorem okRbRz : edgeOk2 (σOf rz wRb.S0) rb rz 1 wRb.S0 (limOf rb) = true := by decide +kernel

theorem okRbRb : edgeOk2 (σOf rb wRb.S1) rb rb 1 wRb.S1 (limOf rb) = true := by decide +kernel

theorem okRbMg : edgeOk2 (σOf mg wRb.S2) rb mg 1 wRb.S2 (limOf rb) = true := by decide +kernel

theorem okRbRa : edgeOk2 (σOf ra wRb.S3) rb ra 1 wRb.S3 (limOf rb) = true := by decide +kernel

theorem okRzMg : edgeOk2 (σOf mg wRz.S0) rz mg 1 wRz.S0 (limOf rz) = true := by decide +kernel

theorem okRzRa : edgeOk2 (σOf ra wRz.S1) rz ra 1 wRz.S1 (limOf rz) = true := by decide +kernel

theorem okMgOd0 : edgeOk2 (σOf od wMg.S0) mg od 1 wMg.S0 (limOf mg) = true := by decide +kernel

theorem okMgMg0 : edgeOk2 (σOf mg wMg.S0) mg mg 1 wMg.S0 (limOf mg) = true := by decide +kernel

theorem okMgOd1 : edgeOk2 (σOf od wMg.S1) mg od 1 wMg.S1 (limOf mg) = true := by decide +kernel

theorem okMgMg1 : edgeOk2 (σOf mg wMg.S1) mg mg 1 wMg.S1 (limOf mg) = true := by decide +kernel

theorem okMgOd2 : edgeOk2 (σOf od wMg.S2) mg od 1 wMg.S2 (limOf mg) = true := by decide +kernel

theorem okMgMg2 : edgeOk2 (σOf mg wMg.S2) mg mg 1 wMg.S2 (limOf mg) = true := by decide +kernel

theorem okMgOd3 : edgeOk2 (σOf od wMg.S3) mg od 1 wMg.S3 (limOf mg) = true := by decide +kernel

theorem okMgMg3 : edgeOk2 (σOf mg wMg.S3) mg mg 1 wMg.S3 (limOf mg) = true := by decide +kernel

theorem okOdRet1 : exitOk F' od.toCut wOd.S1 (.var 16) (limOf od) = true := by decide +kernel

theorem okOdRet2 : exitOk F' od.toCut wOd.S2 (.var 16) (limOf od) = true := by decide +kernel

theorem okOdRet4 : exitOk F' od.toCut wOd.S4 (.var 16) (limOf od) = true := by decide +kernel

theorem okOdRet7 : exitOk F' od.toCut wOd.S7 (.var 16) (limOf od) = true := by decide +kernel


/-! ## The ghosts each edge gives -/

/-- Into the merge: the fronts (`35` the right run's at `x`), the backs, the output's ends, `h` steps left. -/
abbrev gMgX (x : Sym) : List (Nat × Sym) :=
  idG [20, 21] ++ [(41, .var 31), (35, x), (36, .ptr 0 (-776)), (37, .var 20), (38, addL (spAdd (sh4 (.var 21))) 16),
    (39, addL x m16), (40, addC m16 (.bin .add .W64 (.var 20) (sh4 (.var 21)))), (42, .ptr 0 (-800))]

/-- Into the left half's head of the next step. -/
abbrev gLaN : List (Nat × Sym) :=
  idG [20, 21, 31, 30, 32] ++ [(22, (addL (.var 22) 1)),
    (29, (addC 16 (.var 29))), (23, (.bin .add .W64 (.var 20) (sh4 (addL (.var 22) 1)))),
    (24, (addL (spAdd (sh4 (addL (.var 22) 1))) 16))]

/-- Into the right half's head of the next step. -/
abbrev gRaN : List (Nat × Sym) :=
  idG [20, 21, 31, 32, 33, 34] ++ [(22, (addL (.var 22) 1)),
    (29, (addC 16 (.var 29))), (23, (.bin .add .W64 (.var 33) (sh4 (addL (.var 22) 1)))),
    (24, (addL (.bin .add .W64 (.var 34) (sh4 (addL (.var 22) 1))) m16)), (42, (.ptr 0 (-800)))]

/-- Into the right half's insertion from the left half's end, the spill born. -/
abbrev gRpN : List (Nat × Sym) := idG [20, 21, 31, 30, 32] ++ [(42, (.ptr 0 (-800)))]


theorem gSsT388 : gsOk (σOf t388 wSs.S1) (idG [20, 21] ++ [(31, hS)]) := by decide +kernel

theorem gSsT285 : gsOk (σOf t285 wSs.S1) (idG [20, 21] ++ [(31, hS)]) := by decide +kernel

theorem gSs26 : gsOk (σOf c26 wSs.S2) (idG [20, 21]) := by decide +kernel

theorem g_2634 : gsOk (σOf c34 w26.S0) (idG [20, 21]) := by decide +kernel

theorem g_34L : gsOk (σOf tLp w34.S0) (idG [20, 21] ++ [(31, hS), (30, (.lit 8)),
    (32, (.bin .sub .W64 (.var 21) hS))]) := by decide +kernel

theorem g_34R : gsOk (σOf tRp w34.S0) (idG [20, 21] ++ [(31, hS), (30, (.lit 8)),
    (32, (.bin .sub .W64 (.var 21) hS))]) := by decide +kernel

theorem gTS2 : gsOk (σOf s2 top388.S) (idG [20, 21, 31] ++ [(25, (.bin .add .W64 (.var 20) (sh4 (.var 31)))),
    (26, (.ptr 0 (-776))), (27, (addL (spAdd (sh4 (.var 31))) 32))]) := by decide +kernel

theorem gTS8 : gsOk (σOf s8 top285.S) (idG [20, 21, 31]) := by decide +kernel

theorem gTRp : gsOk (σOf rp topRp.S) gRpN := by decide +kernel

theorem gQ2Lp : gsOk (σOf lp wQ2.S0) (idG [20, 21, 31] ++ [(30, (.lit 4)),
    (32, (.bin .sub .W64 (.var 21) (.var 31)))]) := by decide +kernel

theorem gQ2Rp : gsOk (σOf rp wQ2.S0) (idG [20, 21, 31] ++ [(30, (.lit 4)), (32, (.bin .sub .W64 (.var 21) (.var 31))),
    (42, (.ptr 0 (-800)))]) := by decide +kernel

theorem gS2Rp : gsOk (σOf rp wS2.S0) (idG [20, 21, 31] ++ [(30, (.lit 1)), (32, (.bin .sub .W64 (.var 21) (.var 31))),
    (42, (.ptr 0 (-800)))]) := by decide +kernel

theorem gS2Lp : gsOk (σOf lp wS2.S0) (idG [20, 21, 31] ++ [(30, (.lit 1)),
    (32, (.bin .sub .W64 (.var 21) (.var 31)))]) := by decide +kernel

theorem gLpLa : gsOk (σOf la wLp.S0) (idG [20, 21, 31, 30, 32] ++ [(22, (.var 30)),
    (29, (.bin .shl .W32 (.un .trunc .W32 (.var 30)) (.lit 4))), (23, (.bin .add .W64 (.var 20) (sh4 (.var 30)))),
    (24, (addL (spAdd (sh4 (.var 30))) 16))]) := by decide +kernel

theorem gLaRp : gsOk (σOf rp wLa.S0) gRpN := by decide +kernel

theorem gLaLa : gsOk (σOf la wLa.S0) gLaN := by decide +kernel

theorem gLaLb : gsOk (σOf lb wLa.S1) (idG [20, 21, 31, 30, 32, 22, 29] ++ [(25, (.var 29)), (26, (.load 1 0 8)),
    (27, (.load 1 8 8)), (24, (spAdd (.var 29)))]) := by decide +kernel

theorem gLbLz : gsOk (σOf lz wLb.S0) (idG [20, 21, 31, 30, 32, 22, 29, 26, 27] ++ [(24, (.ptr 0 (-776)))]) := by
  decide +kernel

theorem gLbLb : gsOk (σOf lb wLb.S1) (idG [20, 21, 31, 30, 32, 22, 29, 26, 27] ++ [(25, (addL (.var 25) m16)),
    (24, (spAdd (addL (.var 25) m16)))]) := by decide +kernel

theorem gLbRp : gsOk (σOf rp wLb.S2) gRpN := by decide +kernel

theorem gLbLa : gsOk (σOf la wLb.S2) gLaN := by decide +kernel

theorem gLzRp : gsOk (σOf rp wLz.S0) gRpN := by decide +kernel

theorem gLzLa : gsOk (σOf la wLz.S0) gLaN := by decide +kernel

theorem gRpMg : gsOk (σOf mg wRp.S0) (gMgX (addC 32 (spAdd (sh4 (.var 31))))) := by decide +kernel

theorem gRpRa : gsOk (σOf ra wRp.S1) (idG [20, 21, 31, 32] ++ [(22, (.var 30)),
    (33, (.bin .add .W64 (.var 20) (sh4 (.var 31)))), (34, (addC 32 (spAdd (sh4 (.var 31))))),
    (29, (.bin .shl .W32 (.un .trunc .W32 (.var 30)) (.lit 4))),
    (23, (.bin .add .W64 (.bin .add .W64 (.var 20) (sh4 (.var 31))) (sh4 (.var 30)))),
    (24, (addL (.bin .add .W64 (addC 32 (spAdd (sh4 (.var 31)))) (sh4 (.var 30))) m16)), (42, (.ptr 0 (-800)))]) := by
  decide +kernel

theorem gRaMg : gsOk (σOf mg wRa.S0) (gMgX (.var 34)) := by decide +kernel

theorem gRaRa : gsOk (σOf ra wRa.S1) gRaN := by decide +kernel

theorem gRaRb : gsOk (σOf rb wRa.S2) (idG [20, 21, 31, 22, 32, 33, 34, 29] ++ [(25, (.var 29)), (26, (.load 1 0 8)),
    (27, (.load 1 8 8)), (24, (addL (.bin .add .W64 (.var 34) (.var 29)) m32)), (42, (.ptr 0 (-800)))]) := by
  decide +kernel

theorem gRbRz : gsOk (σOf rz wRb.S0) (idG [20, 21, 31, 22, 32, 33, 34, 29, 26, 27] ++ [(24, (.var 34)),
    (42, (.ptr 0 (-800)))]) := by decide +kernel

theorem gRbRb : gsOk (σOf rb wRb.S1) (idG [20, 21, 31, 22, 32, 33, 34, 29, 26, 27] ++ [(25, (addL (.var 25) m16)),
    (24, (addL (.bin .add .W64 (.var 34) (addL (.var 25) m16)) m32)), (42, (.ptr 0 (-800)))]) := by decide +kernel

theorem gRbMg : gsOk (σOf mg wRb.S2) (gMgX (.var 34)) := by decide +kernel

theorem gRbRa : gsOk (σOf ra wRb.S3) gRaN := by decide +kernel

theorem gRzMg : gsOk (σOf mg wRz.S0) (gMgX (.var 34)) := by decide +kernel

theorem gRzRa : gsOk (σOf ra wRz.S1) gRaN := by decide +kernel

/-! ## The elements each leaf of the frame's top stores, the bytes it writes -/

/-- `v[i]` (region 1) into the scratch's `[i]` (region 2's second element). -/
theorem cHead : cpB wLa.S0 2 16 16 (ldw 1 0) ∧ cpB wLa.S1 2 16 16 (ldw 1 0) ∧ cpB wRa.S0 2 16 16 (ldw 1 0) ∧
    cpB wRa.S1 2 16 16 (ldw 1 0) ∧ cpB wRa.S2 2 16 16 (ldw 1 0) := by decide +kernel

/-- The inner loop's move, `[p - 1]` to `[p]`, and `tmp` into the hole at `p - 1`. -/
theorem cHole : cpB wLb.S0 1 32 16 (ldw 1 16) ∧ cpB wLb.S1 1 32 16 (ldw 1 16) ∧ cpB wLb.S2 1 32 16 (ldw 1 16) ∧
    cpB wLb.S2 1 16 16 tmpS ∧ cpB wRb.S0 1 32 16 (ldw 1 16) ∧ cpB wRb.S1 1 32 16 (ldw 1 16) ∧
    cpB wRb.S2 1 32 16 (ldw 1 16) ∧ cpB wRb.S2 1 16 16 tmpS ∧ cpB wRb.S3 1 32 16 (ldw 1 16) ∧
    cpB wRb.S3 1 16 16 tmpS := by decide +kernel

/-- `tmp` into the hole at `0`. -/
theorem cZero : cpB wLz.S0 1 0 16 tmpS ∧ cpB wRz.S0 1 0 16 tmpS ∧ cpB wRz.S1 1 0 16 tmpS := by decide +kernel

/-- Below `8` elements, `v[0]` and `v[h]` into the scratch's `[0]` and `[h]`. -/
theorem cS2 : cpB wS2.S0 3 0 16 (ldw 1 0) ∧ cpB wS2.S0 4 0 16 (ldw 2 0) := by decide +kernel

/-- The frame's top. -/
abbrev frW : Nat × Nat × Nat := (0, 0, 48)

theorem wHead : writesWithin wLa.S0 [frW, (2, 16, 32)] ∧ writesWithin wLa.S1 [frW, (2, 16, 32)] := by
  decide +kernel

theorem wHole : writesWithin wLb.S0 [frW, (1, 32, 48)] ∧ writesWithin wLb.S1 [frW, (1, 32, 48)] ∧
    writesWithin wLb.S2 [frW, (1, 16, 48)] := by decide +kernel

theorem wZero : writesWithin wLz.S0 [frW, (1, 0, 16)] := by decide +kernel

/-- The right half's leaves: also the spill, which those into the merge write. -/
theorem wHeadR : writesWithin wRa.S0 [frW, (2, 16, 32), (3, 0, 24)] ∧
    writesWithin wRa.S1 [frW, (2, 16, 32), (3, 0, 24)] ∧ writesWithin wRa.S2 [frW, (2, 16, 32), (3, 0, 24)] := by
  decide +kernel

theorem wHoleR : writesWithin wRb.S0 [frW, (1, 32, 48), (2, 0, 24)] ∧
    writesWithin wRb.S1 [frW, (1, 32, 48), (2, 0, 24)] ∧ writesWithin wRb.S2 [frW, (1, 16, 48), (2, 0, 24)] ∧
    writesWithin wRb.S3 [frW, (1, 16, 48), (2, 0, 24)] := by decide +kernel

theorem wZeroR : writesWithin wRz.S0 [frW, (1, 0, 16), (2, 0, 24)] ∧
    writesWithin wRz.S1 [frW, (1, 0, 16), (2, 0, 24)] := by decide +kernel

theorem wS2w : writesWithin wS2.S0 [frW, (3, 0, 16), (4, 0, 16)] := by decide +kernel

/-- Into the merge, `n` spilled to the spill's last word. -/
theorem cSpill : cpB wRp.S0 1 16 8 (fun _ => .var 21) ∧ cpB wRa.S0 3 16 8 (fun _ => .var 21) ∧
    cpB wRb.S2 2 16 8 (fun _ => .var 21) ∧ cpB wRz.S0 2 16 8 (fun _ => .var 21) := by decide +kernel

theorem wRpw : writesWithin wRp.S0 [frW, (1, 0, 24)] ∧ writesWithin wRp.S1 [frW] := by decide +kernel

/-! ## The merge: the ghosts its edges set, the elements its leaves store -/

/-- The code's compare of the ranges at regions `a` and `b`: `a`'s start below `b`'s. -/
abbrev ltL (a b : Nat) : SBool := .cmp .ult .W64 (.load a 0 8) (.load b 0 8)

/-- A compare as `1` or `0`. -/
abbrev bit (c : SBool) : Sym := .ite c (.lit 1) (.lit 0)

/-- A front's step: `16` when `c`, its byte set into `x`'s low byte (`setb`), then zero-extended and shifted. -/
abbrev advF (x : Sym) (c : SBool) : Sym :=
  .bin .shl .W32 (.bin .merge .W8 (.lit 0) (.un .trunc .W8 (.bin .merge .W8 x (bit c)))) (.lit 4)

/-- Into the merge's end: the fronts (35 right, 36 left) and the backs (38 right, 39 left) stepped by the compares,
the output's front one on, the spill kept. -/
abbrev gOdM : List (Nat × Sym) := idG [20, 21] ++ [(35, .bin .add .W64 (advF (.load 2 0 8) (ltL 2 1)) (.var 35)),
  (36, .bin .add .W64 (advF (.reg .rbp) (ltL 2 1).not) (.var 36)), (37, addC 16 (.var 37)),
  (38, .bin .add .W64 (.bin .shl .W64 (.bin .add .W64 (.lit (2 ^ 64 - 1)) (bit (ltL 4 3))) (.lit 4)) (.var 38)),
  (39, .bin .add .W64 (.bin .shl .W64 (.bin .sub .W64 (.lit 0) (bit (ltL 4 3))) (.lit 4)) (.var 39)),
  (42, .ptr 0 (-800))]

/-- Into the merge's loop: also the output's back one back, a step less. -/
abbrev gMgM : List (Nat × Sym) := gOdM ++ [(40, addC m16 (.var 40)), (41, .bin .sub .W64 (.var 41) (.lit 1))]

theorem gMg : gsOk (σOf mg wMg.S0) gMgM ∧ gsOk (σOf mg wMg.S1) gMgM ∧ gsOk (σOf mg wMg.S2) gMgM ∧
    gsOk (σOf mg wMg.S3) gMgM ∧ gsOk (σOf od wMg.S0) gOdM ∧ gsOk (σOf od wMg.S1) gOdM ∧
    gsOk (σOf od wMg.S2) gOdM ∧ gsOk (σOf od wMg.S3) gOdM := by decide +kernel

/-- The fronts' pick (the right one's below the left, `S0`, `S1`) to the output's front (region 5), the backs' (the
right one's below the left, `S0`, `S2`) to its back (region 6). -/
theorem cMg : cpB wMg.S0 5 0 16 (ldw 2 0) ∧ cpB wMg.S0 6 0 16 (ldw 3 0) ∧ cpB wMg.S1 5 0 16 (ldw 2 0) ∧
    cpB wMg.S1 6 0 16 (ldw 4 0) ∧ cpB wMg.S2 5 0 16 (ldw 1 0) ∧ cpB wMg.S2 6 0 16 (ldw 3 0) ∧
    cpB wMg.S3 5 0 16 (ldw 1 0) ∧ cpB wMg.S3 6 0 16 (ldw 4 0) := by decide +kernel

theorem wMgW : writesWithin wMg.S0 [frW, (5, 0, 16), (6, 0, 16)] ∧ writesWithin wMg.S1 [frW, (5, 0, 16), (6, 0, 16)] ∧
    writesWithin wMg.S2 [frW, (5, 0, 16), (6, 0, 16)] ∧ writesWithin wMg.S3 [frW, (5, 0, 16), (6, 0, 16)] := by
  decide +kernel

/-! ## From `ss` to the frame's top: the registers the calls read, the bytes the leaves write -/

/-- The first `sort8_stable` call: `v` to the scratch's `[0]`, its scratch at `[n]`. -/
theorem regsSs26 : wSs.S2.reg .rsp = some (.ptr 0 0) ∧ wSs.S2.reg .rdi = some (.var 20) ∧
    wSs.S2.reg .rsi = some (.ptr 0 40) ∧
    wSs.S2.reg .rdx = some (.bin .add .W64 (.lit 32) (.bin .add .W64 (.ptr 0 8) (sh4 (.var 21)))) := by
  decide +kernel

/-- The second: `v + 16 h` to the scratch's `[h]`, its scratch at `[n + 8]`. -/
theorem regs2634 : w26.S0.reg .rsp = some (.ptr 0 0) ∧ w26.S0.reg .rdi = some (.bin .add .W64 (.var 20) (sh4 hS)) ∧
    w26.S0.reg .rsi = some (.bin .add .W64 (.lit 32) (.bin .add .W64 (.ptr 0 8) (sh4 hS))) ∧
    w26.S0.reg .rdx = some (.bin .add .W64 (.lit 160) (.bin .add .W64 (.ptr 0 8) (sh4 (.var 21)))) := by
  decide +kernel

/-- The calls' leaves write the return address only; the others nothing. -/
theorem wwSs26 : writesWithin wSs.S2 [(0, 0, 8)] = true := by decide +kernel

theorem ww2634 : writesWithin w26.S0 [(0, 0, 8)] = true := by decide +kernel

theorem ww34 : writesWithin w34.S0 [] = true := by decide +kernel

theorem wwSsT : writesWithin wSs.S1 [] = true := by decide +kernel

theorem wwSsRet : writesWithin wSs.S0 [] = true := by decide +kernel

theorem shrLp : Qs.ShrinkOk tLp rng.F dF = true := by decide +kernel

theorem shrRp : Qs.ShrinkOk tRp rng.F dF = true := by decide +kernel

theorem shrT388 : Qs.ShrinkOk t388 rng.F dF = true := by decide +kernel

theorem shrT285 : Qs.ShrinkOk t285 rng.F dF = true := by decide +kernel

/-! ## The inlined `sort4_stable`s: the ghosts their edges set, the elements their leaves store -/

/-- Into `q1`: the first group's picks, `v + 16 h` and the scratch. -/
theorem gS8Q1 : gsOk (σOf q1 wS8.S0) (idG [20, 21, 31] ++ [(33, minU 1 pA1 pC1), (34, ulU 1 pA1 pB1 pC1),
    (35, urU 1 pB1 pC1 pD1), (36, maxU 1 pB1 pD1), (25, vHs), (26, .ptr 0 (-776))]) := by decide +kernel

/-- Into `q2`: the second group's picks, the scratch and its `[h]`. -/
theorem gQ1Q2 : gsOk (σOf q2 wQ1.S0) (idG [20, 21, 31, 36] ++ [(37, minU 1 pA2 pC2), (38, maxU 1 pB2 pD2),
    (39, urU 1 pB2 pC2 pD2), (40, ulU 1 pA2 pB2 pC2), (26, .ptr 0 (-776)),
    (27, addL (spAdd (sh4 (.var 31))) 32)]) := by decide +kernel

/-- The first group's three below its maximum (the minimum, then the fifth comparison's choices) to the scratch's
`[0, 3)` (region 2). -/
theorem cQ1 : cpB wQ1.S0 2 0 16 (ldw 3 0) ∧ cpB wQ1.S0 2 16 16 (selW (c5 5 4) 5 4) ∧
    cpB wQ1.S0 2 32 16 (selW (c5 5 4) 4 5) := by decide +kernel

/-- The first group's maximum to the scratch's `[3]` (region 1), the second group to its `[h, h + 4)` (region 2). -/
theorem cQ2 : cpB wQ2.S0 1 48 16 (ldw 3 0) ∧ cpB wQ2.S0 2 0 16 (ldw 4 0) ∧
    cpB wQ2.S0 2 16 16 (selW (c5 6 7) 6 7) ∧ cpB wQ2.S0 2 32 16 (selW (c5 6 7) 7 6) ∧
    cpB wQ2.S0 2 48 16 (ldw 5 0) := by decide +kernel

theorem wS8w : writesWithin wS8.S0 [] := by decide +kernel

theorem wQ1w : writesWithin wQ1.S0 [(2, 0, 48)] := by decide +kernel

theorem wQ2w : writesWithin wQ2.S0 [(1, 48, 64), (2, 0, 64)] := by decide +kernel

/-! ## The merge's end -/

/-- The left run not spent: its front below its back's end. -/
abbrev cOdd : SBool := .cmp .ult .W64 (.var 36) (.bin .add .W64 (.lit 16) (.var 39))

/-- For an odd length, the pick to the output's middle (region 3). -/
theorem cOd : cpB wOd.S1 3 0 16 (fun w => .ite cOdd (ldw 1 0 w) (ldw 2 0 w)) := by decide +kernel

theorem wOdW : writesWithin wOd.S1 [frW, (3, 0, 16)] ∧ writesWithin wOd.S7 [frW] ∧ writesWithin wOd.S1 (limOf od) ∧
    writesWithin wOd.S7 (limOf od) := by decide +kernel

end

end ProverAsm.Bus.X64.Sort.QsK.SsRng
