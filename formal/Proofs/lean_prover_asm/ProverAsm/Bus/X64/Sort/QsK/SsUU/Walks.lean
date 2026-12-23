module

public import ProverAsm.Bus.X64.Sort.QsK.SsUU.Cuts
public import ProverAsm.Bus.X64.Sort.QsK.Edges
public import Elf.X64.Sym.Cfg.Call2
public import Bridge.ProverX64V3Clmul.Code.Std.UsizeUsizeLt6
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Sort.QsK.SsUU.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Std.UsizeUsizeLt6

/-!
# `quicksort<(usize, usize)>`'s small sort: its walks and their checks

Each cut's walk (`sym_walk`) and, by the kernel on the walks' states, each edge's check: the ghosts `σOf` gives,
the registers, words and regions the target cut has, the writes in the source's regions (`limOf`); the `sort8_stable`
calls' (`callOk2`, the callee writing the frame below its pushes, `clim8`) and the returns' (`exitOk`). The leaves at
the panic block (`panicI`) have no check: the facts rule them out.
-/

namespace ProverAsm.Bus.X64.Sort.QsK.SsUU

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Std.UsizeUsizeLt6

set_option Elab.async false

@[expose] public section

sym_walk wSs := run code uuJt cutsS (ss uu).i (ss uu).S

sym_walk w26 := run code uuJt cutsS c26.i c26.S

sym_walk w34 := run code uuJt cutsS c34.i c34.S

sym_walk wS2 := run code uuJt cutsS s2.i s2.S

sym_walk wLp := run code uuJt cutsS lp.i lp.S

sym_walk wLa := run code uuJt cutsS la.i la.S

sym_walk wLb := run code uuJt cutsS lb.i lb.S

sym_walk wLz := run code uuJt cutsS lz.i lz.S

sym_walk wRp := run code uuJt cutsS rp.i rp.S

sym_walk wRa := run code uuJt cutsS ra.i ra.S

sym_walk wRb := run code uuJt cutsS rb.i rb.S

sym_walk wRz := run code uuJt cutsS rz.i rz.S

sym_walk wMg := run code uuJt cutsS mg.i mg.S

sym_walk wOd := run code uuJt cutsS od.i od.S

/-- The bytes the `sort8_stable` calls write: the frame below its pushes, past RSP's `16`. -/
def clim8 : List (Nat × Nat × Nat) := [(0, 24, 800)]

/-! ## The checks, by the kernel on the walks' states -/

theorem okSsT : edgeOk2 (σOf t530 wSs.S1) (ss uu) t530 1 wSs.S1 (limOf (ss uu)) = true := by decide +kernel

theorem okSsRet : exitOk uu.F (ss uu).toCut wSs.S0 (.var 16) (limOf (ss uu)) = true := by decide +kernel

theorem okSs26 : callOk2 (σOf c26 wSs.S2) [] [] (ss uu) c26 1 wSs.S2 (limOf (ss uu)) clim8 [] = true := by
  decide +kernel

theorem ok2634 : callOk2 (σOf c34 w26.S0) [] [] c26 c34 1 w26.S0 (limOf c26) clim8 [] = true := by
  decide +kernel

theorem ok34Lp : edgeOk2 (σOf tLp w34.S0) c34 tLp 1 w34.S0 (limOf c34) = true := by decide +kernel

theorem ok34Rp : edgeOk2 (σOf tRp w34.S0) c34 tRp 1 w34.S0 (limOf c34) = true := by decide +kernel

theorem okTS2 : edgeOk2 (σOf s2 top530.S) top530 s2 1 top530.S [] = true := by decide +kernel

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


/-! ## From `ss` to the frame's top: the ghosts and registers the steps read -/

theorem σSsT : σOf t530 wSs.S1 = [(20, .var 20), (21, .var 21), (31, hS)] := by decide +kernel

theorem σTS2 : σOf s2 top530.S = [(20, .var 20), (21, .var 21), (31, .var 31),
    (25, .bin .add .W64 (.var 20) (sh4 (.var 31))), (26, .ptr 0 (-776)),
    (26, .bin .add .W64 (.ptr 0 (-768)) (.lit (2 ^ 64 - 8))),
    (27, .bin .add .W64 (.bin .add .W64 rspS (sh4 (.var 31))) (.lit 16))] := by decide +kernel

theorem σSs26 : σOf c26 wSs.S2 = [(20, .var 20), (21, .var 21)] := by decide +kernel

theorem σ2634 : σOf c34 w26.S0 = [(20, .var 20), (21, .var 21)] := by decide +kernel

theorem σ34L : σOf tLp w34.S0 = [(20, .var 20), (21, .var 21), (31, hS), (30, .lit 8),
    (32, .bin .sub .W64 (.var 21) hS)] := by decide +kernel

theorem σ34R : σOf tRp w34.S0 = [(20, .var 20), (21, .var 21), (31, hS), (30, .lit 8),
    (32, .bin .sub .W64 (.var 21) hS)] := by decide +kernel

/-- The first `sort8_stable` call's arguments: `v`, the scratch, the scratch's `[n + 8)` past it. -/
theorem regsSs26 : wSs.S2.reg .rsp = some (.ptr 0 0) ∧ wSs.S2.reg .rdi = some (.var 20) ∧
    wSs.S2.reg .rsi = some (.ptr 0 24) ∧
    wSs.S2.reg .rdx = some (.bin .add .W64 (.lit 16) (.bin .add .W64 (.ptr 0 8) (sh4 (.var 21)))) := by
  decide +kernel

/-- The second's: `v + 16 h`, the scratch's `[h]`, the scratch's `[n + 8)` past the first's. -/
theorem regs2634 : w26.S0.reg .rsp = some (.ptr 0 0) ∧ w26.S0.reg .rdi = some (.bin .add .W64 (.var 20) (sh4 hS)) ∧
    w26.S0.reg .rsi = some (.bin .add .W64 (.lit 16) (.bin .add .W64 (.ptr 0 8) (sh4 hS))) ∧
    w26.S0.reg .rdx = some (.bin .add .W64 (.lit 144) (.bin .add .W64 (.ptr 0 8) (sh4 (.var 21)))) := by
  decide +kernel


/-- The calls' leaves write the return address only; the others nothing. -/
theorem wwSs26 : writesWithin wSs.S2 [(0, 0, 8)] = true := by decide +kernel

theorem ww2634 : writesWithin w26.S0 [(0, 0, 8)] = true := by decide +kernel

theorem ww34 : writesWithin w34.S0 [] = true := by decide +kernel

theorem wwSsT : writesWithin wSs.S1 [] = true := by decide +kernel

theorem rspSs26 : wSs.S2.reg .rsp = some (.ptr 0 0) := by decide +kernel

theorem shrLp : Qs.ShrinkOk tLp uu.F dF = true := by decide +kernel

theorem shrRp : Qs.ShrinkOk tRp uu.F dF = true := by decide +kernel

theorem shrT : Qs.ShrinkOk t530 uu.F dF = true := by decide +kernel

end

end ProverAsm.Bus.X64.Sort.QsK.SsUU
