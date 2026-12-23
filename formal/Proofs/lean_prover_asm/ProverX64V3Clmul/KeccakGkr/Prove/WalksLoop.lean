module

public import ProverX64V3Clmul.KeccakGkr.Prove.TailLoopCuts
public import ProverX64V3Clmul.KeccakGkr.Prove.WalksTail
public import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.EdgeFast
public meta import ProverX64V3Clmul.KeccakGkr.Prove.TailLoopCuts
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.EdgeFast
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.WitnessProve

/-!
# `Witness::prove`'s walks of the layer loop (x86-64)

The walks of `TailLoopCuts` from the loop's head (directive `1992`) to the cut before `open`'s call
(`c2032`), with the checks of their leaves against the cuts they reach, their registers and writes,
and the moves before `open` that `TailMove` reads from `w2020`'s leaf. Every check on a leaf is in
this module, where the kernel reduces the walks.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.KeccakGkr.WitnessProve

set_option Elab.async false

public section

sym_walk w1992 := run code jt [2002] c1992.i c1992.S
sym_walk w2002 := run code jt [2006] c2002.i c2002.S
sym_walk w2006 := run code jt [2011, 1984] c2006.i c2006.S
sym_walk w2011 := run code jt [1984] c2011.i c2011.S
sym_walk w1984 := run code jt [1990] c1984.i c1984.S
sym_walk w1990 := run code jt [1992, 2017] c1990.i c1990.S
sym_walk w2017 := run code jt [2020] c2017.i c2017.S
sym_walk w2020 := run code jt [2032] c2020.i c2020.S

end

public section

/-- `prove_layer`'s writes in the frame: the result (code `576`, `456` bytes); the transcript. -/
@[expose] def climPL : List (Nat × Nat × Nat) := [cstk, (0, 592, 1048), (3, 0, 288)]

/-- `memcpy`'s writes: the claim (code `1032`, `456` bytes). -/
@[expose] def climMC : List (Nat × Nat × Nat) := [cstk, (0, 1048, 1504)]

/-- The step, counted. -/
@[expose] def σstep (S : SState) : List (Nat × Sym) := [(76, regOf S .r15)]

/-- The claim's words after `memcpy`, read back. -/
@[expose] def resMC : List (Nat × Nat × Nat) :=
  [(0, 1048, 70), (0, 1056, 71), (0, 1072, 72), (0, 1080, 73)]

/-- The stack arguments' region at `c2032`. -/
@[expose] def σopen : List (Nat × Sym) := [(75, .ptr 0 (-32))]

theorem e2002 : callOk2 [] [] [] c1992 c2002 8 w1992.S0 lim0 climPL [] = true := by decide +kernel
theorem e2002_cov : (c1992.dirty ++ lim0 ++ climPL).all
    (covered [] (exOf [] []) c1992 c2002) = true := by decide +kernel
theorem e2006a : edgeOkF 18 [] c2002 c2006 8 w2002.S0 [] = true := by decide +kernel
theorem e2006a_cov : (c2002.dirty ++ []).all (covered [] [] c2002 c2006) = true := by
  decide +kernel
theorem e2006b : callOk2 [] [] [] c2002 c2006 8 w2002.S1 lim0 [cstk] [] = true := by decide +kernel
theorem e2006b_cov : (c2002.dirty ++ lim0 ++ [cstk]).all
    (covered [] (exOf [] []) c2002 c2006) = true := by decide +kernel
theorem e1984a : edgeOkF 18 [] c2006 c1984 8 w2006.S0 [] = true := by decide +kernel
theorem e1984a_cov : (c2006.dirty ++ []).all (covered [] [] c2006 c1984) = true := by
  decide +kernel
theorem e2011 : callOk2 [] [] [] c2006 c2011 8 w2006.S1 lim0 [cstk] [] = true := by decide +kernel
theorem e2011_cov : (c2006.dirty ++ lim0 ++ [cstk]).all
    (covered [] (exOf [] []) c2006 c2011) = true := by decide +kernel
theorem e1984b : edgeOkF 18 [] c2011 c1984 8 w2011.S0 [] = true := by decide +kernel
theorem e1984b_cov : (c2011.dirty ++ []).all (covered [] [] c2011 c1984) = true := by
  decide +kernel
theorem e1990 : callOk2 (σstep w1984.S0) [] resMC c1984 c1990 8 w1984.S0 lim0 climMC [] = true := by
  decide +kernel
theorem e1990_cov : (c1984.dirty ++ lim0 ++ climMC).all
    (covered (σstep w1984.S0) (exOf [] resMC) c1984 c1990) = true := by decide +kernel
theorem e2017b : callOk2 [] [] [] c1990 c2017 8 w1990.S1 lim0 [cstk] [] = true := by decide +kernel
theorem e2017b_cov : (c1990.dirty ++ lim0 ++ [cstk]).all
    (covered [] (exOf [] []) c1990 c2017) = true := by decide +kernel
theorem e1992 : edgeOkF 18 [] c1990 c1992 8 w1990.S2 lim0 = true := by decide +kernel
theorem e1992_cov : (c1990.dirty ++ lim0).all (covered [] [] c1990 c1992) = true := by
  decide +kernel
theorem e2020 : callOk2 [] [] [] c2017 c2020 8 w2017.S0 lim0 [cstk] [] = true := by decide +kernel
theorem e2020_cov : (c2017.dirty ++ lim0 ++ [cstk]).all
    (covered [] (exOf [] []) c2017 c2020) = true := by decide +kernel
theorem e2032 : edgeOkF 18 σopen c2020 c2032 8 w2020.S0 lim0 = true := by decide +kernel
theorem e2032_cov : (c2020.dirty ++ lim0).all (covered σopen [] c2020 c2032) = true := by
  decide +kernel

end

/-! ## The leaves' registers and writes

The arguments and the writes of the leaves: a call's leaf writes only the return address
(`limRet`), a leaf at a cut nothing. -/

public section

/-- `prove_layer(out, ps, self, scratch, step, claim)`; the span's tag and fields written. -/
theorem r1992 : w1992.S0.reg .rsp = some (.ptr 0 8) ∧ w1992.S0.reg .rdi = some (.ptr 0 592) ∧
    w1992.S0.reg .rsi = some (.ptr 3 0) ∧ w1992.S0.reg .rdx = some (.ptr 2 0) ∧
    w1992.S0.reg .rcx = some (.ptr 0 256) ∧ w1992.S0.reg .r8 = some (.var 76) ∧
    w1992.S0.reg .r9 = some (.ptr 0 1048) := by decide +kernel
theorem ww1992 : writesWithin w1992.S0 [(0, 8, 16), (0, 104, 112), (0, 136, 144)] = true := by
  decide +kernel

theorem wa2002 : writesWithin w2002.S0 [] = true := by decide +kernel
theorem r2002 : w2002.S1.reg .rsp = some (.ptr 0 8) ∧ w2002.S1.reg .rdi = some (.var 71) := by
  decide +kernel
theorem ww2002 : writesWithin w2002.S1 limRet = true := by decide +kernel

theorem wa2006 : writesWithin w2006.S0 [] = true := by decide +kernel
theorem r2006 : w2006.S1.reg .rsp = some (.ptr 0 8) ∧ w2006.S1.reg .rdi = some (.var 73) := by
  decide +kernel
theorem ww2006 : writesWithin w2006.S1 limRet = true := by decide +kernel
theorem wa2011 : writesWithin w2011.S0 [] = true := by decide +kernel

theorem r1984 : w1984.S0.reg .rsp = some (.ptr 0 8) ∧ w1984.S0.reg .rdi = some (.ptr 0 1048) ∧
    w1984.S0.reg .rsi = some (.ptr 0 592) ∧ w1984.S0.reg .rdx = some (.lit 456) ∧
    w1984.S0.reg .r15 = some (.bin .add .W64 (.var 76) (.lit 1)) := by decide +kernel
theorem ww1984 : writesWithin w1984.S0 limRet = true := by decide +kernel

theorem r1990 : w1990.S1.reg .rsp = some (.ptr 0 8) ∧ w1990.S1.reg .rdi = some (.var 78) := by
  decide +kernel
theorem ww1990 : writesWithin w1990.S1 limRet = true := by decide +kernel
theorem wa1990 : writesWithin w1990.S2 [] = true := by decide +kernel

theorem r2017 : w2017.S0.reg .rsp = some (.ptr 0 8) ∧ w2017.S0.reg .rdi = some (.var 80) := by
  decide +kernel
theorem ww2017 : writesWithin w2017.S0 limRet = true := by decide +kernel

end

/-! ## The moves before `open` (`TailMove`) -/

@[expose] public section

/-- The walk's writes `ws` give region `0`'s `n` bytes from `od` the cut's known words' bytes from
`os`. -/
def movedOk (ws known : List Write) (od os n : Nat) : Bool :=
  (List.range n).all fun i ↦ match findWrite 0 (od + i) ws with
    | some (v, t) => known.any fun w ↦ w.r == 0 && Nat.ble w.off (os + i) &&
        Nat.blt (os + i) (w.off + w.n) && w.v == v && os + i - w.off == t
    | none => false

/-- The ranges the moves write: the `AtInstance`'s and `eq`'s new places, the span's fields. -/
def limMove : List (Nat × Nat × Nat) := [(0, 592, 664), (0, 208, 232), (0, 136, 144), (0, 104, 112)]

end

public section

theorem mv_eq : movedOk w2020.S0.mem c2020.S.known 208 512 24 = true := by decide +kernel
theorem mv_ai : movedOk w2020.S0.mem c2020.S.known 592 360 72 = true := by decide +kernel
theorem ww2020 : writesWithin w2020.S0 limMove = true := by decide +kernel

end

end ProverX64V3Clmul.KeccakGkr.Prove
