module

public import ProverX64V3Clmul.Execute.SegRun.Top.Prep.Cuts
public meta import ProverX64V3Clmul.Execute.SegRun.Top.Prep.Cuts
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.HeadCuts
public meta import ProverX64V3Clmul.Execute.SegRun.Top.Merge.HeadCuts
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsRun
public import Bridge.ProverAsm.Statement.Prove
public import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.Call2
public meta import Elf.X64.Sym.WalkCmd

/-!
# `segments::run`'s dispatch's preparation (x86-64): the walks of part (b) and their edges

The walks from part (b)'s cuts (`Prep.Cuts`) and, for each leaf, its edge check against the next
cut's template: `edgeOk2` at a cut, `callOk2` at a call's return (the callees' writes: `Prediction::own`
its result at body `1024`, `GPow::new` its table there, the two `memcpy`s the frame's table copy and
the `Mem`'s table; `__rust_alloc` and the pages' `memcpy` none in the templates), `writesWithin` at a
stop (`5076`, `4927`, `4929`). The ghosts' substitutions are explicit (`σ…`) and generated;
the generator is not in the repository.

The calls' argument registers (`w…_callRegs`) and the bytes each leaf writes itself
(`w…_within`, the ranges `lim…`; the edges take the whole frame below the pushes) are read off the
same leaves. The stops `4929`, `5076` are each one call of `raw_vec::handle_error` with the alignment in RDI (`wStop…_ok`);
`4927` (the outputs' size past `isize::MAX`) is not reached (`segs_test`).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Prep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegmentsRun

set_option Elab.async false

sym_walk wReady := run code jumpTargets prepCuts cReady.i cReady.S
sym_walk wOwn := run code jumpTargets prepCuts cOwn.i cOwn.S
sym_walk wPages := run code jumpTargets prepCuts cPages.i cPages.S
sym_walk wCopied := run code jumpTargets prepCuts cCopied.i cCopied.S
sym_walk wVec := run code jumpTargets prepCuts cVec.i cVec.S
sym_walk wNew := run code jumpTargets prepCuts cNew.i cNew.S
sym_walk wTake := run code jumpTargets prepCuts cTake.i cTake.S
sym_walk wPut := run code jumpTargets prepCuts cPut.i cPut.S
sym_walk wOuts := run code jumpTargets prepCuts cOuts.i cOuts.S
sym_walk wStop4929 := run code jumpTargets [] 4929 Merge.stopFr
sym_walk wStop5076 := run code jumpTargets [] 5076 Merge.stopFr

@[expose] public section

/-- `wReady`'s leaves at the next cuts. -/
theorem ok_Ready :
    callOk2 [] [] [(0, 1032, 50), (0, 1040, 51)] cReady cOwn 14 wReady.S0 [(0, 0, 2400)] [(0, 1032, 1048)] [] = true ∧
    (cReady.dirty ++ [(0, 0, 2400)] ++ [(0, 1032, 1048)]).all
      (covered [] (exOf [] [(0, 1032, 50), (0, 1040, 51)]) cReady cOwn) = true ∧
    wReady.S0.reg .rsp = some (.ptr 0 0) := by
  decide +kernel

/-- **`wReady`'s call of `Prediction::own`**: RSP `R - 8`, RDI the result at body `1024` (region `0`'s
`1032`), RSI the prediction at `328` (`336`), RDX `bounds[0]` (region `14`), RCX `bounds[segs]`
(region `15`). -/
theorem wReady_callRegs :
    wReady.S0.reg .rsp = some (.ptr 0 0) ∧ wReady.S0.reg .rdi = some (.ptr 0 1032) ∧
      wReady.S0.reg .rsi = some (.ptr 0 336) ∧ wReady.S0.reg .rdx = some (.load 14 0 8) ∧
      wReady.S0.reg .rcx = some (.load 15 0 8) := by
  decide +kernel

/-- `wOwn`'s leaf 0, at `cVec`. -/
def σOwn0 : List (Nat × Sym) :=
  [(59, (.un .trunc .W32 (.bin .merge .W8 (.lit 0) (.ite (.cmp .ult .W32 (.un (.bytes 0 4) .W64 (.var 51)) (.un (.bytes 4 4) .W64 (.var 51))) (.lit 1) (.lit 0))))),
    (60, (.un (.bytes 0 4) .W64 (.var 51))),
    (57, (.lit 8))]

/-- `wOwn`'s leaf 1, the call's return at `cPages`. -/
def σOwn1 : List (Nat × Sym) :=
  [(59, (.un .trunc .W32 (.bin .merge .W8 (.lit 0) (.ite (.cmp .ult .W32 (.un (.bytes 0 4) .W64 (.var 51)) (.un (.bytes 4 4) .W64 (.var 51))) (.lit 1) (.lit 0))))),
    (60, (.un (.bytes 0 4) .W64 (.var 51)))]

/-- `wOwn`'s leaf 2, at `cVec`. -/
def σOwn2 : List (Nat × Sym) :=
  [(59, (.lit 1)),
    (60, (.un .trunc .W32 (.ite (.not (.cmp .ult .W32 (.un (.bytes 0 4) .W64 (.var 51)) (.un (.bytes 4 4) .W64 (.var 51)))) (.un (.bytes 0 4) .W64 (.var 50)) (.un .trunc .W32 (.ite (.cmp .ult .W32 (.un (.bytes 0 4) .W64 (.var 50)) (.un (.bytes 0 4) .W64 (.var 51))) (.un (.bytes 0 4) .W64 (.var 50)) (.un (.bytes 0 4) .W64 (.var 51))))))),
    (57, (.lit 8))]

/-- `wOwn`'s leaf 3, the call's return at `cPages`. -/
def σOwn3 : List (Nat × Sym) :=
  [(59, (.lit 1)),
    (60, (.un .trunc .W32 (.ite (.not (.cmp .ult .W32 (.un (.bytes 0 4) .W64 (.var 51)) (.un (.bytes 4 4) .W64 (.var 51)))) (.un (.bytes 0 4) .W64 (.var 50)) (.un .trunc .W32 (.ite (.cmp .ult .W32 (.un (.bytes 0 4) .W64 (.var 50)) (.un (.bytes 0 4) .W64 (.var 51))) (.un (.bytes 0 4) .W64 (.var 50)) (.un (.bytes 0 4) .W64 (.var 51)))))))]

/-- `wOwn`'s leaves at the next cuts. -/
theorem ok_Own :
    edgeOk2 σOwn0 cOwn cVec 14 wOwn.S0 [(0, 0, 2400)] = true ∧
    (cOwn.dirty ++ [(0, 0, 2400)]).all (covered σOwn0 [] cOwn cVec) = true ∧
    callOk2 σOwn1 [(.rax, 54)] [] cOwn cPages 14 wOwn.S1 [(0, 0, 2400)] [] [] = true ∧
    (cOwn.dirty ++ [(0, 0, 2400)] ++ []).all
      (covered σOwn1 (exOf [(.rax, 54)] []) cOwn cPages) = true ∧
    wOwn.S1.reg .rsp = some (.ptr 0 0) ∧
    edgeOk2 σOwn2 cOwn cVec 14 wOwn.S2 [(0, 0, 2400)] = true ∧
    (cOwn.dirty ++ [(0, 0, 2400)]).all (covered σOwn2 [] cOwn cVec) = true ∧
    callOk2 σOwn3 [(.rax, 54)] [] cOwn cPages 14 wOwn.S3 [(0, 0, 2400)] [] [] = true ∧
    (cOwn.dirty ++ [(0, 0, 2400)] ++ []).all
      (covered σOwn3 (exOf [(.rax, 54)] []) cOwn cPages) = true ∧
    wOwn.S3.reg .rsp = some (.ptr 0 0) := by
  decide +kernel

/-- `wPages`'s leaves at the next cuts. -/
theorem ok_Pages :
    writesWithin wPages.S0 [] = true ∧ wPages.S0.reg .rsp = some (.ptr 0 8) ∧
    callOk2 [] [] [] cPages cCopied 14 wPages.S1 [(0, 0, 2400)] [] [] = true ∧
    (cPages.dirty ++ [(0, 0, 2400)] ++ []).all
      (covered [] (exOf [] []) cPages cCopied) = true ∧
    wPages.S1.reg .rsp = some (.ptr 0 0) := by
  decide +kernel

/-- `wCopied`'s leaf 0, at `cVec`. -/
def σCopied0 : List (Nat × Sym) :=
  [(57, (.var 54))]

/-- `wCopied`'s leaves at the next cuts. -/
theorem ok_Copied :
    edgeOk2 σCopied0 cCopied cVec 14 wCopied.S0 [] = true ∧
    (cCopied.dirty ++ []).all (covered σCopied0 [] cCopied cVec) = true := by
  decide +kernel

/-- `wVec`'s leaves at the next cuts. -/
theorem ok_Vec :
    callOk2 [] [] [] cVec cNew 14 wVec.S0 [(0, 0, 2400)] [(0, 1032, 1680)] [] = true ∧
    (cVec.dirty ++ [(0, 0, 2400)] ++ [(0, 1032, 1680)]).all
      (covered [] (exOf [] []) cVec cNew) = true ∧
    wVec.S0.reg .rsp = some (.ptr 0 0) := by
  decide +kernel

/-- `wNew`'s leaves at the next cuts. -/
theorem ok_New :
    callOk2 [] [] [] cNew cTake 14 wNew.S0 [(0, 0, 2400)] [(0, 1752, 2400)] [] = true ∧
    (cNew.dirty ++ [(0, 0, 2400)] ++ [(0, 1752, 2400)]).all
      (covered [] (exOf [] []) cNew cTake) = true ∧
    wNew.S0.reg .rsp = some (.ptr 0 0) := by
  decide +kernel

/-- `wTake`'s leaves at the next cuts. -/
theorem ok_Take :
    callOk2 [] [] [] cTake cPut 14 wTake.S0 [(0, 0, 2400)] [(3, 48, 696)] [] = true ∧
    (cTake.dirty ++ [(0, 0, 2400)] ++ [(3, 48, 696)]).all
      (covered [] (exOf [] []) cTake cPut) = true ∧
    wTake.S0.reg .rsp = some (.ptr 0 0) := by
  decide +kernel

/-- `wPut`'s leaf 1, at `cLaunch`. -/
def σPut1 : List (Nat × Sym) :=
  [(61, (.lit 0)),
    (58, (.lit 8))]

/-- `wPut`'s leaves at the next cuts. -/
theorem ok_Put :
    writesWithin wPut.S0 [(0, 0, 2400)] = true ∧ wPut.S0.reg .rsp = some (.ptr 0 8) ∧
    edgeOk2 σPut1 cPut cLaunch 14 wPut.S1 [(0, 0, 2400)] = true ∧
    (cPut.dirty ++ [(0, 0, 2400)]).all (covered σPut1 [] cPut cLaunch) = true ∧
    callOk2 [] [(.rax, 58)] [] cPut cOuts 14 wPut.S2 [(0, 0, 2400)] [] [] = true ∧
    (cPut.dirty ++ [(0, 0, 2400)] ++ []).all
      (covered [] (exOf [(.rax, 58)] []) cPut cOuts) = true ∧
    wPut.S2.reg .rsp = some (.ptr 0 0) := by
  decide +kernel

/-- `wOuts`'s leaf 1, at `cLaunch`. -/
def σOuts1 : List (Nat × Sym) :=
  [(61, (.var 46))]

/-- `wOuts`'s leaves at the next cuts. -/
theorem ok_Outs :
    writesWithin wOuts.S0 [] = true ∧ wOuts.S0.reg .rsp = some (.ptr 0 8) ∧
    edgeOk2 σOuts1 cOuts cLaunch 14 wOuts.S1 [(0, 0, 2400)] = true ∧
    (cOuts.dirty ++ [(0, 0, 2400)]).all (covered σOuts1 [] cOuts cLaunch) = true := by
  decide +kernel

/-! ## The calls' registers -/

/-- `8 pages`, the size of the pages' copy. -/
def pageSize : Sym := .bin .mul .W64 (.var 55) (.lit 8)

/-- `584 segs`, the size of the outputs' block. -/
def outsSize : Sym := .bin .mul .W64 (.var 46) (.lit 584)

/-- **`wOwn`'s calls of `__rust_alloc(8 pages, 8)`.** -/
theorem wOwn_callRegs :
    (wOwn.S1.reg .rdi = some pageSize ∧ wOwn.S1.reg .rsi = some (.lit 8)) ∧
      wOwn.S3.reg .rdi = some pageSize ∧ wOwn.S3.reg .rsi = some (.lit 8) := by
  decide +kernel

/-- **`wPages`'s call of `memcpy(copy, [Mem + 8], 8 pages)`.** -/
theorem wPages_callRegs :
    wPages.S1.reg .rdi = some (.var 54) ∧ wPages.S1.reg .rsi = some (.var 56) ∧
      wPages.S1.reg .rdx = some pageSize := by
  decide +kernel

/-- **`wVec`'s call of `GPow::new(R + 1024, 0)`.** -/
theorem wVec_callRegs :
    wVec.S0.reg .rdi = some (.ptr 0 1032) ∧ wVec.S0.reg .rsi = some (.lit 0) := by
  decide +kernel

/-- **`wNew`'s call of `memcpy(R + 1744, Mem + 48, 648)`.** -/
theorem wNew_callRegs :
    wNew.S0.reg .rdi = some (.ptr 0 1752) ∧ wNew.S0.reg .rsi = some (.ptr 3 48) ∧
      wNew.S0.reg .rdx = some (.lit 648) := by
  decide +kernel

/-- **`wTake`'s call of `memcpy(Mem + 48, R + 1024, 648)`.** -/
theorem wTake_callRegs :
    wTake.S0.reg .rdi = some (.ptr 3 48) ∧ wTake.S0.reg .rsi = some (.ptr 0 1032) ∧
      wTake.S0.reg .rdx = some (.lit 648) := by
  decide +kernel

/-- **`wPut`'s call of `__rust_alloc(584 segs, 8)`.** -/
theorem wPut_callRegs :
    wPut.S2.reg .rdi = some outsSize ∧ wPut.S2.reg .rsi = some (.lit 8) := by
  decide +kernel

/-! ## What the leaves write themselves -/

/-- The return address's slot. -/
def limRet : List (Nat × Nat × Nat) := [(0, 0, 8)]

/-- `par_lo` (body `768`), and a call's return address. -/
def limPar : List (Nat × Nat × Nat) := [(0, 0, 8), (0, 776, 784)]

/-- The pages' `Vec` (body `776`), and a call's return address. -/
def limVec : List (Nat × Nat × Nat) := [(0, 0, 8), (0, 784, 808)]

/-- The captures (body `1024`), and a call's return address. -/
def limCap : List (Nat × Nat × Nat) := [(0, 0, 8), (0, 1032, 1104)]

/-- The outputs' `Vec` (body `528`) and the closure's environment (body `448`, `704`, `1704`). -/
def limEnv : List (Nat × Nat × Nat) := [(0, 456, 464), (0, 536, 560), (0, 712, 720), (0, 1712, 1728)]

/-- **Each leaf's own writes.** -/
theorem prep_within :
    writesWithin wReady.S0 limRet = true ∧
    (writesWithin wOwn.S0 limPar = true ∧ writesWithin wOwn.S1 limPar = true ∧
      writesWithin wOwn.S2 limPar = true ∧ writesWithin wOwn.S3 limPar = true) ∧
    writesWithin wPages.S1 limRet = true ∧ writesWithin wCopied.S0 [] = true ∧
    writesWithin wVec.S0 limVec = true ∧ writesWithin wNew.S0 limRet = true ∧
    writesWithin wTake.S0 limRet = true ∧ writesWithin wPut.S2 limCap = true ∧
    writesWithin wOuts.S1 limEnv = true := by
  decide +kernel

/-! ## The stops -/

/-- `4929`: `__rust_alloc`'s null result for the outputs, one call of a stop entry. -/
theorem wStop4929_ok : ∃ lf l i, run code jumpTargets [] 4929 Merge.stopFr = some [lf] ∧
    lf.stop = .call l i ∧ l = ProverAsm.Runtime.rawVecHandleErrorLabel ∧ lf.S.reg .rdi = some (.reg .r14) :=
  ⟨_, _, _, wStop4929, rfl, rfl, by decide +kernel⟩

/-- `wOuts`'s leaf at `4929`: R14 the alignment `8`. -/
theorem wOuts_r14 : wOuts.S0.reg .r14 = some (.lit 8) := by
  decide +kernel

/-- `5076`: `__rust_alloc`'s null result for the pages' copy, one call of a stop entry. -/
theorem wStop5076_ok : ∃ lf l i, run code jumpTargets [] 5076 Merge.stopFr = some [lf] ∧
    lf.stop = .call l i ∧ l = ProverAsm.Runtime.rawVecHandleErrorLabel ∧ lf.S.reg .rdi = some (.lit 8) :=
  ⟨_, _, _, wStop5076, rfl, rfl, by decide +kernel⟩

end

end ProverX64V3Clmul.Execute.SegRun.Top.Prep
