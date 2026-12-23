module

public import ProverX64V3Clmul.Execute.SegWalk.DigitDecomposeExp.Body.Cuts
public meta import ProverX64V3Clmul.Execute.SegWalk.DigitDecomposeExp.Body.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.Call2
public import ProverX64V3Clmul.Execute.GPowLoop
public import ProverX64V3Clmul.Execute.SegWalk.BitDecompose.Body.Walks

/-!
# `walk::<Segment>`'s `DigitDecomposeExp` handler (x86-64), the loop's iteration: the walks

The walks from the cuts and their checks; the digit as the code computes it (`frS`, `shrS`,
`digS`); `g_pow`'s loop (`powD`, `powD_walks`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.DigitDecomposeExp.Body

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegmentsSegment
open ProverX64V3Clmul.Execute.GPowLoop (PowCode PowWalks)
open ProverX64V3Clmul.Execute.SegWalk.BitDecompose.Body (cellT usedT)

set_option Elab.async false

sym_walk wHd := run code jt [hH.i] hd.i hd.S

sym_walk wH := run code jt [pwH.i, pwE.i] hH.i hH.S

sym_walk wSt := run code jt [Put.ens.i] pwE.i pwE.S

sym_walk wX := run code jt [hd.i, fin.i] Put.exit.i Put.exit.S

sym_walk wPowM := run code jt [4038] 4062 pw.S

sym_walk wPowS := run code jt [4062, 4079] 4038 pw.S

@[expose] public section

/-- A leaf's register, `0` if unknown. -/
def rg (S : SState) (r : Reg64) : Sym := (S.reg r).getD (.lit 0)

/-- `from = st + digit_bits · j`: `st` (ghost 53), `digit_bits` the hint's `u32` at `16`, `j`
(ghost 50). -/
def frS : Sym := .bin .add .W64 (.var 53) (.bin .mul .W64 (.load 2 16 4) (.var 50))

/-- `from` past `127`. -/
def bigC : SBool :=
  (SBool.cmp .ult .W64 frS (.lit 127)).not.and (SBool.cmp .eq .W64 frS (.lit 127)).not

/-- `n >>> from`'s low word, `n`'s lanes in ghosts `54`, `55`. -/
def shrS : Sym :=
  .ite (SBool.cmp .eq .W8 (.bin .and .W8 frS (.lit 64)) (.lit 0))
    (.tern .shrd .W64 (.var 54) (.var 55) frS) (.bin .shr .W64 (.var 55) frS)

/-- The digit: `n >>> from` masked by the mask's complement (ghost 56). -/
def digS : Sym := .bin .and .W64 (.un .not .W64 (.var 56)) shrS

/-- The digit `0`. -/
def zeroDC : SBool := SBool.cmp .eq .W64 digS (.lit 0)

/-- To `ensure`'s end: the word's zero lanes, the cell `bb + j`, `used`. -/
def σE : List (Nat × Sym) :=
  [(31, .lit 0), (32, .lit 0), (33, .un .trunc .W32 cellT), (47, usedT)]

/-- To `R13` the word `1`. -/
def σ1 : List (Nat × Sym) := [(30, .lit 1)]

/-- **`g_pow`'s loop** in the digit loop: the bit's test 4062, the square 4038, the end 4079;
the base RDX, the result R13; EBP `j`, RDI the segment and R15 kept. -/
def powD : PowCode := ⟨4062, 4038, 4079, .rdx, .r13, [.rbp, .rdi, .r15]⟩

end

public section

/-! ## The head, the hint, the digit -/

theorem ok_HdH : edgeOk2 [] hd hH 2 wHd.S0 [] = true ∧
    hd.dirty.all (covered [] [] hd hH) = true ∧ wHd.S0.mem = [] := by decide +kernel

theorem ok_HBig : edgeOk2 σ1 hH pwE 2 wH.S0 [] = true ∧
    hH.dirty.all (covered σ1 [] hH pwE) = true ∧ wH.S0.reg .r13 = some (.lit 1) := by
  decide +kernel

theorem ok_HZero : edgeOk2 σ1 hH pwE 2 wH.S1 [] = true ∧
    hH.dirty.all (covered σ1 [] hH pwE) = true ∧ wH.S1.reg .r13 = some (.lit 1) := by
  decide +kernel

theorem ok_HPow : edgeOk2 [] hH pwH 2 wH.S2 [] = true ∧
    hH.dirty.all (covered [] [] hH pwH) = true ∧
    wH.S2.reg .rax = some digS ∧ wH.S2.reg .rcx = some (.lit 0) ∧
    wH.S2.reg .rdx = some (.lit 2) ∧ wH.S2.reg .r13 = some (.lit 1) ∧ wH.S2.mem = [] := by
  decide +kernel

/-! ## `ensure(bb + j)` and the word -/

theorem ok_St : edgeOk2 σE pwE Put.ens 2 wSt.S0 ([(0, 200, 224)] ++ [(1, 248, 256)]) = true ∧
    (pwE.dirty ++ ([(0, 200, 224)] ++ [(1, 248, 256)])).all (covered σE [] pwE Put.ens) = true := by
  decide +kernel

/-! ## `j + 1` -/

theorem ok_XF : edgeOk2 [] Put.exit fin 2 wX.S0 [(0, 816, 820)] = true ∧
    (Put.exit.dirty ++ [(0, 816, 820)]).all (covered [] [] Put.exit fin) = true := by
  decide +kernel

theorem ok_XH : writesWithin wX.S1 [] = true ∧ wX.S1.reg .rsp = some (.ptr 0 8) ∧
    wX.S1.reg .rbp = some (.bin .add .W64 (.var 50) (.lit 1)) ∧
    wX.S1.reg .r15 = some (.var 15) := by
  decide +kernel

/-! ## `g_pow`'s loop -/

/-- **`g_pow`'s walks meet `pow_run`'s checks.** -/
theorem powD_walks : PowWalks code jt pw.S powD :=
  ⟨⟨_, _, wPowM, by decide +kernel⟩, ⟨_, wPowS, by decide +kernel⟩⟩

end

end ProverX64V3Clmul.Execute.SegWalk.DigitDecomposeExp.Body
