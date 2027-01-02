module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.Read
public meta import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.Read
import ProverAsm.Heavy

/-!
# The quad's round of `prove_layer`, its two walks (x86-64)

`.L569` (`6129`) to `.L570` (`6363`): the values at `0` and at infinity of the round after the quad's, from the quad's elements and the challenge `r`.

- `toQA`: to `6191`, `r²` in RSI, RDI, RCX, and the sums of `r`'s limbs;
- `toQB`: to `6363`, the two values in the frame.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.Round

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Field.Powers (gSpillLo gSpillHi)
open ProverX64V3Clmul.KeccakGkr.ProverProveLayer
open ProverX64V3Clmul.Runtime (wroteAt)
open ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd.XorForm (check)
open ProverAsm.Whir.X64.FoldRows (xo)

set_option Elab.async false

@[expose] public section

/-- At `6191`: the square in RSI, RDI, RCX. -/
def toQA : To where
  stop := .at 6191
  regs := [(.r12, .reg .r12), (.r13, .reg .r13), (.r14, .reg .r14), (.r15, .reg .r15), (.rax, xo (fL 1688) (fL 1680))]
  more S := regIs S .rsi (check (sqS (fL 1680))) && regIs S .rdi (check (sqS (fL 1696))) && regIs S .rcx (check (sqS2 (fL 1688) (fL 1696))) &&
    laneIs S .mm0 0 (· = fL 1696) && laneIs S .mm2 0 (· = fL 1680) && laneIs S .mm2 1 (· = fL 1688)

/-- The leaves: `r`, `r²`, `f0`, `f0 + f1 + q01`, `q01`, `q02`, `q02 + q13 + q0123`, `q0123`. -/
def qbL : List (Sym × List Nat) :=
  [(.vreg .mm2 0, [0]), (.vreg .mm2 1, [1]), (.vreg .mm0 0, [2]), (.reg .rax, [0, 1]), (.reg .rsi, [3]), (.reg .rdi, [4]), (.reg .rcx, [5])] ++
  splL 2 608 1216 ++ karL 3 1472 432 464 ++ karL 4 928 240 1824 ++ splL 5 896 416 ++ karL 6 1392 1056 1872 ++ karL 7 864 816 1040 ++ [(.reg .r13, [17])]

/-- At `6363`: the two values in the frame, no quad left, the reduction's table in XMM11. -/
def toQB : To where
  stop := .at 6363
  regs := [(.r12, .reg .r12), (.r13, .reg .r13), (.r14, .reg .r14), (.r15, .reg .r15)]
  fr := [(112, 128), (208, 224), (272, 288), (368, 384), (400, 416), (528, 536), (720, 724)]
  more S := wroteAt 0 720 4 (.lit 0) S.mem && splIs S qbL [.s [2], .m [0] [3], .m [1] [4]] 192 512 && splIs S qbL [.s [5], .m [0] [6], .m [1] [7]] 256 352 &&
    laneIs S .mm11 0 (· = .lit gSpillLo) && laneIs S .mm11 1 (· = .lit gSpillHi)

end

public section

theorem okQA_run : ∃ lv, run code jumpTargets [6191] 6129 (arS [] [] [] []) = some lv ∧ lv.all (fun lf ↦ [toQA].any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem okQB_run : ∃ lv, run code jumpTargets [6363] 6191 (arS [] [] [] [.mm0, .mm2]) = some lv ∧ lv.all (fun lf ↦ [toQB].any (·.ok lf)) = true := ranOk_get (by heavy_decide)

end

#guard_axioms okQA_run
#guard_axioms okQB_run

end ProverX64V3Clmul.KeccakGkr.ProveLayer.Round
