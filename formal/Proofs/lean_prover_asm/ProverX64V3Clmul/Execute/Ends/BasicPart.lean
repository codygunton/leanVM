module

public import Elf.X64.Sym.ReplaceLow
public import ProverX64V3Clmul.Execute.SegRun.WordMove
public import ProverX64V3Clmul.Execute.SegRun.Worker.ContractPart
public import ProverX64V3Clmul.Execute.SegWalk.Held
public import ProverX64V3Clmul.KeccakGkr.Blocks

/-!
# Part of `Basic` (x86-64)

Declarations of `ProverX64V3Clmul.Execute.Ends.Basic`:
`cT`, `apart_of_forall`, `cT_eval`.
-/

namespace ProverX64V3Clmul.Execute.Ends

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier

@[expose] public section

/-- `x = 0`, as `test x, x` tests it. -/
def cT (x : Sym) : SBool := .cmp .eq .W64 (.bin .and .W64 x x) (.lit 0)

end

public section

theorem cT_eval [Kraken.Labels] (env : Env) (x : Sym) : (cT x).eval env = decide (x.eval env = 0) := by
  simp only [cT, SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, low_W64, ext_W64, BitVec.and_self]
  exact beq_eq_decide _ _

/-- **Two ranges that share no byte are apart**, neither wrapping. -/
theorem apart_of_forall {a b : BitVec 64} {n k : Nat} (ha : NoWrap a n) (hb : NoWrap b k)
    (hn : 0 < n) (hk : 0 < k) (h : ∀ j < n, ¬ InRange b k (a + BitVec.ofNat 64 j)) : Apart a n b k := by
  unfold Apart
  unfold NoWrap at ha hb
  by_contra hc
  rw [not_or] at hc
  obtain ⟨h1, h2⟩ := hc
  by_cases hab : a.toNat ≤ b.toNat
  · have hj := h (b.toNat - a.toNat) (by omega)
    apply hj
    rw [ProverX64V3Clmul.Runtime.inRange_iff hb, KeccakGkr.toNat_add_of_lt (by omega)]
    omega
  · have hj := h 0 (by omega)
    apply hj
    rw [ProverX64V3Clmul.Runtime.inRange_iff hb, KeccakGkr.toNat_add_of_lt (by omega)]
    omega

end

end ProverX64V3Clmul.Execute.Ends
