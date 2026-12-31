module

public import ProverX64V3Clmul.Runtime.RealRun.Rows.Cb
public import Bridge.ProverX64V3Clmul.Code.Field.MultilinearEqEval

/-!
# C1.04:eqEval

`Deployment.C1.Target.eq_eval_spec`: `eq_eval`, placed anywhere, meets `EqEvalPost r x` from any state of `EqEvalPre r x`. The row checks `EqEvalPre` at the first arrival at the function's entry.

The variables:

- `k : ℕ`: where the function is placed (the host's); the row prints it.
- `r : List E`: the `rdx` elements of 24 bytes at `rsi` (`eqEsOf`).
- `x : List E`: the `r8` elements of 24 bytes at `rcx`.

What the theorem claims: the contract alone.
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Mle.EqEval

@[expose] public section

/-- The symbol of `primitives::multilinear::eq_eval`. -/
def eqEvalSym : String := "_RNvNtCs7VU6Pm764Vb_21primitives_x86v3clmul11multilinear7eq_eval"

def rowC1_04_eqEval : Row :=
  let e := eqEvalSym
  let regs := fun (s : Stop) ↦ s!"rdi {s.reg .rdi} rsi {s.reg .rsi} rdx {s.reg .rdx} rcx {s.reg .rcx} r8 {s.reg .r8} rsp {s.reg .rsp}"
  { id := "C1.04:eqEval"
    thm := "Deployment.C1.Target.eq_eval_spec"
    work := ["C1.04:eqEval"]
    stops := [{ id := e, sym := some e }]
    premises := [
      placedPremise "Placed" ProverX64V3Clmul.Field.MultilinearEqEval.code,
      codeAt e e,
      atStop e "pre.EqEvalPre.EsAt" (fun s ↦ eqEsAtB s (s.reg .rsi) (s.reg .rdx).toNat) regs "r = the rdx elements at rsi",
      atStop e "pre.EqEvalPre.reg" (fun s ↦ decide (BitVec.ofNat 64 (s.reg .rdx).toNat = s.reg .rdx)) regs "r.length = rdx",
      atStop e "pre.EqEvalPre.lt" (fun s ↦ decide ((s.reg .rsi).toNat + 24 * (s.reg .rdx).toNat < 2 ^ 64)) regs,
      atStop e "pre.EqEvalPre.EsAt#2" (fun s ↦ eqEsAtB s (s.reg .rcx) (s.reg .r8).toNat) regs "x = the r8 elements at rcx",
      atStop e "pre.EqEvalPre.reg#2" (fun s ↦ decide (BitVec.ofNat 64 (s.reg .r8).toNat = s.reg .r8)) regs "x.length = r8",
      atStop e "pre.EqEvalPre.lt#2" (fun s ↦ decide ((s.reg .rcx).toNat + 24 * (s.reg .r8).toNat < 2 ^ 64)) regs,
      atHost e "pre.EqEvalPre.WordAt" (fun h s ↦ letI : Host := h; wordAtB s (addrOf oneConst) 4 1) (fun _ _ ↦ "the word at oneConst"),
      atHost e "pre.EqEvalPre.le" (fun h _ ↦ letI : Host := h; decide ((addrOf oneConst).toNat + 4 ≤ 2 ^ 64)) (fun _ _ ↦ ""),
      atHost e "pre.EqEvalPre.WordAt#2" (fun h s ↦ letI : Host := h; wordAtB s (addrOf spillConst) 16 spillWord)
        (fun _ _ ↦ "the 16 bytes at spillConst"),
      atHost e "pre.EqEvalPre.eq_hMod" (fun h _ ↦ letI : Host := h; decide ((addrOf spillConst).toNat % 16 = 0)) (fun _ _ ↦ ""),
      atHost e "pre.EqEvalPre.le#2" (fun h _ ↦ letI : Host := h; decide ((addrOf spillConst).toNat + 16 ≤ 2 ^ 64)) (fun _ _ ↦ ""),
      atStop e "pre.EqEvalPre.Mapped" (fun s ↦ mappedAtB s (s.reg .rdi) 24) regs,
      atStop e "pre.EqEvalPre.NoWrap" (fun s ↦ noWrapB (s.reg .rdi) 24) regs,
      atStop e "pre.EqEvalPre.StackOk" (fun s ↦ stackB s 0) regs,
      atStop e "pre.EqEvalPre.Apart" (fun s ↦ apartB (s.reg .rdi) 24 (s.reg .rsp) 8) regs] }

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
