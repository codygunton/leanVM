module

public import ProverX64V3Clmul.Execute.ErrNew.Front
public import ProverX64V3Clmul.Execute.ErrNew.Calls
import ProverAsm.Heavy

/-!
# `ExecError::new` meets its contract (x86-64)

`execErrorNew_spec`: `ExecErrorNewSpec` with `S' + 144` bytes of stack, from the contracts of
`malloc`, `memcpy` and `format_inner` on the site's template, each with `S'`: the frame is `144`
bytes. The run is the cuts of `Cuts.lean` chained: the entry and the site lookup
(`Front.lean`), then the calls and the end (`Calls.lean`).
-/

namespace ProverX64V3Clmul.Execute.ErrNew

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverX64V3Clmul.Execute.SegWalk
open ProverX64V3Clmul.Execute.ExecErrorNew (code)

public section

/-- **`ExecError::new` meets `ExecErrorNewSpec`**, given `malloc`'s, `memcpy`'s and
`format_inner`'s contracts with `S'` bytes of stack, with `S' + 144`. -/
theorem execErrorNew_spec [Host] {k : Nat} (hp : Placed code k) {rt : Runtime} {S' : Nat}
    (hmal : MallocSpec rt S') (hmcp : MemcpySpec S') (hfmt : SiteFormatSpec rt S') :
    ExecErrorNewSpec rt (S' + 144) := by
  intro σ0 m0 hpre
  rw [show Kraken.label! execErrorNewLabel = Host.addrOf k from hp.label (j := 0) rfl]
  have hS : 144 ≤ S' + 144 := Nat.le_add_left _ _
  have hS' : S' + 144 ≤ S' + 144 := Nat.le_refl _
  have htail := tail_step hp hpre hS
  have hstr := str_step hp hpre hS htail
  have hmal' := mal_step hp hpre hS' hmal
    (malRet_step hp hpre (mcp_step hp hpre hS' hmcp hstr))
  have hfmt' := fmt_step hp hpre hS' hfmt (fmtRet_step hp hpre hS htail)
  have hno := noLine_step hp hpre hS hmal' (loopN_run hp hpre hS hmal' hstr)
  have hline := line_step hp hpre hS hno hfmt' (loopL_run hp hpre hS hfmt')
  exact Eventually.bind (entry_step hp hpre hS) fun st ⟨g, hA⟩ ↦
    hdr_step hp hpre hS hline hno g st hA

end

#guard_axioms execErrorNew_spec

end ProverX64V3Clmul.Execute.ErrNew
