module

public import ProverX64V3Clmul.Runtime.DispKit.Spec

/-!
# `open`'s frame, as the dispatch kit takes it (x86-64)

`openK`: the record of a site of the dispatch kit has the frame's size. The run's lemmas read no other number of it, so they hold for each of the five sites of `open`: a site's own record has the same size (`SiteFit`).
The frame is the `824` bytes of locals and the `16` bytes below RSP that a call writes: the word at `o(%rsp)` is at the kit's offset `o + 16`.
-/

namespace ProverX64V3Clmul.KeccakGkr.OpenFn

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.DispKit

@[expose] public section

/-- **The frame**: `840` bytes. -/
def openK : DispSite where
  head := 0
  inl := 0
  back := 0
  tback := 0
  clear := 0
  done := 0
  fsz := 840
  itS := .lit 0
  nS := .lit 0
  data := 0
  vt := ""
  tramp := ""
  slots := []
  hslots := []
  callRegs := []
  outRegs := []
  headRegs := []
  itO := 0

end

end ProverX64V3Clmul.KeccakGkr.OpenFn
