module

public import ProverAsm.Transcript.X64Tier.Announce.Cuts
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Transcript.X64Tier.Announce.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution
import ProverAsm.Heavy

/-!
# `announce_public` inlined into `cpu::prove_execution`: the walks and their checks

`wL` from the start (3004) to the first site: the sizes loaded. `wP j`, `wR j`, `wW j`: the walks of site `j` from its
store, from `do_reserve_and_handle`'s return and from its append. `wD` from 3137, four scalars waiting, to the call of
`duplex`. `wE` from the last append to 3267. `SiteOk`: a site's three walks with their leaves and what the leaves show;
`ok0` to `ok7` are the eight sites'.
-/

namespace ProverAsm.Transcript.X64Tier.Announce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Prove.CpuProveExecution

set_option Elab.async false

@[expose] public section

/-- **A site's walks**: `P` forks to the call of `do_reserve_and_handle` and to the append, `R` and `W` have one leaf
each; the leaves' checks (`Site.resOk`, `appOk`, `retOk`, `pushOk`). -/
structure SiteOk (s : Site) (T1 T2 TR TW : SState) : Prop where
  hP : run code jt cuts s.i s.P.S = some
    [⟨[(fullC, true)], T1, .call ProverAsm.Statement.TranscriptTier.reserveSym s.iR⟩,
      ⟨[(fullC, false)], T2, .at s.iW⟩]
  hR : run code jt cuts s.iR s.R.S = some [⟨[], TR, .at s.iW⟩]
  hW : run code jt cuts s.iW s.W.S = some [⟨[], TW, .at s.iN⟩]
  res : s.resOk T1 = true
  app : s.appOk T2 = true
  ret : s.retOk TR = true
  push : s.pushOk TW = true

sym_walk wL := run code jt cuts c0.i c0.S
sym_walk wP0 := run code jt cuts s0.i s0.P.S
sym_walk wR0 := run code jt cuts s0.iR s0.R.S
sym_walk wW0 := run code jt cuts s0.iW s0.W.S
sym_walk wP1 := run code jt cuts s1.i s1.P.S
sym_walk wR1 := run code jt cuts s1.iR s1.R.S
sym_walk wW1 := run code jt cuts s1.iW s1.W.S
sym_walk wP2 := run code jt cuts s2.i s2.P.S
sym_walk wR2 := run code jt cuts s2.iR s2.R.S
sym_walk wW2 := run code jt cuts s2.iW s2.W.S
sym_walk wP3 := run code jt cuts s3.i s3.P.S
sym_walk wR3 := run code jt cuts s3.iR s3.R.S
sym_walk wW3 := run code jt cuts s3.iW s3.W.S
sym_walk wD := run code jt cuts c4.i c4.S
sym_walk wP4 := run code jt cuts s4.i s4.P.S
sym_walk wR4 := run code jt cuts s4.iR s4.R.S
sym_walk wW4 := run code jt cuts s4.iW s4.W.S
sym_walk wP5 := run code jt cuts s5.i s5.P.S
sym_walk wR5 := run code jt cuts s5.iR s5.R.S
sym_walk wW5 := run code jt cuts s5.iW s5.W.S
sym_walk wP6 := run code jt cuts s6.i s6.P.S
sym_walk wR6 := run code jt cuts s6.iR s6.R.S
sym_walk wW6 := run code jt cuts s6.iW s6.W.S
sym_walk wP7 := run code jt cuts s7.i s7.P.S
sym_walk wR7 := run code jt cuts s7.iR s7.R.S
sym_walk wW7 := run code jt cuts s7.iW s7.W.S
sym_walk wE := run code jt cuts c8.i c8.S

theorem ok0 : SiteOk s0 wP0.S0 wP0.S1 wR0.S0 wW0.S0 :=
  ⟨wP0, wR0, wW0, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem ok1 : SiteOk s1 wP1.S0 wP1.S1 wR1.S0 wW1.S0 :=
  ⟨wP1, wR1, wW1, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem ok2 : SiteOk s2 wP2.S0 wP2.S1 wR2.S0 wW2.S0 :=
  ⟨wP2, wR2, wW2, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem ok3 : SiteOk s3 wP3.S0 wP3.S1 wR3.S0 wW3.S0 :=
  ⟨wP3, wR3, wW3, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem ok4 : SiteOk s4 wP4.S0 wP4.S1 wR4.S0 wW4.S0 :=
  ⟨wP4, wR4, wW4, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem ok5 : SiteOk s5 wP5.S0 wP5.S1 wR5.S0 wW5.S0 :=
  ⟨wP5, wR5, wW5, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem ok6 : SiteOk s6 wP6.S0 wP6.S1 wR6.S0 wW6.S0 :=
  ⟨wP6, wR6, wW6, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem ok7 : SiteOk s7 wP7.S0 wP7.S1 wR7.S0 wW7.S0 :=
  ⟨wP7, wR7, wW7, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- `wL`'s leaf: the sizes in their registers and the last table's at `192(%rsp)`. -/
theorem wL_ok : writesWithin wL.S0 [(0, 200, 208)] = true ∧ regsIn wL.S0 (rspR :: s0.regs) = true ∧
    ∀ i < 8, findWrite 0 (200 + i) wL.S0.mem = some (.var 26, i) := by
  heavy_decide

/-- `wD`'s leaf, at the call of `duplex`: the challenge at `480` (RDI), the state at `960` (RSI). -/
theorem wD_ok : writesWithin wD.S0 [(0, 0, 8)] = true ∧ regsIn wD.S0 r4 = true ∧
    wD.S0.reg .rdi = some (.ptr 0 488) ∧ wD.S0.reg .rsi = some (.ptr 0 968) ∧
    wD.S0.reg .rsp = some (.ptr 0 0) := by
  heavy_decide

/-- `wE`'s leaf: the words at `848` and `880`. -/
theorem wE_ok : writesWithin wE.S0 [(0, 856, 864), (0, 888, 896)] = true ∧ regsIn wE.S0 (rspR :: r8) = true ∧
    (∀ i < 8, findWrite 0 (856 + i) wE.S0.mem = some (.lit 2, i)) ∧
    ∀ i < 8, findWrite 0 (888 + i) wE.S0.mem = some (.lit 0, i) := by
  heavy_decide

end

end ProverAsm.Transcript.X64Tier.Announce
