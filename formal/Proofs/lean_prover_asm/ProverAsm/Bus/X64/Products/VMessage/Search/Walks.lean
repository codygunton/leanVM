module

public import ProverAsm.Bus.X64.Products.VMessage.Search.Cuts
public import ProverAsm.Bus.X64.Products.VMessage.Base
public import ProverAsm.Bus.X64.Products.Closure.KitSearch
public import ProverAsm.Heavy
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Products.VMessage.Search.Cuts
public meta import ProverAsm.Bus.X64.Products.Closure.KitSearch
public meta import Bridge.ProverX64V3Clmul.Code.Bus.MessageClosure0

/-!
# `vertical::message`'s task: the search's walks

From the loop's body `lc` (`wL`: no run to `sn`, more to the probe `sp`, one to the last probe `sf`),
the probe (`wP`: to itself or `sf`), the last probe (`wF`: the index 0 to `sn`, else the run's end
`se`), the run's end (`wE`: covered to the loop's head, else `sn`). Each edge checked, with the run
the target reads (region 8, ghost 44) at the runs' buffer (ghost 31).
-/

namespace ProverAsm.Bus.X64.Products.VMessage

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.Products.Closure
open ProverX64V3Clmul.Bus.MessageClosure0 (code)

set_option Elab.async false

@[expose] public section

/-- The search's cuts. -/
def scuts : List Nat := [head.i, sp.i, sf.i, se.i, sn.i]

/-- The runs' count halved. -/
def hlfL : Sym := .bin .shr .W64 (.var 28) (.lit 1)

/-- The edge from `lc` to the probe. -/
def σL1 : List (Nat × Sym) :=
  [(38, .bin .shl .W64 (.var 29) (.lit 4)), (39, hlfL), (40, .lit 0), (41, .var 28), (42, hlfL),
    (43, .bin .shl .W64 hlfL (.lit 4)), (44, .bin .add .W64 (.var 31) (.bin .shl .W64 hlfL (.lit 4)))]

/-- The edge from `lc` to the last probe. -/
def σL2 : List (Nat × Sym) :=
  [(38, .bin .shl .W64 (.var 29) (.lit 4)), (39, .lit 0), (43, .lit 0),
    (44, .bin .add .W64 (.var 31) (.lit 0))]

/-- The kinds of the search cuts' regions. -/
def ksS : List Kd := ksB ++ [.rd]

end

sym_walk wL := run code jt scuts lc.i lc.S
sym_walk wP := run code jt scuts sp.i sp.S
sym_walk wF := run code jt scuts sf.i sf.S
sym_walk wE := run code jt scuts se.i se.S

public section

theorem sp_kinds : kindsOk sp ksS 8 = true := by decide
theorem sf_kinds : kindsOk sf ksS 8 = true := by decide
theorem se_kinds : kindsOk se ksS 8 = true := by decide

theorem eL0 : edgeOk2 [] lc sn 8 wL.S0 dirtyB = true ∧ (lc.dirty ++ dirtyB).all (covered [] [] lc sn) = true := by
  heavy_decide
theorem eL1 : edgeOk2 σL1 lc sp 8 wL.S1 dirtyB = true ∧ (lc.dirty ++ dirtyB).all (covered σL1 [] lc sp) = true := by
  heavy_decide
theorem eL2 : edgeOk2 σL2 lc sf 8 wL.S2 dirtyB = true ∧ (lc.dirty ++ dirtyB).all (covered σL2 [] lc sf) = true := by
  heavy_decide
theorem eP1 : edgeOk2 (σP1 8 31) sp sp 8 wP.S0 dirtyB = true ∧
    (sp.dirty ++ dirtyB).all (covered (σP1 8 31) [] sp sp) = true := by
  heavy_decide
theorem eP2 : edgeOk2 (σP2 8 31) sp sf 8 wP.S1 dirtyB = true ∧
    (sp.dirty ++ dirtyB).all (covered (σP2 8 31) [] sp sf) = true := by
  heavy_decide
theorem eF0 : edgeOk2 [] sf sn 8 wF.S0 dirtyB = true ∧ (sf.dirty ++ dirtyB).all (covered [] [] sf sn) = true := by
  heavy_decide
theorem eF1 : edgeOk2 (σE 8 31) sf se 8 wF.S1 dirtyB = true ∧
    (sf.dirty ++ dirtyB).all (covered (σE 8 31) [] sf se) = true := by
  heavy_decide
theorem eE0 : edgeOk2 [] se head 8 wE.S0 dirtyB = true ∧ (se.dirty ++ dirtyB).all (covered [] [] se head) = true := by
  heavy_decide
theorem eE1 : edgeOk2 [] se sn 8 wE.S0 dirtyB = true ∧ (se.dirty ++ dirtyB).all (covered [] [] se sn) = true := by
  heavy_decide

end

end ProverAsm.Bus.X64.Products.VMessage
