module

public import ProverAsm.Bus.X64.Products.RL.Cuts
public import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Div
public import Elf.X64.Sym.Cfg.Call2
public import ProverAsm.Bus.X64.Products.Ghosts
public import ProverAsm.Heavy
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Div
public meta import Elf.X64.Sym.Cfg.Call2
public meta import ProverAsm.Bus.X64.Products.Ghosts
public meta import ProverAsm.Bus.X64.Products.RL.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Bus.GkrProveProductsWith

/-!
# `gkr::prove_products_with`: `RL`'s walks, the round's transcript and parts a and f

The symbolic walks of `RL`'s cuts (`RL/Cuts.lean`), from the round's head to the message's start (`stopsA`), part a (`stopsA2`), part f (`stopsF2`); the batch's turns are in `RL/WalksBt.lean`, `CH`'s stub in `RL/Stub.lean`.
-/

namespace ProverAsm.Bus.X64.Products.RL

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Bus.GkrProveProductsWith

set_option Elab.async false

@[expose] public section

sym_walk wRl := run code jumpTargets stopsA rl.i rl.S
sym_walk wAs5391 := run code jumpTargets stopsA (asR 5391).i (asR 5391).S
sym_walk wAs5394 := run code jumpTargets stopsA (asR 5394).i (asR 5394).S
sym_walk wAs5397 := run code jumpTargets stopsA (asR 5397).i (asR 5397).S
sym_walk wAs5400 := run code jumpTargets stopsA (asR 5400).i (asR 5400).S
sym_walk wDx := run code jumpTargets stopsA dx.i dx.S
sym_walk wPu := run code jumpTargets stopsA pu.i pu.S

/-- Into `eqr`: `eq_table`'s arguments kept (R12, R14, R15); the trees' states' ghosts kept. -/
def gsEqr : List (Nat × Src) := [(293, .reg .r12), (294, .reg .r14), (295, .reg .r15)]

/-- The ranges `pu`'s walk writes: the local area, its return slot, the round point's slot. -/
def puLims : List (Nat × Nat × Nat) := [(8, 0, 3072), (9, 0, 8), (own 1, 0, 24)]

end

public section

/-- `pu` to `eqr` over `eq_table`, which writes its `Vec` at 1472. -/
theorem okPuEqr :
    callOk2 (srcσ wPu.S2 gsEqr) [] [] pu eqr 26 wPu.S2 puLims [(8, 1472, 1496)] [] = true := by
  heavy_decide

end

@[expose] public section

sym_walk wA5454 := run code jumpTargets stopsA2 eqr.i eqr.S
sym_walk wA5468 := run code jumpTargets stopsA2 pmA.i pmA.S
sym_walk wA6189 := run code jumpTargets stopsA2 j713.i j713.S
sym_walk wA6194 := run code jumpTargets stopsA2 cpA.i cpA.S
sym_walk wA6228 := run code jumpTargets stopsA2 j716.i j716.S
sym_walk wA6237 := run code jumpTargets stopsA2 eqA.i eqA.S
sym_walk wA6359 := run code jumpTargets stopsA2 (lgA 6359).i (lgA 6359).S
sym_walk wA6361 := run code jumpTargets stopsA2 (lgA 6361).i (lgA 6361).S
sym_walk wA6363 := run code jumpTargets stopsA2 (lgA 6363).i (lgA 6363).S

sym_walk wF8350 := run code jumpTargets stopsF2 (cutF 8350).i (cutF 8350).S
sym_walk wF8356 := run code jumpTargets stopsF2 (cutF 8356).i (cutF 8356).S
sym_walk wF8362 := run code jumpTargets stopsF2 (cutF 8362).i (cutF 8362).S
sym_walk wF8368 := run code jumpTargets stopsF2 (cutF 8368).i (cutF 8368).S
sym_walk wF8374 := run code jumpTargets stopsF2 (cutF 8374).i (cutF 8374).S
sym_walk wF8388 := run code jumpTargets stopsF2 (cutF 8388).i (cutF 8388).S
sym_walk wF8398 := run code jumpTargets stopsF2 (cutF 8398).i (cutF 8398).S
sym_walk wF8402 := run code jumpTargets stopsF2 (cutF 8402).i (cutF 8402).S
sym_walk wF8421 := run code jumpTargets stopsF2 (cutF 8421).i (cutF 8421).S
sym_walk wF8431 := run code jumpTargets stopsF2 (cutF 8431).i (cutF 8431).S
sym_walk wF8435 := run code jumpTargets stopsF2 (cutF 8435).i (cutF 8435).S
sym_walk wF8454 := run code jumpTargets stopsF2 (cutF 8454).i (cutF 8454).S
sym_walk wF8464 := run code jumpTargets stopsF2 (cutF 8464).i (cutF 8464).S
sym_walk wF8468 := run code jumpTargets stopsF2 (cutF 8468).i (cutF 8468).S
sym_walk wF8474 := run code jumpTargets stopsF2 (cutF 8474).i (cutF 8474).S
sym_walk wF8480 := run code jumpTargets stopsF2 (cutF 8480).i (cutF 8480).S
sym_walk wF8486 := run code jumpTargets stopsF2 (cutF 8486).i (cutF 8486).S
sym_walk wF8492 := run code jumpTargets stopsF2 (cutF 8492).i (cutF 8492).S


end

end ProverAsm.Bus.X64.Products.RL
