module

public import ProverAsm.Bus.X64.Products.RL.CD.Step
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Products.RL.CD.Step
public meta import Bridge.ProverX64V3Clmul.Code.Bus.GkrProveProductsWith

/-!
# `gkr::prove_products_with`: `RL`'s vertical message, part d's walks

The walks from part d's cuts (`CD.Cuts`, `stopsCD`), the chunks' `Vec` and the three `coarsen`s,
up to part e's entry `ve`, each checked by `walkR`: its `Plain` cuts, the cuts its calls return to
(`__rust_alloc`, `__rust_realloc`, `coarsen`; `cdCallee`), a leaf at a panic's call (`cdPanics`)
with RSP the local area's base. The leaves at the chunks' slot cuts (`chB`, `chL`, `chN`, which
have a region of their own) and at the chunks' failed growth (8898) are left to the caller (`outs`).
-/

namespace ProverAsm.Bus.X64.Products.RL.CD

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Bus.GkrProveProductsWith

set_option Elab.async false

@[expose] public section

sym_walk wd0 := run code jumpTargets stopsCD d0.i d0.S

end

public section

theorem okd0 : walkR d0 [cc0] [(chA 1), (chA 2), (chA 3)] cdCallee [] cdPanics
    (run code jumpTargets stopsCD d0.i d0.S) = true := by
  rw [wd0]; decide +kernel

theorem gld0 : E.glOk cdKeep d0 [cc0] [] (fun _ => {}) (run code jumpTargets stopsCD d0.i d0.S) = true := by
  rw [wd0]; decide +kernel

theorem ccd0 : ccOk d0 (run code jumpTargets stopsCD d0.i d0.S) = true := by
  rw [wd0]; decide +kernel

theorem dcd0 : dCallOk d0 [(chA 1), (chA 2), (chA 3)] cdCallee ProverAsm.Runtime.rustAllocLabel [(.rsi, .lit 8)] allocSz
    (run code jumpTargets stopsCD d0.i d0.S) = true := by
  rw [wd0]; decide +kernel

end

@[expose] public section

sym_walk wchA1 := run code jumpTargets stopsCD (chA 1).i (chA 1).S

end

public section

theorem okchA1 : walkR (chA 1) [] [] cdCallee [7502] cdPanics
    (run code jumpTargets stopsCD (chA 1).i (chA 1).S) = true := by
  rw [wchA1]; decide +kernel

end

@[expose] public section

sym_walk wchB1 := run code jumpTargets stopsCD (chB 1).i (chB 1).S

end

public section

theorem okchB1 : walkR (chB 1) [] [] cdCallee [7526] cdPanics
    (run code jumpTargets stopsCD (chB 1).i (chB 1).S) = true := by
  rw [wchB1]; decide +kernel

end

@[expose] public section

sym_walk wchL1 := run code jumpTargets stopsCD (chL 1).i (chL 1).S

end

public section

theorem okchL1 : walkR (chL 1) [cc0] [(chG 1), (chG 2), (chG 3)] cdCallee [7526, 8898] cdPanics
    (run code jumpTargets stopsCD (chL 1).i (chL 1).S) = true := by
  rw [wchL1]; decide +kernel

end

@[expose] public section

sym_walk wchG1 := run code jumpTargets stopsCD (chG 1).i (chG 1).S

end

public section

theorem okchG1 : walkR (chG 1) [] [] cdCallee [7509] cdPanics
    (run code jumpTargets stopsCD (chG 1).i (chG 1).S) = true := by
  rw [wchG1]; decide +kernel

end

@[expose] public section

sym_walk wchN1 := run code jumpTargets stopsCD (chN 1).i (chN 1).S

end

public section

theorem okchN1 : walkR (chN 1) [] [] cdCallee [7526] cdPanics
    (run code jumpTargets stopsCD (chN 1).i (chN 1).S) = true := by
  rw [wchN1]; decide +kernel

end

@[expose] public section

sym_walk wchA2 := run code jumpTargets stopsCD (chA 2).i (chA 2).S

end

public section

theorem okchA2 : walkR (chA 2) [] [] cdCallee [7502] cdPanics
    (run code jumpTargets stopsCD (chA 2).i (chA 2).S) = true := by
  rw [wchA2]; decide +kernel

end

@[expose] public section

sym_walk wchB2 := run code jumpTargets stopsCD (chB 2).i (chB 2).S

end

public section

theorem okchB2 : walkR (chB 2) [] [] cdCallee [7526] cdPanics
    (run code jumpTargets stopsCD (chB 2).i (chB 2).S) = true := by
  rw [wchB2]; decide +kernel

end

@[expose] public section

sym_walk wchL2 := run code jumpTargets stopsCD (chL 2).i (chL 2).S

end

public section

theorem okchL2 : walkR (chL 2) [cc0] [(chG 2), (chG 3)] cdCallee [7526, 8898] cdPanics
    (run code jumpTargets stopsCD (chL 2).i (chL 2).S) = true := by
  rw [wchL2]; decide +kernel

end

@[expose] public section

sym_walk wchG2 := run code jumpTargets stopsCD (chG 2).i (chG 2).S

end

public section

theorem okchG2 : walkR (chG 2) [] [] cdCallee [7509] cdPanics
    (run code jumpTargets stopsCD (chG 2).i (chG 2).S) = true := by
  rw [wchG2]; decide +kernel

end

@[expose] public section

sym_walk wchN2 := run code jumpTargets stopsCD (chN 2).i (chN 2).S

end

public section

theorem okchN2 : walkR (chN 2) [] [] cdCallee [7526] cdPanics
    (run code jumpTargets stopsCD (chN 2).i (chN 2).S) = true := by
  rw [wchN2]; decide +kernel

end

@[expose] public section

sym_walk wchA3 := run code jumpTargets stopsCD (chA 3).i (chA 3).S

end

public section

theorem okchA3 : walkR (chA 3) [] [] cdCallee [7502] cdPanics
    (run code jumpTargets stopsCD (chA 3).i (chA 3).S) = true := by
  rw [wchA3]; decide +kernel

end

@[expose] public section

sym_walk wchB3 := run code jumpTargets stopsCD (chB 3).i (chB 3).S

end

public section

theorem okchB3 : walkR (chB 3) [] [] cdCallee [7526] cdPanics
    (run code jumpTargets stopsCD (chB 3).i (chB 3).S) = true := by
  rw [wchB3]; decide +kernel

end

@[expose] public section

sym_walk wchL3 := run code jumpTargets stopsCD (chL 3).i (chL 3).S

end

public section

theorem okchL3 : walkR (chL 3) [cc0] [(chG 3)] cdCallee [7526, 8898] cdPanics
    (run code jumpTargets stopsCD (chL 3).i (chL 3).S) = true := by
  rw [wchL3]; decide +kernel

end

@[expose] public section

sym_walk wchG3 := run code jumpTargets stopsCD (chG 3).i (chG 3).S

end

public section

theorem okchG3 : walkR (chG 3) [] [] cdCallee [7509] cdPanics
    (run code jumpTargets stopsCD (chG 3).i (chG 3).S) = true := by
  rw [wchG3]; decide +kernel

end

@[expose] public section

sym_walk wchN3 := run code jumpTargets stopsCD (chN 3).i (chN 3).S

end

public section

theorem okchN3 : walkR (chN 3) [] [] cdCallee [7526] cdPanics
    (run code jumpTargets stopsCD (chN 3).i (chN 3).S) = true := by
  rw [wchN3]; decide +kernel

end

@[expose] public section

sym_walk wcc0 := run code jumpTargets stopsCD cc0.i cc0.S

end

public section

theorem okcc0 : walkR cc0 [] [co0] cdCallee [] cdPanics
    (run code jumpTargets stopsCD cc0.i cc0.S) = true := by
  rw [wcc0]; decide +kernel

theorem dccc0 : dCallOk cc0 [co0] cdCallee ProverAsm.Contract.Bus.Balance.coarsenLabel
    [(.rdi, .ptr 8 1344), (.rsi, .var 1316), (.rdx, .var 1317)] (fun _ _ => true)
    (run code jumpTargets stopsCD cc0.i cc0.S) = true := by
  rw [wcc0]; decide +kernel

end

@[expose] public section

sym_walk wco0 := run code jumpTargets stopsCD co0.i co0.S

end

public section

theorem okco0 : walkR co0 [] [co1] cdCallee [] cdPanics
    (run code jumpTargets stopsCD co0.i co0.S) = true := by
  rw [wco0]; decide +kernel

theorem dcco0 : dCallOk co0 [co1] cdCallee ProverAsm.Contract.Bus.Balance.coarsenLabel
    [(.rdi, .ptr 8 1344), (.rsi, .var 1213), (.rdx, .var 1214)] (fun _ _ => true)
    (run code jumpTargets stopsCD co0.i co0.S) = true := by
  rw [wco0]; decide +kernel

end

@[expose] public section

sym_walk wco1 := run code jumpTargets stopsCD co1.i co1.S

end

public section

theorem okco1 : walkR co1 [] [co2] cdCallee [] cdPanics
    (run code jumpTargets stopsCD co1.i co1.S) = true := by
  rw [wco1]; decide +kernel

theorem dcco1 : dCallOk co1 [co2] cdCallee ProverAsm.Contract.Bus.Balance.coarsenLabel
    [(.rdi, .ptr 8 1344), (.rsi, .var 1223), (.rdx, .var 1224)] (fun _ _ => true)
    (run code jumpTargets stopsCD co1.i co1.S) = true := by
  rw [wco1]; decide +kernel

end

@[expose] public section

sym_walk wco2 := run code jumpTargets stopsCD co2.i co2.S

end

public section

theorem okco2 : walkR co2 [ve] [] cdCallee [] cdPanics
    (run code jumpTargets stopsCD co2.i co2.S) = true := by
  rw [wco2]; decide +kernel

theorem glco2 : E.glOk cdKeep co2 [ve] [] (fun _ => {}) (run code jumpTargets stopsCD co2.i co2.S) = true := by
  rw [wco2]; decide +kernel

end

end ProverAsm.Bus.X64.Products.RL.CD
