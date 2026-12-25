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
with RSP the local area's base. The leaves at the chunks' slot cuts (`chB`, `chW`, which have a
region of their own) are left to the caller (`outs`) and checked by `chOut`; the walks from them by
`chOk`; the chunks' edges' conditions and ghosts by `chLk`.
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

theorem coChA1 : chOut (chA 1) [chB 1] (run code jumpTargets stopsCD (chA 1).i (chA 1).S) = true := by
  rw [wchA1]; decide +kernel

theorem lkChA1 : chLk (chA 1) [chB 1] (run code jumpTargets stopsCD (chA 1).i (chA 1).S) = true := by
  rw [wchA1]; decide +kernel

end

@[expose] public section

sym_walk wchB1 := run code jumpTargets stopsCD (chB 1).i (chB 1).S

end

public section

theorem okchB1 : chOk (chB 1) [chL 1] (run code jumpTargets stopsCD (chB 1).i (chB 1).S) = true := by
  rw [wchB1]; decide +kernel

theorem lkChB1 : chLk (chB 1) [chL 1] (run code jumpTargets stopsCD (chB 1).i (chB 1).S) = true := by
  rw [wchB1]; decide +kernel

end

@[expose] public section

sym_walk wchL1 := run code jumpTargets stopsCD (chL 1).i (chL 1).S

end

public section

theorem okchL1 : walkR (chL 1) [cc0, e80] [(chG 1), (chG 2), (chG 3)] cdCallee [7520] cdPanics
    (run code jumpTargets stopsCD (chL 1).i (chL 1).S) = true := by
  rw [wchL1]; decide +kernel

theorem coChL1 : chOut (chL 1) [(chW 1), (chW 2), (chW 3)] (run code jumpTargets stopsCD (chL 1).i (chL 1).S) = true := by
  rw [wchL1]; decide +kernel

theorem lkChL1 : chLk (chL 1) [(chW 1), (chW 2), (chW 3)] (run code jumpTargets stopsCD (chL 1).i (chL 1).S) = true := by
  rw [wchL1]; decide +kernel

theorem glChL1 : E.glOk cdKeep (chL 1) [cc0, e80] [] (fun _ => {}) (run code jumpTargets stopsCD (chL 1).i (chL 1).S) = true := by
  rw [wchL1]; decide +kernel

theorem ccChL1 : ccOk (chL 1) (run code jumpTargets stopsCD (chL 1).i (chL 1).S) = true := by
  rw [wchL1]; decide +kernel

theorem dcChL1 : dCallOk (chL 1) [(chG 1), (chG 2), (chG 3)] cdCallee ProverAsm.Runtime.rustReallocLabel
    [(.rdi, .var 1320), (.rsi, .bin .shl .W64 (.var 1327) (.lit 4)), (.rdx, .lit 8)] reallocSz
    (run code jumpTargets stopsCD (chL 1).i (chL 1).S) = true := by
  rw [wchL1]; decide +kernel

end

@[expose] public section

sym_walk wchW1 := run code jumpTargets stopsCD (chW 1).i (chW 1).S

end

public section

theorem okchW1 : chOk (chW 1) [chL 1] (run code jumpTargets stopsCD (chW 1).i (chW 1).S) = true := by
  rw [wchW1]; decide +kernel

theorem lkChW1 : chLk (chW 1) [chL 1] (run code jumpTargets stopsCD (chW 1).i (chW 1).S) = true := by
  rw [wchW1]; decide +kernel

end

@[expose] public section

sym_walk wchG1 := run code jumpTargets stopsCD (chG 1).i (chG 1).S

end

public section

theorem okchG1 : walkR (chG 1) [chN 1] [] cdCallee [] cdPanics
    (run code jumpTargets stopsCD (chG 1).i (chG 1).S) = true := by
  rw [wchG1]; decide +kernel

theorem lkChG1 : chLk (chG 1) [chN 1] (run code jumpTargets stopsCD (chG 1).i (chG 1).S) = true := by
  rw [wchG1]; decide +kernel

theorem glChG1 : E.glOk cdKeep (chG 1) [chN 1] [] (fun _ => {}) (run code jumpTargets stopsCD (chG 1).i (chG 1).S) = true := by
  rw [wchG1]; decide +kernel

end

@[expose] public section

sym_walk wchN1 := run code jumpTargets stopsCD (chN 1).i (chN 1).S

end

public section

theorem okchN1 : walkR (chN 1) [] [] cdCallee [7520] cdPanics
    (run code jumpTargets stopsCD (chN 1).i (chN 1).S) = true := by
  rw [wchN1]; decide +kernel

theorem coChN1 : chOut (chN 1) [chW 1] (run code jumpTargets stopsCD (chN 1).i (chN 1).S) = true := by
  rw [wchN1]; decide +kernel

theorem lkChN1 : chLk (chN 1) [chW 1] (run code jumpTargets stopsCD (chN 1).i (chN 1).S) = true := by
  rw [wchN1]; decide +kernel

end

@[expose] public section

sym_walk wchA2 := run code jumpTargets stopsCD (chA 2).i (chA 2).S

end

public section

theorem okchA2 : walkR (chA 2) [] [] cdCallee [7502] cdPanics
    (run code jumpTargets stopsCD (chA 2).i (chA 2).S) = true := by
  rw [wchA2]; decide +kernel

theorem coChA2 : chOut (chA 2) [chB 2] (run code jumpTargets stopsCD (chA 2).i (chA 2).S) = true := by
  rw [wchA2]; decide +kernel

theorem lkChA2 : chLk (chA 2) [chB 2] (run code jumpTargets stopsCD (chA 2).i (chA 2).S) = true := by
  rw [wchA2]; decide +kernel

end

@[expose] public section

sym_walk wchB2 := run code jumpTargets stopsCD (chB 2).i (chB 2).S

end

public section

theorem okchB2 : chOk (chB 2) [chL 2] (run code jumpTargets stopsCD (chB 2).i (chB 2).S) = true := by
  rw [wchB2]; decide +kernel

theorem lkChB2 : chLk (chB 2) [chL 2] (run code jumpTargets stopsCD (chB 2).i (chB 2).S) = true := by
  rw [wchB2]; decide +kernel

end

@[expose] public section

sym_walk wchL2 := run code jumpTargets stopsCD (chL 2).i (chL 2).S

end

public section

theorem okchL2 : walkR (chL 2) [cc0, e80] [(chG 2), (chG 3)] cdCallee [7520] cdPanics
    (run code jumpTargets stopsCD (chL 2).i (chL 2).S) = true := by
  rw [wchL2]; decide +kernel

theorem coChL2 : chOut (chL 2) [(chW 2), (chW 3)] (run code jumpTargets stopsCD (chL 2).i (chL 2).S) = true := by
  rw [wchL2]; decide +kernel

theorem lkChL2 : chLk (chL 2) [(chW 2), (chW 3)] (run code jumpTargets stopsCD (chL 2).i (chL 2).S) = true := by
  rw [wchL2]; decide +kernel

theorem glChL2 : E.glOk cdKeep (chL 2) [cc0, e80] [] (fun _ => {}) (run code jumpTargets stopsCD (chL 2).i (chL 2).S) = true := by
  rw [wchL2]; decide +kernel

theorem ccChL2 : ccOk (chL 2) (run code jumpTargets stopsCD (chL 2).i (chL 2).S) = true := by
  rw [wchL2]; decide +kernel

theorem dcChL2 : dCallOk (chL 2) [(chG 2), (chG 3)] cdCallee ProverAsm.Runtime.rustReallocLabel
    [(.rdi, .var 1320), (.rsi, .bin .shl .W64 (.var 1327) (.lit 4)), (.rdx, .lit 8)] reallocSz
    (run code jumpTargets stopsCD (chL 2).i (chL 2).S) = true := by
  rw [wchL2]; decide +kernel

end

@[expose] public section

sym_walk wchW2 := run code jumpTargets stopsCD (chW 2).i (chW 2).S

end

public section

theorem okchW2 : chOk (chW 2) [chL 2] (run code jumpTargets stopsCD (chW 2).i (chW 2).S) = true := by
  rw [wchW2]; decide +kernel

theorem lkChW2 : chLk (chW 2) [chL 2] (run code jumpTargets stopsCD (chW 2).i (chW 2).S) = true := by
  rw [wchW2]; decide +kernel

end

@[expose] public section

sym_walk wchG2 := run code jumpTargets stopsCD (chG 2).i (chG 2).S

end

public section

theorem okchG2 : walkR (chG 2) [chN 2] [] cdCallee [] cdPanics
    (run code jumpTargets stopsCD (chG 2).i (chG 2).S) = true := by
  rw [wchG2]; decide +kernel

theorem lkChG2 : chLk (chG 2) [chN 2] (run code jumpTargets stopsCD (chG 2).i (chG 2).S) = true := by
  rw [wchG2]; decide +kernel

theorem glChG2 : E.glOk cdKeep (chG 2) [chN 2] [] (fun _ => {}) (run code jumpTargets stopsCD (chG 2).i (chG 2).S) = true := by
  rw [wchG2]; decide +kernel

end

@[expose] public section

sym_walk wchN2 := run code jumpTargets stopsCD (chN 2).i (chN 2).S

end

public section

theorem okchN2 : walkR (chN 2) [] [] cdCallee [7520] cdPanics
    (run code jumpTargets stopsCD (chN 2).i (chN 2).S) = true := by
  rw [wchN2]; decide +kernel

theorem coChN2 : chOut (chN 2) [chW 2] (run code jumpTargets stopsCD (chN 2).i (chN 2).S) = true := by
  rw [wchN2]; decide +kernel

theorem lkChN2 : chLk (chN 2) [chW 2] (run code jumpTargets stopsCD (chN 2).i (chN 2).S) = true := by
  rw [wchN2]; decide +kernel

end

@[expose] public section

sym_walk wchA3 := run code jumpTargets stopsCD (chA 3).i (chA 3).S

end

public section

theorem okchA3 : walkR (chA 3) [] [] cdCallee [7502] cdPanics
    (run code jumpTargets stopsCD (chA 3).i (chA 3).S) = true := by
  rw [wchA3]; decide +kernel

theorem coChA3 : chOut (chA 3) [chB 3] (run code jumpTargets stopsCD (chA 3).i (chA 3).S) = true := by
  rw [wchA3]; decide +kernel

theorem lkChA3 : chLk (chA 3) [chB 3] (run code jumpTargets stopsCD (chA 3).i (chA 3).S) = true := by
  rw [wchA3]; decide +kernel

end

@[expose] public section

sym_walk wchB3 := run code jumpTargets stopsCD (chB 3).i (chB 3).S

end

public section

theorem okchB3 : chOk (chB 3) [chL 3] (run code jumpTargets stopsCD (chB 3).i (chB 3).S) = true := by
  rw [wchB3]; decide +kernel

theorem lkChB3 : chLk (chB 3) [chL 3] (run code jumpTargets stopsCD (chB 3).i (chB 3).S) = true := by
  rw [wchB3]; decide +kernel

end

@[expose] public section

sym_walk wchL3 := run code jumpTargets stopsCD (chL 3).i (chL 3).S

end

public section

theorem okchL3 : walkR (chL 3) [cc0, e80] [(chG 3)] cdCallee [7520] cdPanics
    (run code jumpTargets stopsCD (chL 3).i (chL 3).S) = true := by
  rw [wchL3]; decide +kernel

theorem coChL3 : chOut (chL 3) [(chW 3)] (run code jumpTargets stopsCD (chL 3).i (chL 3).S) = true := by
  rw [wchL3]; decide +kernel

theorem lkChL3 : chLk (chL 3) [(chW 3)] (run code jumpTargets stopsCD (chL 3).i (chL 3).S) = true := by
  rw [wchL3]; decide +kernel

theorem glChL3 : E.glOk cdKeep (chL 3) [cc0, e80] [] (fun _ => {}) (run code jumpTargets stopsCD (chL 3).i (chL 3).S) = true := by
  rw [wchL3]; decide +kernel

theorem ccChL3 : ccOk (chL 3) (run code jumpTargets stopsCD (chL 3).i (chL 3).S) = true := by
  rw [wchL3]; decide +kernel

theorem dcChL3 : dCallOk (chL 3) [(chG 3)] cdCallee ProverAsm.Runtime.rustReallocLabel
    [(.rdi, .var 1320), (.rsi, .bin .shl .W64 (.var 1327) (.lit 4)), (.rdx, .lit 8)] reallocSz
    (run code jumpTargets stopsCD (chL 3).i (chL 3).S) = true := by
  rw [wchL3]; decide +kernel

end

@[expose] public section

sym_walk wchW3 := run code jumpTargets stopsCD (chW 3).i (chW 3).S

end

public section

theorem okchW3 : chOk (chW 3) [chL 3] (run code jumpTargets stopsCD (chW 3).i (chW 3).S) = true := by
  rw [wchW3]; decide +kernel

theorem lkChW3 : chLk (chW 3) [chL 3] (run code jumpTargets stopsCD (chW 3).i (chW 3).S) = true := by
  rw [wchW3]; decide +kernel

end

@[expose] public section

sym_walk wchG3 := run code jumpTargets stopsCD (chG 3).i (chG 3).S

end

public section

theorem okchG3 : walkR (chG 3) [chN 3] [] cdCallee [] cdPanics
    (run code jumpTargets stopsCD (chG 3).i (chG 3).S) = true := by
  rw [wchG3]; decide +kernel

theorem lkChG3 : chLk (chG 3) [chN 3] (run code jumpTargets stopsCD (chG 3).i (chG 3).S) = true := by
  rw [wchG3]; decide +kernel

theorem glChG3 : E.glOk cdKeep (chG 3) [chN 3] [] (fun _ => {}) (run code jumpTargets stopsCD (chG 3).i (chG 3).S) = true := by
  rw [wchG3]; decide +kernel

end

@[expose] public section

sym_walk wchN3 := run code jumpTargets stopsCD (chN 3).i (chN 3).S

end

public section

theorem okchN3 : walkR (chN 3) [] [] cdCallee [7520] cdPanics
    (run code jumpTargets stopsCD (chN 3).i (chN 3).S) = true := by
  rw [wchN3]; decide +kernel

theorem coChN3 : chOut (chN 3) [chW 3] (run code jumpTargets stopsCD (chN 3).i (chN 3).S) = true := by
  rw [wchN3]; decide +kernel

theorem lkChN3 : chLk (chN 3) [chW 3] (run code jumpTargets stopsCD (chN 3).i (chN 3).S) = true := by
  rw [wchN3]; decide +kernel

end

@[expose] public section

sym_walk we80 := run code jumpTargets stopsCD e80.i e80.S

end

public section

theorem oke80 : walkR e80 [] [] cdCallee [] cdPanics (run code jumpTargets stopsCD e80.i e80.S) = true := by
  rw [we80]; decide +kernel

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
