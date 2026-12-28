module

public import ProverX64V3Clmul.Shim.ProgramNew.Cuts
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Shim.ProgramNew.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Isa.ProgramNew

/-!
# `Program::new`'s result (P5): the walk

From `fin` (`.LBB188_325`) the code writes the slot's 216 bytes and returns: no branch, no call
(`wFin`, one `ret` leaf). The slot's 27 words (`resV`): the compiled program's 16 words, copied
by `vmovups` from RSI's 128 bytes (`load 2 (8 k) 8`); the stacked bytecode's capacity (`36`),
buffer (`31`) and length (`40`); `bytecode.blocks`' capacity (`64`), buffer (`65`) and length
(`66`); the stacked length again (`40`); the IV's four words (`60` to `63`, through `416(%rsp)`).
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Fin

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Shim.ProgramNew ProverX64V3Clmul.Isa.ProgramNew

set_option Elab.async false

@[expose] public section

sym_walk wFin := run ProverX64V3Clmul.Isa.ProgramNew.code [] [] fin.i fin.S

/-- The leaf's writes: the frame (the IV through `416(%rsp)`) and the slot. -/
abbrev limF : List (Nat × Nat × Nat) := [(0, 0, fsz), (1, 0, 216)]

/-- The slot's words, in order. -/
def resV : List Sym :=
  (List.range 16).map (fun k ↦ .load 2 (8 * k) 8) ++
    [.var 36, .var 31, .var 40, .var 64, .var 65, .var 66, .var 40, .var 60, .var 61, .var 62,
      .var 63]

theorem exitFin : exitOk fsz fin.toCut wFin.S0 (.var 16) limF = true := by decide +kernel

theorem wrFin : writesWithin wFin.S0 limF = true := by decide +kernel

/-- **The slot's bytes**: byte `t` of word `k` is byte `t` of `resV`'s `k`th. -/
theorem fwFin : ∀ k < 27, ∀ t < 8,
    findWrite 1 (8 * k + t) wFin.S0.mem = some (resV.getD k (.lit 0), t) := by decide +kernel

/-- The slot's first 128 bytes are loads of the compiled program's words. -/
theorem resV_load : ∀ j < 128, resV.getD (j / 8) (.lit 0) = .load 2 (8 * (j / 8)) 8 := by
  decide +kernel

/-- The slot's last 32 bytes are the IV's words. -/
theorem resV_iv : ∀ j < 32, resV.getD (23 + j / 8) (.lit 0) = .var (60 + j / 8) := by
  decide +kernel

end

end ProverX64V3Clmul.Shim.ProgramNew.Fin
