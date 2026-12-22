module

public import ProverX64V3Clmul.Execute.SegRun.Own.Cuts
public meta import ProverX64V3Clmul.Execute.SegRun.Own.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Execute.PredictionOwn
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.Call2
public meta import Elf.X64.Sym.Cfg.Call2
public import ProverAsm.Heavy
public meta import ProverAsm.Heavy

/-!
# `Prediction::own` (x86-64): the walks from the cuts (`Own.Cuts`)
-/

namespace ProverX64V3Clmul.Execute.SegRun.Own

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.PredictionOwn

set_option Elab.async false

@[expose] public section

/-- The state of a stop call's walk: RSP 8 into the 8 bytes below it. -/
def stopS : SState := init [8] [(.rsp, .ptr 0 8)]

/-- `n = min(at2.cursors.len(), dcur.len())`, as the entry computes it. -/
def nMinS : Sym := .ite (.cmp .ult .W64 (.load 2 48 8) (.load 2 16 8)) (.load 2 48 8) (.load 2 16 8)

/-- The ghosts the entry's walk gives: `n`, the cursors' and the steps' pointers, the prediction's
two words. -/
def σEnt : List (Nat × Sym) :=
  [(22, nMinS), (23, .load 2 8 8), (24, .load 2 40 8), (25, .load 2 24 8), (26, .load 2 88 8)]

/-- With no cursors: the blocks are the dangling `8`. -/
def σEntFin : List (Nat × Sym) := σEnt ++ [(21, .lit 8), (35, .lit 8)]

/-- The window ghosts `w`, `w + 1`, `w + 2` of entry `i` of the steps, the cursors and the block
at ghost `blk`. -/
def winσ (i : Sym) (w blk : Nat) : List (Nat × Sym) := [(w, at8 24 i), (w + 1, at8 23 i), (w + 2, at8 blk i)]

/-- The vector loop over `A` at byte offset `x`. -/
def σVecA (x : Sym) : List (Nat × Sym) :=
  [(27, x), (28, .bin .add .W64 (.var 24) x), (29, .bin .add .W64 (.var 23) x),
    (30, .bin .add .W64 (.var 21) x)]

/-- `i + 1`, the next entry. -/
def inc (j : Nat) : Sym := .bin .add .W64 (.var j) (.lit 1)

/-- The result's words, carried to `tail`. -/
def σRes : List (Nat × Sym) := [(45, resLo), (46, resHi)]

/-- The frame's range a leaf writes. -/
def lim0 : List (Nat × Nat × Nat) := [(0, 0, frameSize)]

/-- The frame and a 64-byte window. -/
def limV : List (Nat × Nat × Nat) := [(0, 0, frameSize), (8, 0, 64)]

/-- The frame and an 8-byte window. -/
def limO : List (Nat × Nat × Nat) := [(0, 0, frameSize), (8, 0, 8)]

/-- The frame and the result. -/
def limF : List (Nat × Nat × Nat) := [(0, 0, frameSize), (1, 0, 16)]

end

sym_walk wEnt := run code (jumpTable code) cuts entry.i entry.S
sym_walk wAllocA := run code (jumpTable code) cuts allocA.i allocA.S
sym_walk wVecA := run code (jumpTable code) cuts vecA.i vecA.S
sym_walk wOneA := run code (jumpTable code) cuts oneA.i oneA.S
sym_walk wAllocB := run code (jumpTable code) cuts allocB.i allocB.S
sym_walk wVecB := run code (jumpTable code) cuts vecB.i vecB.S
sym_walk wOneB := run code (jumpTable code) cuts oneB.i oneB.S
sym_walk wFin := run code (jumpTable code) cuts fin.i fin.S
sym_walk wTail := run code (jumpTable code) cuts tail.i tail.S
sym_walk wStop16 := run code (jumpTable code) [] 16 stopS

/-! ## The walks' leaves at the next cut

The leaf states are definitions of this module (`sym_walk`), so the checks on them are here. -/

public section

theorem ok_ent :
    edgeOk2 σEntFin entry fin 6 wEnt.S0 lim0 = true ∧
    (entry.dirty ++ lim0).all (covered σEntFin [] entry fin) = true ∧
    callOk2 σEnt [(.rax, 21)] [] entry allocA 6 wEnt.S1 lim0 [] [] = true ∧
    (entry.dirty ++ lim0 ++ []).all (covered σEnt (exOf [(.rax, 21)] []) entry allocA) = true ∧
    writesWithin wEnt.S1 lim0 = true ∧ wEnt.S1.reg .rsp = some (.ptr 0 0) ∧
    wEnt.S1.reg .rdi = some (.bin .mul .W64 nMinS (.lit 8)) ∧
    wEnt.S2.reg .rsp = some (.ptr 0 8) ∧ writesWithin wEnt.S0 lim0 = true := by
  heavy_decide

theorem ok_allocA :
    wAllocA.S0.reg .rsp = some (.ptr 0 0) ∧
    edgeOk2 (σVecA (.lit 0)) allocA vecA 6 wAllocA.S1 lim0 = true ∧
    (allocA.dirty ++ lim0).all (covered (σVecA (.lit 0)) [] allocA vecA) = true ∧
    edgeOk2 ((31, .lit 0) :: winσ (.lit 0) 32 21) allocA oneA 6 wAllocA.S2 lim0 = true ∧
    (allocA.dirty ++ lim0).all (covered ((31, .lit 0) :: winσ (.lit 0) 32 21) [] allocA oneA) =
      true := by
  heavy_decide

theorem ok_vecA :
    edgeOk2 (σVecA (.bin .add .W64 (.lit 64) (.var 27))) vecA vecA 6 wVecA.S0 limV = true ∧
    ([(0, 0, frameSize)]).all
      (covered (σVecA (.bin .add .W64 (.lit 64) (.var 27))) [] vecA vecA) = true ∧
    edgeOk2 ((31, n8floorS) :: winσ n8floorS 32 21) vecA oneA 6 wVecA.S1 limV = true ∧
    ([(0, 0, frameSize)]).all (covered ((31, n8floorS) :: winσ n8floorS 32 21) [] vecA oneA) = true ∧
    callOk2 [] [(.rax, 35)] [] vecA allocB 6 wVecA.S2 limV [] [] = true ∧
    ([(0, 0, frameSize)]).all (covered [] (exOf [(.rax, 35)] []) vecA allocB) = true ∧
    wVecA.S2.reg .rsp = some (.ptr 0 0) ∧ wVecA.S2.reg .rdi = some n8S := by
  heavy_decide

theorem ok_oneA :
    edgeOk2 ((31, inc 31) :: winσ (inc 31) 32 21) oneA oneA 6 wOneA.S0 limO = true ∧
    ([(0, 0, frameSize)]).all (covered ((31, inc 31) :: winσ (inc 31) 32 21) [] oneA oneA) = true ∧
    callOk2 [] [(.rax, 35)] [] oneA allocB 6 wOneA.S1 limO [] [] = true ∧
    ([(0, 0, frameSize)]).all (covered [] (exOf [(.rax, 35)] []) oneA allocB) = true ∧
    wOneA.S1.reg .rsp = some (.ptr 0 0) ∧ wOneA.S1.reg .rdi = some n8S := by
  heavy_decide

theorem ok_allocB :
    wAllocB.S0.reg .rsp = some (.ptr 0 0) ∧
    edgeOk2 ((36, .lit 0) :: winσ (.lit 0) 38 35) allocB vecB 6 wAllocB.S1 lim0 = true ∧
    (allocB.dirty ++ lim0).all (covered ((36, .lit 0) :: winσ (.lit 0) 38 35) [] allocB vecB) =
      true ∧
    edgeOk2 ((37, .lit 0) :: winσ (.lit 0) 41 35) allocB oneB 6 wAllocB.S2 lim0 = true ∧
    (allocB.dirty ++ lim0).all (covered ((37, .lit 0) :: winσ (.lit 0) 41 35) [] allocB oneB) =
      true := by
  heavy_decide

/-- `8 ⌊n / 8⌋`, `B`'s vector loop's end. -/
@[expose] def endBS : Sym := .bin .and .W64 maskS nS

theorem ok_vecB :
    edgeOk2 ((36, .bin .add .W64 (.lit 8) (.var 36)) :: winσ (.bin .add .W64 (.lit 8) (.var 36)) 38 35)
      vecB vecB 6 wVecB.S0 limV = true ∧
    ([(0, 0, frameSize)]).all (covered ((36, .bin .add .W64 (.lit 8) (.var 36)) ::
      winσ (.bin .add .W64 (.lit 8) (.var 36)) 38 35) [] vecB vecB) = true ∧
    edgeOk2 [] vecB fin 6 wVecB.S1 limV = true ∧
    ([(0, 0, frameSize)]).all (covered [] [] vecB fin) = true ∧
    edgeOk2 ((37, endBS) :: winσ endBS 41 35) vecB oneB 6 wVecB.S1 limV = true ∧
    ([(0, 0, frameSize)]).all (covered ((37, endBS) :: winσ endBS 41 35) [] vecB oneB) = true := by
  heavy_decide

theorem ok_oneB :
    edgeOk2 ((37, inc 37) :: winσ (inc 37) 41 35) oneB oneB 6 wOneB.S0 limO = true ∧
    ([(0, 0, frameSize)]).all (covered ((37, inc 37) :: winσ (inc 37) 41 35) [] oneB oneB) = true ∧
    edgeOk2 [] oneB fin 6 wOneB.S0 limO = true ∧
    ([(0, 0, frameSize)]).all (covered [] [] oneB fin) = true := by
  heavy_decide


theorem ok_fin :
    exitOk frameSize fin.toCut wFin.S0 (.var 16) limF = true ∧
    callOk2 σRes [] [] fin tail 6 wFin.S1 limF [] [] = true ∧
    (fin.dirty ++ limF ++ []).all (covered σRes [] fin tail) = true ∧
    wFin.S1.reg .rsp = some (.ptr 0 0) ∧ wFin.S1.reg .rdi = some (.var 35) ∧
    (∀ i < 8, findWrite 1 (0 + i) wFin.S0.mem = some (resLo, i)) ∧
    (∀ i < 8, findWrite 1 (8 + i) wFin.S0.mem = some (resHi, i)) := by
  heavy_decide

theorem ok_tail :
    wTail.S0.reg .rsp = some (.ptr 0 (frameSize : Nat)) ∧ wTail.S0.reg .rdi = some (.var 21) ∧
    [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15].all (fun q => wTail.S0.reg q == some (.var q.idx)) ∧
    wTail.S0.mem = [] := by
  heavy_decide

end

end ProverX64V3Clmul.Execute.SegRun.Own
