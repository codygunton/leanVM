module

public import ProverAsm.Bus.X64.Table.Prove.Bind.Large.TagWalks
public import ProverAsm.Bus.X64.Table.Prove.Bind.FewTerms
public meta import ProverAsm.Bus.X64.Table.Prove.Bind.Large.TagWalks
public meta import ProverAsm.Bus.X64.Table.Prove.Bind.Weights
public meta import Elf.X64.Got
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Cut2
public meta import Bridge.ProverX64V3Clmul.Code.Bus.TableSumcheckProve
import ProverAsm.Bus.X64.Kit
import ProverAsm.Heavy

/-!
# The fold of a large table: the sum of the slots (4346 to 4489)

A slot has 24 groups of four words from offset 32. The loop keeps the sum of each group in a register (`locR`) or in the frame (`locM`). `add_terms`: a turn at a slot with the tag 1 adds its words. `sum_up`: behind the loop, `SumWords`'
groups are the sums of four groups.
-/

namespace ProverAsm.Bus.X64.Table.Prove.Bind

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.BodyKit
open ProverX64V3Clmul.Bus.TableSumcheckProve (code jumpTargets)
open ProverX64V3Clmul.KeccakGkr.RowsSums

set_option Elab.async false

@[expose] public section

/-- The groups that the loop keeps in registers. -/
def locR : List (Nat × RegMm) := [(0, .mm6), (1, .mm3), (2, .mm7), (3, .mm4), (5, .mm5), (7, .mm15), (10, .mm0), (11, .mm1), (14, .mm13), (16, .mm14), (17, .mm10), (19, .mm11), (20, .mm8), (21, .mm12), (22, .mm9)]

/-- The groups that the loop keeps in the frame, with their places. -/
def locM : List (Nat × Nat) := [(4, 32), (6, 352), (8, 96), (9, 224), (12, 576), (13, 384), (15, 256), (18, 480), (23, 192)]

/-- The frame's places of `locM`, for the checks of the alignment. -/
def accB : List (Nat × Nat) := [(32, 32), (352, 32), (96, 32), (224, 32), (576, 32), (384, 32), (256, 32), (480, 32), (192, 32)]

/-- **After the job** (4346). Region 1 is `IN_TASK`. Ghosts: 23 the number of the slots, 24 and 25 its two parts. -/
def clearT : Cut2 where
  i := 4346
  rs := [(17, 3848), (26, 1)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.r15, .var 19), (.r12, .var 20), (.r14, .var 22)]
  words := [fw 88 (.ptr 1 0), fw 192 (.var 23), fw 480 (.var 24), fw 384 (.var 25)]
  bounds := frameBounds accB

/-- **The head of the loop** (4386). Region 1 is the slot. Ghosts: 21 the slots, 22 the slot's offset, 23 the end's, 24 the slot, 25 its tag; group `g`'s words are `26 + 4 g` to `29 + 4 g`. -/
def accT : Cut2 where
  i := 4386
  rs := [(17, 3848), (24, 896)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.r15, .var 19), (.r12, .var 20), (.r14, .var 21), (.rcx, .var 22), (.rax, .var 23)]
  words := ⟨1, 0, 1, .var 25⟩ :: locM.flatMap fun p ↦ (List.range 4).map fun t ↦ fw (p.2 + 8 * t) (.var (26 + 4 * p.1 + t))
  aliases := [(.bin .add .W64 (.var 21) (.var 22), 1, 0)]
  bounds := frameBounds accB
  vregs := locR.map fun p ↦ (p.2, (List.range 4).map fun t ↦ .var (26 + 4 * p.1 + t))

/-- **Behind the loop** (4451). Ghosts: 21 the slots, 22 the number of the threads, 23 the address of `free`'s GOT slot, 24 and 25 nothing; the groups as at `accT`. -/
def upT : Cut2 where
  i := 4451
  ret := 4484
  rs := [(17, 3848), (23, 8)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.r15, .var 19), (.r12, .var 20), (.r14, .var 21)]
  words := fw 1120 (.var 22) :: ⟨1, 0, 8, .label "free"⟩ :: locM.flatMap fun p ↦ (List.range 4).map fun t ↦ fw (p.2 + 8 * t) (.var (26 + 4 * p.1 + t))
  labels := [(gotLabel "free", 1)]
  ro := [1]
  bounds := frameBounds accB
  vregs := locR.map fun p ↦ (p.2, (List.range 4).map fun t ↦ .var (26 + 4 * p.1 + t))

/-- The groups of `SumWords` while `free` runs: their places in the frame. -/
def saved : List (Nat × Nat) := [(0, 576), (1, 256), (2, 96), (3, 480), (4, 192), (5, 384)]

/-- **After `free`** (4484). Group `g`'s words are the ghosts `21 + 4 g` to `24 + 4 g`. -/
def backT : Cut2 where
  i := 4484
  rs := [(17, 3848)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.r15, .var 19), (.r12, .var 20)]
  words := saved.flatMap fun p ↦ (List.range 4).map fun t ↦ fw (p.2 + 8 * t) (.var (21 + 4 * p.1 + t))
  bounds := frameBounds accB

sym_walk wClear := run code jumpTargets [4386, 4567] clearT.i clearT.S
sym_walk wAcc := run code jumpTargets [4386, 4451] accT.i accT.S
sym_walk wUp := run code jumpTargets [4484, 4489] upT.i upT.S
sym_walk wBack := run code jumpTargets [4489] backT.i backT.S

/-- **The register has four words of the terms `t`**, and zeros above. -/
def vecTerms (S : SState) (e : List (Sym × List Term)) (r : RegMm) (t : Nat → List Term) : Bool := match S.vreg r with
  | some ls => (List.range 8).all fun j ↦ match nfB e 200 (vlaneAt ls j) with
    | some l => decide (addT l (if j < 4 then t j else []) = [])
    | none => false
  | none => false

/-- The names: word `j` of the sums is `j`, the slot's `96 + j`. -/
def accE : List (Sym × List Term) := (List.range 96).flatMap fun j ↦ [(.var (26 + j), nms [j]), (.load 1 (32 + 8 * j) 8, nms [96 + j])]

/-- The names after `free`: word `j` of `SumWords` is `j`. -/
def backE : List (Sym × List Term) := (List.range 24).map fun j ↦ (.var (21 + j), nms [j])

/-- The groups of `SumWords` in registers. -/
def sumR6 : List (Nat × RegMm) := [(0, .mm7), (1, .mm2), (3, .mm3), (4, .mm4), (5, .mm5)]

/-- The leaf has the groups `t`, each in its place. -/
def groupsOk (A : Cut2) (S : SState) (e : List (Sym × List Term)) (t : Nat → List Term) : Bool :=
  (locR.all fun p ↦ vecTerms S e p.2 fun j ↦ t (4 * p.1 + j)) && locM.all fun p ↦ (List.range 4).all fun j ↦ hasTerms A S e 0 (p.2 + 8 * j + 8) (t (4 * p.1 + j))

/-- The word `j` of `SumWords` from the slots' words: four groups. -/
def sumUp (j : Nat) : List Term := nms ((List.range 4).map fun p ↦ 48 * (j / 12) + 12 * p + j % 12)

end

public section

theorem clear_zero : groupsOk clearT wClear.S1 [] (fun _ ↦ []) = true := by decide +kernel

theorem add_terms : groupsOk accT wAcc.S1 accE (fun j ↦ nms [j, 96 + j]) = true := by decide +kernel

theorem skip_terms : groupsOk accT wAcc.S0 accE (fun j ↦ nms [j]) = true := by decide +kernel

theorem up_terms : (saved.all fun p ↦ (List.range 4).all fun t ↦ hasTerms upT wUp.S1 accE 0 (p.2 + 8 * t + 8) (sumUp (4 * p.1 + t))) = true := by decide +kernel

theorem back_terms : ((sumR6.all fun p ↦ vecTerms wBack.S0 backE p.2 fun t ↦ nms [4 * p.1 + t]) && (List.range 4).all fun t ↦ hasTerms backT wBack.S0 backE 0 (96 + 8 * t + 8) (nms [8 + t])) = true := by decide +kernel

end

end ProverAsm.Bus.X64.Table.Prove.Bind
