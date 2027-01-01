module

public import ProverAsm.Bus.X64.Products.Begin.Walks
import all ProverAsm.Bus.X64.Products.Begin.Walks
public import ProverAsm.Bus.X64.Products.Kit.Heap
import ProverAsm.Commit.X64.LeafHash.Basic
import ProverAsm.Runtime.Fragment
import ProverAsm.Heavy

/-!
# The copy of a list of runs, into a new buffer

`copy`: one proof for the three copies (`Clone`), from the return of `malloc` with a buffer to the end of the loops. `CloneWalks`: what the proof uses of the walks. `Mid`: the state between two turns, with `t`
runs copied. `refused`: `malloc` gave no buffer.
-/

namespace ProverAsm.Bus.X64.Products.Begin

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut
open ProverAsm.Bus.X64.Products.Kit ProverAsm.Bus.X64.Products.RowText
open ProverX64V3Clmul.Bus.GkrProveProductsWith (code jumpTargets)

set_option Elab.async false

@[expose] public section

/-- Whether the state has these registers. -/
def Has (S : SState) (l : List (Reg64 × Sym)) : Bool := l.all fun p ↦ decide (S.reg p.1 = some p.2)

/-- The register of R12 and R15 that has the number of runs, and the other one. -/
def Clone.lenR (c : Clone) : Reg64 := if c.lenR12 then .r12 else .r15
@[inherit_doc Clone.lenR] def Clone.otherR (c : Clone) : Reg64 := if c.lenR12 then .r15 else .r12

/-- The registers that the copy leaves, as its templates have them. -/
def Clone.same (c : Clone) : List (Reg64 × Sym) := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.rbx, .var 19), (.r13, .var 20), (c.otherR, .var 21), (c.lenR, .var 22)] ++ c.regs

/-- The word that the copy writes: the new buffer's address. -/
def Clone.lim (c : Clone) : List (Nat × Nat × Nat) := (c.slot.map fun o ↦ (0, o + 8, o + 16)).toList

abbrev addS (a b : Sym) : Sym := .bin .add .W64 a b
abbrev subS (a b : Sym) : Sym := .bin .sub .W64 a b

/-- The number of runs, less one; the code bounds it by `2 ^ 60`. -/
def lessOne : Sym := .ite (.cmp .ult .W64 (.bin .bzhi .W64 (.var 22) (.bin .merge .W8 (.var 23) (.lit 60))) (addS (.var 22) (.lit 18446744073709551615)))
  (.bin .bzhi .W64 (.var 22) (.bin .merge .W8 (.var 23) (.lit 60))) (addS (.var 22) (.lit 18446744073709551615))

/-- The low three bits of ghost 25 and one. -/
def lowBits : Sym := .bin .and .W32 (.un .trunc .W32 (addS (.var 25) (.lit 1))) (.lit 7)

/-- **What the proof uses of the walks of the copy `c`**: the leaves, and what their states have. -/
structure CloneWalks (c : Clone) where
  (bN bB sP sM pW wW mT tT oT : SState)
  back : run code jumpTargets cuts c.back.i c.back.S = some [⟨[(.cmp .eq .W64 (.bin .and .W64 (.var 23) (.var 23)) (.lit 0), true)], bN, .call "_RNvNtCsgFX3jaOk65H_5alloc7raw_vec12handle_error" 9107⟩,
    ⟨[(.cmp .eq .W64 (.bin .and .W64 (.var 23) (.var 23)) (.lit 0), false)], bB, .at c.test⟩]
  small : run code jumpTargets cuts c.small.i c.small.S = some [⟨[(.not (.cmp .ult .W64 (.var 25) (.lit 8)), true)], sP, .at (c.turn - 10)⟩,
    ⟨[(.not (.cmp .ult .W64 (.var 25) (.lit 8)), false)], sM, .at (c.turn + 12)⟩]
  part : run code jumpTargets cuts c.part.i c.part.S = some [⟨[], pW, .at c.turn⟩]
  wide : run code jumpTargets cuts c.wide.i c.wide.S = some [⟨[(.not (.cmp .eq .W64 (addS (.lit 18446744073709551608) (.var 27)) (.lit 0)), true)], wW, .at c.turn⟩,
    ⟨[(.not (.cmp .eq .W64 (addS (.lit 18446744073709551608) (.var 27)) (.lit 0)), false)], wW, .at (c.turn + 12)⟩]
  mid : run code jumpTargets cuts c.mid.i c.mid.S = some [⟨[], mT, .at (c.turn + 18)⟩]
  tail : run code jumpTargets cuts c.tail.i c.tail.S = some [⟨[(.cmp .eq .W64 (.var 25) (.var 24), true)], tT, .at (c.turn + 27)⟩, ⟨[(.cmp .eq .W64 (.var 25) (.var 24), false)], tT, .at (c.turn + 21)⟩]
  one : run code jumpTargets cuts c.one.i c.one.S = some [⟨[(.not (.cmp .eq .W64 (subS (.var 27) (.lit 1)) (.lit 0)), true)], oT, .at (c.turn + 18)⟩,
    ⟨[(.not (.cmp .eq .W64 (subS (.var 27) (.lit 1)) (.lit 0)), false)], oT, .at (c.turn + 27)⟩]
  bNr : Has bN [(.rsp, .ptr 0 0), (.rdi, .lit 8)] = true ∧ writesWithin bN ((0, 0, 8) :: c.lim) = true
  bBr : Has bB (c.same ++ [(.r14, .var 24), (.rdx, lessOne), (.rcx, .bin .shl .W64 (.var 22) (.lit 4))]) = true ∧ writesWithin bB c.lim = true ∧
    (c.slot.all fun o ↦ hasWord c.back bB 0 (o + 8) (.var 23)) = true
  sPr : Has sP (c.same ++ [(.r14, .var 24), (.rdx, addS (.var 25) (.lit 1)), (.rcx, .var 26), (.rsi, .ite (.not (.cmp .eq .W32 lowBits (.lit 0))) lowBits (.lit 8))]) = true ∧ writesWithin sP [] = true
  sMr : Has sM (c.same ++ [(.r14, .var 24), (.rdx, .lit 0), (.rcx, .var 26), (.rsi, .var 24), (.rax, .var 22)]) = true ∧ writesWithin sM [] = true
  pWr : Has pW (c.same ++ [(.r14, .var 24), (.rdx, subS (.var 25) (.var 27)), (.rcx, .var 26), (.r8, subS (.var 25) (.var 27)), (.rdi, .lit 64),
    (.rsi, addS (.var 24) (.bin .shl .W64 (subS (.var 25) (.var 27)) (.lit 4))), (.rax, subS (.var 22) (subS (.var 25) (.var 27))), (.r9, .var 23)] ++ if c.slot = none then [(.r10, .var 23)] else []) = true ∧
    writesWithin pW [] = true
  wWr : Has wW (c.same ++ [(.r14, .var 24), (.rdx, .var 25), (.rcx, .var 26), (.r8, addS (.lit 18446744073709551608) (.var 27)), (.rdi, subS (.var 28) (.lit 18446744073709551488)), (.rsi, .var 29), (.rax, .var 30),
    (.r9, .var 23)] ++ if c.slot = none then [(.r10, .var 23)] else []) = true ∧ writesWithin wW [(2, 0, 128)] = true ∧ ((List.range 16).all fun i ↦ hasWord c.wide wW 2 (8 * i) (.load 1 (8 * i) 8)) = true
  mTr : Has mT (c.same ++ [(.r14, addS (.var 26) (.var 24)), (.rsi, .var 27), (.rcx, addS (.bin .shl .W64 (.var 25) (.lit 4)) (.var 23)), (.rax, .var 28)]) = true ∧ writesWithin mT [] = true
  tTr : Has tT (c.same ++ [(.r14, .var 24), (.rsi, .var 25), (.rcx, .var 26), (.rax, .var 27)]) = true ∧ writesWithin tT [] = true
  oTr : Has oT (c.same ++ [(.r14, .var 24), (.rsi, .ptr 1 16), (.rcx, .ptr 2 16), (.rax, subS (.var 27) (.lit 1))]) = true ∧ writesWithin oT [(2, 0, 16)] = true ∧
    ((List.range 2).all fun i ↦ hasWord c.one oT 2 (8 * i) (.load 1 (8 * i) 8)) = true

end

def k0 : CloneWalks c0 := by
  refine ⟨wB0.S0, wB0.S1, wS0.S0, wS0.S1, wP0.S0, wW0.S0, wM0.S0, wT0.S0, wO0.S0, wB0, wS0, wP0, wW0, wM0, wT0, wO0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

def k1 : CloneWalks c1 := by
  refine ⟨wB1.S0, wB1.S1, wS1.S0, wS1.S1, wP1.S0, wW1.S0, wM1.S0, wT1.S0, wO1.S0, wB1, wS1, wP1, wW1, wM1, wT1, wO1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

def k2 : CloneWalks c2 := by
  refine ⟨wB2.S0, wB2.S1, wS2.S0, wS2.S1, wP2.S0, wW2.S0, wM2.S0, wT2.S0, wO2.S0, wB2, wS2, wP2, wW2, wM2, wT2, wO2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

end ProverAsm.Bus.X64.Products.Begin

