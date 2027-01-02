module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.FieldWalks
public meta import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.FieldWalks
public meta import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.Basis
public meta import ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip.Powers
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.ProverProveLayer
import ProverAsm.Heavy

/-!
# The walks of the weights in the power basis (x86-64)

From `2253` to `2309`: one walk for each weight, its 24 lookups unrolled (`okpb`); from `2331` to `2425` the same for the groups' weights (`okgb`).
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.ToSkip

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverX64V3Clmul.KeccakGkr.ProverProveLayer

set_option Elab.async false

@[expose] public section

/-- Byte `j` of the element at region `2`, three times it; word `t` of table `j`'s entry, and the sum of the first `n`. -/
def ebZ (j : Nat) : Sym := .un (.zext .W8) .W32 (.bin .shr .W64 (.load 2 (8 * (j / 8)) 8) (.lit (8 * (j % 8))))
def ebI (j : Nat) : Sym := .bin .add .W64 (ebZ j) (.bin .mul .W64 (ebZ j) (.lit 2))
def ebL (t j : Nat) : Sym := .loadx 1 (6144 * j + 8 * t) (.bin .mul .W64 (ebI j) (.lit 8)) 8
def ebS (t : Nat) : Nat → Sym
  | 0 => .lit 0
  | j + 1 => .bin .xor .W64 (ebS t j) (ebL t j)
def ebB : List (Sym × Nat) := (List.range 24).map fun j ↦ (ebI j, 766)
/-- The address of element `r` of the array at `p`. -/
def elA (p : Sym) (r : Reg64) : Sym := .bin .add .W64 p (.bin .mul .W64 (.bin .add .W64 (.reg r) (.bin .mul .W64 (.reg r) (.lit 2))) (.lit 8))

def toPa : To where
  stop := .at 2274
  regs := same [.r13, .r15] ++ [(.rsi, .lit 0), (.rax, .ptr 1 16), (.rcx, .lit 24), (.rdx, .lit 147456)]
  words := [(0, 360, .reg .rax)]
  fr := [(360, 368)]
def paS : SState := withB [] (withV [] (vS [147456] [1] [(.rsp, .ptr 0 16)] [⟨0, 1576, 8, .ptr 1 0⟩, ⟨0, 1584, 8, .lit 24⟩]))
/-- Weight `rsi`. -/
def pbS : SState := withB (frAl :: ebB) (withV [] (vS [147456, 24, 24] [1, 2] [(.rsp, .ptr 0 16), (.rax, .ptr 1 16), (.rcx, .lit 24), (.rdx, .lit 147456)] [⟨0, 360, 8, .var 0⟩, ⟨0, 1088, 8, .var 1⟩] [] [(elA (.var 0) .rsi, 3, 0), (elA (.var 1) .rsi, 2, 0)]))

end

public section
sym_walk kpa := run
