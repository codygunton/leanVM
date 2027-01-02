module

public import ProverAsm.Whir.Rec.Kit.Frame
public import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.Whir.WhirRecursiveProverWithPreparedBasis
import ProverAsm.Heavy
public meta import ProverAsm.Whir.Rec.Kit.Frame
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Cut2
public meta import Bridge.ProverX64V3Clmul.Code.Whir.WhirRecursiveProverWithPreparedBasis

/-!
# The last level's openings: the walks (x86-64)

After its queries the last level calls `LigeroWitness::open` (7718) with the commitment at `1680(%rsp)`, copies the rows' capacity and address, which it frees at the end, moves the opening to `752(%rsp)` and
gives it to `ProverState::add_merkle_opening` (7729). A codeword tag of all ones would lead to a panic (`_1552`).
-/

namespace ProverAsm.Whir.Rec.Last

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Whir.Rec.Kit
open ProverX64V3Clmul.Whir.WhirRecursiveProverWithPreparedBasis (code)

set_option Elab.async false

@[expose] public section

def jtO : List (Nat × Nat) := [(7713, 9055)]

/-- **The queries are drawn** (directive 7712): R14 the opened codeword's tag, RBX the `ProverState`, the queries' address and number. -/
def atO : Cut2 where
  i := 7712
  rs := [(17, 7840)]
  regs := [(.rsp, .ptr 0 8), (.r14, .var 18), (.rbx, .var 19)]
  words := [fw 144 (.var 20), fw 152 (.var 21)]
  ret := 7719

/-- **`open` returned** (directive 7719): the rows' `Vec` at 3136, the opening's at 3160. -/
def atP : Cut2 where
  i := 7719
  rs := [(17, 7840)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 18)]
  words := [fw 3136 (.var 19), fw 3144 (.var 20), fw 3160 (.var 21), fw 3168 (.var 22), fw 3176 (.var 23)]
  bounds := [alignFactAt 0 760 16]
  ret := 7730

sym_walk wO := run code jtO [9055] atO.i atO.S
sym_walk wP := run code jtO [9055] atP.i atP.S

/-- The ranges that the walks write. -/
def limO : List (Nat × Nat × Nat) := [(0, 0, 8)]
def limP : List (Nat × Nat × Nat) := [(0, 0, 8), (0, 48, 56), (0, 184, 192), (0, 760, 784)]

theorem wO_ok : writesWithin wO.S1 limO = true ∧ wO.S1.reg .rsp = some (.ptr 0 (0 : Nat)) ∧ wO.S1.reg .rdi = some (.ptr 0 (3136 + 8 : Nat)) ∧ wO.S1.reg .rsi = some (.ptr 0 (1680 + 8 : Nat)) ∧
    wO.S1.reg .rdx = some (.var 20) ∧ wO.S1.reg .rcx = some (.var 21) ∧ wO.S1.reg .rbx = some (.var 19) := by decide +kernel

theorem wP_ok : writesWithin wP.S0 limP = true ∧ wP.S0.reg .rsp = some (.ptr 0 (0 : Nat)) ∧ wP.S0.reg .rdi = some (.var 18) ∧ wP.S0.reg .rsi = some (.ptr 0 (752 + 8 : Nat)) ∧
    hasWord atP wP.S0 0 (40 + 8) (.var 19) = true ∧ hasWord atP wP.S0 0 (176 + 8) (.var 20) = true ∧ hasWord atP wP.S0 0 (752 + 8) (.var 21) = true ∧ hasWord atP wP.S0 0 (760 + 8) (.var 22) = true ∧
    hasWord atP wP.S0 0 (768 + 8) (.var 23) = true := by decide +kernel

end

end ProverAsm.Whir.Rec.Last
