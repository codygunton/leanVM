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
# The openings of a later level: the walks (x86-64)

In a level after the first, the code from directive 3244 calls `LigeroWitness::open` (3318) with the commitment at `1680(%rsp)` and the queries, moves the opening to `1168(%rsp)` and gives it to
`ProverState::add_merkle_opening` (3330), then goes to block `_712` (4367). A codeword tag of all ones at `1680(%rsp)` would lead to a panic (`_1517`).
-/

namespace ProverAsm.Whir.Rec.OpenLater

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Whir.Rec.Kit
open ProverX64V3Clmul.Whir.WhirRecursiveProverWithPreparedBasis (code)

set_option Elab.async false

@[expose] public section

/-- The targets of the jumps on the way: the later levels' arm, the panic, block `_712`. -/
def jt : List (Nat × Nat) := [(3249, 3311), (3313, 8878), (3331, 4367)]

def cuts : List Nat := [8878, 4367]

/-- **The queries are drawn** (directive 3244): RBP the number of the queries, R13 a word of the out-of-domain value; word 72 all ones, as the level is not the first, the opened codeword's tag at 1680, the
queries' address at 1864. -/
def atQ : Cut2 where
  i := 3244
  rs := [(17, 7840)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.r13, .var 19), (.r15, .ptr 0 3144)]
  words := [fw 72 (.lit 18446744073709551615), fw 1680 (.var 20), fw 1864 (.var 21)]
  ret := 3319

/-- **`open` returned** (directive 3319): the rows' `Vec` at 3136, the opening's at 3160, the `ProverState`'s address at 7824. -/
def atR : Cut2 where
  i := 3319
  rs := [(17, 7840)]
  regs := [(.rsp, .ptr 0 8)]
  words := [fw 3136 (.var 18), fw 3144 (.var 19), fw 3152 (.var 20), fw 3160 (.var 21), fw 3168 (.var 22), fw 3176 (.var 23), fw 7824 (.var 24)]
  bounds := [alignFactAt 0 1176 16]
  ret := 3331

/-- **`add_merkle_opening` returned** (directive 3331). -/
def atA : Cut2 where
  i := 3331
  rs := [(17, 7840)]
  regs := [(.rsp, .ptr 0 8)]
  words := []

sym_walk wQ := run code jt cuts atQ.i atQ.S
sym_walk wR := run code jt cuts atR.i atR.S
sym_walk wA := run code jt cuts atA.i atA.S

/-! ## What the leaves are -/

/-- The ranges that the walks write. -/
def limQ : List (Nat × Nat × Nat) := [(0, 0, 8), (0, 408, 416), (0, 440, 448), (0, 2568, 2576)]
def limR : List (Nat × Nat × Nat) := [(0, 0, 8), (0, 232, 240), (0, 1176, 1200)]

theorem wQ_ok : writesWithin wQ.S1 limQ = true ∧ wQ.S1.reg .rsp = some (.ptr 0 (0 : Nat)) ∧ wQ.S1.reg .rdi = some (.ptr 0 (3136 + 8 : Nat)) ∧ wQ.S1.reg .rsi = some (.ptr 0 (1680 + 8 : Nat)) ∧
    wQ.S1.reg .rdx = some (.var 21) ∧ wQ.S1.reg .rcx = some (.var 18) ∧ wQ.S1.reg .r12 = some (.reg .r12) ∧ wQ.S1.reg .r15 = some (.ptr 0 (3136 + 8 : Nat)) ∧
    hasWord atQ wQ.S1 0 (400 + 8) (.lit 2) = true ∧ hasWord atQ wQ.S1 0 (432 + 8) (.lit 0) = true ∧ hasWord atQ wQ.S1 0 (2560 + 8) (.var 19) = true := by decide +kernel

theorem wR_ok : writesWithin wR.S0 limR = true ∧ wR.S0.reg .rsp = some (.ptr 0 (0 : Nat)) ∧ wR.S0.reg .rdi = some (.var 24) ∧ wR.S0.reg .rsi = some (.ptr 0 (1168 + 8 : Nat)) ∧
    wR.S0.reg .r13 = some (.var 18) ∧ wR.S0.reg .r14 = some (.var 20) ∧ wR.S0.reg .r12 = some (.reg .r12) ∧ wR.S0.reg .r15 = some (.reg .r15) ∧
    hasWord atR wR.S0 0 (224 + 8) (.var 19) = true ∧ hasWord atR wR.S0 0 (1168 + 8) (.var 21) = true ∧ hasWord atR wR.S0 0 (1176 + 8) (.var 22) = true ∧
    hasWord atR wR.S0 0 (1184 + 8) (.var 23) = true := by decide +kernel

theorem wA_ok : writesWithin wA.S0 [] = true ∧ wA.S0.reg .rsp = some (.ptr 0 (8 : Nat)) ∧ wA.S0.reg .r13 = some (.reg .r13) ∧ wA.S0.reg .r14 = some (.reg .r14) ∧
    wA.S0.reg .r12 = some (.reg .r12) ∧ wA.S0.reg .r15 = some (.reg .r15) := by decide +kernel

end

end ProverAsm.Whir.Rec.OpenLater
