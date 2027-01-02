module

public import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.Whir.WhirRecursiveProverWithPreparedBasis
import ProverAsm.Heavy
public meta import ProverAsm.Whir.Rec.Kit.Frame
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Cut2
public meta import Bridge.ProverX64V3Clmul.Code.Whir.WhirRecursiveProverWithPreparedBasis
public import ProverAsm.Whir.Rec.Kit.Frame

/-!
# The openings of level 0, the walks up to the opened rows (x86-64)

From directive 3244 the code moves the stack's `ProverData` to `1504(%rsp)` and calls `CutTree::group_positions` (3282) and `AdditiveNttF64::rows` (3292).
-/

namespace ProverAsm.Whir.Rec.OpenFirst

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Whir.Rec.Kit
open ProverX64V3Clmul.Whir.WhirRecursiveProverWithPreparedBasis (code)

set_option Elab.async false

@[expose] public section

/-- The words of the `ProverData` after its tag: each word's place in the frame, and its offset in the `ProverData`. -/
def moved : List (Nat × Nat) :=
  [(2928, 8), (2936, 16), (2944, 24), (2952, 32), (2960, 40), (592, 48), (808, 56), (2912, 64), (2920, 72), (816, 80), (2896, 88), (2904, 96), (824, 104), (2880, 112), (2888, 120), (208, 128),
    (3104, 136), (3112, 144), (3120, 152), (3128, 160)]

/-- **The queries are drawn** (directive 3244): RBP the number of the queries, R13 a word of the out-of-domain value, the queries' address at 1864, the tag of the stack's codeword at 72. -/
def atQ : Cut2 where
  i := 3244
  rs := [(17, 7840)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.r13, .var 19), (.rbx, .ptr 0 344)]
  words := [fw 1864 (.var 20), fw 72 (.var 21), fw 2928 (.var 22), fw 2936 (.var 23), fw 2944 (.var 24), fw 2952 (.var 25), fw 2960 (.var 26), fw 592 (.var 27), fw 808 (.var 28), fw 2912 (.var 29), fw 2920 (.var 30),
    fw 816 (.var 31), fw 2896 (.var 32), fw 2904 (.var 33), fw 824 (.var 34), fw 2880 (.var 35), fw 2888 (.var 36), fw 208 (.var 37), fw 3104 (.var 38), fw 3112 (.var 39), fw 3120 (.var 40), fw 3128 (.var 41)]
  bounds := [alignFactAt 0 2920 16, alignFactAt 0 2904 16, alignFactAt 0 2888 16]
  ret := 3283

/-- **`group_positions` returned** (directive 3283): the positions' `Vec` at 336, the address and the length of the stack at 664 and 560. -/
def atP : Cut2 where
  i := 3283
  rs := [(17, 7840)]
  regs := [(.rsp, .ptr 0 8)]
  words := [fw 344 (.var 18), fw 352 (.var 19), fw 664 (.var 20), fw 560 (.var 21)]
  ret := 3293

sym_walk wQ := run code [(3249, 3311)] [3311] atQ.i atQ.S
sym_walk wP := run code [] [] atP.i atP.S

/-! ## What the leaves are -/

/-- The ranges that the walks write. -/
def limQ : List (Nat × Nat × Nat) := [(0, 0, 8), (0, 48, 64), (0, 408, 416), (0, 440, 448), (0, 1512, 1680), (0, 2568, 2576)]
def limP : List (Nat × Nat × Nat) := [(0, 0, 16)]

theorem wQ_ok : writesWithin wQ.S1 limQ = true ∧ wQ.S1.reg .rsp = some (.ptr 0 (0 : Nat)) ∧ wQ.S1.reg .rdi = some (.ptr 0 (336 + 8 : Nat)) ∧ wQ.S1.reg .rsi = some (.var 39) ∧ wQ.S1.reg .rdx = some (.var 20) ∧
    wQ.S1.reg .rcx = some (.var 18) ∧ wQ.S1.reg .rbp = some (.var 18) ∧ wQ.S1.reg .r14 = some (.var 41) ∧ [(400, Sym.lit 2), (432, .lit 0), (2560, .var 19), (48, .var 39), (40, .var 20), (1504, .var 21)].all
      (fun p ↦ hasWord atQ wQ.S1 0 (p.1 + 8) p.2) = true ∧ (List.range 20).all (fun i ↦ hasWord atQ wQ.S1 0 (1504 + (moved.getD i (0, 0)).2 + 8) (.var (22 + i))) = true := by decide +kernel

theorem wP_ok : writesWithin wP.S0 limP = true ∧ wP.S0.reg .rsp = some (.ptr 0 (0 : Nat)) ∧ wP.S0.reg .rdi = some (.ptr 0 (256 + 8 : Nat)) ∧ wP.S0.reg .rsi = some (.ptr 0 (1576 + 8 : Nat)) ∧
    wP.S0.reg .rdx = some (.ptr 0 (1504 + 8 : Nat)) ∧ wP.S0.reg .rcx = some (.var 20) ∧ wP.S0.reg .r8 = some (.var 21) ∧ wP.S0.reg .r9 = some (.var 18) ∧ wP.S0.reg .r15 = some (.var 18) ∧
    wP.S0.reg .r12 = some (.var 19) ∧ wP.S0.reg .rbp = some (.reg .rbp) ∧ wP.S0.reg .r14 = some (.reg .r14) ∧ hasWord atP wP.S0 0 (0 + 8) (.var 19) = true := by decide +kernel

end

end ProverAsm.Whir.Rec.OpenFirst
