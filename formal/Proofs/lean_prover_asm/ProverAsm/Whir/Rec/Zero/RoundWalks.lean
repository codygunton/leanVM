module

public import ProverAsm.Whir.Rec.Kit.Cuts
public import ProverAsm.Whir.Rec.Kit.Frame
import ProverAsm.Heavy
public import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Whir.Rec.Kit.Frame
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Cut2
public meta import Elf.X64.Sym.Cfg.Got
public meta import Bridge.ProverX64V3Clmul.Code.Whir.WhirRecursiveProverWithPreparedBasis
public meta import ProverAsm.Whir.Rec.Kit.Cuts

/-!
# The first rounds over the lanes start: the walks (x86-64)

From 621 to 697: the `LaneRounds` are moved to word 2176 (`atRa`), and the challenges' second copy gets its block (`atRb`).
-/

namespace ProverAsm.Whir.Rec.Zero

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Whir.Rec.Kit ProverAsm.Runtime
open ProverX64V3Clmul.Whir.WhirRecursiveProverWithPreparedBasis (code)

set_option Elab.async false

@[expose] public section

/-- The jumps from 621 to 697. -/
def jtR : List (Nat × Nat) := [(659, 665), (664, 9498), (667, 678), (674, 9051), (677, 683), (689, 1128), (9054, 661)]

/-- The words that the `LaneRounds` are made of: the terms', then `(from, to)`. -/
def movedWords : List (Nat × Nat) := (List.range 17).map (fun j ↦ (3136 + 8 * j, 2200 + 8 * j)) ++ [(560, 2176), (48, 2184), (16, 2192), (184, 2408), (88, 2416), (280, 2336), (208, 2344), (96, 2352), (464, 2360)]

/-- **Directive 621**: ghosts 20 and 21 are `P`'s address and length, region 1 the slot of `malloc`, ghosts 22 to 47 the words of `movedWords`. -/
def atRa : Cut2 where
  i := 621
  rs := [(17, 7840), (19, 8)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 20), (.r12, .var 21)]
  words := movedWords.zipIdx.map (fun w ↦ fw w.1.1 (.var (22 + w.2))) ++ [fw 216 (.lit 6), fw 536 (.lit 384307168202282325), ⟨1, 0, 8, .label "malloc"⟩]
  labels := [(gotLabel "malloc", 1)]
  ret := 672

/-- **After `malloc`** (672): ghost 18 is its answer, 19 the address of `IN_TASK`, 20 the `ProverState`. -/
def atRb : Cut2 where
  i := 672
  rs := [(17, 7840)]
  regs := [(.rsp, .ptr 0 8), (.rax, .var 18)]
  words := [fw 216 (.lit 6), fw 8 (.var 19), fw 7824 (.var 20)]
  ret := 664

end

sym_walk wRa := run code jtR [] atRa.i atRa.S
sym_walk wRb := run code jtR [697] atRb.i atRb.S

end ProverAsm.Whir.Rec.Zero
