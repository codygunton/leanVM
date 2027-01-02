module

public import ProverAsm.Whir.Rec.Weights.FoldWalks
import ProverAsm.Heavy
public meta import ProverAsm.Whir.Rec.Kit.Frame
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Cut2
public meta import Elf.X64.Sym.Cfg.Got
public meta import Bridge.ProverX64V3Clmul.Code.Whir.WhirRecursiveProverWithPreparedBasis

/-!
# The sparse arm up to its first job: the templates (x86-64)

From directive 4652 to 4949: the transform's twiddles, the nonzeros and their sort, the windows that hold one, the buffer of the first pass.
-/

namespace ProverAsm.Whir.Rec.Sparse

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Whir.Rec.Kit
open ProverX64V3Clmul.Whir.WhirRecursiveProverWithPreparedBasis (code)

set_option Elab.async false

@[expose] public section

/-- The targets of the jumps on the way. -/
def jtA : List (Nat × Nat) := [(4680, 7788), (4685, 4778), (4692, 7790), (4694, 4824), (4696, 4852), (4849, 4832), (4851, 4863), (4869, 7014), (4881, 7924), (4889, 7926), (4895, 4910), (4904, 9349), (4909, 4899),
  (4916, 8315), (4922, 8317), (7016, 7521), (7526, 4870)]

def cutsA : List Nat := [4655, 4691, 4778, 4832, 4852, 4863, 4870, 4888, 4899, 4910, 4921, 4949, 7017, 7788, 7790, 7924, 7926, 8315, 8317, 9349]

/-- The sparse arm starts (directive 4652): RBX the logarithm of the domain. -/
def aA : Cut2 where
  i := 4652
  rs := [(17, 7832)]
  regs := [(.rsp, .ptr 0 8)]
  words := []
  ret := 4655

/-- The twiddles are there (directive 4655): RBX the domain's logarithm, R14 the number of the queries, R15 the rate's exponent. -/
def aB : Cut2 where
  i := 4655
  rs := [(17, 7832)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 18), (.r12, .var 19), (.r13, .lit 1), (.r14, .var 20), (.r15, .var 21)]
  words := [fw 720 (.var 22), fw 168 (.var 20)]
  ret := 4691

/-- `__rust_alloc` returned the nonzeros' buffer (directive 4691): R15 their number. -/
def aC : Cut2 where
  i := 4691
  rs := [(17, 7832)]
  regs := [(.rsp, .ptr 0 8), (.rax, .var 18), (.r14, .lit 8), (.r15, .var 19)]
  words := [fw 40 (.var 20), fw 200 (.var 21)]

/-- Two nonzeros are written (directive 4832): RCX the number of those before, RDX the even number to reach. Region 1 the two positions, region 2 the two values, region 3 the pairs' places. -/
def aD : Cut2 where
  i := 4832
  rs := [(17, 7832), (18, 16), (19, 48), (20, 64)]
  regs := [(.rsp, .ptr 0 8), (.rcx, .var 21), (.rdx, .var 22), (.r9, .var 23), (.rsi, .ptr 3 40), (.rdi, .ptr 2 0)]
  words := [{ r := 1, off := 0, n := 8, v := .var 24 }, { r := 1, off := 8, n := 8, v := .var 25 }, { r := 2, off := 0, n := 8, v := .var 26 }, { r := 2, off := 8, n := 8, v := .var 27 }, { r := 2, off := 16, n := 8, v := .var 28 }, { r := 2, off := 24, n := 8, v := .var 29 }, { r := 2, off := 32, n := 8, v := .var 30 }, { r := 2, off := 40, n := 8, v := .var 31 }]
  aliases := [(.bin .add .W64 (.var 23) (.bin .mul .W64 (.var 21) (.lit 8)), 1, 0)]

/-- The last of an odd number of nonzeros is written (directive 4852): RCX its number, RAX the buffer. -/
def aE : Cut2 where
  i := 4852
  rs := [(17, 7832), (18, 8), (19, 24), (20, 32)]
  regs := [(.rsp, .ptr 0 8), (.rcx, .var 21), (.rax, .var 22)]
  words := [fw 40 (.var 23), fw 200 (.var 24), { r := 1, off := 0, n := 8, v := .var 25 }, { r := 2, off := 0, n := 8, v := .var 26 }, { r := 2, off := 8, n := 8, v := .var 27 }, { r := 2, off := 16, n := 8, v := .var 28 }]
  aliases := [(.bin .add .W64 (.var 24) (.bin .mul .W64 (.var 21) (.lit 8)), 1, 0), (.bin .add .W64 (.var 22) (.bin .shl .W64 (.var 21) (.lit 5)), 3, 0),
    (.bin .add .W64 (.var 23) (.bin .mul .W64 (.bin .add .W64 (.var 21) (.bin .mul .W64 (.var 21) (.lit 2))) (.lit 8)), 2, 0)]

/-- The nonzeros are written (directive 4863). -/
def aF : Cut2 where
  i := 4863
  rs := [(17, 7832)]
  regs := [(.rsp, .ptr 0 8), (.rax, .var 18), (.r15, .var 19)]
  words := []
  ret := 7525

/-- They are sorted (directive 7525). -/
def aG : Cut2 where
  i := 7525
  rs := [(17, 7832)]
  regs := [(.rsp, .ptr 0 8)]
  words := []

/-- The windows' marks start (directive 4870). -/
def aH : Cut2 where
  i := 4870
  rs := [(17, 7832)]
  regs := [(.rsp, .ptr 0 8), (.r13, .lit 1)]
  words := [fw 936 (.var 18), fw 944 (.lit 10)]
  ret := 4888

/-- `__rust_alloc_zeroed` returned the marks' buffer (directive 4888): RBX their number. -/
def aI : Cut2 where
  i := 4888
  rs := [(17, 7832)]
  regs := [(.rsp, .ptr 0 8), (.rax, .var 18), (.rbx, .var 19)]
  words := [fw 624 (.var 20), fw 616 (.var 21)]

/-- A mark is set (directive 4899): RDX the bytes of the nonzeros before, RAX those of all. Region 1 the nonzero's position, region 2 its window's mark. -/
def aJ : Cut2 where
  i := 4899
  rs := [(17, 7832), (18, 8), (19, 1)]
  regs := [(.rsp, .ptr 0 8), (.rcx, .var 20), (.rdx, .var 21), (.rax, .var 22)]
  words := [fw 944 (.lit 10), fw 392 (.var 23), fw 384 (.var 24), ⟨1, 0, 8, .var 25⟩]
  aliases := [(.bin .add .W64 (.var 20) (.var 21), 1, 0), (.bin .add .W64 (.var 24) (.bin .shr .W64 (.var 25) (.lit 10)), 2, 0)]

/-- The marks are set (directive 4910). -/
def aK : Cut2 where
  i := 4910
  rs := [(17, 7832)]
  regs := [(.rsp, .ptr 0 8)]
  words := [fw 936 (.var 18)]
  ret := 4921

/-- `__rust_alloc` returned the first pass's buffer (directive 4921): R15 the domain's logarithm. -/
def aL : Cut2 where
  i := 4921
  rs := [(17, 7832)]
  regs := [(.rsp, .ptr 0 8), (.rax, .var 18), (.r13, .lit 1), (.r15, .var 19)]
  words := [fw 392 (.var 20)]

/-- A buffer was refused: R14 its alignment. -/
def aR (i ret al : Nat) : Cut2 where
  i := i
  rs := [(17, 7832)]
  regs := [(.rsp, .ptr 0 8), (.r14, .lit al)]
  words := []
  ret := ret

sym_walk vA := run code jtA cutsA aA.i aA.S
sym_walk vB := run code jtA cutsA aB.i aB.S
sym_walk vC := run code jtA cutsA aC.i aC.S
sym_walk vD := run code jtA cutsA aD.i aD.S
sym_walk vE := run code jtA cutsA aE.i aE.S
sym_walk vF := run code jtA cutsA aF.i aF.S
sym_walk vG := run code jtA cutsA aG.i aG.S
sym_walk vH := run code jtA cutsA aH.i aH.S
sym_walk vI := run code jtA cutsA aI.i aI.S
sym_walk vJ := run code jtA cutsA aJ.i aJ.S
sym_walk vK := run code jtA cutsA aK.i aK.S
sym_walk vL := run code jtA cutsA aL.i aL.S
sym_walk vRN := run code jtA cutsA (aR 7790 7795 8).i (aR 7790 7795 8).S
sym_walk vRO := run code jtA cutsA (aR 7926 7931 1).i (aR 7926 7931 1).S
sym_walk vRS := run code jtA cutsA (aR 8317 8321 8).i (aR 8317 8321 8).S

end

end ProverAsm.Whir.Rec.Sparse
