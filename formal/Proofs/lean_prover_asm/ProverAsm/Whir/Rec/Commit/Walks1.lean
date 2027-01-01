module

public import ProverAsm.Whir.Rec.Kit.Frame
public import Elf.X64.Sym.Cfg.Got
public import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.Whir.WhirRecursiveProverWithPreparedBasis
public import ProverAsm.Heavy
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Whir.Rec.Kit.Frame
public meta import Elf.X64.Sym.Cfg.Got
public meta import Bridge.ProverX64V3Clmul.Code.Whir.WhirRecursiveProverWithPreparedBasis

/-!
# A level's next commitment: the walks of the sizes (x86-64)

From block `_370` (directive 2456) to the call of `standard` (2499), and from its return to the call of `MerkleBuilder::new` (2519).
-/

namespace ProverAsm.Whir.Rec.Commit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Whir.Rec.Kit
open ProverX64V3Clmul.Whir.WhirRecursiveProverWithPreparedBasis (code)

set_option Elab.async false

@[expose] public section

/-- The targets of the jumps on the way. -/
def jtS : List (Nat × Nat) := [(2459, 8623), (2463, 8629), (2467, 2469), (2477, 7680), (2480, 9195), (2485, 8638), (2489, 9189), (2506, 8646)]

def cutsS : List Nat := [7680, 8623, 8629, 8638, 9189, 9195, 8646]

/-- The address of word `i + 1` of the array at `x`, as the code forms it from the level's number `i`. -/
def nextWord (x : Sym) : Sym := mkAdd64 (mkAdd64 x (mkBin .mul .W64 (mkAdd64 (.var 19) (.lit 1)) (.lit 8))) (.lit 0)

/-- **Block `_370`** (directive 2456). R15 the scalars of the folded polynomial, R9 the level, RCX the number of the last level. Region `1`: the next level's fold count; region `2`: its rate. -/
def atC : Cut2 where
  i := 2456
  rs := [(17, 7840), (28, 8), (29, 8)]
  regs := [(.rsp, .ptr 0 8), (.r15, .var 18), (.r9, .var 19), (.rdx, .var 26), (.rcx, .var 23), (.r12, .var 23), (.r13, .lit 1)]
  words := [fw 48 (.var 19), fw 504 (.var 27), fw 512 (.var 18), fw 728 (.var 23), fw 1680 (.var 24), fw 1840 (.var 25), fw 2080 (.var 20), fw 2648 (.var 21), ⟨1, 0, 8, .var 30⟩, ⟨2, 0, 8, .var 31⟩]
  aliases := [(nextWord (.var 20), 1, 0), (nextWord (.var 21), 2, 0)]
  ret := 2500

/-- **`standard` returned** (directive 2500): RBX the next level's folds, R14 the logarithm of the message's rows, R15 the scalars, R13 `1`; the rate at 16, the scalars at 88. -/
def atN : Cut2 where
  i := 2500
  rs := [(17, 7840)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 18), (.r14, .var 19), (.r15, .var 20), (.r13, .lit 1)]
  words := [fw 16 (.var 21)]
  ret := 2520

sym_walk wC := run code jtS cutsS atC.i atC.S
sym_walk wN := run code jtS cutsS atN.i atN.S

end


end ProverAsm.Whir.Rec.Commit
