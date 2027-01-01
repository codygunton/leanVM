module

public import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.Cut2
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Cut2
public import Bridge.ProverX64V3Clmul.Code.Whir.WhirRecursiveProverWithPreparedBasis
public meta import Bridge.ProverX64V3Clmul.Code.Whir.WhirRecursiveProverWithPreparedBasis

/-!
# The walks from the grind to the queries' powers (3209 to 3244)

Each walk starts from a template of the present state. Region `0` is the frame with the return slot of a call below it and the stack argument above (`Kit/Frame.lean`).

- `cG`: the call of `grind` (3209).
- `cQ`: its return (3210): to the exit with no nonce (7890), or the level's number of queries and the call of `sample_queries_ordered` (3220).
- `cD`: the sampler's return (3221): the ground challenge's tag is taken, and `duplex` is called (3237).
- `cP`: the draw's end (3238), to the call of `powers` (3243).
-/

namespace ProverAsm.Whir.Rec.Grind

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Whir.WhirRecursiveProverWithPreparedBasis

set_option Elab.async false

@[expose] public section

/-- The registers that the callees keep, each a ghost. -/
def keptRegs : List (Reg64 × Sym) := [(.rbx, .var 10), (.r12, .var 11), (.r13, .var 12), (.r14, .var 13), (.r15, .var 14), (.rbp, .var 15)]

/-- **The call of `grind`.** -/
def cG : Cut2 where
  i := 3209
  rs := [(1, 7840)]
  regs := (.rsp, .ptr 0 8) :: (.rdi, .var 2) :: keptRegs
  words := []
  ret := 3210

sym_walk wG := run code [] [3210] cG.i cG.S

/-- **After `grind`**: region `1` is the level's number of queries, at the ghost 25, the buffer of the configuration at the ghost 22 and the level the ghost 20. -/
def cQ : Cut2 where
  i := 3210
  rs := [(1, 7840), (25, 8)]
  regs := (.rsp, .ptr 0 8) :: (.rax, .var 16) :: keptRegs
  words := [⟨0, 56, 8, .var 20⟩, ⟨0, 2048, 8, .var 21⟩, ⟨0, 2624, 8, .var 22⟩, ⟨0, 7832, 8, .var 2⟩, ⟨0, 664, 8, .var 24⟩, ⟨1, 0, 8, .var 23⟩]
  aliases := [(mkAdd64 (.var 22) (mkBin .mul .W64 (.var 20) (.lit 8)), 1, 0)]
  ro := [1]
  ret := 3221

sym_walk wQ := run code [(3211, 7890), (3214, 9258)] [7890, 9258] cQ.i cQ.S

/-- **After the sampler**: region `1` is the tag of the `ProverState`'s ground challenge, the ghost 17. -/
def cD : Cut2 where
  i := 3221
  rs := [(1, 7840), (2, 8)]
  regs := (.rsp, .ptr 0 8) :: keptRegs
  words := [⟨0, 7832, 8, .ptr 1 0⟩, ⟨1, 0, 8, .var 17⟩]
  ret := 3238

sym_walk wD := run code [(3226, 3234)] [3227] cD.i cD.S

/-- **After the draw of `λ`**: R14 is its place, the word at 1872 the number of the queries. -/
def cP : Cut2 where
  i := 3238
  rs := [(1, 7840)]
  regs := (.rsp, .ptr 0 8) :: (.r14, .ptr 0 2664) :: keptRegs.eraseIdx 3
  words := [⟨0, 1880, 8, .var 18⟩]
  ret := 3244

sym_walk wP := run code [] [3244] cP.i cP.S

end

end ProverAsm.Whir.Rec.Grind
