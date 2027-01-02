module

public import ProverAsm.Whir.Rec.Kit.Frame
public import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.Cut2
public meta import ProverAsm.Whir.Rec.Kit.Frame
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Cut2
public import Bridge.ProverX64V3Clmul.Code.Whir.WhirRecursiveProverWithPreparedBasis
public meta import Bridge.ProverX64V3Clmul.Code.Whir.WhirRecursiveProverWithPreparedBasis
import ProverAsm.Heavy

/-!
# The walks from the grind to the queries' powers (3209 to 3244)

Each walk starts from a template of the present state. Region `0`, at the ghost 17, is the frame with the return slot of a call below it and the stack argument above (`Kit/Frame.lean`).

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

/-- The call of `grind`: only RSP is named, each other register is its own value. -/
def cG : Cut2 where
  i := 3209
  rs := [(17, 7840)]
  regs := [(.rsp, .ptr 0 8)]
  words := []
  ret := 3210

sym_walk wG := run code [] [3210] cG.i cG.S

/-- **After `grind`**: region `1` is the level's number of queries, at the ghost 24, in the configuration's buffer at the ghost 20; the level is the ghost 18. -/
def cQ : Cut2 where
  i := 3210
  rs := [(17, 7840), (24, 8)]
  regs := [(.rsp, .ptr 0 8)]
  words := [⟨0, 56, 8, .var 18⟩, ⟨0, 2048, 8, .var 19⟩, ⟨0, 2624, 8, .var 20⟩, ⟨0, 7832, 8, .var 21⟩, ⟨0, 664, 8, .var 22⟩, ⟨1, 0, 8, .var 23⟩]
  aliases := [(mkAdd64 (.var 20) (mkBin .mul .W64 (.var 18) (.lit 8)), 1, 0)]
  ro := [1]
  ret := 3221

sym_walk wQ := run code [(3211, 7890), (3214, 9258)] [7890, 9258] cQ.i cQ.S

/-- **After the sampler**: region `1` is the tag of the `ProverState`'s ground challenge, the ghost 19. -/
def cD : Cut2 where
  i := 3221
  rs := [(17, 7840), (18, 8)]
  regs := [(.rsp, .ptr 0 8)]
  words := [⟨0, 7832, 8, .ptr 1 0⟩, ⟨1, 0, 8, .var 19⟩]
  ret := 3238

sym_walk wD := run code [(3226, 3234)] [3227] cD.i cD.S

/-- **After the draw of `λ`**: R14 is its place, the word at 1872 the number of the queries. -/
def cP : Cut2 where
  i := 3238
  rs := [(17, 7840)]
  regs := [(.rsp, .ptr 0 8), (.r14, .ptr 0 2664)]
  words := [⟨0, 1880, 8, .var 18⟩]
  ret := 3244

sym_walk wP := run code [] [3244] cP.i cP.S

/-! ## What the leaves are -/

/-- What a walk to a call writes: the return slot; the one to `duplex` the value's first word and the tag too. -/
def limC : List (Nat × Nat × Nat) := [(0, 0, 8)]
def limD : List (Nat × Nat × Nat) := [(0, 0, 8), (0, 2576, 2584), (1, 0, 8)]

/-- The state keeps the registers of a level. -/
def keepsRegs (S : SState) (rs : List Reg64) : Bool := rs.all fun r ↦ S.reg r == some (.reg r)

theorem wG_ok : writesWithin wG.S0 limC = true ∧ wG.S0.reg .rsp = some (.ptr 0 (0 : Nat)) ∧ wG.S0.reg .rdi = some (.reg .rdi) ∧ keepsRegs wG.S0 [.r13, .r12, .rbx, .r15, .r14] = true := by decide +kernel

theorem wQ_ok : writesWithin wQ.S0 [] = true ∧ wQ.S0.reg .rsp = some (.ptr 0 (8 : Nat)) ∧ keepsRegs wQ.S0 [.r13, .r12, .rbx, .r15, .r14, .rax] = true ∧
    writesWithin wQ.S2 limC = true ∧ wQ.S2.reg .rsp = some (.ptr 0 (0 : Nat)) ∧ wQ.S2.reg .rdi = some (.ptr 0 (1856 + 8 : Nat)) ∧ wQ.S2.reg .rsi = some (.var 21) ∧ wQ.S2.reg .rdx = some (.var 22) ∧
    wQ.S2.reg .rcx = some (.var 23) ∧ keepsRegs wQ.S2 [.r13, .r12, .rbx, .r15, .r14] = true := by decide +kernel

theorem wD_ok : writesWithin wD.S0 limD = true ∧ wD.S0.reg .rsp = some (.ptr 0 (0 : Nat)) ∧ wD.S0.reg .rdi = some (.ptr 0 (2656 + 8 : Nat)) ∧ wD.S0.reg .rsi = some (.ptr 1 0) ∧
    wD.S0.reg .r14 = some (.ptr 0 (2656 + 8 : Nat)) ∧ keepsRegs wD.S0 [.r13, .r12, .rbx, .r15] = true ∧ Kit.hasWord cD wD.S0 0 (2568 + 8) (.reg .r14) = true ∧
    Kit.hasWord cD wD.S0 1 0 (.lit 0) = true := by decide +kernel

theorem wP_ok : writesWithin wP.S0 limC = true ∧ wP.S0.reg .rsp = some (.ptr 0 (0 : Nat)) ∧ wP.S0.reg .rdi = some (.ptr 0 (2152 + 8 : Nat)) ∧ wP.S0.reg .rsi = some (.ptr 0 (2656 + 8 : Nat)) ∧
    wP.S0.reg .rdx = some (.var 18) ∧ wP.S0.reg .rbp = some (.var 18) ∧ keepsRegs wP.S0 [.r13, .r12, .rbx, .r15] = true := by decide +kernel

end

end ProverAsm.Whir.Rec.Grind
