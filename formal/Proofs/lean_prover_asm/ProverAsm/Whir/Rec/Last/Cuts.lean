module

public import ProverAsm.Whir.Rec.Kit.Frame
public import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.Cut2
public import Bridge.ProverX64V3Clmul.Code.Whir.WhirRecursiveProverWithPreparedBasis
public meta import ProverAsm.Whir.Rec.Kit.Frame
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Cut2
public meta import Bridge.ProverX64V3Clmul.Code.Whir.WhirRecursiveProverWithPreparedBasis
import ProverAsm.Heavy

/-!
# The last level's grind and queries: the walks (x86-64)

After its rounds the last level sends the folded polynomial (the loop at 7687), calls `grind` (7697) and draws its queries (7711). Where the search finds no nonce the code goes to 8212. In each template
region `0` is the frame with the return slot of a call; a code offset `o` is at `o + 8`.
-/

namespace ProverAsm.Whir.Rec.Last

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Whir.WhirRecursiveProverWithPreparedBasis (code)

set_option Elab.async false

@[expose] public section

/-- **The last level's rounds are done**: R15 is the number of the polynomial's scalars, their address is the word at 504. -/
def cA : Cut2 where
  i := 7680
  rs := [(17, 7840)]
  regs := [(.rsp, .ptr 0 8)]
  words := [⟨0, 512, 8, .var 18⟩]

sym_walk wA := run code [] [7687] cA.i cA.S

/-- **The loop's head**: RBX is the next scalar's address. -/
def cB : Cut2 where
  i := 7687
  rs := [(17, 7840)]
  regs := [(.rsp, .ptr 0 8)]
  words := [⟨0, 7832, 8, .var 18⟩]
  ret := 7692

sym_walk wB := run code [] [] cB.i cB.S

/-- **After `add_scalar`**: R15 is 24 times the scalars that were left. -/
def cC : Cut2 where
  i := 7692
  rs := [(17, 7840)]
  regs := [(.rsp, .ptr 0 8), (.r15, .var 19)]
  words := [⟨0, 7832, 8, .var 18⟩]
  ret := 7698

sym_walk wC := run code [(7694, 7687)] [7687] cC.i cC.S

/-- **After `grind`**: region `1` is the configuration's words of the queries' buffer, the ghost 18, and of the number of levels, the ghost 19; region `2` is the last level's number of queries. -/
def cD : Cut2 where
  i := 7698
  rs := [(17, 7832), (21, 16), (22, 8)]
  regs := [(.rsp, .ptr 0 8)]
  words := [⟨0, 2080, 8, .ptr 1 (-48)⟩, ⟨1, 0, 8, .var 18⟩, ⟨1, 8, 8, .var 19⟩, ⟨0, 936, 8, .var 19⟩, ⟨2, 0, 8, .var 20⟩]
  aliases := [(mkAdd64 (mkAdd64 (.var 18) (mkBin .mul .W64 (.var 19) (.lit 8))) (.lit 18446744073709551608), 2, 0)]
  ro := [1, 2]
  ret := 7712

sym_walk wD := run code [(7700, 8212), (7704, 9423)] [8212, 9423] cD.i cD.S

/-! ## What the leaves are -/

/-- What a walk writes: the span of no subscriber at 400; the return slot of a call. -/
def limA : List (Nat × Nat × Nat) := [(0, 408, 416), (0, 440, 448)]
def limC : List (Nat × Nat × Nat) := [(0, 0, 8)]

/-- The state keeps these registers. -/
def keepsRegs (S : SState) (rs : List Reg64) : Bool := rs.all fun r ↦ S.reg r == some (.reg r)

/-- R15 at the loop's start: 24 times the number of scalars. -/
def bytes24 : Sym := .bin .add .W64 (.bin .mul .W64 (.reg .r15) (.lit 8)) (.bin .mul .W64 (.bin .mul .W64 (.reg .r15) (.lit 8)) (.lit 2))

theorem wA_ok : writesWithin wA.S0 limA = true ∧ wA.S0.reg .rsp = some (.ptr 0 (8 : Nat)) ∧ wA.S0.reg .rbx = some (.var 18) ∧ wA.S0.reg .r13 = some (.reg .rsi) ∧ wA.S0.reg .r15 = some bytes24 ∧
    keepsRegs wA.S0 [.r12, .r14] = true ∧ Kit.hasWord cA wA.S0 0 (400 + 8) (.lit 2) = true := by decide +kernel

theorem wB_ok : writesWithin wB.S0 limC = true ∧ wB.S0.reg .rsp = some (.ptr 0 (0 : Nat)) ∧ wB.S0.reg .rdi = some (.var 18) ∧ wB.S0.reg .rsi = some (.reg .rbx) ∧
    keepsRegs wB.S0 [.r12, .r14, .rbx, .r13, .r15] = true := by decide +kernel

theorem wC_ok : writesWithin wC.S0 [] = true ∧ wC.S0.reg .rsp = some (.ptr 0 (8 : Nat)) ∧ wC.S0.reg .rbx = some (.bin .add .W64 (.lit 24) (.reg .rbx)) ∧
    wC.S0.reg .r15 = some (.bin .add .W64 (.lit 18446744073709551592) (.var 19)) ∧ keepsRegs wC.S0 [.r12, .r14, .r13] = true ∧
    writesWithin wC.S1 limC = true ∧ wC.S1.reg .rsp = some (.ptr 0 (0 : Nat)) ∧ wC.S1.reg .rdi = some (.var 18) ∧ wC.S1.reg .rbx = some (.var 18) ∧ keepsRegs wC.S1 [.r12, .r14, .r13] = true := by decide +kernel

theorem wD_ok : writesWithin wD.S0 [] = true ∧ wD.S0.reg .rsp = some (.ptr 0 (8 : Nat)) ∧ wD.S0.reg .rbp = some (.bin .merge .W8 (.reg .rbp) (.lit 1)) ∧ keepsRegs wD.S0 [.r12, .r14] = true ∧
    writesWithin wD.S2 limC = true ∧ wD.S2.reg .rsp = some (.ptr 0 (0 : Nat)) ∧ wD.S2.reg .rdi = some (.ptr 0 (136 + 8 : Nat)) ∧ wD.S2.reg .rsi = some (.reg .rbx) ∧ wD.S2.reg .rdx = some (.reg .r13) ∧
    wD.S2.reg .rcx = some (.var 20) ∧ keepsRegs wD.S2 [.r12, .r14, .rbx] = true := by decide +kernel

end

end ProverAsm.Whir.Rec.Last
