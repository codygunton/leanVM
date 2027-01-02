module

public import ProverAsm.Bus.X64.BodyKit.Stage
public import ProverAsm.Bus.X64.Table.Prove.Home
public import ProverX64V3Clmul.Field.Powers.Mul
public import Elf.X64.Got
public import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.Bus.TableSumcheckProve
public meta import ProverAsm.Bus.X64.BodyKit.Stage
public meta import ProverAsm.Bus.X64.Table.Prove.Home
public meta import ProverX64V3Clmul.Field.Powers.Mul
public meta import Elf.X64.Got
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Cut2
public meta import Bridge.ProverX64V3Clmul.Code.Bus.TableSumcheckProve

/-!
# The loop that binds the challenge: the walks of a table's weight (3499 to 3495 or 3553), and of the turn (3495)
-/

namespace ProverAsm.Bus.X64.Table.Prove.Bind

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.BodyKit
open ProverX64V3Clmul.Field.Powers (xr tableLanes gSpillLo gSpillHi)
open ProverX64V3Clmul.Bus.TableSumcheckProve (code jumpTargets)

set_option Elab.async false

@[expose] public section

/-- The registers of the loop: the mask, the table, the tables' end. -/
abbrev loopR : List (Reg64 × Sym) := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.r14, .lit 10293942005418276), (.r15, .ptr 1 0), (.r12, .var 20)]

/-- **The head of the loop.** Region 1 is the table's record, region 2 the constant of the reduction. Ghosts: 20 the tables' end, 21 the round's variable, 22 to 24 the limbs of the factor or the challenge, 25 to 27 those of the
weight, 28 the table's height; 29 to 31 the limbs of the factor of an active table's weight. -/
def turnT : Cut2 where
  i := 3499
  rs := [(17, 3848), (19, 224), (21, 16)]
  regs := loopR
  words := [fw 680 (.var 22), ⟨1, 192, 8, .var 23⟩, ⟨1, 200, 8, .var 25⟩, ⟨1, 208, 8, .var 26⟩, ⟨1, 216, 8, .var 27⟩, fw 448 (.var 28), fw 456 (.var 29), fw 464 (.var 30),
    fw 1376 (.var 31), fw 1384 (.var 32), fw 1760 (.var 33), fw 1768 (xr (.var 31) (.var 32)), fw 1728 (xr (.var 31) (.var 33)), fw 1736 (xr (.var 32) (.var 33)), ⟨2, 0, 8, .lit gSpillLo⟩, ⟨2, 8, 8, .lit gSpillHi⟩]
  labels := [(".LCPI336_5", 2)]
  bounds := frameBounds [(448, 16), (1376, 16), (1728, 16), (1760, 16)] ++ [(.bin .and .W64 (.ptr 2 0) (.lit 15), 1)]
  ro := [2]

/-- **The end of a turn.** -/
def stepT : Cut2 where
  i := 3495
  rs := [(17, 3848)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.r14, .lit 10293942005418276), (.r15, .var 19), (.r12, .var 20)]
  words := []

sym_walk wTurn := run code jumpTargets [3495, 3553] turnT.i turnT.S
sym_walk wStep := run code jumpTargets [3499, 4697] stepT.i stepT.S

end

end ProverAsm.Bus.X64.Table.Prove.Bind
public meta section
open NativeRustcX64.Sym in
partial def pS : NativeRustcX64.Sym → String
  | .var i => s!"v{i}"
  | .lit n => s!"#{n}"
  | .ptr r o => s!"p{r}+{o}"
  | .bin .xor _ a b => s!"({pS a}^{pS b})"
  | .bin .clmul _ a b => s!"L[{pS a},{pS b}]"
  | .bin .clmulhi _ a b => s!"H[{pS a},{pS b}]"
  | .bin .add _ a b => s!"({pS a}+{pS b})"
  | .bin .mul _ a b => s!"({pS a}*{pS b})"
  | .bin .shl _ a b => s!"({pS a}<<{pS b})"
  | .bin .shr _ a b => s!"({pS a}>>{pS b})"
  | _ => "?"
end
open ProverAsm.Bus.X64.Table.Prove.Bind NativeRustcX64.Sym.Cfg NativeRustcX64.Sym
meta def q (S : SState) (o : Nat) : IO Unit := IO.println <| "\n".intercalate <| (S.mem.filter fun w => w.r == 1 && w.off == o).map fun w => s!"{w.off} {w.n} " ++ pS w.v
#eval q wTurn.S0 200
#eval q wTurn.S0 208
#eval q wTurn.S0 216
#eval q wTurn.S1 200
#eval q wTurn.S1 208
#eval q wTurn.S1 216
