module

public import ProverAsm.Bus.X64.BodyKit.Stage
public import ProverAsm.Bus.X64.Table.Prove.Home
public import ProverAsm.Bus.X64.Table.Prove.Msg.Sum
public import ProverAsm.Bus.X64.Table.Prove.Msg.Lanes
public import Elf.X64.Got
public import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.Bus.TableSumcheckProve
public meta import ProverAsm.Bus.X64.BodyKit.Stage
public meta import ProverAsm.Bus.X64.Table.Prove.Home
public meta import ProverAsm.Bus.X64.Table.Prove.Msg.Sum
public meta import ProverAsm.Bus.X64.Table.Prove.Msg.Lanes
public meta import Elf.X64.Got
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Cut2
public meta import Bridge.ProverX64V3Clmul.Code.Bus.TableSumcheckProve

/-!
# The coefficients of a linear form in eight lanes: the walk of a term

`splat` copies a term of 32 bytes (the column, the coefficient) to 256 bytes (the column at `0`, the coefficient's limbs in eight lanes at `64`). It is in the code twice: for the linear part (1506), and for a group's right
side (1594).
-/

namespace ProverAsm.Bus.X64.Table.Prove.Msg

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.BodyKit
open ProverX64V3Clmul.Bus.TableSumcheckProve (code jumpTargets)
open ProverAsm.Bus.X64.Table.Prove
open ProverX64V3Clmul.Field.Powers (xr tableLanes gSpillLo gSpillHi)

set_option Elab.async false

@[expose] public section

/-- **A term of the loop at `i`**, whose source is at the register `src`. Region 1 is the term, region 2 its place. Ghosts: 21 the offset in RDX, 22 the terms left, 23 the buffer, 24 the source, 25 the column, 26 to 28 the
coefficient. -/
def splatT (i : Nat) (src : Reg64) : Cut2 where
  i := i
  rs := [(17, 3848), (19, 32), (20, 256)]
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.rdx, .var 21), (.rsi, .var 22), (.rax, .var 23), (src, .var 24)]
  words := [⟨1, 0, 8, .var 25⟩, ⟨1, 8, 8, .var 26⟩, ⟨1, 16, 8, .var 27⟩, ⟨1, 24, 8, .var 28⟩]
  aliases := [(.bin .add .W64 (.var 24) (.var 21), 1, 16), (.bin .add .W64 (.var 23) (.bin .mul .W64 (.var 21) (.lit 8)), 2, 128)]
  bounds := [(.bin .and .W64 (.ptr 2 0) (.lit 31), 1)]
  ro := [1]

sym_walk wSplatL := run code jumpTargets [1506, 1521] (splatT 1506 .r15).i (splatT 1506 .r15).S
sym_walk wSplatR := run code jumpTargets [1594, 1609] (splatT 1594 .r10).i (splatT 1594 .r10).S

end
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
  | .bin .and _ a b => s!"({pS a}&{pS b})"
  | .bin .or _ a b => s!"({pS a}|{pS b})"
  | .bin .sub _ a b => s!"({pS a}-{pS b})"
  | .bin _ _ a b => s!"OP[{pS a},{pS b}]"
  | .un _ _ a => s!"U[{pS a}]"
  | .label l => s!"lab {l}"
  | _ => "<>"
end

public meta section
open NativeRustcX64 NativeRustcX64.Sym in
def pL (lf : Leaf) : String := s!"LEAF {(repr lf.stop).pretty 100000} R {(([Reg64.rax,.rbx,.rcx,.rdx,.rsi,.rdi,.rbp,.rsp,.r8,.r9,.r10,.r11,.r12,.r13,.r14,.r15].filterMap fun q => (lf.S.reg q).bind fun v => if pS v = "<>" then none else some s!"{(repr q).pretty}:{pS v}"))} M {(lf.S.mem.map fun w => s!"{w.r},{w.off},{w.n}:{pS w.v}")} C {(repr lf.conds).pretty 100000}"
open NativeRustcX64 NativeRustcX64.Sym in
def pV (lf : Leaf) : String := s!"LEAF V {(lf.S.vregs.map fun (p : RegMm × List Sym) => s!"{(repr p.1).pretty}:{p.2.map pS}")}"
end
#eval IO.println (String.intercalate "\n" ((((run code jumpTargets [1506,1521] (splatT 1506 .r15).i (splatT 1506 .r15).S).getD []).map fun l => [pL l, pV l]).flatten))
end ProverAsm.Bus.X64.Table.Prove.Msg
