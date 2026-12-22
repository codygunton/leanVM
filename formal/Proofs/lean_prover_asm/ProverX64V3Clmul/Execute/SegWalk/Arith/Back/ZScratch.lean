import Elf.X64.Sym.Cfg.Got
import Elf.X64.Sym.WalkCmd
import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegmentsSegment
def opS {α} [Repr α] (a : α) : String := ((reprStr a).splitOn ".").getLast!
mutual
partial def ps : Sym → String
  | .lit n => s!"{n}" | .reg r => s!"%{opS r}" | .var i => s!"v{i}" | .ptr r o => s!"p{r}+{o}"
  | .label l => s!"L({l})" | .load r o n => s!"ld{r}[{o}:{n}]" | .loadx r o x n => s!"ldx{r}[{o}+{ps x}:{n}]"
  | .retAddr => "ret" | .vreg r j => s!"{opS r}.{j}"
  | .bin op w a b => s!"({opS op}{opS w} {ps a} {ps b})" | .un op w a => s!"({opS op}{opS w} {ps a})"
  | .tern op w a b c => s!"({opS op}{opS w} {ps a} {ps b} {ps c})" | .ite c a b => s!"(ite {pb c} {ps a} {ps b})"
partial def pb : SBool → String
  | .lit b => s!"{b}" | .not b => s!"!{pb b}" | .and a b => s!"({pb a} && {pb b})" | .or a b => s!"({pb a} || {pb b})"
  | .beq a b => s!"({pb a} == {pb b})" | .ite c a b => s!"(ite {pb c} {pb a} {pb b})"
  | .cmp op w a b => s!"({opS op}{opS w} {ps a} {ps b})" | .msb w a => s!"msb{opS w}({ps a})"
  | .flagCF => "CF" | .flagZF => "ZF" | .flagSF => "SF" | .flagOF => "OF"
end
def pw (w : Write) : String := s!"[{w.r}+{w.off}:{w.n}]={ps w.v}"
def showLeaves (v : Option (List Leaf)) : String :=
  match v with
  | none => "FAIL"
  | some lv => "\n".intercalate (lv.map fun lf =>
      s!"STOP {describeLeaves [lf]}\n CONDS {lf.conds.map fun c => (pb c.1, c.2)}\n REGS {(allRegs.filterMap fun r => (lf.S.reg r).map fun v => s!"{opS r}={ps v}")}\n MEM {lf.S.mem.map pw}")

def mk (i : Nat) (rs : List (Nat × Nat)) (regs : List (Reg64 × Sym)) (ws : List Write) : Cut2 where
  i := i
  rs := rs
  regs := regs
  words := ws
def bE : Cut2 := mk 4567 [(17, 2808)] [(.rsp, .ptr 0 8), (.r12, .var 12), (.rbp, .var 7), (.rdi, .var 5), (.r10, .var 10)] [⟨0, 56, 8, .var 30⟩]
#eval IO.println (toString ((jumpTable code).filter fun p => (4567 ≤ p.1 ∧ p.1 ≤ 4576)))
#eval IO.println (showLeaves (run code [(4575, 8895)] [8895, 4576] 4567 bE.S))
