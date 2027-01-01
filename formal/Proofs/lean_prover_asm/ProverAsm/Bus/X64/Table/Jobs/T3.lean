module
public import ProverAsm.Bus.X64.Table.Jobs.EntTabs
public import Bridge.ProverX64V3Clmul.Code.Bus.Closure6Closure0Closure1
public meta import Bridge.ProverX64V3Clmul.Code.Bus.Closure6Closure0Closure1
public meta import ProverAsm.Bus.X64.Table.Jobs.EntTabs
public meta import ProverAsm.Runtime.ClaimTls
namespace ProverAsm.Bus.X64.Table.Exp
open ProverAsm.Bus.X64.Table.Fold
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Whir.Slots ProverAsm.Runtime
open ProverX64V3Clmul.Bus.Closure6Closure0Closure1 (code)
public meta section
def rn (r : Reg64) : String := ((reprStr r).splitOn ".").getLast!
def wn (w : Width) : String := match w with | .W64 => "" | .W32 => "32" | .W16 => "16" | .W8 => "8"
def on (o : BinOp) : String := ((reprStr o).splitOn ".").getLast!
def cn (o : CmpOp) : String := ((reprStr o).splitOn ".").getLast!
mutual
partial def ps : Sym → String
  | .lit n => toString n
  | .reg r => rn r
  | .var i => s!"g{i}"
  | .ptr r o => s!"&{r}+{o}"
  | .label l => s!"L:{l}"
  | .load r o n => s!"[{r}:{o}:{n}]"
  | .vreg r j => s!"{reprStr r}.{j}"
  | .bin o w a b => s!"({on o}{wn w} {ps a} {ps b})"
  | .un o w a => s!"({((reprStr o).splitOn ".").getLast!}{wn w} {ps a})"
  | .ite c a b => s!"(if {pb c} then {ps a} else {ps b})"
  | .retAddr => "RET"
  | s => reprStr s
partial def pb : SBool → String
  | .lit b => toString b
  | .not b => s!"!{pb b}"
  | .and a b => s!"({pb a} && {pb b})"
  | .or a b => s!"({pb a} || {pb b})"
  | .cmp o w a b => s!"({cn o}{wn w} {ps a} {ps b})"
  | .flagCF => "CF" | .flagZF => "ZF"
  | b => reprStr b
end
def pl (v : Bool) (l : Leaf) : String :=
  let nm := ["rax","rbx","rcx","rdx","rsi","rdi","rsp","rbp","r8","r9","r10","r11","r12","r13","r14","r15"]
  let rs := (l.S.regs.zip nm).filterMap fun (o, n) ↦ match o with | none => some s!"{n}=?" | some (.reg r) => if rn r = n then none else some s!"{n}={rn r}" | some s => some s!"{n}={ps s}"
  s!"\n## {reprStr l.stop} IF {l.conds.map fun c ↦ (if c.2 then "" else "NOT ") ++ pb c.1}\n  {rs}\n  mem {if v then toString (l.S.mem.map fun w ↦ s!"{w.r}:{w.off}:{w.n}={ps w.v}") else toString l.S.mem.length}"
def go (S : SState) (i : Nat) (cuts : List Nat) (v : Bool := true) : String := match run code (jumpTable code) cuts i S with | none => "FAIL" | some l => String.join (l.map (pl v))

def Q (regs : List (Reg64 × Sym)) (al : List (Sym × Nat × Int)) (sz : List Nat) (bd : List (Sym × Nat) := []) (lb : List (Label × Nat) := []) (wd : List Write := []) : Ph where
  sizes := 1920 :: sz
  ro := []
  labels := lb
  words := wd
  bounds := bd
  regs := (.rsp, .ptr 0 32) :: regs
  aliases := al
  lim := []
def numS : Sym := .bin .mul .W64 (.load 4 0 8) (.load 2 8 8)
def sl5 : Sym := .bin .shl .W64 (.bin .add .W64 numS (.bin .mul .W64 numS (.lit 4))) (.lit 8)
#eval IO.println ("== 0 " ++ go (({ Q [] [] [16] with sizes := [56, 16], regs := [(.rsp, .ptr 0 48), (.rdi, .ptr 1 0)] } : Ph).S []) 0 [15])
#eval IO.println ("== 15 " ++ go (init [8] [(.rsp, .ptr 0 8)]) 15 [])
#eval IO.println ("== 16 " ++ go ((Q [(.rbx, .ptr 1 0), (.r14, .ptr 2 0)] [(.load 1 8 8, 3, -16), (.bin .add .W64 (.reg .rax) (.label workerIdDtpoffLabel), 4, 0), (.bin .add .W64 (.load 2 0 8) sl5, 5, 0)] [16, 24, 8, 8, 1184]).S []) 16 [36, 1250, 1357])
#eval IO.println ("== 36 " ++ go ((Q [] [(.load 0 72 8, 1, 0)] [1184]).S []) 36 [49])
#eval IO.println ("== 1250 " ++ go ((Q [(.rcx, .ptr 1 0)] [(.load 1 0 8, 2, 0), (.load 2 0 8, 3, 0), (.load 2 8 8, 4, 0)] [8, 16, 64, 8, 8] [alignFact 0 32, alignFact 3 32] [(gotLabel "posix_memalign", 5)] [⟨5, 0, 8, .label "posix_memalign"⟩]).S []) 1250 [1281, 1292])
#eval IO.println ("== 1281 " ++ go ((Q [] [] []).S []) 1281 [1302, 1379])
#eval IO.println ("== 1302 " ++ go ((Q [] [] []).S []) 1302 [1308, 1345])
#eval IO.println ("== 1308 " ++ go ((Q [(.rdx, .ptr 1 0)] [] [256] [alignFact 0 32, alignFact 1 32]).S []) 1308 [1308, 1328])
#eval IO.println ("== 1328 " ++ go ((Q [(.rdx, .ptr 1 0)] [(.load 0 72 8, 2, 0)] [256, 1184, 8] [alignFact 0 32, alignFact 1 32] [(gotLabel "memset", 3)] [⟨3, 0, 8, .label "memset"⟩]).S []) 1328 [1355])
#eval IO.println ("== 1355 " ++ go ((Q [] [] []).S []) 1355 [36, 1357])
#eval IO.println ("== 1357 " ++ go (({ Q [] [] [] with sizes := [56], regs := [(.rbp, .ptr 0 40)] } : Ph).S []) 1357 [])
#eval IO.println ("== 1379 " ++ go ((Q [] [] []).S []) 1409 [])
