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

def P (regs : List (Reg64 × Sym)) (al : List (Sym × Nat × Int)) (sz : List Nat) : Ph where
  sizes := 1920 :: sz
  ro := []
  regs := (.rsp, .ptr 0 32) :: regs
  aliases := al
  lim := []
#eval IO.println ("== 329 " ++ go ((P [] [(.load 0 776 8, 1, 0)] [8]).S []) 329 [355, 1373])
#eval IO.println ("== 356 " ++ go ((P [] [] []).S []) 356 [362])
#eval IO.println ("== 641 " ++ go ((P [] [] []).S []) 641 [649, 1367])
#eval IO.println ("== 1234 " ++ go ((P [] [] []).S []) 1234 [329, 1241])
#eval IO.println ("== 1241 " ++ go ((P [] [] []).S []) 1241 [49, 1357])
#eval IO.println ("== 245 " ++ go ((P [] [(.load 0 448 8, 1, 0), (.load 1 48 8, 2, 0), (.load 1 16 8, 3, 0)] [80, 8, 8]).S []) 245 [257, 1385, 1391])
#eval IO.println ("== 262 " ++ go ((P [] [] []).S []) 263 [272])
#eval IO.println ("== 269 " ++ go ((P [] [] []).S []) 269 [272])
#eval IO.println ("== 278 " ++ go ((P [] [] []).S []) 278 [292])
#eval IO.println ("== 283 " ++ go ((P [] [] []).S []) 283 [292])
#eval IO.println ("== 299 " ++ go ((P [(.rcx, .ptr 1 0)] [] [80]).S []) 299 [329, 1241])
#eval IO.println ("== 305 " ++ go ((P [(.rcx, .ptr 1 0)] [] [80]).S []) 305 [329, 1241])
end ProverAsm.Bus.X64.Table.Exp
