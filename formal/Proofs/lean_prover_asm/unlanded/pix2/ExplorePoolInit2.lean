module

public import Bridge.ProverX64V3Clmul.Code.Pool.ParallelPoolClosure0
public meta import Bridge.ProverX64V3Clmul.Code.Pool.ParallelPoolClosure0
public import Bridge.ProverX64V3Clmul.Code.Pool.ParallelPoolClosure02
public meta import Bridge.ProverX64V3Clmul.Code.Pool.ParallelPoolClosure02
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import Bridge.Elf.X64.Spec.Got
public meta import Bridge.Elf.X64.Spec.Got

/-! Exploration only (not committed, PoolInitProof, row 2.4): the walks of `POOL`'s setup for one thread
(`T = 1`): `OnceLock<&Pool>::initialize` (`ParallelPoolClosure0`) and its closure (`ParallelPoolClosure02`),
and the prefix for any `T`. -/

namespace ExplorePoolInit

open NativeRustcX64 NativeRustcX64.Sym

public meta section

def ppW : Width → String
  | .W8 => ".W8" | .W16 => ".W16" | .W32 => ".W32" | .W64 => ".W64"

def ppB : BinOp → String := fun o => "." ++ ((reprStr o).splitOn ".").getLast!
def ppU : UnOp → String
  | .zext w => s!"(.zext {ppW w})" | .sext w => s!"(.sext {ppW w})"
  | .bytes t n => s!"(.bytes {t} {n})"
  | o => "." ++ ((reprStr o).splitOn ".").getLast!

mutual
partial def ppS : Sym → String
  | .lit n => s!"(.lit {n})"
  | .reg r => s!"(.reg .{((reprStr r).splitOn ".").getLast!})"
  | .var i => s!"(.var {i})"
  | .ptr r o => s!"(.ptr {r} ({o}))"
  | .label l => s!"(.label {repr l})"
  | .load r o n => s!"(.load {r} {o} {n})"
  | .loadx r o i n => s!"(.loadx {r} {o} {ppS i} {n})"
  | .retAddr => ".retAddr"
  | .vreg r j => s!"(.vreg .{((reprStr r).splitOn ".").getLast!} {j})"
  | .bin o w a b => s!"(.bin {ppB o} {ppW w} {ppS a} {ppS b})"
  | .un o w a => s!"(.un {ppU o} {ppW w} {ppS a})"
  | .tern o w a b c => s!"(.tern .{((reprStr o).splitOn ".").getLast!} {ppW w} {ppS a} {ppS b} {ppS c})"
  | .ite c a b => s!"(.ite {ppC c} {ppS a} {ppS b})"
partial def ppC : SBool → String
  | .lit b => s!"(.lit {b})"
  | .not b => s!"(.not {ppC b})"
  | .and b c => s!"(.and {ppC b} {ppC c})"
  | .or b c => s!"(.or {ppC b} {ppC c})"
  | .beq b c => s!"(.beq {ppC b} {ppC c})"
  | .ite c a b => s!"(.ite {ppC c} {ppC a} {ppC b})"
  | .cmp o w a b => s!"(.cmp .{((reprStr o).splitOn ".").getLast!} {ppW w} {ppS a} {ppS b})"
  | .msb w a => s!"(.msb {ppW w} {ppS a})"
  | b => reprStr b
end

def stopStr : Stop → String
  | .at i => s!".at {i}" | .call l i => s!".call {repr l} {i}" | .callAt t i => s!".callAt {ppS t} {i}"
  | .stuck i => s!".stuck {i}" | .ret a => s!".ret {ppS a}" | .jmpAt t => s!".jmpAt {ppS t}" | .out l => s!".out {repr l}"

def regNames : List String :=
  ["rax", "rbx", "rcx", "rdx", "rsi", "rdi", "rsp", "rbp", "r8", "r9", "r10", "r11", "r12", "r13", "r14", "r15"]

/-- One walk's leaves: index, stop, conditions (newest first), the registers that changed from
`.reg r`, the memory writes. -/
def leaves (name : String) (lv : Option (List Leaf)) : String := Id.run do
  match lv with
  | none => return s!"== {name}: run = none\n"
  | some lv =>
    let mut out := s!"== {name}: {lv.length} leaves\n"
    for (lf, j) in lv.zipIdx do
      out := out ++ s!" [{j}] stop {stopStr lf.stop}\n   conds [{", ".intercalate (lf.conds.map fun (c, b) => s!"({ppC c}, {b})")}]\n"
      for (r, k) in lf.S.regs.zipIdx do
        match r with
        | some v =>
          let nm := regNames.getD k s!"r{k}"
          unless ppS v == s!"(.reg .{nm})" do out := out ++ s!"   {nm} := {ppS v}\n"
        | none => out := out ++ s!"   {regNames.getD k s!"r{k}"} := none\n"
      out := out ++ s!"   mem [{", ".intercalate (lf.S.mem.map fun w => s!"⟨{w.r}, {w.off}, {w.n}, {ppS w.v}⟩")}]\n"
    return out


def labelsOf (code : List Directive) : String :=
  ", ".intercalate (code.zipIdx.filterMap fun (d, i) => match d with | .label l => some s!"({i}, {l})" | _ => none)

def idx (code : List Directive) (l : String) : Nat := (code.findIdx? (· = .label l)).getD 999999

def callsOf (code : List Directive) : String :=
  "\n".intercalate (code.zipIdx.filterMap fun (d, i) =>
    if ((reprStr d).splitOn "call").length > 1 then some s!"{i}: {reprStr d}" else none)

/-- The directive after the first call of `l` among the leaves. -/
def after (lv : Option (List Leaf)) (l : String) : Nat :=
  ((lv.getD []).findSome? fun lf => match lf.stop with
    | .call l' i => if l' = l then some i else none | _ => none).getD 999999

namespace C
open ProverX64V3Clmul.Pool.ParallelPoolClosure02
def topo : Label := "_RNvNtCsbEINLP2WzYj_8parallel8topology8TOPOLOGY"
def w (cuts : List Nat) (i : Nat) (S : SState) := run code jumpTargets cuts i S
def e0 : SState := (((initRo [2, 3, 4] [744, 8, 8, 20, 8] [(.rsp, .ptr 0 736), (.rdi, .ptr 2 0)]
  [(topo, 3), (gotLabel "malloc", 4)]).withKnownBytes 2 0 8 (.ptr 1 0)).withKnownBytes 1 0 8 (.var 0)).withKnownBytes
  4 0 8 (.label "malloc")
def eT : SState := ((e0.withKnownBytes 3 0 8 (.var 1)).withKnownBytes 3 8 8 (.var 2)).withKnownBytes 3 16 4 (.lit 0)
-- the entry, any counts
def wT := w [664, 46] 0 eT
-- the array, 2 or 3 workers
def aS (n : Nat) : SState := (init [744, 24 * n] [(.rsp, .ptr 0 8), (.rax, .ptr 1 0), (.r14, .lit (24 * n)),
  (.r15, .lit n)]).withKnownBytes 0 40 8 (.lit n)
-- the array, 4 or more: to the loop's head
def bS : SState := (init [744, 8] [(.rsp, .ptr 0 8), (.rax, .ptr 1 0), (.r14, .var 1), (.r15, .var 2)]).withKnownBytes
  0 40 8 (.var 2)
-- four workers a turn
def lS : SState := init [744, 96] [(.rsp, .ptr 0 8), (.rsi, .ptr 1 88), (.rax, .var 0), (.rcx, .var 1), (.rdx, .var 2),
  (.rbx, .var 3)]
def lSp : SState := init [744, 96] [(.rsp, .ptr 0 8), (.rsi, .ptr 1 88), (.rcx, .var 1), (.rdx, .var 2)]
-- the last r workers
def tS (r : Nat) : SState := init [744, 24 * r] [(.rsp, .ptr 0 8), (.rcx, .ptr 1 16), (.rax, .lit (24 * r)), (.rdx, .lit 0)]
def tS2 (r : Nat) : SState := init [744, 24 * r] [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0), (.rcx, .lit 0), (.rax, .lit r)]
def pmS : SState := (initRo [1] [744, 8] [(.rsp, .ptr 0 8)] [(gotLabel "posix_memalign", 1)]).withKnownBytes 1 0 8
  (.label "posix_memalign")
def pS : SState := ((init [744, 640] [(.rsp, .ptr 0 8), (.r14, .var 0), (.r15, .var 0), (.rbx, .var 1)]).withKnownBytes 0 40 8
  (.var 0)).withKnownBytes 0 248 8 (.ptr 1 0)
def L (n : Nat) : Nat := idx code s!".LParallelPoolClosure02_{n}"
def eS : SState := (((init [744, 8] [(.rsp, .ptr 0 8)])).withKnownBytes 0 136 8 (.var 0)).withKnownBytes 0 152 8 (.ptr 1 0)
def all : String := s!"L18 {L 18} L19 {L 19} L119 {L 119}\n"
  ++ leaves "wT" wT ++ leaves "a2" (w [739, 88] 35 (aS 2)) ++ leaves "a3" (w [739, 88] 35 (aS 3))
  ++ leaves "b" (w [739, 59, 82] 35 bS) ++ leaves "l" (w [59, 88, 82] 59 lS) ++ leaves "lp" (w [59, 72, 73, 74] 59 lSp)
  ++ leaves "t1" (w [88] 82 (tS 1)) ++ leaves "t2" (w [88] 82 (tS 2)) ++ leaves "t3" (w [88] 82 (tS 3))
  ++ leaves "u3" (w [88] 74 (tS2 3)) ++ leaves "pm" (w [] 88 pmS)
  ++ leaves "p" (w [670, 113, 114, L 119] 94 pS) ++ leaves "e" (w [] (L 119) eS)
end C

end

#eval IO.println C.all
#eval IO.println (reprStr ((ProverX64V3Clmul.Pool.ParallelPoolClosure02.code.drop 53).take 66))

end ExplorePoolInit
