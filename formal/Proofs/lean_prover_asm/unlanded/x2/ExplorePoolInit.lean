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

namespace I
open ProverX64V3Clmul.Pool.ParallelPoolClosure0
def once : Label := "_RNvMs0_NtNtNtNtCs8ZKwes1zzDd_3std3sys4sync4once5futexNtB5_4Once4call"
def pool : Label := "_RNvNvCsbEINLP2WzYj_8parallel4pool4POOL"
def w (S : SState) (i : Nat) := run code jumpTargets [] i S
def e : SState := init [56, 16] [(.rsp, .ptr 0 48)] [(pool, 1)]
def e3 : SState := e.withKnownBytes 1 8 4 (.lit 3)
def all : String := s!"code {code.length}\nlabels {labelsOf code}\nentryOffset {entryOffset} b0 {b0Offset} b1 {b1Offset} b2 {b2Offset} b3 {b3Offset}\n"
  ++ leaves "init" (w e 0) ++ leaves "init3" (w e3 0) ++ leaves "back" (w (init [56] [(.rsp, .ptr 0 8)]) (after (w e 0) once))
end I

namespace C
open ProverX64V3Clmul.Pool.ParallelPoolClosure02
def topo : Label := "_RNvNtCsbEINLP2WzYj_8parallel8topology8TOPOLOGY"
def L (n : Nat) : Nat := idx code s!".LParallelPoolClosure02_{n}"
def w (cuts : List Nat) (i : Nat) (S : SState) := run code jumpTargets cuts i S
/-- Regions: 0 the frame (736 below the entry's RSP, and the return address), 1 `c`; read-only: 2 the data
word at RDI, 3 `TOPOLOGY`, 4 `malloc`'s slot. -/
def e0 : SState := (((initRo [2, 3, 4] [744, 8, 8, 20, 8] [(.rsp, .ptr 0 736), (.rdi, .ptr 2 0)]
  [(topo, 3), (gotLabel "malloc", 4)]).withKnownBytes 2 0 8 (.ptr 1 0)).withKnownBytes 1 0 8 (.var 0)).withKnownBytes
  4 0 8 (.label "malloc")
def e (p q : Nat) : SState := ((e0.withKnownBytes 3 0 8 (.lit p)).withKnownBytes 3 8 8 (.lit q)).withKnownBytes 3 16 4 (.lit 0)
def eT : SState := ((e0.withKnownBytes 3 0 8 (.var 1)).withKnownBytes 3 8 8 (.var 2)).withKnownBytes 3 16 4 (.lit 0)
def wA := w [L 127] 0 (e 1 0)
def wB := w [L 127] 0 (e 0 1)
def wT := w [L 127, L 128] 0 eT
def i1 : Nat := after wA "malloc"
def mS : SState := (((initRo [2] [744, 24, 8] [(.rsp, .ptr 0 8), (.rax, .ptr 1 0), (.r14, .lit 24), (.r15, .lit 1)]
  [(gotLabel "posix_memalign", 2)]).withKnownBytes 0 40 8 (.lit 1)).withKnownBytes 2 0 8 (.label "posix_memalign"))
def w2 := w [L 145] i1 mS
def w2F := w [] i1 (init [744] [(.rsp, .ptr 0 8), (.rax, .lit 0)])
def i2 : Nat := after w2 "posix_memalign"
def w3 := w [L 129, i2 + 2] i2 (init [744] [(.rsp, .ptr 0 8)])
def pS : SState := (((init [744, 8, 640] [(.rsp, .ptr 0 8), (.r14, .lit 1), (.r15, .lit 1)]).withKnownBytes 0 40 8
  (.lit 1)).withKnownBytes 0 152 8 (.ptr 1 0)).withKnownBytes 0 248 8 (.ptr 2 0)
def w4 := w [L 129] (i2 + 2) pS
/-- The array's loops for any `T`: from `malloc`'s return, cuts at the loops' heads, the tests and the end. -/
def mT : SState := initRo [1] [744, 8] [(.rsp, .ptr 0 8), (.rax, .var 0), (.r14, .var 1), (.r15, .var 2)]
  [(gotLabel "posix_memalign", 1)]
def wT1 := w [L 145, L 7, L 9, L 10, L 12, L 13, L 14] i1 mT
def stop : SState := init [8] [(.rsp, .ptr 0 8)]
def all : String := s!"code {code.length}\nlabels {labelsOf code}\nentryOffset {entryOffset}\ncalls\n{callsOf code}\n"
  ++ s!"i1 {i1} i2 {i2}\n" ++ leaves "wA" wA ++ leaves "wB" wB ++ leaves "wT" wT ++ leaves "w2" w2 ++ leaves "w2F" w2F
  ++ leaves "w3" w3 ++ leaves "w4" w4 ++ leaves "wT1" wT1
  ++ leaves "s127" (w [] (L 127) stop) ++ leaves "s129" (w [] (L 129) stop) ++ leaves "s145" (w [] (L 145) stop)
end C

end

#eval IO.println I.all
#eval IO.println C.all

end ExplorePoolInit
