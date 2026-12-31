module

public import Bridge.ProverX64V3Clmul.Code.Isa.OnceCall
public meta import Bridge.ProverX64V3Clmul.Code.Isa.OnceCall
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import Bridge.Elf.X64.Spec.Got
public meta import Bridge.Elf.X64.Spec.Got

/-! Exploration only (not committed, F1Stack): the walks of `Once::call`. -/

namespace ExploreOnce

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
      unless lf.S.vregs.isEmpty do
        out := out ++ s!"   vregs [{", ".intercalate (lf.S.vregs.map fun (r, ls) => s!"({((reprStr r).splitOn ".").getLast!}, [{", ".intercalate (ls.map ppS)}])")}]\n"
      out := out ++ s!"   mem [{", ".intercalate (lf.S.mem.map fun w => s!"⟨{w.r}, {w.off}, {w.n}, {ppS w.v}⟩")}]\n"
    return out



def rs : List Nat := [120, 4, 8, 8, 8]
def entry (w : Nat) : SState :=
  ({ init rs [(.rsp, .ptr 0 112), (.rdi, .ptr 1 0), (.rdx, .ptr 4 (-32))]
      [("syscall@GOTPCREL", 2), ("__errno_location@GOTPCREL", 3)] with roRegions := [2, 3, 4] }).withKnownBytes 1 0 4 (.lit w)
def frame : List Write := [⟨0, 64, 8, .var 0⟩, ⟨0, 72, 8, .var 1⟩, ⟨0, 80, 8, .var 2⟩, ⟨0, 88, 8, .var 3⟩,
  ⟨0, 96, 8, .var 4⟩, ⟨0, 104, 8, .var 5⟩, ⟨0, 112, 8, .var 6⟩]
def back : SState :=
  { (init [120, 4] [(.rsp, .ptr 0 8), (.rbp, .ptr 0 104), (.rbx, .ptr 1 0)]).withKnownBytes 1 0 4 (.lit 1) with
    known := ⟨1, 0, 4, .lit 1⟩ :: frame }
open ProverX64V3Clmul.Isa.OnceCall in
def all : String := leaves "entry0" (run code jumpTargets [] 0 (entry 0)) ++
  leaves "entry3" (run code jumpTargets [] 0 (entry 3)) ++ leaves "back" (run code jumpTargets [] 77 back)

end

#eval IO.println all

end ExploreOnce
