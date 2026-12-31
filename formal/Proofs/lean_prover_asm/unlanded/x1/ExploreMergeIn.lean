module

public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsRun
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsRun
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-! Exploration only (not committed): the leaves of `segments::run`'s walks 2131 to 2240 (merge part
(d)) and 3620 to 3624 (part (e)), and the frame words each leaf leaves. -/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge.ExploreIn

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

def frameWs : List (Nat × Nat) :=
  [(16, 8), (24, 8), (104, 8), (176, 8), (192, 8), (224, 8), (240, 8), (248, 8), (256, 8), (312, 8),
    (424, 8), (480, 8), (692, 4), (696, 4), (700, 4), (896, 4), (952, 8)]

/-- The frame's words at each leaf (`loadSym` at region offset `o + 8`). -/
def loads (name : String) (lv : Option (List Leaf)) : String := Id.run do
  match lv with
  | none => return ""
  | some lv =>
    let mut out := ""
    for (lf, j) in lv.zipIdx do
      for w in frameWs do
        out := out ++ s!"{name} [{j}] word {w.1}: {ppS (loadSym lf.S.mem 0 (w.1 + 8) w.2)}\n"
    return out

end

open ProverX64V3Clmul.Execute.SegmentsRun

#eval IO.println (leaves "in" (run code jumpTargets [2147, 2158] 2131
  { init [2456] [(.rsp, .ptr 0 8)] with bounds := [alignFactAt 0 1688 16] }))
#eval IO.println (loads "in" (run code jumpTargets [2147, 2158] 2131
  { init [2456] [(.rsp, .ptr 0 8)] with bounds := [alignFactAt 0 1688 16] }))
#eval IO.println (leaves "scan" (run code jumpTargets [2147, 2156, 2241, 3625, 4952] 2147
  (initRo [1] [2456, 8] [(.rsp, .ptr 0 8), (.r15, .ptr 1 0)] [] [])))
#eval IO.println (loads "scan" (run code jumpTargets [2147, 2156, 2241, 3625, 4952] 2147
  (initRo [1] [2456, 8] [(.rsp, .ptr 0 8), (.r15, .ptr 1 0)] [] [])))
#eval IO.println (leaves "next" (run code jumpTargets [2241, 3625] 3620 (init [2456] [(.rsp, .ptr 0 8)])))

end ProverX64V3Clmul.Execute.SegRun.Top.Merge.ExploreIn
