module

public import ProverAsm.Runtime.X64.Hrk.Walks
public meta import ProverAsm.Runtime.X64.Hrk.Walks
public import ProverAsm.Runtime.X64.Hrk.CalleeWalks
public meta import ProverAsm.Runtime.X64.Hrk.CalleeWalks

/-! Exploration only (not committed, HrkProof): the leaves of the walks. -/

namespace ExploreHrk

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



end

section
open ProverX64V3Clmul.Isa.LinuxHashmapRandomKeys ProverAsm.Runtime.Hrk ProverAsm.Runtime.Hrk.Main
#eval IO.println (leaves "Main.wEntry" (run code jumpTargets [17, 112] 0 entryS))
end
section
open ProverX64V3Clmul.Isa.LinuxHashmapRandomKeys ProverAsm.Runtime.Hrk ProverAsm.Runtime.Hrk.Main
#eval IO.println (leaves "Main.w17" (run code jumpTargets [20, 54] 17 (cut 0 body [] [])))
end
section
open ProverX64V3Clmul.Isa.LinuxHashmapRandomKeys ProverAsm.Runtime.Hrk ProverAsm.Runtime.Hrk.Main
#eval IO.println (leaves "Main.w20a" (run code jumpTargets [] 20 (cut 0 body [] [⟨2, 0, 1, .lit 0⟩])))
end
section
open ProverX64V3Clmul.Isa.LinuxHashmapRandomKeys ProverAsm.Runtime.Hrk ProverAsm.Runtime.Hrk.Main
#eval IO.println (leaves "Main.w20b" (run code jumpTargets [] 20 (cut 0 body [] [⟨2, 0, 1, .lit 1⟩])))
end
section
open ProverX64V3Clmul.Isa.LinuxHashmapRandomKeys ProverAsm.Runtime.Hrk ProverAsm.Runtime.Hrk.Main
#eval IO.println (leaves "Main.w33" (run code jumpTargets [17, 182] 33 (cut 0 body [] [])))
end
section
open ProverX64V3Clmul.Isa.LinuxHashmapRandomKeys ProverAsm.Runtime.Hrk ProverAsm.Runtime.Hrk.Main
#eval IO.println (leaves "Main.w36" (run code jumpTargets [40, 168] 36 errS))
end
section
open ProverX64V3Clmul.Isa.LinuxHashmapRandomKeys ProverAsm.Runtime.Hrk ProverAsm.Runtime.Hrk.Main
#eval IO.println (leaves "Main.w40" (run code jumpTargets [] 40 jumpS))
end
section
open ProverX64V3Clmul.Isa.LinuxHashmapRandomKeys ProverAsm.Runtime.Hrk ProverAsm.Runtime.Hrk.Main
#eval IO.println (leaves "Main.w44a" (run code jumpTargets [20, 168] 44 (cut 0 (body ++ [(.r15, .lit 0)]) [] [])))
end
section
open ProverX64V3Clmul.Isa.LinuxHashmapRandomKeys ProverAsm.Runtime.Hrk ProverAsm.Runtime.Hrk.Main
#eval IO.println (leaves "Main.w44b" (run code jumpTargets [20, 168] 44 (cut 0 (body ++ [(.r15, .lit 1)]) [] [])))
end
section
open ProverX64V3Clmul.Isa.LinuxHashmapRandomKeys ProverAsm.Runtime.Hrk ProverAsm.Runtime.Hrk.Main
#eval IO.println (leaves "Main.w48" (run code jumpTargets [20] 48 (cut 0 body [] [])))
end
section
open ProverX64V3Clmul.Isa.LinuxHashmapRandomKeys ProverAsm.Runtime.Hrk ProverAsm.Runtime.Hrk.Main
#eval IO.println (leaves "Main.w54a" (run code jumpTargets [] 54 (cut 0 body [] [⟨2, 0, 1, .lit 0⟩])))
end
section
open ProverX64V3Clmul.Isa.LinuxHashmapRandomKeys ProverAsm.Runtime.Hrk ProverAsm.Runtime.Hrk.Main
#eval IO.println (leaves "Main.w54b" (run code jumpTargets [] 54 (cut 0 body [] [⟨2, 0, 1, .lit 1⟩])))
end
section
open ProverX64V3Clmul.Isa.LinuxHashmapRandomKeys ProverAsm.Runtime.Hrk ProverAsm.Runtime.Hrk.Main
#eval IO.println (leaves "Main.w68" (run code jumpTargets [17, 182] 68 (cut 0 body [] [])))
end
section
open ProverX64V3Clmul.Isa.LinuxHashmapRandomKeys ProverAsm.Runtime.Hrk ProverAsm.Runtime.Hrk.Main
#eval IO.println (leaves "Main.w71" (run code jumpTargets [75, 168] 71 errS))
end
section
open ProverX64V3Clmul.Isa.LinuxHashmapRandomKeys ProverAsm.Runtime.Hrk ProverAsm.Runtime.Hrk.Main
#eval IO.println (leaves "Main.w75" (run code jumpTargets [] 75 jumpS))
end
section
open ProverX64V3Clmul.Isa.LinuxHashmapRandomKeys ProverAsm.Runtime.Hrk ProverAsm.Runtime.Hrk.Main
#eval IO.println (leaves "Main.w79a" (run code jumpTargets [54, 168] 79 (cut 0 (body ++ [(.r15, .lit 0)]) [] [])))
end
section
open ProverX64V3Clmul.Isa.LinuxHashmapRandomKeys ProverAsm.Runtime.Hrk ProverAsm.Runtime.Hrk.Main
#eval IO.println (leaves "Main.w79b" (run code jumpTargets [54, 168] 79 (cut 0 (body ++ [(.r15, .lit 1)]) [] [])))
end
section
open ProverX64V3Clmul.Isa.LinuxHashmapRandomKeys ProverAsm.Runtime.Hrk ProverAsm.Runtime.Hrk.Main
#eval IO.println (leaves "Main.w102" (run code jumpTargets [112] 102 (cut 0 body [] [])))
end
section
open ProverX64V3Clmul.Isa.LinuxHashmapRandomKeys ProverAsm.Runtime.Hrk ProverAsm.Runtime.Hrk.Main
#eval IO.println (leaves "Main.w109" (run code jumpTargets [112, 168] 109 (cut 0 body [] [])))
end
section
open ProverX64V3Clmul.Isa.LinuxHashmapRandomKeys ProverAsm.Runtime.Hrk ProverAsm.Runtime.Hrk.Main
#eval IO.println (leaves "Main.w112a" (run code jumpTargets [137] 112 (cut 0 body [] [⟨3, 0, 4, .lit 0⟩])))
end
section
open ProverX64V3Clmul.Isa.LinuxHashmapRandomKeys ProverAsm.Runtime.Hrk ProverAsm.Runtime.Hrk.Main
#eval IO.println (leaves "Main.w112b" (run code jumpTargets [137] 112 (cut 0 body [] [⟨3, 0, 4, .lit 3⟩])))
end
section
open ProverX64V3Clmul.Isa.LinuxHashmapRandomKeys ProverAsm.Runtime.Hrk ProverAsm.Runtime.Hrk.Main
#eval IO.println (leaves "Main.w117" (run code jumpTargets [137, 194] 117 (cut 0 body [] [])))
end
section
open ProverX64V3Clmul.Isa.LinuxHashmapRandomKeys ProverAsm.Runtime.Hrk ProverAsm.Runtime.Hrk.Main
#eval IO.println (leaves "Main.w124" (run code jumpTargets [129] 124 errS))
end
section
open ProverX64V3Clmul.Isa.LinuxHashmapRandomKeys ProverAsm.Runtime.Hrk ProverAsm.Runtime.Hrk.Main
#eval IO.println (leaves "Main.w129" (run code jumpTargets [] 129 (cut 0 body [] [⟨4, 0, 8, .ptr 9 0⟩])))
end
section
open ProverX64V3Clmul.Isa.LinuxHashmapRandomKeys ProverAsm.Runtime.Hrk ProverAsm.Runtime.Hrk.Main
#eval IO.println (leaves "Main.w133" (run code jumpTargets [137, 194] 133 (cut 0 body [] [])))
end
section
open ProverX64V3Clmul.Isa.LinuxHashmapRandomKeys ProverAsm.Runtime.Hrk ProverAsm.Runtime.Hrk.Main
#eval IO.println (leaves "Main.w137" (run code jumpTargets [] 137 (cut 0 body [] [])))
end
section
open ProverX64V3Clmul.Isa.LinuxHashmapRandomKeys ProverAsm.Runtime.Hrk ProverAsm.Runtime.Hrk.Main
#eval IO.println (leaves "Main.w142" (run code jumpTargets [122, 137, 157, 194] 142 (cut 0 body [] [])))
end
section
open ProverX64V3Clmul.Isa.LinuxHashmapRandomKeys ProverAsm.Runtime.Hrk ProverAsm.Runtime.Hrk.Main
#eval IO.println (leaves "Main.w168" (run code jumpTargets [] 168 (cut 0 body [] [])))
end
section
open ProverX64V3Clmul.Isa.LinuxHashmapRandomKeys ProverAsm.Runtime.Hrk ProverAsm.Runtime.Hrk.Main
#eval IO.println (leaves "Main.w122" (run code jumpTargets [] 122 (cut 0 body [] [])))
end
section
open ProverX64V3Clmul.Isa.LinuxHashmapRandomKeys ProverAsm.Runtime.Hrk ProverAsm.Runtime.Hrk.Main
#eval IO.println (leaves "Main.w194" (run code jumpTargets [] 194 (cut 0 body [] [])))
end
section
open ProverX64V3Clmul.Isa.ErrorError ProverAsm.Runtime.Hrk ProverAsm.Runtime.Hrk.Init
#eval IO.println (leaves "Init.wEntry" (run code jumpTargets [] 0 entryS))
end
section
open ProverX64V3Clmul.Isa.ErrorError ProverAsm.Runtime.Hrk ProverAsm.Runtime.Hrk.Init
#eval IO.println (leaves "Init.wBack" (run code jumpTargets [] 26 backS))
end
section
open ProverX64V3Clmul.Runtime.DeviceInit ProverAsm.Runtime.Hrk ProverAsm.Runtime.Hrk.Dev
#eval IO.println (leaves "Dev.wEntry" (run code jumpTargets [] 0 entryS))
end
section
open ProverX64V3Clmul.Runtime.DeviceInit ProverAsm.Runtime.Hrk ProverAsm.Runtime.Hrk.Dev
#eval IO.println (leaves "Dev.w27" (run code jumpTargets [] 27 (bodyS [.mm0, .mm1, .mm2, .mm3])))
end
section
open ProverX64V3Clmul.Runtime.DeviceInit ProverAsm.Runtime.Hrk ProverAsm.Runtime.Hrk.Dev
#eval IO.println (leaves "Dev.w35" (run code jumpTargets [] 35 (bodyS [.mm0])))
end
section
open ProverX64V3Clmul.Runtime.DeviceInit ProverAsm.Runtime.Hrk ProverAsm.Runtime.Hrk.Dev
#eval IO.println (leaves "Dev.w45a" (run code jumpTargets [] 45 (openS 0)))
end
section
open ProverX64V3Clmul.Runtime.DeviceInit ProverAsm.Runtime.Hrk ProverAsm.Runtime.Hrk.Dev
#eval IO.println (leaves "Dev.w45b" (run code jumpTargets [] 45 (openS 1)))
end
section
open ProverX64V3Clmul.Runtime.FileOpenC ProverAsm.Runtime.Hrk ProverAsm.Runtime.Hrk.Open
#eval IO.println (leaves "Open.wEntry" (run code jumpTargets [89] 0 (cut 0 [(.rsp, .ptr 0 80), (.rdi, .ptr 1 0), (.rdx, .ptr 3 0)] [])))
end
section
open ProverX64V3Clmul.Runtime.FileOpenC ProverAsm.Runtime.Hrk ProverAsm.Runtime.Hrk.Open
#eval IO.println (leaves "Open.w89" (run code jumpTargets [] 89 (cut 0 body frame)))
end
section
open ProverX64V3Clmul.Runtime.FileOpenC ProverAsm.Runtime.Hrk ProverAsm.Runtime.Hrk.Open
#eval IO.println (leaves "Open.w95" (run code jumpTargets [] 95 (cut 0 body frame)))
end
section
open ProverX64V3Clmul.Runtime.FileOpenC ProverAsm.Runtime.Hrk ProverAsm.Runtime.Hrk.Open
#eval IO.println (leaves "Open.w98" (run code jumpTargets [102] 98 (cut 1 (body ++ [(.rax, .ptr 7 0)]) frame)))
end
section
open ProverX64V3Clmul.Runtime.FileOpenC ProverAsm.Runtime.Hrk ProverAsm.Runtime.Hrk.Open
#eval IO.println (leaves "Open.w102" (run code jumpTargets [] 102 (cut 0 body (⟨2, 0, 8, .ptr 6 0⟩ :: frame))))
end
section
open ProverX64V3Clmul.Runtime.FileOpenC ProverAsm.Runtime.Hrk ProverAsm.Runtime.Hrk.Open
#eval IO.println (leaves "Open.w106" (run code jumpTargets [89] 106 (cut 0 body frame)))
end
section
open ProverX64V3Clmul.Runtime.IsInterrupted ProverAsm.Runtime.Hrk ProverAsm.Runtime.Hrk.Intr
#eval IO.println (leaves "Intr.wEntry" (run code jumpTargets [] 0 (init [8] [(.rsp, .ptr 0 0)])))
end

end ExploreHrk
