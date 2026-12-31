module

public import Bridge.ProverX64V3Clmul.Code.Isa.FieldKClosure04
public meta import Bridge.ProverX64V3Clmul.Code.Isa.FieldKClosure04
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.EdgeFast
public meta import Elf.X64.Sym.Cfg.EdgeFast
public import Elf.X64.Sym.Cfg.Got
public meta import Elf.X64.Sym.Cfg.Got
public import Elf.X64.Sym.Cfg.Call2
public meta import Elf.X64.Sym.Cfg.Call2

/-! Exploration only: the leaves of `quicksort`'s partition walks. -/

namespace ProverX64V3Clmul.Shim.ProgramNew.Drift.Qs.ExploreP

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Isa.FieldKClosure04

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

/-- `a + b`. -/
def add64 (a b : Sym) : Sym := .bin .add .W64 a b

/-- `32 x`, as a shift. -/
def shl5 (x : Sym) : Sym := .bin .shl .W64 x (.lit 5)

abbrev F : Nat := 144
def syms : List Label := ["memcpy"]
def gotW : List Write := gotWords 0 syms
def entry : Cut2 := Cut2.entryGot F [] syms
def labels0 : List (Label × Nat) := [(gotLabel "memcpy", 1)]
def pushW : List Write :=
  [⟨0, 144, 8, .var 16⟩, ⟨0, 136, 8, .var 7⟩, ⟨0, 128, 8, .var 15⟩, ⟨0, 120, 8, .var 14⟩,
    ⟨0, 112, 8, .var 13⟩, ⟨0, 104, 8, .var 12⟩, ⟨0, 96, 8, .var 1⟩]
def rs0 : List (Nat × Nat) := [(17, 152), (18, 8)]
def qcut (i : Nat) (regs : List (Reg64 × Sym)) (w : List Write := []) (rs : List (Nat × Nat) := [])
    (al : List (Sym × Nat × Int) := []) (bd : List (Sym × Nat) := []) (ret : Nat := 0) : Cut2 where
  i := i
  rs := rs0 ++ rs
  regs := (.rsp, .ptr 0 8) :: regs
  words := pushW ++ gotW ++ w
  dirty := [(0, 0, F)]
  born := (List.range rs.length).map (2 + ·)
  labels := labels0
  ro := [1]
  aliases := al
  bounds := bd
  ret := ret
def ss : Cut2 := qcut 309 [(.rbx, .var 3), (.r13, .var 20), (.r14, .var 21)]
def x : Cut2 := qcut 607 []
def writable (A : Cut2) : List (Nat × Nat × Nat) :=
  (0, 0, F) :: A.born.map fun r => (r, 0, Cfg.sizeAt A.toCut r)
/-! ## The frame -/

/-- The loop's frame words: `cur` (ghost 20), the scratch's length, the ancestor pivot (23), `cur + 32` (24). -/
def wordsL : List Write := [⟨0, 8, 8, .var 20⟩, ⟨0, 16, 8, .var 2⟩, ⟨0, 40, 8, .var 23⟩, ⟨0, 48, 8, .var 24⟩]

/-- The first partition's: the limit less one (22). -/
def wordsP : List Write := wordsL ++ [⟨0, 32, 4, .var 22⟩]

/-- Its copies': the left part's bytes (38). -/
def wordsC : List Write := wordsP ++ [⟨0, 24, 8, .var 38⟩]

/-- The equal partition's: `32 n` (34) in place of `cur`. -/
def wordsE : List Write := [⟨0, 8, 8, .var 34⟩, ⟨0, 16, 8, .var 2⟩, ⟨0, 32, 4, .var 22⟩]

/-! ## The pivot -/

/-- The loop's registers: RBX the scratch, R15 `n` (21), RBP the limit (22). -/
def loopR : List (Reg64 × Sym) := [(.rbx, .var 3), (.r15, .var 21), (.rbp, .var 22)]

/-- `lp` (24): the loop's head. -/
def lp : Cut2 := qcut 24 loopR wordsL (ret := 57)

/-- `dr` (298): the limit `0`: eager `drift::sort`. -/
def dr : Cut2 := qcut 298 loopR wordsL (ret := 306)

/-- `md` (37): below `64` entries, the median of `cur`'s entries at RDI (20), R12 (25) and RDX (26)
(regions 2 to 4). -/
def md : Cut2 := qcut 37 (loopR ++ [(.rdi, .var 20), (.r12, .var 25), (.rdx, .var 26)]) wordsL
  [(20, 32), (25, 32), (26, 32)] [(.var 20, 2, 0), (.var 25, 3, 0), (.var 26, 4, 0)]

/-- `m3` (57): after `median3_rec`, whose result RAX is no ghost. -/
def m3 : Cut2 := qcut 57 loopR wordsL

/-- `pk` (59): the pivot chosen, at R12 (27, region 2). -/
def pk : Cut2 := qcut 59 (loopR ++ [(.rdi, .var 20), (.r12, .var 27)]) wordsL [(27, 32)] [(.var 27, 2, 0)]

/-- The first partition's kept registers: RDI `cur`, R12 the pivot's address, R10 its index (28). -/
def partR : List (Reg64 × Sym) :=
  [(.rbx, .var 3), (.r15, .var 21), (.rdi, .var 20), (.r12, .var 27), (.r10, .var 28)]

/-- `an` (69): an ancestor pivot (23, region 2, read only) and the pivot (region 3). -/
def an : Cut2 where
  i := 69
  rs := rs0 ++ [(23, 32), (27, 32)]
  regs := (.rsp, .ptr 0 8) :: partR
  words := pushW ++ gotW ++ wordsP
  dirty := [(0, 0, F)]
  born := [3]
  labels := labels0
  ro := [1, 2]
  aliases := [(.var 23, 2, 0), (.var 27, 3, 0)]

/-- `p0` (73): the first partition. -/
def p0 : Cut2 := qcut 73 partR wordsP

/-! ## The first partition's scan -/

/-- The scan's registers: R13 `32 n` (34), RAX the scan (30), RCX the scratch's end less the entries read
(31), R14 the left count (32), RDX the scan's end's index (29). -/
def scanR : List (Reg64 × Sym) := partR ++
  [(.r13, .var 34), (.rax, .var 30), (.rcx, .var 31), (.r14, .var 32), (.rdx, .var 29)]

/-- `ps1` (83): the scan of a segment, to the entry RDX. -/
def ps1 : Cut2 := qcut 83 scanR wordsP

/-- `pi1` (90): one entry (region 2), compared with the pivot (region 3). -/
def pi1 : Cut2 := qcut 90 (scanR ++ [(.rsi, .var 33)]) wordsP [(30, 32), (27, 32)]
  [(.var 30, 2, 0), (.var 27, 3, 0)]

/-- `s1` (98): its store, to the scratch's entry at R9 (35) and R8 (36), region 3. -/
def s1 : Cut2 := qcut 98 (scanR ++ [(.rsi, .var 33), (.r9, .var 35), (.r8, .var 36)]) wordsP
  [(30, 32), (37, 32)] [(.var 30, 2, 0), (add64 (.var 35) (.var 36), 3, 0)]

/-- `j1` (104): a segment's end: the pivot's turn or the copies. -/
def j1 : Cut2 := qcut 104 scanR wordsP (ret := 124)

/-- `pv1` (107): the pivot goes right. -/
def pv1 : Cut2 := qcut 107 scanR wordsP [(30, 32), (37, 32)]
  [(.var 30, 2, 0), (add64 (add64 (.var 31) (shl5 (.var 32))) (.lit 18446744073709551584), 3, 0)]

/-! ## The first partition's copies and the recursion -/

/-- `2^59 - 2`, which the reversed copies `xor` with an even index. -/
def cL : Sym := .lit 576460752303423486

/-- `cl1` (124): after `memcpy` of the left part. -/
def cl1 : Cut2 := qcut 124 [(.rbx, .var 3), (.r15, .var 21), (.r12, .var 27), (.rbp, .var 28), (.r13, .var 34),
  (.r14, .var 32)] wordsC

/-- The copies' registers: R11 the scratch's end (44), R14 the left count, RSI the right count (45). -/
def copyR : List (Reg64 × Sym) := partR ++ [(.r11, .var 44), (.r14, .var 32), (.rsi, .var 45)]

/-- `rc1` (147): the right part copied back reversed, two entries a turn: RAX the entries copied (40), RCX
their even count (41), RDX the output's second entry (42), R13 the source's (43); the source's two entries
(regions 2, 3), the output's (region 4). -/
def rc1 : Cut2 := qcut 147 (copyR ++ [(.rax, .var 40), (.rcx, .var 41), (.rdx, .var 42), (.r13, .var 43), (.r8, cL)])
  wordsC [(43, 32), (46, 32), (47, 64)]
  [(.var 43, 2, 0), (add64 (.var 44) (shl5 (.bin .xor .W64 (.var 40) cL)), 3, 0), (.var 42, 4, 32)]

/-- `ro1` (162): the odd entry (region 2) to its place (region 3). -/
def ro1 : Cut2 := qcut 162 (copyR ++ [(.rax, .var 40)]) wordsC [(46, 32), (47, 32)]
  [(add64 (.var 44) (shl5 (.un .not .W64 (.var 40))), 2, 0),
    (add64 (add64 (.var 20) (.var 38)) (shl5 (.var 40)), 3, 0)]

/-- `rd1` (171): `cur` partitioned. -/
def rd1 : Cut2 := qcut 171 (partR ++ [(.r14, .var 32), (.rsi, .var 45)]) wordsC (ret := 186)

/-- `rq` (186): after the recursive call on the right part: RBP the limit, R14 the left count. -/
def rq : Cut2 := qcut 186 [(.rbx, .var 3), (.rbp, .var 22), (.r14, .var 32)] wordsL

/-! ## The equal partition -/

/-- `e0` (191): the equal partition. -/
def e0 : Cut2 := qcut 191 partR wordsP

/-- Its scan's registers: R10 the scan's end's index (29), RBP the left count (32). -/
def scanE : List (Reg64 × Sym) :=
  [(.rbx, .var 3), (.r15, .var 21), (.rdi, .var 20), (.r12, .var 27), (.r10, .var 29), (.rax, .var 30),
    (.rcx, .var 31), (.rbp, .var 32)]

/-- `ps2` (201), `pi2` (208), `s2` (216), `j2` (222), `pv2` (225): its scan, as the first one's; the pivot
goes left. -/
def ps2 : Cut2 := qcut 201 scanE wordsE
def pi2 : Cut2 := qcut 208 (scanE ++ [(.rdx, .var 33)]) wordsE [(30, 32), (27, 32)]
  [(.var 30, 2, 0), (.var 27, 3, 0)]
def s2 : Cut2 := qcut 216 (scanE ++ [(.rdx, .var 33), (.rsi, .var 35), (.r8, .var 36)]) wordsE
  [(30, 32), (37, 32)] [(.var 30, 2, 0), (add64 (.var 35) (.var 36), 3, 0)]
def j2 : Cut2 := qcut 222 scanE wordsE (ret := 243)
def pv2 : Cut2 := qcut 225 scanE wordsE [(30, 32), (37, 32)]
  [(.var 30, 2, 0), (add64 (.var 3) (shl5 (.var 32)), 3, 0)]

/-- `cl2` (243): after `memcpy` of its left part. -/
def cl2 : Cut2 := qcut 243 [(.rbx, .var 3), (.r15, .var 21), (.rbp, .var 32), (.r12, .var 38), (.r13, .var 20)] wordsE

/-- Its copies' registers: R9 the scratch's end (44), R14 the right count (45). -/
def copyE : List (Reg64 × Sym) :=
  [(.rbx, .var 3), (.r15, .var 21), (.rbp, .var 32), (.r9, .var 44), (.r14, .var 45)]

/-- `rc2` (265), `ro2` (281), `rd2` (288): its right part copied back, as the first one's; R8 or R13 the
right part's start (48). -/
def rc2 : Cut2 := qcut 265 (copyE ++ [(.r8, .var 48), (.rax, .var 40), (.rcx, .var 41), (.rdx, .var 42),
    (.r10, .var 43), (.rdi, cL)]) wordsE [(43, 32), (46, 32), (47, 64)]
  [(.var 43, 2, 0), (add64 (.var 44) (shl5 (.bin .xor .W64 (.var 40) cL)), 3, 0), (.var 42, 4, 32)]
def ro2 : Cut2 := qcut 281 (copyE ++ [(.r13, .var 48), (.rax, .var 40)]) wordsE [(46, 32), (47, 32)]
  [(add64 (.var 44) (shl5 (.un .not .W64 (.var 40))), 2, 0), (add64 (.var 48) (shl5 (.var 40)), 3, 0)]
def rd2 : Cut2 := qcut 288 [(.rbx, .var 3), (.r15, .var 21), (.rbp, .var 32), (.r14, .var 45), (.r13, .var 48)] wordsE

/-- The cuts' directives, and those of the four panics' blocks (`617`, `630`, `632`). -/
def cutsP : List Nat :=
  [lp.i, dr.i, md.i, m3.i, pk.i, an.i, p0.i, ps1.i, pi1.i, s1.i, j1.i, pv1.i, cl1.i, rc1.i, ro1.i, rd1.i, rq.i, e0.i,
    ps2.i, pi2.i, s2.i, j2.i, pv2.i, cl2.i, rc2.i, ro2.i, rd2.i, ss.i, x.i, 617, 630, 632]

/-- The ghosts a leaf gives: each register of `B` that is a ghost from 20. -/
def autoσ (B : Cut2) (S : SState) : List (Nat × Sym) :=
  B.regs.filterMap (fun q => match q.2 with
    | .var j => if 20 ≤ j then (S.reg q.1).map fun v => (j, v) else none
    | _ => none) ++
  B.words.filterMap (fun w => match w.v with
    | .var j => if 20 ≤ j ∧ B.regs.all (fun q => q.2 != .var j) then some (j, loadSym (S.mem ++ S.known) w.r w.off w.n) else none
    | _ => none)

def cutOf (i : Nat) : Option Cut2 :=
  [lp, dr, md, m3, pk, an, p0, ps1, pi1, s1, j1, pv1, cl1, rc1, ro1, rd1, rq, e0, ps2, pi2, s2, j2, pv2, cl2, rc2, ro2, rd2, ss, x].find? (·.i == i)

/-- The failing parts of the edge from `A` at each leaf, under the leaf's own ghosts. -/
def edges (name : String) (A : Cut2) (lv : Option (List Leaf)) : String := Id.run do
  match lv with
  | none => return ""
  | some lv =>
    let mut out := ""
    for (lf, j) in lv.zipIdx do
      let (t, isC) := match lf.stop with | .at i => (i, false) | .call _ i => (i, true) | _ => (9999, false)
      match cutOf t with
      | none => out := out ++ s!"{name} [{j}] edge none\n"
      | some B =>
        let σ := autoσ B lf.S
        let ok := if isC then callOk2 σ [] [] A B 2 lf.S (writable A) (A.born.map fun r => (r, 0, Cfg.sizeAt A.toCut r)) [] else edgeOkF 18 σ A B 2 lf.S (writable A)
        let br := B.regs.filter fun q => !regOk σ [] A.toCut B.toCut lf.S q
        let bw := B.words.filter fun w => !wordOk σ [] A.toCut B.toCut lf.S w
        out := out ++ s!"{name} [{j}] edge to {t}: {ok}; σ = [{", ".intercalate (σ.map fun (i, v) => s!"({i}, {ppS v})")}]; bad regs {br.map fun q => reprStr q.1}; bad words {bw.map fun w => (w.r, w.off)}\n"
    return out
end

#eval IO.println (leaves "entry" (run code (jumpTable code) cutsP entry.i entry.S) ++ edges "entry" entry (run code (jumpTable code) cutsP entry.i entry.S))
#eval IO.println (leaves "lp" (run code (jumpTable code) cutsP lp.i lp.S) ++ edges "lp" lp (run code (jumpTable code) cutsP lp.i lp.S))
#eval IO.println (leaves "dr" (run code (jumpTable code) cutsP dr.i dr.S) ++ edges "dr" dr (run code (jumpTable code) cutsP dr.i dr.S))
#eval IO.println (leaves "md" (run code (jumpTable code) cutsP md.i md.S) ++ edges "md" md (run code (jumpTable code) cutsP md.i md.S))
#eval IO.println (leaves "m3" (run code (jumpTable code) cutsP m3.i m3.S) ++ edges "m3" m3 (run code (jumpTable code) cutsP m3.i m3.S))
#eval IO.println (leaves "pk" (run code (jumpTable code) cutsP pk.i pk.S) ++ edges "pk" pk (run code (jumpTable code) cutsP pk.i pk.S))
#eval IO.println (leaves "an" (run code (jumpTable code) cutsP an.i an.S) ++ edges "an" an (run code (jumpTable code) cutsP an.i an.S))
#eval IO.println (leaves "p0" (run code (jumpTable code) cutsP p0.i p0.S) ++ edges "p0" p0 (run code (jumpTable code) cutsP p0.i p0.S))
#eval IO.println (leaves "ps1" (run code (jumpTable code) cutsP ps1.i ps1.S) ++ edges "ps1" ps1 (run code (jumpTable code) cutsP ps1.i ps1.S))
#eval IO.println (leaves "pi1" (run code (jumpTable code) cutsP pi1.i pi1.S) ++ edges "pi1" pi1 (run code (jumpTable code) cutsP pi1.i pi1.S))
#eval IO.println (leaves "s1" (run code (jumpTable code) cutsP s1.i s1.S) ++ edges "s1" s1 (run code (jumpTable code) cutsP s1.i s1.S))
#eval IO.println (leaves "j1" (run code (jumpTable code) cutsP j1.i j1.S) ++ edges "j1" j1 (run code (jumpTable code) cutsP j1.i j1.S))
#eval IO.println (leaves "pv1" (run code (jumpTable code) cutsP pv1.i pv1.S) ++ edges "pv1" pv1 (run code (jumpTable code) cutsP pv1.i pv1.S))
#eval IO.println (leaves "cl1" (run code (jumpTable code) cutsP cl1.i cl1.S) ++ edges "cl1" cl1 (run code (jumpTable code) cutsP cl1.i cl1.S))
#eval IO.println (leaves "rc1" (run code (jumpTable code) cutsP rc1.i rc1.S) ++ edges "rc1" rc1 (run code (jumpTable code) cutsP rc1.i rc1.S))
#eval IO.println (leaves "ro1" (run code (jumpTable code) cutsP ro1.i ro1.S) ++ edges "ro1" ro1 (run code (jumpTable code) cutsP ro1.i ro1.S))
#eval IO.println (leaves "rd1" (run code (jumpTable code) cutsP rd1.i rd1.S) ++ edges "rd1" rd1 (run code (jumpTable code) cutsP rd1.i rd1.S))
#eval IO.println (leaves "rq" (run code (jumpTable code) cutsP rq.i rq.S) ++ edges "rq" rq (run code (jumpTable code) cutsP rq.i rq.S))
#eval IO.println (leaves "e0" (run code (jumpTable code) cutsP e0.i e0.S) ++ edges "e0" e0 (run code (jumpTable code) cutsP e0.i e0.S))
#eval IO.println (leaves "ps2" (run code (jumpTable code) cutsP ps2.i ps2.S) ++ edges "ps2" ps2 (run code (jumpTable code) cutsP ps2.i ps2.S))
#eval IO.println (leaves "pi2" (run code (jumpTable code) cutsP pi2.i pi2.S) ++ edges "pi2" pi2 (run code (jumpTable code) cutsP pi2.i pi2.S))
#eval IO.println (leaves "s2" (run code (jumpTable code) cutsP s2.i s2.S) ++ edges "s2" s2 (run code (jumpTable code) cutsP s2.i s2.S))
#eval IO.println (leaves "j2" (run code (jumpTable code) cutsP j2.i j2.S) ++ edges "j2" j2 (run code (jumpTable code) cutsP j2.i j2.S))
#eval IO.println (leaves "pv2" (run code (jumpTable code) cutsP pv2.i pv2.S) ++ edges "pv2" pv2 (run code (jumpTable code) cutsP pv2.i pv2.S))
#eval IO.println (leaves "cl2" (run code (jumpTable code) cutsP cl2.i cl2.S) ++ edges "cl2" cl2 (run code (jumpTable code) cutsP cl2.i cl2.S))
#eval IO.println (leaves "rc2" (run code (jumpTable code) cutsP rc2.i rc2.S) ++ edges "rc2" rc2 (run code (jumpTable code) cutsP rc2.i rc2.S))
#eval IO.println (leaves "ro2" (run code (jumpTable code) cutsP ro2.i ro2.S) ++ edges "ro2" ro2 (run code (jumpTable code) cutsP ro2.i ro2.S))
#eval IO.println (leaves "rd2" (run code (jumpTable code) cutsP rd2.i rd2.S) ++ edges "rd2" rd2 (run code (jumpTable code) cutsP rd2.i rd2.S))
#eval IO.println (leaves "x" (run code (jumpTable code) cutsP x.i x.S) ++ edges "x" x (run code (jumpTable code) cutsP x.i x.S))

end ProverX64V3Clmul.Shim.ProgramNew.Drift.Qs.ExploreP
