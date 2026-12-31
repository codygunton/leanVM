module

public import Bridge.ProverX64V3Clmul.Code.Isa.LinuxHashmapRandomKeys
public meta import Bridge.ProverX64V3Clmul.Code.Isa.LinuxHashmapRandomKeys
public import Bridge.ProverX64V3Clmul.Code.Isa.ErrorError
public meta import Bridge.ProverX64V3Clmul.Code.Isa.ErrorError
public import Bridge.ProverX64V3Clmul.Code.Runtime.DeviceInit
public meta import Bridge.ProverX64V3Clmul.Code.Runtime.DeviceInit
public import Bridge.ProverX64V3Clmul.Code.Runtime.FileOpenC
public meta import Bridge.ProverX64V3Clmul.Code.Runtime.FileOpenC
public import Bridge.ProverX64V3Clmul.Code.Runtime.IsInterrupted
public meta import Bridge.ProverX64V3Clmul.Code.Runtime.IsInterrupted
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import Bridge.Elf.X64.Spec.Got
public meta import Bridge.Elf.X64.Spec.Got

/-! Exploration only (not committed, HrkProof, row 2.5): the walks of `hashmap_random_keys`, `DEVICE`'s
initializer, its closure, `File::open_c` and `is_interrupted`. -/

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


def dirs (code : List Directive) : String :=
  "\n".intercalate (code.zipIdx.map fun (d, i) => s!"{i}: {((reprStr d).replace "\n" " ").replace "  " ""}")

def isInt : Label := "_RNvNtNtNtNtCs8ZKwes1zzDd_3std3sys2io5error4unix14is_interrupted"
def osf : Label := "_RNvNtNtNtCskADBYZwJmSU_4core2io5error12os_functions12OS_FUNCTIONS"
def ost : Label := ".Lanon.d74135bdccc798679365a46b1d65ca28.71"
def dev : Label := "_RNvNvNtNtNtCs8ZKwes1zzDd_3std3sys6random5linux9getrandom6DEVICE"
def avail : Label := "_RNvNvNtNtNtCs8ZKwes1zzDd_3std3sys6random5linux9getrandom19GETRANDOM_AVAILABLE.0"
def insec : Label := "_RNvNvNtNtNtCs8ZKwes1zzDd_3std3sys6random5linux9getrandom23GRND_INSECURE_AVAILABLE.0"

/-- The directive after the `n`th call (an instruction whose print has `.call`). -/
def callIdx (code : List Directive) : List Nat :=
  code.zipIdx.filterMap fun (d, i) => if ((reprStr d).splitOn "Operation.call").length > 1 then some i else none

namespace H
open ProverX64V3Clmul.Isa.LinuxHashmapRandomKeys
def L (n : Nat) : Nat := idx code s!".LLinuxHashmapRandomKeys_{n}"
def cuts : List Nat := [L 2, L 5, L 10, L 14, L 16, L 27, L 34]
def words (a d : Sym) (i : Sym) : List Write :=
  [⟨0, 64, 8, .var 10⟩, ⟨0, 72, 8, .var 11⟩, ⟨0, 80, 8, .var 12⟩, ⟨0, 88, 8, .var 13⟩, ⟨0, 96, 8, .var 14⟩,
   ⟨0, 104, 8, .var 15⟩, ⟨0, 112, 8, .var 16⟩, ⟨1, 0, 1, a⟩, ⟨2, 0, 1, i⟩, ⟨3, 0, 4, d⟩,
   ⟨5, 0, 8, .label "getrandom"⟩, ⟨6, 0, 8, .label "__errno_location"⟩, ⟨7, 0, 8, .label "read"⟩,
   ⟨8, 0, 8, .label "syscall"⟩, ⟨9, 16, 8, .label isInt⟩]
def labs : List (Label × Nat) := [(avail, 1), (insec, 2), (dev, 3), (osf, 4), (gotLabel "getrandom", 5),
  (gotLabel "__errno_location", 6), (gotLabel "read", 7), (gotLabel "syscall", 8), (ost, 9)]
def rs : List Nat := [120, 1, 1, 8, 8, 8, 8, 8, 8, 24]
def st (regs : List (Reg64 × Sym)) (a d i : Sym) (ex : List Nat := []) (w : List Write := []) : SState :=
  { initRo [5, 6, 7, 8, 9, 10] (rs ++ ex) regs labs with known := w ++ words a d i }
def fr : List (Reg64 × Sym) := [(.rsp, .ptr 0 8), (.rbp, .ptr 0 104), (.rbx, .var 0), (.r14, .var 1)]
def entry : SState := { initRo [5, 6, 7, 8, 9, 10] rs [(.rsp, .ptr 0 112)] labs with
  known := (words (.var 17) (.var 18) (.var 19)).drop 7 }
def r13 (i : Nat) : Sym := .bin .merge .W8 (.var 5) (.lit (1 - i))
def aft (i : Nat) : List (Reg64 × Sym) := fr ++ [(.r12, .label "getrandom"), (.r13, r13 i), (.r15, .lit i)]
def w (S : SState) (i : Nat) := run code jumpTargets cuts i S
def c := callIdx code
def S14 := st (fr ++ [(.rcx, .label "getrandom")]) (.var 17) (.var 18) (.var 19)
def S5 (i : Nat) := st (fr ++ [(.rcx, .label "getrandom")]) (.var 17) (.var 18) (.lit i)
def S16 (i : Nat) := st (fr ++ [(.r12, .label "getrandom")]) (.var 17) (.var 18) (.lit i)
def ret (i : Nat) := st (aft i ++ [(.rax, .var 2)]) (.var 17) (.var 18) (.lit i)
def err (i : Nat) := st (aft i ++ [(.rax, .ptr 10 0)]) (.var 17) (.var 18) (.lit i) [4] [⟨10, 0, 4, .var 3⟩]
def S2 (d : Nat) := st fr (.var 17) (.lit d) (.var 19)
def dv := st fr (.var 17) (.var 18) (.var 19)
def dvr := st (fr ++ [(.rax, .var 2)]) (.var 17) (.var 18) (.var 19)
def dve := st (fr ++ [(.rax, .ptr 10 0)]) (.var 17) (.var 18) (.var 19) [4] [⟨10, 0, 4, .var 3⟩]
def dv34 := st (fr ++ [(.r15, .var 4)]) (.var 17) (.var 18) (.var 19) [] [⟨4, 0, 8, .ptr 9 0⟩]
def dvi := st (fr ++ [(.r15, .var 4), (.rax, .var 2)]) (.var 17) (.var 18) (.var 19)
def nx (k : Nat) : Nat := c.getD k 0 + 1
/-- The table's jump: an entry of the table as region 10, at the address the executor computes. -/
def jidx : List Nat := code.zipIdx.filterMap fun (d, i) =>
  if ((reprStr d).splitOn "LJTI").length > 1 then some i else none
def jS (i : Nat) := st (aft i ++ [(.rcx, .var 6), (.rax, .var 3)]) (.var 17) (.var 18) (.lit i) [4] [⟨10, 0, 4, .var 7⟩]
def bothI (nm : String) (f : Nat → SState) (j : Nat) : String := leaves (nm ++ " i=0") (w (f 0) j) ++ leaves (nm ++ " i=1") (w (f 1) j)
def all : String := s!"code {code.length}\nlabels {labelsOf code}\nentryOffset {entryOffset}\ncalls {c}\njt {jidx}\njumpTargets {jumpTargets}\n{dirs code}\n"
  ++ leaves "entry" (w entry 0) ++ leaves "L14" (run code jumpTargets (cuts.erase (L 14)) (L 14) S14)
  ++ bothI "L5" S5 (L 5) ++ bothI "L16" S16 (L 16)
  ++ leaves "L2 d=0" (run code jumpTargets (cuts.erase (L 2)) (L 2) (S2 0)) ++ leaves "L2 d=3" (run code jumpTargets (cuts.erase (L 2)) (L 2) (S2 3))
  ++ leaves "L27" (run code jumpTargets (cuts.erase (L 27)) (L 27) dv) ++ leaves "L34" (run code jumpTargets (cuts.erase (L 34)) (L 34) dv34)
  ++ leaves "L10" (run code jumpTargets (cuts.erase (L 10)) (L 10) dv)
  ++ (List.range c.length).foldl (fun s k => s ++ bothI s!"ret{k}" ret (nx k) ++ leaves s!"dvr{k}" (w dvr (nx k))
        ++ bothI s!"err{k}" err (nx k) ++ leaves s!"dve{k}" (w dve (nx k)) ++ leaves s!"dvi{k}" (w dvi (nx k))) ""
  ++ jidx.foldl (fun s j => s ++ bothI s!"jt{j}" jS j) ""
  ++ [8, 9, 12, 19, 24, 26].foldl (fun s n => s ++ bothI s!"T{n}" (fun i => st (aft i) (.var 17) (.var 18) (.lit i)) (L n)) ""
end H

namespace HL
/-- Leaves without the bulk: only the walks a proof needs are read. -/
def x := H.all
end HL

namespace I
open ProverX64V3Clmul.Isa.ErrorError
def once : Label := "_RNvMs0_NtNtNtNtCs8ZKwes1zzDd_3std3sys4sync4once5futexNtB5_4Once4call"
def w (S : SState) (i : Nat) := run code jumpTargets [] i S
/-- Region 0: 64 below the entry's RSP and the return address; 1 `DEVICE`. -/
def e : SState := init [72, 8] [(.rsp, .ptr 0 64)] [(dev, 1)]
def e3 : SState := e.withKnownBytes 1 0 4 (.lit 3)
def e0 : SState := e.withKnownBytes 1 0 4 (.lit 0)
def bk : SState := { init [72] [(.rsp, .ptr 0 8), (.rbp, .ptr 0 56)] with
  known := [⟨0, 40, 8, .var 0⟩, ⟨0, 48, 8, .var 1⟩, ⟨0, 56, 8, .var 2⟩, ⟨0, 64, 8, .var 3⟩] }
def all : String := s!"code {code.length}\nlabels {labelsOf code}\nentryOffset {entryOffset}\n{dirs code}\n"
  ++ leaves "init3" (w e3 0) ++ leaves "init0" (w e0 0) ++ leaves "back" (w bk (after (w e3 0) once))
end I

namespace D
open ProverX64V3Clmul.Runtime.DeviceInit
def openC : Label := "_RNvMsi_NtNtNtCs8ZKwes1zzDd_3std3sys2fs4unixNtB5_4File6open_c"
/-- Regions: 0 the frame (464 below the entry's RSP, and the return address); 1 the initializer's 32 bytes
(the closure's two words, the data word RDI points to, the error slot); 2 the descriptor's word; 3 the
`OnceState`; 4 (read only) `.LCPI1124_0`. -/
def e : SState := { initRo [4] [472, 32, 4, 4, 16] [(.rsp, .ptr 0 464), (.rdi, .ptr 1 16), (.rsi, .ptr 3 0)] [(".LCPI1124_0", 4)] with
  known := [⟨1, 0, 8, .ptr 2 0⟩, ⟨1, 8, 8, .ptr 1 24⟩, ⟨1, 16, 8, .ptr 1 0⟩, ⟨1, 24, 8, .lit 0⟩,
    ⟨4, 0, 8, .lit 0x0706050403020100⟩, ⟨4, 8, 8, .lit 0x0f0e0d0c0b0a0908⟩] }
def w (S : SState) (i : Nat) := run code jumpTargets [] i S
def stuckIdx (lv : Option (List Leaf)) : List Nat := (lv.getD []).filterMap fun lf => match lf.stop with | .stuck i => some i | _ => none
def after3 (nm : String) (i : Nat) (S : SState) : String := leaves nm (w S i)
def firstS : Option (Nat × SState) := ((w e 0).getD []).findSome? fun lf => match lf.stop with | .stuck i => some (i, lf.S) | _ => none
def step (p : Nat × SState) (r : RegMm) : String × Option (Nat × SState) :=
  let S := p.2.setVReg r [.vreg r 0, .vreg r 1]
  let lv := w S (p.1 + 1)
  (leaves s!"from {p.1 + 1}" lv, (lv.getD []).findSome? fun lf => match lf.stop with | .stuck i => some (i, lf.S) | _ => none)
def chain : String := Id.run do
  let mut out := ""
  let mut cur := firstS
  for r in [RegMm.mm3, .mm0, .mm0] do
    match cur with
    | some p => let (s, n) := step p r; out := out ++ s; cur := n
    | none => out := out ++ "no stuck state\n"
  return out
/-- After `open_c`: the result at `-40(%rbp)` = 416 in the frame. -/
def bk (t : Nat) : SState := { init [472, 32, 4, 4] [(.rsp, .ptr 0 8), (.rbp, .ptr 0 456), (.rbx, .ptr 3 0), (.r14, .ptr 1 24), (.r15, .ptr 2 0)] with
  known := [⟨0, 416, 4, .lit t⟩, ⟨0, 420, 4, .var 4⟩, ⟨0, 424, 8, .var 5⟩, ⟨0, 432, 8, .var 0⟩, ⟨0, 440, 8, .var 1⟩, ⟨0, 448, 8, .var 2⟩, ⟨0, 456, 8, .var 3⟩,
    ⟨0, 464, 8, .var 6⟩, ⟨1, 24, 8, .lit 0⟩] }
def ci : Nat := (code.zipIdx.findSome? fun (d, i) => if ((reprStr d).splitOn "open_c").length > 1 then some i else none).getD 0
def all : String := s!"code {code.length}\nlabels {labelsOf code}\nentryOffset {entryOffset}\n{dirs code}\n"
  ++ leaves "entry" (w e 0) ++ chain ++ leaves "ok" (w (bk 0) (ci + 1)) ++ leaves "bad" (w (bk 1) (ci + 1))
end D

namespace O
open ProverX64V3Clmul.Runtime.FileOpenC
def L (n : Nat) : Nat := idx code s!".LFileOpenC_{n}"
def cuts : List Nat := [L 19, L 21]
/-- Regions: 0 the frame (80 below the entry's RSP, and the return address); 1 the result; 2 `OS_FUNCTIONS`;
read only: 3 the options, 4 and 5 the slots of `open64` and `__errno_location`, 6 the OS-error table. -/
def labs : List (Label × Nat) := [(osf, 2), (gotLabel "open64", 4), (gotLabel "__errno_location", 5), (ost, 6)]
def ro : List Write := [⟨3, 0, 4, .lit 0⟩, ⟨3, 4, 4, .lit 438⟩, ⟨3, 8, 1, .lit 1⟩, ⟨3, 9, 1, .lit 0⟩, ⟨3, 10, 1, .lit 0⟩,
  ⟨3, 11, 1, .lit 0⟩, ⟨3, 12, 1, .lit 0⟩, ⟨3, 13, 1, .lit 0⟩, ⟨4, 0, 8, .label "open64"⟩, ⟨5, 0, 8, .label "__errno_location"⟩,
  ⟨6, 16, 8, .label isInt⟩]
def e : SState := { initRo [3, 4, 5, 6] [88, 16, 8, 16, 8, 8, 24] [(.rsp, .ptr 0 80), (.rdi, .ptr 1 0), (.rdx, .ptr 3 0)] labs with known := ro }
def fw : List Write := [⟨0, 16, 8, .var 0⟩, ⟨0, 24, 8, .ptr 1 0⟩, ⟨0, 32, 8, .var 10⟩, ⟨0, 40, 8, .var 11⟩, ⟨0, 48, 8, .var 12⟩,
  ⟨0, 56, 8, .var 13⟩, ⟨0, 64, 8, .var 14⟩, ⟨0, 72, 8, .var 15⟩, ⟨0, 80, 8, .var 16⟩]
def lp : List (Reg64 × Sym) := [(.rsp, .ptr 0 8), (.rbp, .ptr 0 72), (.rbx, .label "open64"), (.r12, .lit 438), (.r14, .ptr 6 0), (.r15, .lit 524288)]
def st (x : List (Reg64 × Sym)) (ex : List Nat := []) (kn : List Write := []) : SState :=
  { initRo [3, 4, 5, 6, 7] ([88, 16, 8, 16, 8, 8, 24] ++ ex) (lp ++ x) labs with known := kn ++ fw ++ ro }
def w (S : SState) (i : Nat) (cs := cuts) := run code jumpTargets cs i S
def c := callIdx code
def all : String := s!"code {code.length}\nlabels {labelsOf code}\nentryOffset {entryOffset}\ncalls {c}\n{dirs code}\n"
  ++ leaves "entry" (w e 0) ++ leaves "L19" (w (st []) (L 19) [L 21])
  ++ leaves "L21" (w (st [(.r13, .var 4)] [] [⟨2, 0, 8, .ptr 6 0⟩]) (L 21) [L 19])
  ++ c.foldl (fun s k => s ++ leaves s!"ret{k}" (w (st [(.rax, .var 2)]) (k + 1))
    ++ leaves s!"err{k}" (w (st [(.rax, .ptr 7 0)] [4] [⟨7, 0, 4, .var 3⟩]) (k + 1))
    ++ leaves s!"int{k}" (w (st [(.rax, .var 2), (.r13, .var 4)]) (k + 1))) ""
end O

namespace N
open ProverX64V3Clmul.Runtime.IsInterrupted
def all : String := s!"{dirs code}\n" ++ leaves "entry" (run code jumpTargets [] 0 (init [8] [(.rsp, .ptr 0 0)]))
end N

end

#eval IO.println H.all
#eval IO.println I.all
#eval IO.println D.all
#eval IO.println O.all
#eval IO.println N.all

end ExploreHrk
