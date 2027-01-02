module

public import ProverAsm.Whir.Rec.Kit.Cuts
public import ProverAsm.Whir.Rec.Kit.Frame
import ProverAsm.Heavy
public import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Whir.Rec.Kit.Frame
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Cut2
public meta import Elf.X64.Sym.Cfg.Got
public meta import Bridge.ProverX64V3Clmul.Code.Whir.WhirRecursiveProverWithPreparedBasis
public meta import ProverAsm.Whir.Rec.Kit.Cuts

/-!
# The rows of the projection are added up: the walks (x86-64)

From 411 to 621: `P` is allocated (`atSa`), its address is tested (`atSb`, `atSr`), it is filled with zeros but for the last element, which the code stores itself (`atSc`, and `atSq` for a `P` of one element). The loop over the rows (`atSd`, 503): the row's lane (`atSe`, `atSf`, after a
division), the vector turns (`atSg`, `atSh`), the single ones (`atSi`, `atSj`, `atSk`), the next row (`atSl`). Then the rows' blocks are freed (`atSm` to `atSo`), and the output (`atSp`).
-/

namespace ProverAsm.Whir.Rec.Zero

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Whir.Rec.Kit ProverAsm.Runtime
open ProverX64V3Clmul.Whir.WhirRecursiveProverWithPreparedBasis (code)

set_option Elab.async false

@[expose] public section

/-- The jumps from 411 to 621. -/
def jtS : List (Nat × Nat) := [(414, 421), (423, 474), (430, 8977), (433, 480), (443, 485), (484, 489), (491, 615), (496, 503), (502, 598), (505, 598), (508, 8766), (512, 517), (516, 521), (527, 7582), (529, 7579), (534, 498), (539, 551), (544, 571),
  (550, 571), (569, 559), (570, 498), (593, 579), (596, 498), (597, 553), (602, 608), (607, 615), (610, 604), (614, 604), (617, 621), (8979, 416)]

/-- `b + 24 i`, as the code makes it. -/
def el24 (b i : Sym) : Sym := .bin .add .W64 b (.bin .mul .W64 (.bin .add .W64 i (.bin .mul .W64 i (.lit 2))) (.lit 8))

/-- **Directive 411**: ghost 18 is the length of `P`, region 1 the slot of `malloc`. -/
def atSa : Cut2 where
  i := 411
  rs := [(17, 7840), (19, 8)]
  regs := [(.rsp, .ptr 0 8), (.r12, .var 18)]
  words := [fw 536 (.lit 384307168202282325), ⟨1, 0, 8, .label "malloc"⟩]
  labels := [(gotLabel "malloc", 1)]
  ret := 427

/-- **After `malloc`** (427): region 1 is the slot of `memset`. -/
def atSb : Cut2 where
  i := 427
  rs := [(17, 7840), (19, 8)]
  regs := [(.rsp, .ptr 0 8), (.r12, .var 18), (.rax, .var 20), (.r15, .var 21)]
  words := [⟨1, 0, 8, .label "memset"⟩]
  labels := [(gotLabel "memset", 1)]
  ret := 440

/-- **`malloc` has refused** (8977): to `handle_error`. -/
def atSr : Cut2 where
  i := 8977
  rs := [(17, 7840)]
  regs := [(.rsp, .ptr 0 8)]
  words := []
  ret := 420

/-- **After `memset`** (440): region 1 is the last element of `P`. -/
def atSc : Cut2 where
  i := 440
  rs := [(17, 7840), (19, 24)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .var 20), (.r15, .var 21), (.r13, .var 22)]
  words := [fw 176 (.var 23), fw 224 (.var 24)]
  aliases := [(.bin .add .W64 (.lit 18446744073709551592) (.bin .add .W64 (.var 20) (.var 21)), 1, 0)]

/-- **`P` has one element** (480): region 1 is that element. -/
def atSq : Cut2 where
  i := 480
  rs := [(17, 7840), (19, 24)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0), (.r12, .var 18), (.r13, .var 20)]
  words := [fw 176 (.var 21), fw 224 (.var 22)]

/-- **The loop over the rows** (503): ghost 18 is the row's `Vec`, 19 its index, 20 the number of parts per lane. -/
def atSd : Cut2 where
  i := 503
  rs := [(17, 7840)]
  regs := [(.rsp, .ptr 0 8), (.r10, .var 18), (.r8, .var 19)]
  words := [fw 288 (.var 20)]

/-- **After the division** (`i` is 516 or 521): region 1 is the row's `Vec`, ghost 19 the lane, 20 the number of terms, 21 and 22 the row's length and buffer, 23 the length of `P`, 24 its buffer. -/
def atSe (i : Nat) : Cut2 where
  i := i
  rs := [(17, 7840), (18, 24)]
  regs := [(.rsp, .ptr 0 8), (.r10, .ptr 1 0), (.rax, .var 19), (.r12, .var 23), (.rbx, .var 24)]
  words := [fw 376 (.var 20), ⟨1, 8, 8, .var 22⟩, ⟨1, 16, 8, .var 21⟩]

/-- **Before the vector turns** (571): ghost 18 is the number of elements, 19 the row's buffer, 20 the length of `P`. -/
def atSg : Cut2 where
  i := 571
  rs := [(17, 7840)]
  regs := [(.rsp, .ptr 0 8), (.rdx, .var 18), (.r11, .var 19), (.r12, .var 20)]
  words := []

/-- **A vector turn** (579): region 1 is the four elements of `P`, region 2 those of the row; ghost 20 is the elements done, 21 the lane's start in `P`, 22 the elements to come, 23 those of all turns, 24 all. -/
def atSh : Cut2 where
  i := 579
  rs := [(17, 7840), (18, 96), (19, 96)]
  regs := [(.rsp, .ptr 0 8), (.r15, .var 20), (.rdi, .var 21), (.rsi, .ptr 2 0), (.r14, .var 22), (.rax, .var 23), (.rdx, .var 24)]
  words := []
  aliases := [(el24 (.var 21) (.var 20), 1, 0)]

/-- **Before the single turns** (`i` is 552 or 553): ghost 18 is the elements done, 19 the row's buffer, 20 the number of elements. -/
def atSi (i : Nat) : Cut2 where
  i := i
  rs := [(17, 7840)]
  regs := [(.rsp, .ptr 0 8), (.rax, .var 18), (.r11, .var 19), (.rdx, .var 20)]
  words := []

/-- **A single turn** (559): region 1 is the element of `P`, region 2 that of the row; ghost 20 is the elements done, 21 the lane's start in `P`, 22 the elements to come. -/
def atSk : Cut2 where
  i := 559
  rs := [(17, 7840), (18, 24), (19, 24)]
  regs := [(.rsp, .ptr 0 8), (.rax, .var 20), (.rdi, .var 21), (.rsi, .ptr 2 16), (.rdx, .var 22)]
  words := []
  aliases := [(el24 (.var 21) (.var 20), 1, 0)]

/-- **After a row** (498): ghost 18 is its `Vec`, 19 its index, 20 the end of the output. -/
def atSl : Cut2 where
  i := 498
  rs := [(17, 7840)]
  regs := [(.rsp, .ptr 0 8), (.r10, .var 18), (.r8, .var 19), (.rbp, .var 20)]
  words := []

/-- **Before the rows are freed** (598): region 1 is the slot of `free`, ghost 19 the output. -/
def atSm : Cut2 where
  i := 598
  rs := [(17, 7840), (18, 8)]
  regs := [(.rsp, .ptr 0 8)]
  words := [fw 224 (.var 19), ⟨1, 0, 8, .label "free"⟩]
  labels := [(gotLabel "free", 1)]

/-- **A row is freed** (608): region 1 is its `Vec`. -/
def atSn : Cut2 where
  i := 608
  rs := [(17, 7840), (18, 24)]
  regs := [(.rsp, .ptr 0 8), (.r14, .ptr 1 8), (.r15, .label "free")]
  words := [⟨1, 0, 8, .var 19⟩, ⟨1, 8, 8, .var 20⟩]
  ret := 614

/-- **After a row is freed** (614): ghost 18 is the next pointer's place less 24, 19 the rows to come. -/
def atSo : Cut2 where
  i := 614
  rs := [(17, 7840)]
  regs := [(.rsp, .ptr 0 8), (.r14, .var 18), (.r13, .var 19)]
  words := []

/-- **The output is freed** (615). -/
def atSp : Cut2 where
  i := 615
  rs := [(17, 7840), (18, 8)]
  regs := [(.rsp, .ptr 0 8)]
  words := [fw 40 (.var 19), fw 224 (.var 20), ⟨1, 0, 8, .label "free"⟩]
  labels := [(gotLabel "free", 1)]
  ret := 621

end

sym_walk wSa := run code jtS [416, 474] atSa.i atSa.S
sym_walk wSb := run code jtS [480, 8977] atSb.i atSb.S
sym_walk wSr := run code jtS [474] atSr.i atSr.S
sym_walk wSc := run code jtS [503, 615] atSc.i atSc.S
sym_walk wSq := run code jtS [503, 615] atSq.i atSq.S
sym_walk wSd := run code jtS [598, 8766, 515, 520] atSd.i atSd.S
sym_walk wSe := run code jtS [7582, 7579, 498, 552, 571] (atSe 516).i (atSe 516).S
sym_walk wSf := run code jtS [7582, 7579, 498, 552, 571] (atSe 521).i (atSe 521).S
sym_walk wSg := run code jtS [579] atSg.i atSg.S
sym_walk wSh := run code jtS [579, 498, 553] atSh.i atSh.S
sym_walk wSi := run code jtS [559] (atSi 552).i (atSi 552).S
sym_walk wSj := run code jtS [559] (atSi 553).i (atSi 553).S
sym_walk wSk := run code jtS [559, 498] atSk.i atSk.S
sym_walk wSl := run code jtS [503, 598] atSl.i atSl.S
sym_walk wSm := run code jtS [608] atSm.i atSm.S
sym_walk wSn := run code jtS [604] atSn.i atSn.S
sym_walk wSo := run code jtS [608, 615] atSo.i atSo.S
sym_walk wSp := run code jtS [621] atSp.i atSp.S

end ProverAsm.Whir.Rec.Zero
