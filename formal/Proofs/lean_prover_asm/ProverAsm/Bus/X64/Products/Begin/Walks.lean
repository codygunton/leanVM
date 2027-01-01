module

public import ProverAsm.Bus.X64.Products.Kit.Frame
public import Elf.X64.Got
public import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.Bus.GkrProveProductsWith
public meta import ProverAsm.Bus.X64.Products.Kit.Frame
public meta import Elf.X64.Got
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Cut2
public meta import Bridge.ProverX64V3Clmul.Code.Bus.GkrProveProductsWith

/-!
# `prove_products_with` up to the trees' levels: the walks

From the entry to the loop that builds the levels (0 to 310). The code makes its frame, computes the depth from the first tree's length, asserts that each tree's values fit, copies the three lists of runs of
ones into buffers of their own, and asks `__tls_get_addr` for `IN_TASK`.

- `atE`, `at10`: the entry; the frame is made.
- `Clone`: one of the three copies, which differ in where they hold the new buffer's address and the number of runs. `back` is the return of its `malloc`, `small` its test for eight runs,
  `wide` a turn that copies eight, `tail` the head of the loop over the runs left, `one` a turn of it.
- `at108`, `at185`: a copy is done; `at111`, `at187`, `at267`: the same, or there was nothing to copy. `at279`: back from `__tls_get_addr`.
-/

namespace ProverAsm.Bus.X64.Products.Begin

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.Products.Kit
open ProverX64V3Clmul.Bus.GkrProveProductsWith (code jumpTargets)

set_option Elab.async false

@[expose] public section

/-- **The entry**: region 0 is where the six registers are pushed, with the return address. -/
def atE : Cut2 where
  i := 0
  rs := [(17, 56)]
  regs := [(.rsp, .ptr 0 48), (.rbp, .var 18), (.rbx, .var 19), (.r12, .var 20), (.r13, .var 21), (.r14, .var 22), (.r15, .var 23), (.rdi, .var 24), (.rsi, .var 25), (.rdx, .var 26)]
  words := []

/-- A template of this stretch, at directive `i`: region 1 is the three `Leaves`, region 2 the GOT slot of `malloc`; RBP is ghost 20. -/
def tmpl (i : Nat) (regs : List (Reg64 × Sym)) (words : List Write) (ret : Nat := 0) : Cut2 where
  i := i
  rs := [(17, frameSize), (18, 288), (19, 8)]
  regs := (.rsp, .ptr 0 8) :: (.rbp, .var 20) :: regs
  words := ⟨2, 0, 8, .label "malloc"⟩ :: words
  labels := [(gotLabel "malloc", 2)]
  ro := [1, 2]
  ret := ret

/-- **The frame is made.** Region 1 has the trees' lengths, and the first list's length and address. -/
def at10 : Cut2 := tmpl 10 [(.rdi, .var 21), (.rsi, .ptr 1 0), (.rdx, .var 22)] [⟨1, 16, 8, .var 23⟩, ⟨1, 112, 8, .var 24⟩, ⟨1, 208, 8, .var 25⟩, ⟨1, 88, 8, .var 26⟩, ⟨1, 80, 8, .var 27⟩] 49

/-- **The first list is copied**, its length at 1208 and its copy at R9. -/
def at108 : Cut2 := tmpl 108 [(.r9, .var 21), (.r12, .var 22), (.r13, .ptr 1 0)] [fw 1208 (.var 23)]

/-- **The first list is done**: its length in RAX, its copy's address in R15, the result's address in R12. Region 1 has the second list's length and address. -/
def at111 : Cut2 := tmpl 111 [(.rax, .var 21), (.r15, .var 22), (.r12, .var 23), (.r13, .ptr 1 0)] [⟨1, 184, 8, .var 24⟩, ⟨1, 176, 8, .var 25⟩, fw 480 (.var 26)] 126

/-- **The second list is copied**, its length at 1200. -/
def at185 : Cut2 := tmpl 185 [(.r13, .ptr 1 0), (.r15, .var 21)] [fw 1200 (.var 22)]

/-- **The second list is done**: its length in R12, its copy's address at 480; the first copy's address in R15. -/
def at187 : Cut2 := tmpl 187 [(.r12, .var 21), (.r15, .var 22), (.r13, .ptr 1 0)] [fw 480 (.var 23), ⟨1, 280, 8, .var 24⟩, ⟨1, 272, 8, .var 25⟩] 204

/-- **The three lists are done**, the depth at 120. -/
def at267 : Cut2 := tmpl 267 [] [fw 120 (.var 21)] 279

/-- **Back from `__tls_get_addr`**: the thread's block in RAX, the depth in RBX. -/
def at279 : Cut2 := tmpl 279 [(.rax, .var 21), (.rbx, .var 22), (.r15, .lit 576460752303423488)] []

/-- **One of the three copies**: the directives of the return of its `malloc`, of its test for eight runs and of its turn of eight runs; whether the number of runs is in R12 (else in R15); the word of the frame
that has the new buffer's address (the first keeps it in R9 alone). -/
structure Clone where
  ret : Nat
  test : Nat
  turn : Nat
  lenR12 : Bool
  slot : Option Nat

def c0 : Clone := ⟨49, 59, 81, false, none⟩
def c1 : Clone := ⟨126, 136, 158, true, some 480⟩
def c2 : Clone := ⟨204, 214, 240, false, some 632⟩

/-- Where the code finds the new buffer's address, ghost 23. -/
def Clone.regs (c : Clone) : List (Reg64 × Sym) := if c.slot = none then [(.r9, .var 23)] else []

@[inherit_doc Clone.regs] def Clone.words (c : Clone) : List Write := (c.slot.map fun o ↦ fw o (.var 23)).toList

/-- A template of a copy: the registers that it leaves are ghosts 18 to 21 (RBP, RBX, R13 and the one of R12 and R15 that has not the number of runs), the number of runs is ghost 22, the new buffer 23, the
list's address 24. -/
def Clone.tmpl (c : Clone) (i : Nat) (regs : List (Reg64 × Sym)) (words : List Write) (rs : List (Nat × Nat) := []) (al : List (Sym × Nat × Int) := []) (ro : List Nat := []) (ret : Nat := 0) : Cut2 where
  i := i
  rs := (17, frameSize) :: rs
  regs := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.rbx, .var 19), (.r13, .var 20), (if c.lenR12 then .r15 else .r12, .var 21), (if c.lenR12 then .r12 else .r15, .var 22)] ++ regs
  words := words
  aliases := al
  ro := ro
  ret := ret

/-- **Back from `malloc`**: the new buffer, or null, in RAX; the list's address in R14. -/
def Clone.back (c : Clone) : Cut2 := c.tmpl c.ret [(.rax, .var 23), (.r14, .var 24)] [] (ret := 9107)

/-- **The test for eight runs**: RDX is one less than their number, RCX their bytes. -/
def Clone.small (c : Clone) : Cut2 := c.tmpl c.test ([(.r14, .var 24), (.rdx, .var 25), (.rcx, .var 26)] ++ c.regs) c.words

/-- **The number of runs to copy by eights**: RDX less RSI. -/
def Clone.part (c : Clone) : Cut2 := c.tmpl (c.turn - 10) ([(.r14, .var 24), (.rdx, .var 25), (.rcx, .var 26), (.rsi, .var 27)] ++ c.regs) c.words

/-- **A turn of eight runs**: of ghost 25 runs, those left are in R8, ghost 27, and RDI is the offset of the turn and 64, ghost 28. Regions 1 and 2 are the 128 bytes to read and to write. -/
def Clone.wide (c : Clone) : Cut2 :=
  c.tmpl c.turn ([(.r14, .var 24), (.rdx, .var 25), (.rcx, .var 26), (.r8, .var 27), (.rdi, .var 28), (.rsi, .var 29), (.rax, .var 30), (.r9, .var 23)] ++ if c.slot = none then [(.r10, .var 23)] else []) c.words
    [(31, 128), (32, 128)] [(.bin .add .W64 (.var 24) (.var 28), 1, 64), (.bin .add .W64 (.var 23) (.var 28), 2, 64)] [1]

/-- **After the turns of eight**: RDX is the number of runs copied, RAX that of those left, RSI where the next is. -/
def Clone.mid (c : Clone) : Cut2 := c.tmpl (c.turn + 12) ([(.r14, .var 24), (.rdx, .var 25), (.rcx, .var 26), (.rsi, .var 27), (.rax, .var 28)] ++ c.regs) c.words

/-- **The loop over the runs left**: RSI and RCX are where to read and to write, RAX the number of the runs left, R14, ghost 24, the end of the list. -/
def Clone.tail (c : Clone) : Cut2 := c.tmpl (c.turn + 18) ([(.r14, .var 24), (.rsi, .var 25), (.rcx, .var 26), (.rax, .var 27)] ++ c.regs) c.words

/-- **A turn of it**, regions 1 and 2 the 16 bytes to read and to write. -/
def Clone.one (c : Clone) : Cut2 := c.tmpl (c.turn + 21) ([(.r14, .var 24), (.rsi, .ptr 1 0), (.rcx, .ptr 2 0), (.rax, .var 27)] ++ c.regs) c.words [(25, 16), (26, 16)] [] [1]

def cuts : List Nat := [10, 49, 59, 71, 81, 93, 99, 102, 108, 111, 126, 136, 148, 158, 170, 176, 179, 185, 187, 204, 214, 230, 240, 252, 258, 261, 267, 279, 310, 9040]

sym_walk wE := run code jumpTargets cuts atE.i atE.S
sym_walk w10 := run code jumpTargets cuts at10.i at10.S
sym_walk w108 := run code jumpTargets cuts at108.i at108.S
sym_walk w111 := run code jumpTargets cuts at111.i at111.S
sym_walk w185 := run code jumpTargets cuts at185.i at185.S
sym_walk w187 := run code jumpTargets cuts at187.i at187.S
sym_walk w267 := run code jumpTargets cuts at267.i at267.S
sym_walk w279 := run code jumpTargets cuts at279.i at279.S

sym_walk wB0 := run code jumpTargets cuts c0.back.i c0.back.S
sym_walk wS0 := run code jumpTargets cuts c0.small.i c0.small.S
sym_walk wP0 := run code jumpTargets cuts c0.part.i c0.part.S
sym_walk wW0 := run code jumpTargets cuts c0.wide.i c0.wide.S
sym_walk wM0 := run code jumpTargets cuts c0.mid.i c0.mid.S
sym_walk wT0 := run code jumpTargets cuts c0.tail.i c0.tail.S
sym_walk wO0 := run code jumpTargets cuts c0.one.i c0.one.S
sym_walk wB1 := run code jumpTargets cuts c1.back.i c1.back.S
sym_walk wS1 := run code jumpTargets cuts c1.small.i c1.small.S
sym_walk wP1 := run code jumpTargets cuts c1.part.i c1.part.S
sym_walk wW1 := run code jumpTargets cuts c1.wide.i c1.wide.S
sym_walk wM1 := run code jumpTargets cuts c1.mid.i c1.mid.S
sym_walk wT1 := run code jumpTargets cuts c1.tail.i c1.tail.S
sym_walk wO1 := run code jumpTargets cuts c1.one.i c1.one.S
sym_walk wB2 := run code jumpTargets cuts c2.back.i c2.back.S
sym_walk wS2 := run code jumpTargets cuts c2.small.i c2.small.S
sym_walk wP2 := run code jumpTargets cuts c2.part.i c2.part.S
sym_walk wW2 := run code jumpTargets cuts c2.wide.i c2.wide.S
sym_walk wM2 := run code jumpTargets cuts c2.mid.i c2.mid.S
sym_walk wT2 := run code jumpTargets cuts c2.tail.i c2.tail.S
sym_walk wO2 := run code jumpTargets cuts c2.one.i c2.one.S

end

end ProverAsm.Bus.X64.Products.Begin

