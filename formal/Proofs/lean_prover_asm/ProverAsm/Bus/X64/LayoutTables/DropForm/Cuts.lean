module

public import Elf.X64.Sym.Cfg.Got
public import Bridge.ProverX64V3Clmul.Code.Verifier.LayoutFormForm

/-!
# `drop_glue::<Form>`'s cuts

`core::ptr::drop_glue::<verifier::layout::Form>` of the pinned assembly
(`ProverX64V3Clmul.Verifier.LayoutFormForm.code`, 51 directives): it builds the form's
`IntoIter` in its frame, then calls `IntoIter::dying_next` until it returns none, and frees each
returned key's buffer (a `Vec<usize>`) when its capacity is not `0`.

The frame (region 0) is the three pushes, 96 bytes of locals and the callee's return slot: 128
bytes below the return address. From its base, the iterator's 72 bytes at 8 (RSP after the
prologue, R14) and the result's 24 at 80 (RBX). The entry's region 1 is the form's root word at RDI
(an empty form's other words but its length need not be data memory), then `free`'s GOT slot; both
read-only (the form may share bytes with the GOT slot). The cuts after the entry have the frame and
the GOT slot (region 1); `nz` the form's 24 bytes (region 2, read-only), `ks` the returned key's 24
bytes (region 2, born: a tree's block is outer memory).

The cuts, with their directives:

- `entry` (0);
- `nz` (8): the form's root not null;
- `top` (29): the loop's head, before the call of `dying_next`, which returns to 33;
- `back` (33): after `dying_next`, the result's node (20), height (21) and index (22);
- `ks` (36): the result's node not null: its key (region 2, base ghost 23 at the node plus
  `8 + 24 ·` the index); `free` of the key's buffer returns to 44;
- `fr` (44): after `free`.

Ghosts: 5 the entry's RDI, 17 the frame, 18 the GOT slot (the entry's 19).
-/

namespace ProverAsm.Bus.X64.LayoutTables.DropForm

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Verifier.LayoutFormForm

set_option Elab.async false

@[expose] public section

/-- The cuts' directives. -/
def cuts : List Nat := [8, 29, 33, 36, 44]

/-- The entry: the frame, the form's root word (RDI, 8 bytes), `free`'s GOT slot; the form and the
slot read-only. -/
def entry : Cut2 :=
  Cut2.entry 128 [(5, 8)] (gotLabs ["free"]) (gotWords 1 ["free"]) 0 [1, 2]

/-- The return address and the pushed callee-saved registers, in the frame. -/
def pushW : List Write := [⟨0, 128, 8, .var 16⟩, ⟨0, 120, 8, .var 15⟩, ⟨0, 112, 8, .var 14⟩,
  ⟨0, 104, 8, .var 1⟩]

/-- `free`'s GOT slot's word. -/
def gotW : Write := ⟨1, 0, 8, .label "free"⟩

/-- The result's node, height and index (ghosts 20, 21, 22). -/
def resW : List Write := [⟨0, 80, 8, .var 20⟩, ⟨0, 88, 8, .var 21⟩, ⟨0, 96, 8, .var 22⟩]

/-- The frame and the GOT slot. -/
def rs0 : List (Nat × Nat) := [(17, 136), (18, 8)]

/-- RSP, the result (RBX), the iterator (R14), `free` (R15). -/
def regs0 : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 8), (.rbx, .ptr 0 80), (.r14, .ptr 0 8), (.r15, .label "free")]

/-- A cut at `i`: the frame, the GOT slot and the regions `more`, the registers `regs0` and `regs`,
the words `pushW`, the GOT slot's and `words`. The frame below the return address may differ. -/
def mk (i : Nat) (more : List (Nat × Nat)) (regs : List (Reg64 × Sym)) (words : List Write)
    (ret : Nat := 0) (aliases : List (Sym × Nat × Int) := []) : Cut2 where
  i := i
  rs := rs0 ++ more
  regs := regs0 ++ regs
  words := pushW ++ gotW :: words
  dirty := [(0, 0, 128)]
  born := if more = [] then [] else [2]
  labels := [(gotLabel "free", 1)]
  ro := [1]
  ret := ret
  aliases := aliases

/-- The form's root not null: the form (region 2, read-only). -/
def nz : Cut2 :=
  { mk 8 [(5, 24)] [(.rdi, .ptr 2 0)] [] with
    regs := [(.rsp, .ptr 0 8), (.rdi, .ptr 2 0)], born := [], ro := [1, 2] }

/-- The loop's head. -/
def top : Cut2 := mk 29 [] [] [] 33

/-- After `dying_next`: the result's words. -/
def back : Cut2 := mk 33 [] [] resW

/-- The node (20) plus `8 · (3 · i)` for the index `i` (22), as the code computes it
(`leaq (%rcx,%rcx,2), %rcx` and `(%rax,%rcx,8)`). -/
def keyBase : Sym :=
  mkAdd64 (.var 20) (mkBin .mul .W64 (mkAdd64 (.var 22) (mkBin .mul .W64 (.var 22) (.lit 2))) (.lit 8))

/-- The key's capacity's address (`8(%rax,%rcx,8)`). -/
def capAt : Sym := mkAdd64 keyBase (.lit 8)

/-- The key's pointer's address (`addq $8, %rax` then `8(%rax)`). -/
def ptrAt : Sym := mkAdd64 (.bin .add .W64 (.lit 8) keyBase) (.lit 8)

/-- The result's node not null: its key (region 2, born, base ghost 23). -/
def ks : Cut2 := mk 36 [(23, 24)] [(.rax, .var 20)] resW 44 [(capAt, 2, 0), (ptrAt, 2, 8)]

/-- After `free`. -/
def fr : Cut2 := mk 44 [] [] []

end

end ProverAsm.Bus.X64.LayoutTables.DropForm
