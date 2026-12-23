module

public import ProverAsm.Bus.X64.Products.VMessage.Search.Cuts

/-!
# `vertical::message`'s task: the group's load and the block's test

- `gi` (directive 107): the group in place, its 1536 bytes (region 8, ghost 45) at R13 less 1360;
- `bt` (directive 439, `.LBB396_19`): the group's slots, slot 0 in YMM4 and the others' copies; the
  `SplitEq`'s header (region 8, ghost 23) at the local word 2280;
- `fr` (directive 451): `flush`'s return, slot 0's copy at 160, R14 the new block (ghost 46), RBX
  the shift (ghost 32), R9 not kept;
- `bk` (directive 455, `.LBB396_21`): the block current, RAX the `SplitEq`'s header.
-/

namespace ProverAsm.Bus.X64.Products.VMessage

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Bus.X64.Products.Closure

@[expose] public section

/-- A cut of the head's frame at `i` with one more region (8, read-only). -/
def mk8 (i : Nat) (regs : List (Reg64 × Sym)) (vr : List (RegMm × List Sym)) (ws : List Write)
    (r : Nat × Nat) (al : List (Sym × Nat × Int)) (bs : List (Sym × Nat) := []) : Cut2 where
  i := i
  rs := baseRs ++ [r]
  regs := head.regs ++ regs
  vregs := vr
  words := head.words ++ ws
  labels := head.labels
  aliases := head.aliases ++ al
  bounds := head.bounds ++ bs
  ro := head.ro ++ [8]
  born := head.born
  dirty := head.dirty

/-- The local area 16-aligned, for the slots' `vmovdqa` of an `xmm`. -/
def al16 : List (Sym × Nat) := [alignFact 6 16]

/-- The group in place. -/
def gi : Cut2 := mk8 107 [] [] [] (45, 1536) [(.var 30, 8, 1360)] al16

/-- The padded copy (directive 258): RAX `64 j` (ghost 46); its call `memcpy`'s returning to 289. -/
def gp : Cut2 := { head with i := 258, regs := head.regs ++ [(.rax, .var 46)], ret := 289 }

/-- After the padded copy's `memcpy` (directive 289): the head's registers but R9. -/
def pc : Cut2 := { head with i := 289, regs := head.regs.filter (·.1 != .r9), bounds := alignB ++ al16 }

/-- The `SplitEq`'s header at the local word 2280. -/
def eqR : Nat × Nat := (23, 80)

def eqAl : List (Sym × Nat × Int) := [(.var 23, 8, 0)]

/-- The block's test, its call `flush`'s returning to 451. -/
def bt : Cut2 := { mk8 439 [] [vg .mm4 100] copyW eqR eqAl with ret := 451 }

/-- `flush`'s return. -/
def fr : Cut2 :=
  { mk8 451 [] [] (copyW ++ wg 160 100) eqR eqAl with
    regs := head.regs.filter (·.1 != .r9) ++ [(.r14, .var 46), (.rbx, .var 32)] }

/-- The block current, its call `panic_bounds_check`'s returning to 2255. -/
def bk : Cut2 := { mk8 455 [(.rax, .var 23), (.rbx, .var 32)] [vg .mm4 100] copyW eqR eqAl with ret := 2255 }

end

end ProverAsm.Bus.X64.Products.VMessage
