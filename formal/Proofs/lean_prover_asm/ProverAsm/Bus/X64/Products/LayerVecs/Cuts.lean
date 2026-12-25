module

public import Elf.X64.Sym.Cfg.Got
public import Bridge.ProverX64V3Clmul.Code.Field.Gf264x3F192Vec3

/-!
# `drop_glue::<[Vec<Vec<F192>>; 3]>`'s cuts

The glue (`ProverX64V3Clmul.Field.Gf264x3F192Vec3.code`) takes at RDI three `Vec<Vec<F192>>`
headers of 24 bytes each (capacity, pointer, length). For each tree `t` it loads the outer pointer
(R14) and length (R15), frees each inner `Vec`'s buffer that has a capacity (`callq *%r13`, R13 `free`
from its GOT slot), then the outer buffer when it has a capacity. The last outer buffer is freed by
a tail call (`jmpq *free@GOTPCREL(%rip)`).

The frame (region 0) is the five pushes and the callee's return slot, 48 bytes below the return
address. Region 1 has base RDI: tree 0's header (24 bytes) up to tree 0's last cut, then empty, its
base only RBX's. Region 2 is `free`'s GOT slot. From tree 1 on, region 3 is the tree's header (base
ghost 20), which the glue reads through RBX (`aliases`). At the end of a tree (`cO`) the next tree's
header is a region already (base ghost 23), so that the free of the outer buffer keeps it.

- `cH t` (`19 + 24 t`): the inner loop's head, the inner header (16 bytes, base ghost 19) at R12 − 8,
  R15 the headers left (ghost 21), R14 the outer pointer (ghost 22); `free` returns to `cC t`;
- `cC t` (`24 + 24 t`): after `free` of an inner buffer;
- `cO t` (`25 + 24 t`): the outer buffer's test; `free` returns to `cT (t + 1)`;
- `cT t` (`30`, `54`): tree `t`'s start, for `t = 1, 2` (tree 0's is the entry).
-/

namespace ProverAsm.Bus.X64.Products.LayerVecs

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

set_option Elab.async false

@[expose] public section

/-- The entry: the frame, tree 0's header (RDI, 24 bytes, read-only), `free`'s GOT slot. -/
def cE : Cut2 := Cut2.entry 48 [(5, 24)] (gotLabs ["free"]) (gotWords 1 ["free"]) 0 [1, 2]

/-- The pushed callee-saved registers and the return address. -/
def pushW : List Write :=
  [⟨0, 48, 8, .var 16⟩, ⟨0, 40, 8, .var 15⟩, ⟨0, 32, 8, .var 14⟩, ⟨0, 24, 8, .var 13⟩,
    ⟨0, 16, 8, .var 12⟩, ⟨0, 8, 8, .var 1⟩]

/-- The words every cut but the entry knows: the pushes and `free`'s slot (region 2). -/
def wordsW : List Write := pushW ++ [⟨2, 0, 8, .label "free"⟩]

/-- Region 1: tree 0's header for tree 0, then empty. -/
def r1 (t : Nat) : Nat × Nat := if t = 0 then (5, 24) else (5, 0)

/-- The regions every cut of tree `t` has: the frame, region 1, `free`'s slot, and from tree 1 on
the tree's header. -/
def baseRs (t : Nat) : List (Nat × Nat) :=
  [(17, 56), r1 t, (18, 8)] ++ if t = 0 then [] else [(20, 24)]

/-- The header's words read through RBX, from tree 1 on: region 3. -/
def hdrAl (t : Nat) : List (Sym × Nat × Int) :=
  if t = 0 then [] else
    [(.ptr 1 (24 * t), 3, 0), (.ptr 1 (24 * t + 8), 3, 8), (.ptr 1 (24 * t + 16), 3, 16)]

/-- The header's region: 1 for tree 0, else 3. -/
def hr (t : Nat) : Nat := if t = 0 then 1 else 3

/-- The inner header's region. -/
def ir (t : Nat) : Nat := if t = 0 then 3 else 4

/-- The read-only regions: all but the frame. -/
def roOf (n : Nat) : List Nat := (List.range n).drop 1

/-- The loop's registers. -/
def regsH (t : Nat) : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0), (.r14, .var 22), (.r15, .var 21), (.r12, .ptr (ir t) 8),
    (.r13, .label "free"), (.rbp, .var 7)]

/-- The inner loop's head; `free` returns to `cC t`. -/
def cH (t : Nat) : Cut2 where
  i := 19 + 24 * t
  rs := baseRs t ++ [(19, 16)]
  regs := regsH t
  words := wordsW
  dirty := [(0, 0, 48)]
  labels := [(gotLabel "free", 2)]
  ro := roOf (ir t + 1)
  aliases := hdrAl t
  ret := 24 + 24 * t

/-- After `free` of an inner buffer. -/
def cC (t : Nat) : Cut2 where
  i := 24 + 24 * t
  rs := baseRs t ++ [(19, 16)]
  regs := regsH t
  words := wordsW
  dirty := [(0, 0, 48)]
  labels := [(gotLabel "free", 2)]
  ro := roOf (ir t + 1)
  aliases := hdrAl t

/-- The outer buffer's test, the next tree's header (base ghost 23) a region; `free` returns to
`cT (t + 1)`. -/
def cO (t : Nat) : Cut2 where
  i := 25 + 24 * t
  rs := baseRs t ++ if t < 2 then [(23, 24)] else []
  regs := [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0), (.r14, .var 22), (.rbp, .var 7)]
  words := wordsW
  dirty := [(0, 0, 48)]
  labels := [(gotLabel "free", 2)]
  ro := roOf ((baseRs t).length + if t < 2 then 1 else 0)
  aliases := hdrAl t
  ret := if t < 2 then 30 + 24 * t else 0

/-- Tree `t`'s start, `t = 1, 2`. -/
def cT (t : Nat) : Cut2 where
  i := 6 + 24 * t
  rs := baseRs t
  regs := [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0), (.rbp, .var 7)]
  words := wordsW
  dirty := [(0, 0, 48)]
  labels := [(gotLabel "free", 2)]
  ro := roOf 4
  aliases := hdrAl t

/-! ## The edges' ghosts -/

/-- From a tree's start to its first inner header (the tree's header region `r`): the inner header's
base, R12 less 8; the headers left; the outer pointer. -/
def σS (r : Nat) : List (Nat × Sym) :=
  [(19, .bin .sub .W64 (.bin .add .W64 (.load r 8 8) (.lit 8)) (.lit 8)), (21, .load r 16 8), (22, .load r 8 8)]

/-- The next tree's header, from tree `t`'s outer test on. -/
def σNext (t : Nat) : List (Nat × Sym) := if t < 2 then [(23, .ptr 1 ((24 * (t + 1) : Nat) : Int))] else []

/-- From a tree's start to its outer test (no inner header). -/
def σSO (t : Nat) : List (Nat × Sym) := (22, .load (hr t) 8 8) :: σNext t

/-- From the inner loop to the outer test. -/
def σO (t : Nat) : List (Nat × Sym) := σNext t

/-- The next inner header: R12 less 8, one header fewer left. -/
def σN (t : Nat) : List (Nat × Sym) :=
  [(19, .bin .sub .W64 (.ptr (ir t) 32) (.lit 8)), (21, .bin .sub .W64 (.var 21) (.lit 1))]

/-- From tree `t`'s outer test to tree `t + 1`'s start: its header. -/
def σT : List (Nat × Sym) := [(20, .var 23)]

/-- The cuts' directives. -/
def cuts : List Nat := [19, 24, 25, 30, 43, 48, 49, 54, 67, 72, 73]

end

end ProverAsm.Bus.X64.Products.LayerVecs
