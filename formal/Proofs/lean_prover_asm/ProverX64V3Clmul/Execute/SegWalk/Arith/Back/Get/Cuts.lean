module

public import ProverAsm.Witness.X64.Lanes.Tpl
public import Elf.X64.Sym.Cfg.Got

/-!
# `MUL`'s `get(k)` and `get(c)` (x86-64): the cuts

`get(k)` reads the cell `k` (EBX, `a` if `a` is written, else `b`) by an inlined `observe`, then
tests its word for zero; `get(c)` reads `c` (ESI, `48(%rsp)`). Each `observe` reaches its cell by
the own ranges' tests and the page, or by `Segment::over`, then decides on the cell's state: kept,
given up on (`movb $1, 264(sa)`), or an `Event::Unwritten` pushed (`grow_one` if full). The walks
run from the cuts below, each a template (`Tpl`) of the machine there, regions:

| cut | directive | regions | registers |
|---|---|---|---|
| `tK` | 7713, `.LBB520_1265`; 7737, `_1271` | frame, segment (ro) | R10 the segment |
| `tKo` | 7725 (own, the page's slot) | frame, segment, slot, cell (ro) | R10, RAX the page |
| `tKs` | 7755 (`_1273`, own, the page's slot) | frame, segment, slot (ro) | R10, RCX the page |
| `tN` | 7749, 8583 (after `over`), 7808 (`_1287`) | none | |
| `tV` | 7760 (`_1275`), 8593 (`_1296`) | frame, segment, cell (ro) | RAX the cell |
| `tE`, `tEc` | 7785 (`_1282`); 8618 (`_1303`) | frame, segment | `tEc`: RAX the segment |
| `tG r` | 7793 (`_1284`), 8625 (`_1305`) | frame, segment, the event's element | `r` the length |
| `tB` | 8545 (`_1269`) | segment | RDI the segment |
| `tC` | 8551 (`_1288`), 8573 (`_1292`) | frame, segment (ro) | RDI the segment |
| `tCo` | 8562 (own, the page's slot) | frame, segment, slot, cell (ro) | RDI, RAX the page |
| `tCs` | 8589 (`_1294`) | frame, segment, slot (ro) | RDI, RCX the page |

Region 0 is the frame from `R - 8` (2808 bytes), region 1 the segment (272). The quotient's entry
is 8641 (`_1432`), the zero's error path 10497 (`_1270`), the bounds panic 9665.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Get

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Witness.X64.Lanes (Tpl)

@[expose] public section

/-- The frame's word at `R` (region 0's `8`): the segment. -/
def segW0 : List Write := [⟨0, 8, 8, .ptr 1 0⟩]

/-- A cell's page, `x >> 16` of its `u32`. -/
def pageOf (x : Sym) : Sym := .bin .shr .W32 (.un .trunc .W32 x) (.lit 16)

/-- The page table's slot `i`, as the code forms its address. -/
def slotAt (i : Sym) : Sym := mkAdd64 (mkAdd64 (.load 1 72 8) (mkBin .mul .W64 i (.lit 8))) (.lit 0)

/-- A cell's offset in its page, `32 (x % 2^16)`, from the cell's low 16 bits `lo`. -/
def offOf (lo : Sym) : Sym := .bin .shl .W32 (.un (.zext .W16) .W32 lo) (.lit 5)

/-- `k`'s offset (EBX); `c`'s (`96(%rsp)`'s low 16 bits). -/
def offK : Sym := offOf (.un .trunc .W32 (.reg .rbx))
def offC : Sym := offOf (.load 0 104 2)

/-- The cell (region 3) from the page's pointer in the slot (region 2). -/
def cellAl (off : Sym) : List (Sym × Nat × Int) :=
  [(mkAdd64 (.load 2 0 8) off, 3, 0), (mkAdd64 (.load 2 0 8) (mkBin .mul .W64 off (.lit 1)), 3, 0)]

/-- The events' new element (region 2): the pointer (the segment's `8`) plus `32 len`. -/
def elemAl (len : Sym) : List (Sym × Nat × Int) :=
  [(mkAdd64 (.load 1 8 8) (.bin .shl .W64 len (.lit 5)), 2, 0),
   (mkAdd64 (.load 1 8 8) (mkBin .mul .W64 (.bin .shl .W64 len (.lit 5)) (.lit 1)), 2, 0)]

/-- The own byte of the second range (`own(2)`'s test): `setae` (past `b`) or `seta` (below `a`),
merged into `x`'s and `y`'s low bytes, or-ed. -/
abbrev own2B (x y e a b : Sym) : Sym :=
  .bin .merge .W8 (.bin .merge .W8 x (.ite (.not (.cmp .ult .W32 e b)) (.lit 1) (.lit 0)))
    (.bin .or .W8 (.bin .merge .W8 x (.ite (.not (.cmp .ult .W32 e b)) (.lit 1) (.lit 0)))
      (.bin .merge .W8 y (.ite (.and (.not (.cmp .ult .W32 a e)) (.not (.cmp .eq .W32 a e)))
        (.lit 1) (.lit 0))))

/-- `k`, `cmovel`'s choice: `a` (R12D) if DL is `2`, else `b` (EBP). -/
def kSel : Sym :=
  .ite (.cmp .eq .W8 (.reg .rdx) (.lit 2)) (.un .trunc .W32 (.reg .r12)) (.un .trunc .W32 (.reg .rbp))

/-- `k`'s own byte (R14) and `c`'s (RBX). -/
def own2K : Sym := own2B (.reg .r14) (.reg .rax) (.reg .rbx) (.load 1 232 4) (.load 1 236 4)
def own2C : Sym := own2B (.reg .rbx) (.reg .rax) (.reg .rsi) (.load 1 232 4) (.load 1 236 4)

/-- The event grow's label: `RawVec<Event>::grow_one`. -/
def eventGrowLabel : Label :=
  "_RNvMs4_NtCsgFX3jaOk65H_5alloc7raw_vecINtB5_6RawVecNtNtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu8segments5EventE8grow_oneBS_"

/-- `160(%rsp)` is 16-aligned (`vmovdqa`). -/
def al160 : Sym × Nat := alignFactAt 0 168 16

def tK : Tpl where
  sizes := [2808, 272]
  ro := [1]
  regs := [(.rsp, .ptr 0 8), (.r10, .ptr 1 0)]

def tKo : Tpl where
  sizes := [2808, 272, 8, 32]
  ro := [1, 2, 3]
  regs := [(.rsp, .ptr 0 8), (.r10, .ptr 1 0)]
  aliases := (slotAt (.reg .rax), 2, 0) :: cellAl offK

def tKs : Tpl where
  sizes := [2808, 272, 8]
  ro := [1, 2]
  regs := [(.rsp, .ptr 0 8), (.r10, .ptr 1 0)]
  aliases := [(slotAt (.reg .rcx), 2, 0)]

def tN : Tpl where
  sizes := []

def tV : Tpl where
  sizes := [2808, 272, 32]
  ro := [2]
  regs := [(.rsp, .ptr 0 8), (.rax, .ptr 2 0)]
  known := segW0
  bounds := [al160]

def tE : Tpl where
  sizes := [2808, 272]
  regs := [(.rsp, .ptr 0 8)]
  known := segW0

def tEc : Tpl where
  sizes := [2808, 272]
  regs := [(.rsp, .ptr 0 8), (.rax, .ptr 1 0)]
  known := segW0

def tG (len : Reg64) : Tpl where
  sizes := [2808, 272, 32]
  regs := [(.rsp, .ptr 0 8)]
  known := segW0
  aliases := elemAl (.reg len)

def tB : Tpl where
  sizes := [272]
  regs := [(.rdi, .ptr 0 0)]

def tC : Tpl where
  sizes := [2808, 272]
  ro := [1]
  regs := [(.rsp, .ptr 0 8), (.rdi, .ptr 1 0)]

def tCo : Tpl where
  sizes := [2808, 272, 8, 32]
  ro := [2, 3]
  regs := [(.rsp, .ptr 0 8), (.rdi, .ptr 1 0)]
  bounds := [al160]
  aliases := (slotAt (.reg .rax), 2, 0) :: cellAl offC

def tCs : Tpl where
  sizes := [2808, 272, 8]
  ro := [1, 2]
  regs := [(.rsp, .ptr 0 8), (.rdi, .ptr 1 0)]
  aliases := [(slotAt (.reg .rcx), 2, 0)]

/-- The jumps the walks meet (`jumpTable code`'s entries). -/
def jt : List (Nat × Nat) :=
  [(7718, 7737), (7720, 7737), (7724, 9665), (7735, 7808), (7736, 8545), (7744, 7750), (7749, 7760),
    (7754, 9665), (7768, 7782), (7770, 7803), (7772, 8541), (7775, 7785), (7778, 7785), (7781, 7805),
    (7784, 7803), (7789, 7793), (7802, 7805), (7812, 8551), (7813, 10497), (8550, 10497),
    (8555, 8573), (8557, 8573), (8561, 9665), (8571, 8638), (8572, 8640), (8580, 8584),
    (8583, 8593), (8588, 9665), (8600, 8614), (8602, 8640), (8604, 8636), (8608, 8618),
    (8611, 8618), (8613, 8640), (8617, 8640), (8621, 8625), (8635, 8640)]

end

end ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Get
