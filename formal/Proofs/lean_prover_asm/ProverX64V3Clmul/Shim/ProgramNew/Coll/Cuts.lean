module

public import ProverX64V3Clmul.Shim.ProgramNew.Iface

/-!
# `Program::new`'s collect, sort and push (`.LBB188_227` to `.LBB188_321`): the cuts

From `coll` (a block's map built) the code allocates the `Vec<(K, Vec<u16>)>` of the map's length
(`__rust_alloc`), moves the entries out through an inline `IntoIter::dying_next`, freeing each node
it leaves, then the front's path; sorts the `Vec` by its entries' lengths (an inline insertion sort
below 21 entries, `driftsort_main` from 21) and pushes it onto `bytecode.blocks`, to the next
`chunk` or to `fin`.

The cuts (the frame's slots as `Cuts.lean`'s; regions from `11`):

- `pa` (the call of `__rust_alloc`), `al` (after it): the `Vec`'s buffer (ghost `73`);
- `hd0`, `hd` (`.LBB188_233`, the loop's head): the first entry (the lazy root, RBX the root,
  `24(%rsp)` the height), or the next (R14 the front's leaf, region `11`, `24(%rsp)` its edge);
- `st` (`.LBB188_259`): the entry's node (RBX, region `12`, its index R15 below `11`), the front's
  leaf (R14, region `11`), the `Vec`'s slot (region `13`, at R13 + 32 R12).

Ghosts: `73` the `Vec`'s buffer, `74` its length so far (R12), `75` the front's leaf, `76`
`24(%rsp)` (the height, then the front's edge), `77` the map's length, `78` the entries left
(`32(%rsp)`), `79` R15, `80` RBX, `81` RBP, `82`, `83` scratch, `84` the entry's node, `85` the
`Vec`'s slot.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Coll

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Isa.ProgramNew

set_option Elab.async false

@[expose] public section

/-- The words of the whole phase: the blocks' loop's (the height at `24(%rsp)`) and the block's end
(`144(%rsp)`). -/
def cw : List Write := chunkW ++ [slotW 144 (.var 72)]

/-- `cw` without `24(%rsp)`, which the loop reuses for the front's edge. -/
def cwx : List Write := chunkW.erase (slotW 24 (.var 70)) ++ [slotW 144 (.var 72)]

/-- The words the loop adds before the first leaf: the words left (`48(%rsp)`), the map's length
(`16(%rsp)`, the `Vec`'s capacity at `312(%rsp)`), the `Vec`'s buffer (`320(%rsp)`). -/
def loopW0 : List Write :=
  [slotW 48 (.var 67), slotW 16 (.var 77), slotW 312 (.var 77), slotW 320 (.var 73)]

/-- The words the loop adds from the first leaf on: `loopW0` and the front's tag (`64(%rsp)`). -/
def loopW : List Write := loopW0 ++ [slotW 64 (.lit 1)]

/-- The words of the end, which an empty map reaches without the loop: the words left, the `Vec`'s
capacity (ghost `106`, the map's length) and buffer. -/
def endW : List Write := [slotW 48 (.var 67), slotW 312 (.var 106), slotW 320 (.var 73)]

/-- **The call of `__rust_alloc`** (`32 len` bytes, align 8), returning to `al`; `handle_error`
(an allocation failure) returns past its call. -/
def pa : Cut2 :=
  mk (label_227Offset + 21) [(.rdi, .var 82), (.rsi, .lit 8), (.rbx, .var 69), (.rbp, .var 77),
    (.r14, .var 82), (.r15, .var 79)]
    (cw ++ [slotW 32 (.var 71), slotW 48 (.var 67)]) (ret := label_227Offset + 22)

/-- **After `__rust_alloc`**: RAX its result (ghost `73`). -/
def al : Cut2 :=
  mk (label_227Offset + 22) [(.rax, .var 73), (.rbx, .var 69), (.rbp, .var 77), (.r14, .var 82),
    (.r15, .var 79)]
    (cw ++ [slotW 32 (.var 71), slotW 48 (.var 67)]) (ret := label_322Offset + 10)

/-- **The loop's head, the first entry**: the lazy root (RBX, ghost `69`), its height at
`24(%rsp)`. -/
def hd0 : Cut2 :=
  mk label_233Offset [(.rax, .var 78), (.r15, .var 79), (.r14, .lit 0), (.rbx, .var 69),
    (.r12, .lit 0), (.r13, .var 73)]
    (cw ++ loopW0 ++ [slotW 32 (.var 78)])

/-- **The loop's head, a later entry**: R14 the front's leaf (region `11`), its edge at
`24(%rsp)`. -/
def hd : Cut2 :=
  mk label_233Offset [(.rax, .var 78), (.r15, .var 79), (.r14, .ptr 11 0), (.rbx, .lit 0),
    (.rbp, .lit 0), (.r12, .var 74), (.r13, .var 73)]
    (cwx ++ loopW ++ [slotW 32 (.var 78), slotW 24 (.var 76)]) (extra := [(75, 368)]) (ro := [11])
    (born := [11])

/-- The `Vec`'s slot at R13 + 32 R12. -/
def slotS : Sym := .bin .add .W64 (.var 73) (.bin .shl .W64 (.var 74) (.lit 5))

/-- The entry's index times three (`leaq (%r15,%r15,2)`), the value's word index. -/
def idx3S : Sym := .bin .add .W64 (.var 79) (.bin .mul .W64 (.var 79) (.lit 2))

/-- **The entry**: RBX its node (region `12`), R15 its index (below `11`), RAX the front's new
edge, R14 the front's leaf (region `11`). -/
def st : Cut2 :=
  mk label_259Offset [(.rax, .var 76), (.r14, .ptr 11 0), (.rbx, .ptr 12 0), (.r15, .var 79),
    (.r12, .var 74), (.r13, .var 73)]
    (cwx ++ loopW ++ [slotW 32 (.var 78)]) (extra := [(75, 368), (84, 368)]) (ro := [11, 12])
    (born := [11, 12]) (bounds := [(.var 79, 11), (idx3S, 31)])

/-- **The entry's value**: RCX its `Vec<u16>` (region `13`, 24 bytes), RAX its capacity (ghost
`86`); the `Vec`'s slot (region `14`) at R13 + 32 R12. -/
def st2 : Cut2 :=
  mk (label_259Offset + 11) [(.rax, .var 86), (.rcx, .ptr 13 0), (.r14, .ptr 11 0), (.rbx, .ptr 12 0),
    (.r15, .var 79), (.r12, .var 74), (.r13, .var 73)]
    (cwx ++ loopW ++ [slotW 32 (.var 78), slotW 24 (.var 76)])
    (extra := [(75, 368), (84, 368), (87, 24), (85, 32)]) (ro := [11, 12, 13])
    (born := [11, 12, 13, 14]) (aliases := [(slotS, 14, 0)])
    (bounds := [(.var 79, 11), alignFactAt 0 (slot 256) 16])
    (dirty := [(14, 0, 32)])

/-! ## The first entry's descent from the root -/

/-- The words of the first entry's descent: `24(%rsp)` the height. -/
def dW : List Write := cw ++ loopW0 ++ [slotW 32 (.var 78)]

/-- **The root's descent, a step at a time** (`.LBB188_240`): RBX the node (region `11`), RCX the
steps done, RAX the steps by one. -/
def rd : Cut2 :=
  mk label_240Offset [(.rbx, .ptr 11 0), (.rcx, .var 83), (.rax, .var 82), (.r14, .lit 0),
    (.r15, .var 79), (.r12, .lit 0), (.r13, .var 73)] dW (extra := [(75, 376)]) (ro := [11])
    (born := [11])

/-- **The root's descent by eight**, at its `j`th load: the node (region `11`) in RBX (`j = 0`) or
RCX, RAX the steps left. -/
def rx (j : Nat) : Cut2 :=
  mk (label_244Offset + 1 + j) [(if j = 0 then .rbx else .rcx, .ptr 11 0), (.rax, .var 82),
    (.r14, .lit 0), (.r15, .var 79), (.r12, .lit 0), (.r13, .var 73)] dW (extra := [(75, 376)])
    (ro := [11]) (born := [11])

/-- **The first leaf** (`.LBB188_245`): RBX (region `11`). -/
def rt : Cut2 :=
  mk label_245Offset [(.rbx, .ptr 11 0), (.r14, .lit 0), (.r15, .var 79), (.r12, .lit 0),
    (.r13, .var 73)] dW (extra := [(75, 368)]) (ro := [11]) (born := [11])

/-! ## The climb -/

/-- The words past the first leaf. -/
def kW : List Write := cwx ++ loopW ++ [slotW 32 (.var 78)]

/-- **The climb** (`.LBB188_246`): R14 the node (region `11`), RBP the nodes climbed. -/
def cl : Cut2 :=
  mk label_246Offset [(.r14, .ptr 11 0), (.rbp, .var 81), (.r12, .var 74), (.r13, .var 73)] kW
    (extra := [(75, 368)]) (ro := [11]) (born := [11])

/-- **The climb's `free`** of the node (RDI, ghost `89`), returning to `ca`: RBX the parent (region
`11`, an internal node), R15 the edge's index. -/
def cc : Cut2 :=
  mk (label_246Offset + 8) [(.rdi, .var 89), (.rbx, .ptr 11 0), (.r15, .var 79), (.rbp, .var 81),
    (.r12, .var 74), (.r13, .var 73)] kW (extra := [(88, 464)]) (ro := [11]) (born := [11])
    (ret := label_246Offset + 9)

/-- **After the climb's `free`**: RBX the parent (region `11`), R15 the edge's index. -/
def ca : Cut2 :=
  mk (label_246Offset + 9) [(.rbx, .ptr 11 0), (.r15, .var 79), (.rbp, .var 81), (.r12, .var 74),
    (.r13, .var 73)] kW (extra := [(88, 464)]) (ro := [11]) (born := [11])

/-! ## The descent to the next leaf edge -/

/-- **The descent, a step at a time** (`.LBB188_251`): RAX the edge (region `11`, 8 bytes), RBX the
entry's node (region `12`), R15 its index, RCX the steps by one, RDX the steps done, RBP the
height. -/
def nr : Cut2 :=
  mk label_251Offset [(.rax, .ptr 11 0), (.rbx, .ptr 12 0), (.r15, .var 79), (.rcx, .var 82),
    (.rdx, .var 83), (.rbp, .var 81), (.r12, .var 74), (.r13, .var 73)] kW
    (extra := [(75, 8), (84, 464)]) (ro := [11, 12]) (born := [11, 12]) (bounds := [(.var 79, 11)])

/-- **The descent by eight**, at its `j`th load: RAX the edge (`j = 0`, 8 bytes) or the node (region
`11`), RCX the steps left. -/
def nx (j : Nat) : Cut2 :=
  mk (label_257Offset + 1 + j) [(.rax, .ptr 11 0), (.rbx, .ptr 12 0), (.r15, .var 79),
    (.rcx, .var 82), (.rbp, .var 81), (.r12, .var 74), (.r13, .var 73)] kW
    (extra := [(75, if j = 0 then 8 else 376), (84, 464)]) (ro := [11, 12]) (born := [11, 12])
    (bounds := [(.var 79, 11)])

/-! ## The end: the front's path freed -/

/-- The words at the end: the words left in R13 again. -/
def zW : List Write := cwx ++ endW

/-- **The path's node** (`.LBB188_303`): R14 (region `11`), RBP the `Vec`'s length. -/
def z : Cut2 :=
  mk label_303Offset [(.r14, .ptr 11 0), (.rbp, .var 77), (.r13, .var 67)] zW
    (extra := [(75, 368)]) (ro := [11]) (born := [11])

/-- **The `free` of a path's node** (RDI) below the root, through R15, returning to `za`: RBX its
parent (region `11`). -/
def zl : Cut2 :=
  mk (label_305Offset + 4) [(.rdi, .var 89), (.rbx, .ptr 11 0), (.r15, .label "free"),
    (.rbp, .var 77), (.r13, .var 67)] zW (extra := [(88, 368)]) (ro := [11]) (born := [11])
    (ret := label_305Offset + 5)

/-- **After it**: RBX the parent (region `11`). -/
def za : Cut2 :=
  mk (label_305Offset + 5) [(.rbx, .ptr 11 0), (.r15, .label "free"), (.rbp, .var 77),
    (.r13, .var 67)] zW (extra := [(88, 368)]) (ro := [11]) (born := [11])

/-- **The root's `free`** (RDI), through R15, returning to `zf0`. -/
def zc : Cut2 :=
  mk (label_307Offset + 3) [(.rdi, .var 89), (.r15, .label "free"), (.rbp, .var 77),
    (.r13, .var 67)] zW (ret := label_308Offset)

/-- **The map freed** (`.LBB188_308`): RBP the `Vec`'s length. -/
def zf0 : Cut2 := mk label_308Offset [(.rbp, .var 77), (.r13, .var 67)] zW

/-- `zf0`, the `Vec`'s capacity ghost `77` (`zf0`'s `106` equals it). -/
def zf : Cut2 :=
  mk label_308Offset [(.rbp, .var 77), (.r13, .var 67)]
    (cwx ++ [slotW 48 (.var 67), slotW 312 (.var 77), slotW 320 (.var 73)])

/-- **The empty map's descent, a step at a time** (`.LBB188_266`): RBX the node (region `11`). -/
def zd : Cut2 :=
  mk label_266Offset [(.rbx, .ptr 11 0), (.rcx, .var 83), (.rax, .var 82), (.rbp, .var 77),
    (.r13, .var 67)]
    (cw ++ endW) (extra := [(75, 376)]) (ro := [11]) (born := [11])

/-- **The empty map's descent by eight**, at its `j`th load: the node (region `11`) in R14 (`j = 0`)
or RCX. -/
def zx (j : Nat) : Cut2 :=
  mk (label_302Offset + 1 + j) [(if j = 0 then .r14 else .rcx, .ptr 11 0), (.rax, .var 82),
    (.rbp, .var 77), (.r13, .var 67)] (cw ++ endW) (extra := [(75, 376)]) (ro := [11]) (born := [11])

/-- The jump hints of the walks (`jumpTable code` from `.LBB188_227` to `.LBB188_322`, and
`.LBB188_349`'s jump to `.LBB188_323` (a failed allocation's `handle_error`), a literal: the walks
check each target). -/
def jt : List (Nat × Nat) :=
  [(1587, 2042), (1590, 1600), (1598, 1603), (1599, 2198), (1620, 1774), (1632, 2183),
    (1634, 1643), (1638, 1687), (1642, 1699), (1646, 1676), (1649, 1660), (1655, 1651),
    (1659, 1662), (1664, 1676), (1675, 1665), (1685, 1639), (1690, 2135), (1698, 1687),
    (1701, 1718), (1706, 1722), (1714, 1709), (1717, 1724), (1721, 1742), (1726, 1740),
    (1739, 1728), (1750, 1793), (1768, 1627), (1772, 1941), (1773, 1963), (1777, 1963),
    (1780, 1911), (1782, 1922), (1788, 1784), (1792, 1925), (1796, 1893), (1799, 1805),
    (1804, 1893), (1810, 2188), (1814, 1819), (1818, 1858), (1826, 2153), (1837, 1823),
    (1839, 1855), (1843, 1861), (1852, 1847), (1854, 1862), (1860, 1879), (1864, 1877),
    (1876, 1865), (1886, 1800), (1892, 1800), (1896, 1965), (1899, 1914), (1909, 1901),
    (1910, 1917), (1913, 1941), (1921, 1965), (1928, 1941), (1940, 1930), (1944, 1956),
    (1954, 1946), (1955, 1959), (1971, 1988), (1986, 846), (1987, 2056), (1992, 2037),
    (1999, 2015), (2014, 1972), (2019, 2010), (2030, 2000), (2033, 2025), (2036, 2003),
    (2041, 1972), (2052, 102), (2055, 416), (2202, 2046)]

/-- The directives the walks stop at: the cuts, the boundary cuts `chunk` and `fin`, and the
entries of the panics no run reaches (`.LBB188_322`, `_333`, `_336`, `_346`, `_347`, and the
`Vec`'s capacity `-1`, `_268`). -/
def cuts : List Nat :=
  [label_227Offset + 21, label_227Offset + 22, label_233Offset, label_240Offset] ++
    (List.range 8).map (label_244Offset + 1 + ·) ++
    [label_245Offset, label_246Offset, label_246Offset + 8, label_246Offset + 9, label_251Offset] ++
    (List.range 8).map (label_257Offset + 1 + ·) ++
    [label_259Offset, label_259Offset + 11, label_266Offset] ++ (List.range 8).map (label_302Offset + 1 + ·) ++
    [label_303Offset, label_305Offset + 4, label_305Offset + 5, label_307Offset + 3, label_308Offset,
      label_309Offset, label_310Offset, label_310Offset + 8, label_314Offset, label_316Offset, label_318Offset,
      label_318Offset + 6,
      label_137Offset, label_325Offset, label_322Offset, label_333Offset, label_336Offset,
      label_346Offset, label_347Offset, label_268Offset]

end

end ProverX64V3Clmul.Shim.ProgramNew.Coll
