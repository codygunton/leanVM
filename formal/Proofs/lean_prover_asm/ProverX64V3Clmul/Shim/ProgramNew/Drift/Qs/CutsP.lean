module

public import ProverX64V3Clmul.Shim.ProgramNew.Drift.Qs.Cuts

/-!
# `quicksort<(K, Vec<u16>)>`'s cuts: the partitions and the recursion

The loop from directive `24` (`lp`), above `32` entries: `cur`, `n` entries of the slice (its address ghost
20, `n` ghost 21), the limit (22), the ancestor pivot's address (23), none `0`.

- The limit `0`: eager `drift::sort` (`dr` 298, `dc` 306 after it).
- The pivot: the median of three entries (`md` 37) below `64` entries, else `median3_rec`'s (`m3` 57
  after it); `pk` 59, its address (27) and index (28); against an ancestor pivot (`an` 69), whose equal
  goes to the equal partition.
- The first partition (`p0` 73): the scan to the pivot, then to the end (`ps1` 83), one entry at a time
  (`pi1` 90 its comparison, `s1` 98 its store); a segment's end (`j1` 104); the pivot itself goes right
  (`pv1` 107). A smaller entry goes to the scratch's start, another below its end.
- Its copies: `memcpy` of the left part (`cl1` 124 after it), the right part reversed (`rc1` 147 two
  entries a turn, `ro1` 162 an odd one); `cur` partitioned (`rd1` 171). With no left part, the equal
  partition; else the recursion on the right part (`rq` 186 after it), and the left one is the next `cur`.
- The equal partition (`e0` 191): the same (`ps2` 201, `pi2` 208, `s2` 216, `j2` 222, `pv2` 225, `cl2` 243,
  `rc2` 265, `ro2` 281, `rd2` 288), the pivot and its equals left; the right part is the next `cur`,
  without an ancestor.

The store's address is one of two by the comparison, whose carry the code adds to the left count after
the store: the cut at the store takes the address as a ghost (37, its region), the carry from the machine.
Ghosts: the scan's end's index (29), its entry (30), the scratch's end less the entries read (31), the left
count (32), `32 n` (34); the entries copied back (40), their even count (41), the two entries' slots.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Drift.Qs.Part

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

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

/-- `dc` (306): after it. -/
def dc : Cut2 := qcut 306 []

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
  [(.var 30, 2, 0), (add64 (.var 31) (shl5 (.var 32)), 3, 32)]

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
  [lp.i, dr.i, dc.i, md.i, m3.i, pk.i, an.i, p0.i, ps1.i, pi1.i, s1.i, j1.i, pv1.i, cl1.i, rc1.i, ro1.i, rd1.i, rq.i,
    e0.i, ps2.i, pi2.i, s2.i, j2.i, pv2.i, cl2.i, rc2.i, ro2.i, rd2.i, ss.i, x.i, 617, 630, 632]

/-! ## The edges' ghosts -/

/-- `-64`. -/
def m64 : Sym := .lit 18446744073709551552

/-- The entry above `32` entries, into the loop. -/
def σE : List (Nat × Sym) :=
  [(20, .var 5), (21, .var 4), (22, .un .trunc .W32 (.var 8)), (23, .var 9), (24, add64 (.var 5) (.lit 32))]

/-- The entry below, into the small sort. -/
def σEs : List (Nat × Sym) := [(20, .var 5), (21, .var 4)]

/-- `n / 8`. -/
def q8 : Sym := .bin .shr .W64 (.var 21) (.lit 3)

/-- `cur`'s entries `4 (n / 8)` and `7 (n / 8)`. -/
def cB : Sym := add64 (.var 20) (.bin .shl .W64 q8 (.lit 7))
def cC : Sym := add64 (.var 20) (.bin .mul .W64 q8 (.lit 224))

def σMd : List (Nat × Sym) := [(25, cB), (26, cC)]

/-- After `median3_rec`: the pivot at RAX. -/
def σM3 : List (Nat × Sym) := [(27, .reg .rax)]

/-- The pivot chosen: its index, the limit less one. -/
def σPk : List (Nat × Sym) :=
  [(28, .bin .shr .W64 (.bin .sub .W64 (.var 27) (.var 20)) (.lit 5)), (22, .bin .sub .W32 (.var 22) (.lit 1))]

/-- A scan's start. -/
def σS0 : List (Nat × Sym) :=
  [(34, shl5 (.var 21)), (30, .var 20), (31, add64 (.var 3) (shl5 (.var 21))), (32, .lit 0), (29, .var 28)]

/-- A segment's end's address. -/
def σSg : List (Nat × Sym) := [(33, add64 (.var 20) (shl5 (.var 29)))]

/-- An entry's store: the reversed part's end one entry lower, the base `b` and the slot. -/
def σSt (b : Sym) : List (Nat × Sym) :=
  [(31, add64 m32 (.var 31)), (35, b), (36, shl5 (.var 32)), (37, add64 b (shl5 (.var 32)))]

/-- The bases: the scratch when the entry goes left. -/
def bas1 : Sym := .ite (.cmp .ult .W64 (.load 2 24 8) (.load 3 24 8)) (.var 3) (add64 m32 (.var 31))
def bas2 : Sym := .ite (.not (.cmp .ult .W64 (.load 3 24 8) (.load 2 24 8))) (.var 3) (add64 m32 (.var 31))

/-- The carry. -/
def cfS : Sym := .ite .flagCF (.lit 1) (.lit 0)

/-- After a store: the next entry, the left count. -/
def σN1 : List (Nat × Sym) := [(30, add64 (.lit 32) (.var 30)), (32, add64 (.var 32) cfS)]
def σN2 : List (Nat × Sym) :=
  [(30, add64 (.lit 32) (.var 30)), (32, .bin .sub .W64 (.bin .sub .W64 (.var 32) (.lit 18446744073709551615)) cfS)]

/-- The pivot's slot: below the reversed part, or after the left one. -/
def σPv1 : List (Nat × Sym) := [(37, add64 (add64 (.var 31) (shl5 (.var 32))) m32)]
def σPv2 : List (Nat × Sym) := [(37, add64 (.var 3) (shl5 (.var 32)))]

/-- After the pivot's turn: the scan to `n`. -/
def σPn1 : List (Nat × Sym) := [(30, add64 (.lit 32) (.var 30)), (31, add64 m32 (.var 31)), (29, .var 21)]
def σPn2 : List (Nat × Sym) := σPn1 ++ [(32, add64 (.var 32) (.lit 1))]

/-- `memcpy` of the left part: its bytes. -/
def σCl : List (Nat × Sym) := [(38, shl5 (.var 32))]

/-- The right count. -/
def cntR : Sym := .bin .sub .W64 (.var 21) (.var 32)

/-- The scratch's last entry. -/
def lastS : Sym := add64 (add64 (.var 3) m32) (.var 34)

/-- The copies' starts: two entries a turn, or the one entry. -/
def σRc1 : List (Nat × Sym) :=
  [(44, add64 (.var 3) (.var 34)), (45, cntR), (40, .lit 0), (41, .bin .and .W64 cntR (.lit 18446744073709551614)),
    (42, add64 (.var 24) (.var 38)), (43, lastS), (46, add64 m32 lastS), (47, add64 m32 (add64 (.var 24) (.var 38)))]
def σRo1 : List (Nat × Sym) :=
  [(44, add64 (.var 3) (.var 34)), (45, cntR), (40, .lit 0), (46, lastS), (47, add64 (.var 20) (.var 38))]
def σRd1 : List (Nat × Sym) := [(45, cntR)]

/-- The next two entries, and the odd one. -/
def σRcN : List (Nat × Sym) :=
  [(40, add64 (.lit 2) (.var 40)), (42, add64 (.lit 64) (.var 42)), (43, add64 m64 (.var 43)),
    (46, add64 m64 (.var 46)), (47, add64 (.lit 64) (.var 47))]
def σRcO : List (Nat × Sym) :=
  [(40, add64 (.lit 2) (.var 40)), (46, add64 m64 (.var 43)), (47, add64 (.lit 64) (.var 47))]

/-- The limit, read back from the frame. -/
def limS : Sym := .un (.bytes 0 4) .W64 (.var 22)

/-- The recursive call, and the left part after it. -/
def σRq : List (Nat × Sym) := [(22, limS)]
def σRqN : List (Nat × Sym) := [(21, .var 32)]

/-- The right part's start in the equal partition. -/
def rgtS : Sym := add64 (.var 38) (.var 20)

/-- The equal partition's copies' starts. -/
def σRc2 : List (Nat × Sym) :=
  [(44, add64 (.var 3) (.var 34)), (45, cntR), (48, rgtS), (40, .lit 0),
    (41, .bin .and .W64 cntR (.lit 18446744073709551614)), (42, add64 (.lit 32) rgtS), (43, lastS),
    (46, add64 m32 lastS), (47, rgtS)]
def σRo2 : List (Nat × Sym) :=
  [(44, add64 (.var 3) (.var 34)), (45, cntR), (48, rgtS), (40, .lit 0), (46, lastS), (47, rgtS)]

/-- The right part, the loop's next: no ancestor. -/
def σRdN : List (Nat × Sym) :=
  [(20, .var 48), (21, .var 45), (22, limS), (23, .lit 0), (24, add64 (.var 48) (.lit 32))]
def σRdS : List (Nat × Sym) := [(20, .var 48), (21, .var 45)]

/-! ## What the leaves write -/

/-- The frame. -/
def limF : List (Nat × Nat × Nat) := [(0, 0, F)]

/-- The frame and the slot (region 3, 32 bytes). -/
def lim3 : List (Nat × Nat × Nat) := [(0, 0, F), (3, 0, 32)]

/-- The frame and the two slots (region 4, 64 bytes). -/
def lim4 : List (Nat × Nat × Nat) := [(0, 0, F), (4, 0, 64)]

/-- An entry's 32 bytes at byte `off` of region `r`, from region `r'`. -/
def EntFrom (r off r' : Nat) (Sy : SState) : Bool :=
  [0, 8, 16, 24].all fun o => (List.range 8).all fun t => findWrite r (off + o + t) Sy.mem == some (.load r' o 8, t)

end

end ProverX64V3Clmul.Shim.ProgramNew.Drift.Qs.Part
