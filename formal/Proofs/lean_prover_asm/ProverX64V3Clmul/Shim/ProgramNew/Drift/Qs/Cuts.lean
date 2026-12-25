module

public import Elf.X64.Sym.Cfg.Got
public import Bridge.ProverX64V3Clmul.Code.Isa.FieldKClosure04

/-!
# `quicksort<(K, Vec<u16>)>`'s cuts: the frame, the entry, the small sort

`core::slice::sort::stable::quicksort::quicksort(v, scratch, limit, ancestor, is_less)` for
`Bytecode::new`'s `members.sort_by_key(|(_, at)| at.len())`, as the ingested code
`ProverX64V3Clmul.Isa.FieldKClosure04.code`. Directive numbers are the code's (`code[i]`), labels and
alignments counted. An entry is 32 bytes, compared by its word at `24` (`is_less`: `<` on it).

The frame (region 0) is the six pushes, 88 bytes of locals and a callee's return slot below the return
address: 144 bytes, 152 with it. A local at `x(%rsp)` is at the frame's offset `x + 8`. Region 1 is
`memcpy`'s GOT slot. The regions from 2 on are windows of the slice or the scratch, born.

The small sort (at most 32 entries) sorts the `n` entries at `cur` (ghosts 21, 20): it sorts each half
into the scratch, then merges the halves back from both ends. `h = n / 2` is ghost 22.

- `entry` (0); `ss` (309), the small sort; `x` (607), the return.
- `s8` (317), from 8 entries: the first half's first four entries (region 2); `n1` (351) after the
  comparisons of their order, the four entries in order, the middle two not compared yet (regions 2 to 5),
  with the second half's (region 6) and the scratch's first four (7); `n2` (398) the same for the second half
  (regions 3 to 6), the first half's third entry in YMM0 (ghosts 30 to 33) and its last (region 2).
- `s1` (421), below 8 entries: each half's first entry is copied.
- `ia` (453) inserts entry `i` (ghost 42) of the first half, `ih` (476) after the last; `ja` (501) the
  second half's, `bm` (524) after the last. `ib1`, `ib2` (464) and `jb1`, `jb2` (512) are the inner loops, the
  hole at byte ghost 46 of the half: at its entry 1, or from its entry 2 on.
- `bi` (557): the merge from both ends, ghost 66 the steps left; `bk` (571) after the front's entry; `bo` (581)
  after the last step; `bp` (593) before the middle entry of an odd length.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Drift.Qs

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-! ## Values -/

/-- `a + b`. -/
def add64 (a b : Sym) : Sym := .bin .add .W64 a b

/-- `a - b`. -/
def sub64 (a b : Sym) : Sym := .bin .sub .W64 a b

/-- `32 x`, as a shift. -/
def shl5 (x : Sym) : Sym := .bin .shl .W64 x (.lit 5)

/-- `32 x`, as a 32-bit shift. -/
def shl5w (x : Sym) : Sym := .bin .shl .W32 x (.lit 5)

/-- `x >> 1`. -/
def shr1 (x : Sym) : Sym := .bin .shr .W64 x (.lit 1)

/-- `-32`. -/
def m32 : Sym := .lit 18446744073709551584

/-! ## The frame -/

/-- The frame's size below the return address. -/
abbrev F : Nat := 144

/-- The GOT slot `quicksort` calls through. -/
def syms : List Label := ["memcpy"]

/-- The GOT slot's word. -/
def gotW : List Write := gotWords 0 syms

/-- The entry: the frame, `memcpy`'s GOT slot. -/
def entry : Cut2 := Cut2.entryGot F [] syms

/-- The GOT slot's label region. -/
def labels0 : List (Label × Nat) := [(gotLabel "memcpy", 1)]

/-- The pushed callee-saved registers and the return address. -/
def pushW : List Write :=
  [⟨0, 144, 8, .var 16⟩, ⟨0, 136, 8, .var 7⟩, ⟨0, 128, 8, .var 15⟩, ⟨0, 120, 8, .var 14⟩,
    ⟨0, 112, 8, .var 13⟩, ⟨0, 104, 8, .var 12⟩, ⟨0, 96, 8, .var 1⟩]

/-- The regions every cut has: the frame, the GOT slot. -/
def rs0 : List (Nat × Nat) := [(17, 152), (18, 8)]

/-- A cut after the pushes: the regions `rs0` and `rs`, the pushes' words, the GOT slot's and `w`; the
regions from `2` on born (windows of the slice or the scratch). -/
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

/-- Where a walk from a cut may write: the frame below the return address and the cut's born regions,
whole. -/
def writable (A : Cut2) : List (Nat × Nat × Nat) :=
  (0, 0, F) :: A.born.map fun r => (r, 0, Cfg.sizeAt A.toCut r)

/-! ## The small sort's cuts -/

/-- The slice's part, its length, half of it. -/
def curS : Sym := .var 20
def lenS : Sym := .var 21
def halfS : Sym := .var 22

/-- The byte offset of the second half. -/
def halfO : Sym := shl5 halfS

/-- The second half's start in the slice and in the scratch. -/
def curH : Sym := add64 curS halfO
def scrH : Sym := add64 (.var 3) halfO

/-- `cur`, spilled. -/
def curW : List Write := [⟨0, 16, 8, curS⟩]

/-- `ss` (309): the small sort of the `n` entries (R14, ghost 21) at `cur` (R13, ghost 20), the scratch in
RBX. -/
def ss : Cut2 := qcut 309 [(.rbx, .var 3), (.r13, curS), (.r14, lenS)]

/-- `x` (607): the return. -/
def x : Cut2 := qcut 607 []

/-- The small sort's registers: the scratch, `n`, `cur`, `h`. -/
def smallR : List (Reg64 × Sym) := [(.rbx, .var 3), (.r14, lenS), (.r13, curS), (.rbp, halfS)]

/-- `s1` (421): below 8 entries, each half's first entry in the slice (regions 2, 3) and the scratch
(regions 4, 5). -/
def s1 : Cut2 := qcut 421 smallR curW [(20, 32), (23, 32), (3, 32), (24, 32)]
  [(curS, 2, 0), (curH, 3, 0), (.var 3, 4, 0), (scrH, 5, 0)]

/-- `s8` (317): from 8 entries, the first four (region 2). -/
def s8 : Cut2 := qcut 317 smallR curW [(20, 128)] [(curS, 2, 0)]

/-- `n1` (351): the first four entries' least (region 2, RDX), greatest (5, RCX) and the two between
(3, R15 and 4, R8). -/
def n1 : Cut2 := qcut 351 (smallR ++ [(.rdx, .ptr 2 0), (.r15, .ptr 3 0), (.r8, .ptr 4 0), (.rcx, .ptr 5 0)])
  curW [(25, 32), (26, 32), (27, 32), (28, 32), (23, 128), (3, 128)] [(curH, 6, 0), (.var 3, 7, 0)]

/-- `n2` (398): the first four entries' greatest (region 2, RCX), the third in YMM0; the second half's
first four (regions 3 to 6), as `n1`. -/
def n2 : Cut2 :=
  { qcut 398 [(.rbx, .var 3), (.r14, lenS), (.rbp, halfS), (.rcx, .ptr 2 0), (.r9, .ptr 3 0), (.r13, .ptr 4 0),
      (.r8, .ptr 5 0), (.rsi, .ptr 6 0), (.rdx, halfO)]
      curW [(28, 32), (34, 32), (35, 32), (36, 32), (37, 32), (3, 128), (24, 128)] [(.var 3, 7, 0), (scrH, 8, 0)] with
    vregs := [(.mm0, [.var 30, .var 31, .var 32, .var 33])] }

/-- An insertion's outer loop at directive `i`: the entry (region 2) at `32 (ghost 42)` past ghost `sj`, the
scratch's entry before its place and its place (region 3), its place as far past ghost `dj`. -/
def insCut (i : Nat) (regs : List (Reg64 × Sym)) (sj dj : Nat) : Cut2 := qcut i regs curW [(45, 32), (47, 64)]
  [(add64 (.var sj) (shl5 (.var 42)), 2, 0), (add64 (.var dj) (shl5 (.var 42)), 3, 32)]

/-- Its inner loop, the hole at entry 1 (region 3: entries 0, 1). -/
def hol1Cut (i : Nat) (regs : List (Reg64 × Sym)) (dj : Nat) : Cut2 := qcut i regs curW [(45, 32), (dj, 64)]
  [(.var 45, 2, 0), (.var dj, 3, 0), (add64 (.var dj) (.var 46), 3, 32)]

/-- Its inner loop, the hole at entry `j` from 2 on (region 3: entries `j - 2` to `j`). -/
def hol2Cut (i : Nat) (regs : List (Reg64 × Sym)) (dj : Nat) : Cut2 := qcut i regs curW [(45, 32), (48, 96)]
  [(.var 45, 2, 0), (add64 (.var dj) (.var 46), 3, 64), (add64 (.var dj) (add64 (.var 46) m32), 3, 32)]

/-- The first half's insertion: the sorted entries of each half at first (RDX, 40), the second half's length
(RSI, 41), the entry `i` (RDI, 42), `32 i` (RCX, 43). -/
def insR : List (Reg64 × Sym) := smallR ++ [(.rdx, .var 40), (.rsi, .var 41), (.rdi, .var 42), (.rcx, .var 43)]

/-- `ia` (453): entry `i` of the first half. -/
def ia : Cut2 := insCut 453 insR 20 3

/-- The inner loop's registers: entry `i` (R8, 45), its key (R9, 44), the hole's offset (R11, 46). -/
def innR : List (Reg64 × Sym) := insR ++ [(.r8, .var 45), (.r9, .var 44), (.r11, .var 46)]

/-- `ib1` (464): the hole at entry 1. -/
def ib1 : Cut2 := hol1Cut 464 innR 3

/-- `ib2` (464): the hole from entry 2 on. -/
def ib2 : Cut2 := hol2Cut 464 innR 3

/-- `ih` (476): the first half sorted in the scratch. -/
def ih : Cut2 := qcut 476 (smallR ++ [(.rdx, .var 40), (.rsi, .var 41)]) curW

/-- The second half's insertion: its start in the slice (RDI, 50) and in the scratch (RCX, 51), its length
(RSI, 41), the entry `i` (RDX, 42), `32 i` (R8, 43). -/
def jnsR : List (Reg64 × Sym) := smallR ++ [(.rsi, .var 41), (.rdi, .var 50), (.rcx, .var 51), (.rdx, .var 42),
  (.r8, .var 43)]

/-- `ja` (501): as `ia`, for the second half. -/
def ja : Cut2 := insCut 501 jnsR 50 51

/-- The second half's inner loop: entry `i` (R9, 45), its key (R10, 44), the hole's offset (R15, 46). -/
def jnnR : List (Reg64 × Sym) := jnsR ++ [(.r9, .var 45), (.r10, .var 44), (.r15, .var 46)]

/-- `jb1` (512): as `ib1`, for the second half. -/
def jb1 : Cut2 := hol1Cut 512 jnnR 51

/-- `jb2` (512): as `ib2`, for the second half. -/
def jb2 : Cut2 := hol2Cut 512 jnnR 51

/-- `bm` (524): both halves sorted in the scratch, the second from RCX (51). -/
def bm : Cut2 := qcut 524 (smallR ++ [(.rcx, .var 51)]) curW

/-- The merge's registers: the second half's front (RCX, 60), the first's (RDI, 61), the first's back (RDX,
62), the second's (RSI, 63), the output's front (R8, 64), `n`. -/
def mrgR : List (Reg64 × Sym) := [(.rcx, .var 60), (.rdi, .var 61), (.rdx, .var 62), (.rsi, .var 63), (.r8, .var 64),
  (.r14, lenS)]

/-- `bi` (557): a step of the merge: the halves' fronts (regions 2, 3), the output's front (region 4); the
output's back (R9, 65), the steps left (RBP, 66). -/
def bi : Cut2 := qcut 557 (mrgR ++ [(.r9, .var 65), (.rbp, .var 66)]) curW [(60, 32), (61, 32), (64, 32)]
  [(.var 60, 2, 0), (.var 61, 3, 0), (.var 64, 4, 0)]

/-- `bk` (571): after the front's entry: the halves' backs (regions 2, 3), the output's back (region 4);
the front's comparison in R15's low byte (67) and, negated, in the frame (68). -/
def bk : Cut2 := qcut 571 (mrgR ++ [(.r9, .var 65), (.r10, .lit 0), (.r11, .lit 0), (.r15, .var 67)])
  (curW ++ [⟨0, 8, 8, .var 66⟩, ⟨0, 24, 1, .var 68⟩]) [(62, 32), (63, 32), (65, 32)]
  [(.var 62, 2, 0), (.var 63, 3, 0), (.var 65, 4, 0)]

/-- `bo` (581): after the last step. -/
def bo : Cut2 := qcut 581 mrgR curW (ret := 630)

/-- `bp` (593): an odd length's middle entry (R10, region 2) and its place (region 3); the comparison of the
first half's front and back, negated (RAX, 69), and itself (R9, 70). -/
def bp : Cut2 := qcut 593 (mrgR ++ [(.r10, .ptr 2 0), (.rax, .var 69), (.r9, .var 70)]) []
  [(71, 32), (64, 32)] [(.var 64, 3, 0)] (ret := 630)

/-- The small sort's cuts' directives, and the loop's head (24). -/
def cutsS : List Nat := [24, 309, 607, 317, 351, 398, 421, 453, 464, 476, 501, 512, 524, 557, 571, 581, 593]

/-! ## The edges' ghosts -/

/-- The entry into `ss`: `v` and its length. -/
def σSs : List (Nat × Sym) := [(20, .var 5), (21, .var 4)]

/-- The edge into `s8`: `h = n / 2`. -/
def σS8 : List (Nat × Sym) := [(22, shr1 lenS)]

/-- The edge into `s1`: `h` and the second halves' starts. -/
def σS1 : List (Nat × Sym) :=
  [(22, shr1 lenS), (23, add64 curS (shl5 (shr1 lenS))), (24, add64 (.var 3) (shl5 (shr1 lenS)))]

/-- The word at `o` of region `r`. -/
def ld (r o : Nat) : Sym := .load r o 8

/-- `x < y`. -/
def ltS (x y : Sym) : SBool := .cmp .ult .W64 x y

/-- `c` as a word, set into a cleared register's low byte. -/
def bitS (c : SBool) : Sym := .bin .merge .W8 (.lit 0) (.ite c (.lit 1) (.lit 0))

section
variable (r : Nat)

/-- The four entries' first comparisons: entry 1 below entry 0, entry 3 below entry 2. -/
def ltA : SBool := ltS (ld r 56) (ld r 24)
def ltB : SBool := ltS (ld r 120) (ld r 88)

/-- The byte offsets of the lesser and the greater of entries 0, 1; of the lesser of 2, 3, less 64, and of
the greater. -/
def oA : Sym := shl5w (bitS (ltA r))
def oB : Sym := shl5w (bitS (.not (ltA r)))
def oC : Sym := shl5w (.un .trunc .W32 (bitS (ltB r)))
def oD : Sym := shl5w (.bin .xor .W32 (bitS (ltB r)) (.lit 3))

/-- The two lesser entries compared, and the two greater. -/
def ltC : SBool := ltS (.loadx r 88 (oC r) 8) (.loadx r 24 (oA r) 8)
def ltD : SBool := ltS (.loadx r 24 (oD r) 8) (.loadx r 24 (oB r) 8)

/-- The four entries by those comparisons, at the addresses `a`, `b`, `c`, `d`: the least, the two between,
the greatest. -/
def net0 (a c : Sym) : Sym := .ite (ltC r) c a
def net1 (a b c : Sym) : Sym := .ite (ltC r) a (.ite (ltD r) c b)
def net2 (b c d : Sym) : Sym := .ite (ltD r) d (.ite (ltC r) b c)
def net3 (b d : Sym) : Sym := .ite (.not (ltD r)) d b

end

/-- The edge from `s8` to `n1`. -/
def σN1 : List (Nat × Sym) :=
  let a := add64 (oA 2) curS
  let b := add64 (oB 2) curS
  let c := add64 (.lit 64) (add64 (oC 2) curS)
  let d := add64 curS (oD 2)
  [(25, net0 2 a c), (26, net1 2 a b c), (27, net2 2 b c d), (28, net3 2 b d), (23, curH)]

/-- The third entry below the second. -/
def ltM : SBool := ltS (ld 4 24) (ld 3 24)

/-- The edge from `n1` to `n2`. -/
def σN2 : List (Nat × Sym) :=
  let a := add64 curH (oA 6)
  let b := add64 curH (oB 6)
  let c := add64 (.lit 64) (add64 (oC 6) curH)
  let d := add64 curH (oD 6)
  [(34, net0 6 a c), (35, net1 6 a b c), (36, net2 6 b c d), (37, net3 6 b d),
    (30, .ite ltM (ld 3 0) (ld 4 0)), (31, .ite ltM (ld 3 8) (ld 4 8)), (32, .ite ltM (ld 3 16) (ld 4 16)),
    (33, .ite ltM (ld 3 24) (ld 4 24)), (24, scrH)]

/-- The first insertion, from `p` sorted entries of each half, `32 p = o`. -/
def σFst (p o : Nat) (om : Nat) : List (Nat × Sym) :=
  [(40, .lit p), (41, sub64 lenS halfS), (42, .lit p), (43, .lit o), (45, add64 curS (.lit o)),
    (47, add64 (.var 3) (.lit om))]

/-- The first half already sorted, `p` entries of the second. -/
def σIh (p : Nat) : List (Nat × Sym) := [(40, .lit p), (41, sub64 lenS halfS)]

/-- The next entry to insert. -/
def σNxt : List (Nat × Sym) := [(42, add64 (.var 42) (.lit 1)), (43, add64 (.lit 32) (.var 43)),
  (45, add64 (.lit 32) (.var 45)), (47, add64 (.lit 32) (.var 47))]

/-- The inner loop from the entry `i` at `b + 32 i`: its key, the hole at `i`. -/
def σIb1 (b : Sym) : List (Nat × Sym) := [(45, add64 b (shl5 (.var 42))), (44, ld 2 24), (46, .var 43)]
def σIb2 (b : Sym) : List (Nat × Sym) := σIb1 b ++ [(48, add64 (.var 47) m32)]

/-- The hole one entry down. -/
def σHo1 : List (Nat × Sym) := [(46, add64 (.var 46) m32)]
def σHo2 : List (Nat × Sym) := [(46, add64 (.var 46) m32), (48, add64 (.var 48) m32)]

/-- The second half's insertion, from the entry ghost 40. -/
def σJa : List (Nat × Sym) := [(50, curH), (51, scrH), (42, .var 40), (43, shl5w (.un .trunc .W32 (.var 40))),
  (45, add64 curH (shl5 (.var 40))), (47, add64 (add64 scrH (shl5 (.var 40))) m32)]

/-- The second half already sorted. -/
def σBm : List (Nat × Sym) := [(51, scrH)]

/-- The merge's first step. -/
def σBi : List (Nat × Sym) := [(60, .var 51), (61, .var 3), (62, add64 (.var 51) m32),
  (63, add64 (add64 (.var 3) (shl5 lenS)) m32), (64, curS), (65, add64 m32 (add64 (shl5 lenS) curS)), (66, halfS)]

/-- The front's comparison: the second half's entry below the first's. -/
def ltF : SBool := ltS (ld 2 24) (ld 3 24)

/-- The edge from `bi` to `bk`: the comparison's bits. -/
def σBk : List (Nat × Sym) := [(67, .bin .merge .W8 (ld 2 24) (.ite ltF (.lit 1) (.lit 0))),
  (68, .ite (.not ltF) (.lit 1) (.lit 0))]

/-- The back's comparison: the second half's entry below the first's. -/
def ltK : SBool := ltS (ld 3 24) (ld 2 24)

/-- `32` when the front took the second half's entry, else `0`; and the other way round. -/
def advR : Sym := shl5w (.bin .merge .W8 (.lit 0) (.un .trunc .W8 (.var 67)))
def advL : Sym := shl5w (.bin .merge .W8 (.lit 0)
  (.un .trunc .W8 (.un (.zext .W8) .W32 (.un (.bytes 0 1) .W64 (.var 68)))))

/-- `-32` when the back took the first half's entry, else `0`; and the other way round. -/
def decL : Sym := shl5 (sub64 (.lit 0) (.ite ltK (.lit 1) (.lit 0)))
def decR : Sym := shl5 (add64 (.lit 18446744073709551615) (.ite ltK (.lit 1) (.lit 0)))

/-- The merge's next step. -/
def σBn : List (Nat × Sym) := [(60, add64 advR (.var 60)), (61, add64 advL (.var 61)), (62, add64 decL (.var 62)),
  (63, add64 decR (.var 63)), (64, add64 (.lit 32) (.var 64)), (65, add64 m32 (.var 65)),
  (66, sub64 (.var 66) (.lit 1))]

/-- The first half's front below its back's end: the middle entry is the first half's. -/
def ltL : SBool := ltS (.var 61) (add64 (.lit 32) (.var 62))

/-- The edge from `bo` to `bp`. -/
def σBp : List (Nat × Sym) := [(62, add64 (.lit 32) (.var 62)), (63, add64 (.lit 32) (.var 63)),
  (69, bitS (.not ltL)), (70, bitS ltL), (71, .ite ltL (.var 61) (.var 60))]

end

end ProverX64V3Clmul.Shim.ProgramNew.Drift.Qs
