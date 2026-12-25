module

public import Elf.X64.Sym.Cfg.Got
public import Elf.X64.Sym.Div
public import ProverAsm.Model.Sort.Drift
public import Bridge.ProverX64V3Clmul.Code.Isa.FieldKClosure03

/-!
# `drift::sort<(K, Vec<u16>)>`'s cuts

`core::slice::sort::stable::drift::sort(v, scratch, eager_sort, is_less)` for `Bytecode::new`'s
`members.sort_by_key(|(_, at)| at.len())`, as the ingested code
`ProverX64V3Clmul.Isa.FieldKClosure03.code`. Directive numbers are the code's (`code[i]`), labels
and alignments counted. An entry is 32 bytes, compared by its word at `24` (`is_less`: `<` on it).

The frame (region 0) is the six pushes, 728 bytes of locals and a callee's return slot below the
return address: 784 bytes, 792 with it. A local at `x(%rsp)` is at the frame's offset `x + 8`; the
run stack's encodings are at 208 (`200(%rsp)`, 66 words), its depths at 142 (`134(%rsp)`, 66
bytes). Region 1 is `memcpy`'s GOT slot. A run is encoded as `2 len + sorted`.

The entry divides `2^62 - 1 + len` by `len` (`merge_tree_scale_factor`): the walks stop at the
division (`divq` at 20, `divl` at 24), its quotient and remainder the ghosts 21 and 22.

The cuts, with their directives:
- `entry` (0);
- `hd` (84): a run's creation, the scan (ghost 23) before the rest (24, RSI), the previous run
  (25, RBP), the stack's length (26, R9), the good run's length (27) in the frame;
- `sh` (91): a run shorter than the good run's length, from the run's start (28, RDI): eager
  `quicksort` of `min rest 32` entries (`q1r` 104 after it) or the unsorted run of `min rest mg`;
- `f` (122): `find_existing_run` from the rest's first two entries (region 2); `a0` (143) the
  non-descending scan, `d0` (160) the strictly descending one, each reading one key (region 2);
  `rn` (181) the run found; `rv` (193) its reverse, an entry at a time (regions 2, 3);
- `dp` (205): the next run's depth (RSI, 33);
- `ps` (416): the push, then the next run's creation, the merges, the push again, the return or the
  final `quicksort` (a tail call);
- `mh` (253): the merge loop's head, `mh2` (257) after the top's index is taken; a logical merge of two
  unsorted runs that fit the scratch, else `quicksort` of either unsorted run (`ql` 302, `qr` 323 after
  them; `ts` 282 the right run's test, the left one sorted) and the physical merge (`cp` 329): `memcpy` of
  the shorter run into the scratch (`mc` 348), then the merge from the end (`md` 354) or from the start
  (`mu` 388), the rest copied back by `memcpy` (`mf` 243).
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Drift.Sort

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Model.Sort.Drift

@[expose] public section

/-! ## Values -/

/-- `a + b`. -/
def add64 (a b : Sym) : Sym := .bin .add .W64 a b

/-- `32 x`, as a shift. -/
def shl5 (x : Sym) : Sym := .bin .shl .W64 x (.lit 5)

/-- `x >> 1`. -/
def shr1 (x : Sym) : Sym := .bin .shr .W64 x (.lit 1)

/-- `-32`. -/
def m32 : Sym := .lit 18446744073709551584

/-- `v - 32`, as the code computes it. -/
def vm32 : Sym := add64 m32 (.var 5)

/-- `2 x + 1`: a sorted run of `x` entries, encoded. -/
def sortedS (x : Sym) : Sym := add64 (add64 x x) (.lit 1)

/-! ## The frame -/

/-- The frame's size below the return address. -/
abbrev F : Nat := 784

/-- The GOT slot `drift::sort` calls through. -/
def syms : List Label := ["memcpy"]

/-- The GOT slot's word. -/
def gotW : List Write := gotWords 0 syms

/-- The entry: the frame, `memcpy`'s GOT slot. -/
def entry : Cut2 := Cut2.entryGot F [] syms

/-- The GOT slot's label region. -/
def labels0 : List (Label × Nat) := [(gotLabel "memcpy", 1)]

/-- The pushed callee-saved registers and the return address. -/
def pushW : List Write :=
  [⟨0, 784, 8, .var 16⟩, ⟨0, 776, 8, .var 7⟩, ⟨0, 768, 8, .var 15⟩, ⟨0, 760, 8, .var 14⟩,
    ⟨0, 752, 8, .var 13⟩, ⟨0, 744, 8, .var 12⟩, ⟨0, 736, 8, .var 1⟩]

/-- The regions every later cut has: the frame, the GOT slot. -/
def rs0 : List (Nat × Nat) := [(17, 792), (18, 8)]

/-- The frame words every cut after the division knows: `v`, the scratch, the good run's length
(27), `len`, the eager flag, `v + 88`, the scale (21), `v - 32`, the scratch's length `k`. -/
def wordsC : List Write := pushW ++ gotW ++
  [⟨0, 16, 8, .var 5⟩, ⟨0, 24, 8, .var 3⟩, ⟨0, 32, 8, .var 27⟩, ⟨0, 40, 8, .var 4⟩,
   ⟨0, 76, 4, .un .trunc .W32 (.var 8)⟩, ⟨0, 80, 8, add64 (.var 5) (.lit 88)⟩, ⟨0, 88, 8, .var 21⟩,
   ⟨0, 96, 8, vm32⟩, ⟨0, 120, 8, .var 2⟩]

/-- A cut after the division: the regions `rs0` and `rs`, the words `wordsC` and `w`; the regions
from `2` on born (windows of `v` or the scratch). -/
def mcut (i : Nat) (regs : List (Reg64 × Sym)) (w : List Write := []) (rs : List (Nat × Nat) := [])
    (al : List (Sym × Nat × Int) := []) (bd : List (Sym × Nat) := []) (ret : Nat := 0) : Cut2 where
  i := i
  rs := rs0 ++ rs
  regs := (.rsp, .ptr 0 8) :: regs
  words := wordsC ++ w
  dirty := [(0, 0, F)]
  born := (List.range rs.length).map (2 + ·)
  labels := labels0
  ro := [1]
  aliases := al
  bounds := bd
  ret := ret

/-- The loop's registers: R13 the scan (23), RBP the previous run (25), R9 the stack's length (26),
RDX the scratch, R12 its length. -/
def loopR : List (Reg64 × Sym) :=
  [(.r13, .var 23), (.rbp, .var 25), (.r9, .var 26), (.rdx, .var 3), (.r12, .var 2)]

/-- `hd` (84): a run's creation: RSI the rest (24). -/
def hd : Cut2 := mcut 84 (loopR ++ [(.rsi, .var 24)])

/-- `sh` (91): a short run: RDI its start (28), RSI the rest. -/
def sh : Cut2 := mcut 91 (loopR ++ [(.rsi, .var 24), (.rdi, .var 28)]) (ret := 104)

/-- `q1r` (104): after eager `quicksort` of the run (R14, 34), the stack's length in RBX. -/
def q1r : Cut2 :=
  mcut 104 [(.r13, .var 23), (.rbp, .var 25), (.rbx, .var 26), (.r12, .var 2), (.r14, .var 34)]

/-- `32 scan`, as the code computes it. -/
def scan32 : Sym := shl5 (.var 23)

/-- The run detection's registers: RDI the run's start (28), RCX `32 scan`, RSI the rest. -/
def runR : List (Reg64 × Sym) := loopR ++ [(.rdi, .var 28), (.rcx, scan32), (.rsi, .var 24)]

/-- `f` (122): `find_existing_run` from the rest's first two entries (region 2). -/
def f : Cut2 := mcut 122 runR [] [(28, 64)] [(.var 28, 2, 0)]

/-- A scan's registers: RAX `i` (35), R9 the key before (36), R8 the address of the key of entry `i`
(38), R11 and R14 the first two keys (29, 30), R15 the rest, RBX the stack's length. -/
def scanR : List (Reg64 × Sym) :=
  [(.r13, .var 23), (.rbp, .var 25), (.rbx, .var 26), (.rdx, .var 3), (.r12, .var 2), (.rdi, .var 28),
    (.rcx, scan32), (.r15, .var 24), (.rax, .var 35), (.r9, .var 36), (.r8, .var 38), (.r11, .var 29),
    (.r14, .var 30)]

/-- A scan's head: the key of entry `i` (region 2). -/
def scanH (i : Nat) : Cut2 := mcut i scanR [] [(38, 8)] [(.var 38, 2, 0)]

/-- The non-descending scan (143) and the strictly descending one (160). -/
def a0 : Cut2 := scanH 143
def d0 : Cut2 := scanH 160

/-- `rn` (181): the run found, RAX its length (35), R11 and R14 its first two keys. -/
def rn : Cut2 := mcut 181 (runR ++ [(.rax, .var 35), (.r11, .var 29), (.r14, .var 30)])

/-- `rv` (193): the reverse, an entry at a time: RDI the front (40, region 2), RSI the back (41,
region 3), R8 the swaps left (42), RAX the run's length (35). -/
def rv : Cut2 := mcut 193 (loopR ++ [(.rdi, .var 40), (.rsi, .var 41), (.r8, .var 42), (.rax, .var 35)]) []
  [(40, 32), (41, 32)] [(.var 40, 2, 0), (.var 41, 3, 0)]

/-- `dp` (205): the next run's depth: RSI the next run (33). -/
def dp : Cut2 := mcut 205 (loopR ++ [(.rsi, .var 33)])

/-- The merge loop's frame words: the scan's end, the last entry's, the next run, the depth (49), the
scan. -/
def wordsM : List Write :=
  [⟨0, 104, 8, add64 scan32 (.var 5)⟩, ⟨0, 112, 8, add64 (vm32) scan32⟩,
    ⟨0, 56, 8, .var 33⟩, ⟨0, 48, 8, .var 49⟩, ⟨0, 128, 8, .var 23⟩]

/-- `mh` (253): the merge loop's head: R9 the stack's length (26), at most `66`; RSI the next run,
RDI the depth. -/
def mh : Cut2 := mcut 253 (loopR ++ [(.rsi, .var 33), (.rdi, .var 49)]) wordsM (bd := [(.var 26, 67)])

/-- `mh2` (257): the top run's index (50, R9), at most `65`. -/
def mh2 : Cut2 := mcut 257 [(.r13, .var 23), (.rbp, .var 25), (.r9, .var 50), (.rdx, .var 3), (.r12, .var 2),
  (.rsi, .var 33), (.rdi, .var 49)] wordsM (bd := [(.var 50, 66)]) (ret := 302)

/-- `ps` (416): the push: RBP the previous run, RDI the depth (49), R9 the stack's length (26), at
most `65`; RSI the next run. -/
def ps : Cut2 := mcut 416 (loopR ++ [(.rsi, .var 33), (.rdi, .var 49)]) (bd := [(.var 26, 66)])

/-- The physical merge's frame words: the merge loop's and the top's index (50). -/
def wordsP : List Write := wordsM ++ [⟨0, 64, 8, .var 50⟩]

/-- The merge's callee-saved registers: RBX and R15 the left and right runs' lengths (52, 53), R14
their sum (54), R13 the merge's start (55), RBP the right run (25), R12 the scratch's length. -/
def mrgR : List (Reg64 × Sym) :=
  [(.rbx, .var 52), (.r15, .var 53), (.r14, .var 54), (.r13, .var 55), (.rbp, .var 25), (.r12, .var 2)]

/-- The merge's registers after a call's restores: RDI the depth, RSI the next run, R9 the top's
index, RDX the scratch. -/
def rstR : List (Reg64 × Sym) := [(.rdi, .var 49), (.rsi, .var 33), (.r9, .var 50), (.rdx, .var 3)]

/-- `ts` (282): the left run sorted: the right run's test. Its own cut, as a cut has one return address: `mh2`
is the one before the left run's `quicksort`. -/
def ts : Cut2 := mcut 282 (mrgR ++ rstR) wordsP (ret := 323)

/-- `ql` (302): after `quicksort` of the left run. -/
def ql : Cut2 := mcut 302 mrgR wordsP (ret := 323)

/-- `qr` (323): after `quicksort` of the right run. -/
def qr : Cut2 := mcut 323 mrgR wordsP

/-- `cp` (329): the physical merge, both runs sorted. -/
def cp : Cut2 := mcut 329 (mrgR ++ rstR) wordsP (ret := 348)

/-- `mc` (348): after `memcpy` of the shorter run (RBP, 56 entries) into the scratch: R12 the right
run's start (57). -/
def mc : Cut2 := mcut 348 [(.rbx, .var 52), (.r15, .var 53), (.r14, .var 54), (.r13, .var 55),
  (.r12, .var 57), (.rbp, shl5 (.var 56))] wordsP

/-- `md` (354): the merge from the end: RAX the output (58), RBP the scratch's rest's end (59), R12
the left run's rest's end (60), R9 the scratch; the scratch's last entry (region 2), the left run's
(region 3), the output (region 4). -/
def md : Cut2 := mcut 354 [(.rbx, .var 52), (.r15, .var 53), (.r14, .var 54), (.r13, .var 55),
  (.rax, .var 58), (.rbp, .var 59), (.r12, .var 60), (.r9, .var 3)] wordsP [(61, 32), (62, 32), (58, 32)]
  [(.var 59, 2, 32), (.var 60, 3, 32), (.var 58, 4, 0)] (ret := 243)

/-- `mu` (388): the merge from the start: R12 the right run's rest (63), RSI the scratch's rest
(64), R13 the output (65), RBP the scratch's end (66), R9 the right run's end; the entries at R12,
RSI and R13 (regions 2 to 4). -/
def mu : Cut2 := mcut 388 [(.rbx, .var 52), (.r15, .var 53), (.r14, .var 54), (.r12, .var 63),
  (.rsi, .var 64), (.r13, .var 65), (.rbp, .var 66), (.r9, add64 (.var 5) scan32)] wordsP
  [(63, 32), (64, 32), (65, 32)] [(.var 63, 2, 0), (.var 64, 3, 0), (.var 65, 4, 0)] (ret := 243)

/-- `mf` (243): after the merge's last `memcpy`. -/
def mf : Cut2 := mcut 243 [(.r14, .var 54)] wordsP

/-- The cuts' directives. -/
def cuts : List Nat :=
  [hd.i, sh.i, q1r.i, f.i, a0.i, d0.i, rn.i, rv.i, dp.i, mh.i, mh2.i, ts.i, ql.i, qr.i, cp.i, mc.i,
    md.i, mu.i, mf.i, ps.i]

/-- A walk's state writes no byte of the frame from `142` to `736`: the run stack's depths and
encodings. -/
def StackKept (Sy : SState) : Bool :=
  (List.range 594).all fun o => (findWrite 0 (142 + o) Sy.mem).isNone

/-! ## The edges' ghosts -/

/-- The `bsr` fallback at the entry: RCX, `(len + 2^62 - 1 | len) >> 32`. -/
def fbE : Sym :=
  .bin .shr .W64 (.bin .or .W64 (.bin .sub .W64 (add64 (.var 4) (.lit 4611686018427387904)) (.lit 1)) (.var 4))
    (.lit 32)

/-- The edge from the division into `hd`: the scan at `0`, the rest `len`, the previous run sorted
and empty, the stack empty, the good run's length `mg`. -/
def σHd0 (mg : Sym) : List (Nat × Sym) :=
  [(23, .lit 0), (24, .var 4), (25, .lit 1), (26, .lit 0), (27, mg)]

/-- The run's start, `v + 32 scan`. -/
def startR : Sym := add64 (.var 5) scan32

/-- The edges into `f` and `sh`: the run's start. -/
def σF : List (Nat × Sym) := [(28, startR)]

/-- A sorted run of `x` entries, as the code encodes it: `2 x + 1`. -/
def sorted2 (x : Sym) : Sym := add64 (.bin .mul .W64 x (.lit 2)) (.lit 1)

/-- One entry left: a sorted run of it. -/
def σOne : List (Nat × Sym) := [(33, sorted2 (.var 24))]

/-- `min rest mg`, as the code computes it. -/
def minMg : Sym := .ite (.not (.cmp .ult .W64 (.var 24) (.var 27))) (.var 27) (.var 24)

/-- An unsorted run of `min rest mg` entries. -/
def σLazy : List (Nat × Sym) := [(33, add64 minMg minMg)]

/-- `min rest 32`, the eager run. -/
def min32 : Sym := .ite (.not (.cmp .ult .W64 (.var 24) (.lit 32))) (.lit 32) (.var 24)

/-- The call of eager `quicksort`: the run's length. -/
def σQ1 : List (Nat × Sym) := [(34, min32)]

/-- After it: the sorted run. -/
def σQ1r : List (Nat × Sym) := [(33, sorted2 (.un .trunc .W32 (.var 34)))]

/-- Two entries, in order: the sorted run of them. -/
def σTwo : List (Nat × Sym) := [(33, .lit 5)]

/-- The address of the key of entry `2` of the run. -/
def key2 : Sym := add64 (add64 (.var 5) (.lit 88)) scan32

/-- The edge into a scan, from `i = 2`. -/
def σScan0 : List (Nat × Sym) :=
  [(35, .lit 2), (36, .load 2 56 8), (38, key2), (29, .load 2 24 8), (30, .load 2 56 8)]

/-- The scan's next entry. -/
def σScanN : List (Nat × Sym) := [(35, add64 (.var 35) (.lit 1)), (36, .load 2 0 8), (38, add64 (.lit 32) (.var 38))]

/-- The scan to the rest's end. -/
def σRnEnd : List (Nat × Sym) := [(35, .var 24)]

/-- A non-descending run of `i` entries: the sorted run. -/
def σRnSorted : List (Nat × Sym) := [(33, sorted2 (.var 35))]

/-- Two entries strictly descending: one swap. -/
def σRv2 : List (Nat × Sym) :=
  [(40, .var 28), (41, add64 (vm32) (add64 scan32 (.lit 64))), (42, .lit 1), (35, .lit 2)]

/-- A strictly descending run of `i` entries: its reverse, `i / 2` swaps. -/
def σRv : List (Nat × Sym) :=
  [(40, .var 28), (41, add64 (vm32) (add64 scan32 (shl5 (.var 35)))), (42, shr1 (.var 35))]

/-- The next swap. -/
def σRvN : List (Nat × Sym) :=
  [(40, add64 (.lit 32) (.var 40)), (41, add64 m32 (.var 41)), (42, .bin .sub .W64 (.var 42) (.lit 1))]

/-- The scaled midpoints' `xor`, whose leading zeros are the next run's depth. -/
def depthX : Sym :=
  .bin .xor .W64 (.bin .mul .W64 (add64 (shr1 (.var 33)) (.bin .mul .W64 (.var 23) (.lit 2))) (.var 21))
    (.bin .mul .W64 (.bin .sub .W64 (.bin .mul .W64 (.var 23) (.lit 2)) (shr1 (.var 25))) (.var 21))

/-- The edge from `dp`: the depth. -/
def σDp : List (Nat × Sym) := [(49, depthOf depthX)]

/-- The scan past the next run. -/
def nextScan : Sym := add64 (shr1 (.var 33)) (.var 23)

/-- The push, then a run's creation. -/
def σPsHd : List (Nat × Sym) :=
  [(26, add64 (.var 26) (.lit 1)), (23, nextScan), (24, .bin .sub .W64 (.var 4) nextScan), (25, .var 33)]

/-- The last push: the empty run, depth `0`. -/
def σPsEnd : List (Nat × Sym) :=
  [(26, add64 (.var 26) (.lit 1)), (23, nextScan), (25, .var 33), (33, .lit 1), (49, .lit 0)]

/-- The edge into `mh2`: the top's index. -/
def σMh2 : List (Nat × Sym) := [(50, .bin .sub .W64 (.var 26) (.lit 1))]

/-- The top run, read from the stack. -/
def topS : Sym := .loadx 0 208 (.bin .mul .W64 (.var 50) (.lit 8)) 8

/-- The merged length. -/
def sumS : Sym := add64 (shr1 topS) (shr1 (.var 25))

/-- The merge's start. -/
def startS : Sym := add64 (.var 5) (shl5 (.bin .sub .W64 (.var 23) sumS))

/-- Two unsorted runs that fit the scratch: one unsorted run, the stack's length `r9`. -/
def σJoin (r9 : Sym) : List (Nat × Sym) := [(26, r9), (25, add64 sumS sumS)]

/-- The merge's ghosts: the left and the right runs' lengths, their sum, the merge's start. -/
def σM : List (Nat × Sym) := [(52, shr1 topS), (53, shr1 (.var 25)), (54, sumS), (55, startS)]

/-- After a merge: the sorted run of the merged entries, the stack's length `r9`. -/
def σMerged (r9 : Sym) : List (Nat × Sym) := [(26, r9), (25, sorted2 (.var 54))]

/-- `min left right`. -/
def shortS : Sym := .ite (.cmp .ult .W64 (.var 53) (.var 52)) (.var 53) (.var 52)

/-- The right run's start. -/
def rightS : Sym := add64 (.var 55) (shl5 (.var 52))

/-- The call of `memcpy` of the shorter run: its length, the right run's start. -/
def σMc : List (Nat × Sym) := [(56, shortS), (57, rightS)]

/-- The scratch's end. -/
def scrEnd : Sym := add64 (.var 3) (shl5 (.var 56))

/-- The edge into `mu`: the right run, the scratch, the output at the merge's start. -/
def σMu : List (Nat × Sym) := [(63, .var 57), (64, .var 3), (65, .var 55), (66, scrEnd)]

/-- The edge into `md`: the output at the merge's last entry, the scratch's end, the left run's end. -/
def σMd : List (Nat × Sym) :=
  [(58, add64 (vm32) scan32), (59, scrEnd), (60, .var 57), (61, add64 scrEnd m32),
    (62, add64 (.var 57) m32)]

/-- A merge step's comparison: the key of region 2's entry below region 3's. -/
def ltC : SBool := .cmp .ult .W64 (.load 2 24 8) (.load 3 24 8)

/-- `32` when `c` holds, else `0`, as the code computes it from the byte `setb`. -/
def step32 (x : Sym) (c : SBool) : Sym :=
  .bin .shl .W32 (.bin .merge .W8 (.lit 0) (.un .trunc .W8 (.bin .merge .W8 x (.ite c (.lit 1) (.lit 0)))))
    (.lit 5)

/-- The merge from the end's next step. -/
def mdRbp : Sym := add64 m32 (add64 (step32 (.load 2 24 8) ltC) (.var 59))
def mdR12 : Sym := add64 m32 (add64 (step32 (.reg .rdi) (.not ltC)) (.var 60))
def σMdN : List (Nat × Sym) :=
  [(58, add64 m32 (.var 58)), (59, mdRbp), (60, mdR12), (61, add64 mdRbp m32), (62, add64 mdR12 m32)]

/-- The merge from the start's next step. -/
def muRsi : Sym := add64 (step32 (.reg .rdi) (.not ltC)) (.var 64)
def muR12 : Sym := add64 (step32 (.load 2 24 8) ltC) (.var 63)
def σMuN : List (Nat × Sym) := [(63, muR12), (64, muRsi), (65, add64 (.lit 32) (.var 65))]

/-- Where a walk from a cut may write: the frame below the return address and the cut's born regions,
whole. -/
def writable (A : Cut2) : List (Nat × Nat × Nat) :=
  (0, 0, F) :: A.born.map fun r => (r, 0, Cfg.sizeAt A.toCut r)

end

end ProverX64V3Clmul.Shim.ProgramNew.Drift.Sort
