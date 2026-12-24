module

public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Base
public meta import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Base
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsRun
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

/-!
# `segments::run`'s serial part (x86-64): part a1's templates and walks, to `predict`'s loop

Work in progress: the cuts from the loop's head (44) to `predict`'s loop body (718, 752), their
templates (`sc`, `Serial.Base`) and walks (`sym_walk`, the literal `jt`). Their edge checks and
steps follow; the templates' ghosts are documented at each cut.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegmentsRun

set_option Elab.async false

@[expose] public section

/-- After the first `walk` (`Stop::First`): the result's tag and its `bool`; the run's pc (47),
streams' pointer and length (52, 53), frame and `next_free` (57, 58); the windows of the marks
(region 13 at ghost 48: `at[pc]`, 49), the loop's list (region 14 at 50: its stream, 51) and the
stream (region 15 at 54: its entries' pointer and length, 55, 56). -/
def w1 : Cut2 :=
  sc 56 [(.r13, .ptr 3 0), (.r15, .ptr 4 0)]
    [⟨0, 1032, 8, .var 45⟩, ⟨0, 1040, 1, .var 46⟩, ⟨4, 272, 4, .var 47⟩, ⟨4, 8, 8, .var 52⟩,
      ⟨4, 16, 8, .var 53⟩, ⟨4, 276, 4, .var 57⟩, ⟨4, 280, 4, .var 58⟩, ⟨13, 0, 4, .var 49⟩,
      ⟨14, 24, 4, .var 51⟩, ⟨15, 16, 8, .var 55⟩, ⟨15, 24, 8, .var 56⟩]
    (rs := [(48, 4), (50, 32), (54, 40)])
    (al := [(.bin .add .W64 (.var 40) (.bin .mul .W64 (.un (.bytes 0 4) .W64 (.var 47)) (.lit 4)), 13, 0),
      (.bin .add .W64 (.var 43) (.bin .shl .W64 (.bin .sub .W64 (.un (.bytes 0 4) .W64 (.var 49)) (.lit 1)) (.lit 5)), 14, 0),
      (.bin .add .W64 (.var 52) (.bin .mul .W64 (.bin .add .W64 (.un (.bytes 0 4) .W64 (.var 51)) (.bin .mul .W64 (.un (.bytes 0 4) .W64 (.var 51)) (.lit 4))) (.lit 8)), 15, 0)])
    (ro := [13, 14, 15]) (ret := 98)

/-- The 32-bit value of a 4-byte word ghost, as a `movl` loads it. -/
def lo32 (j : Nat) : Sym := .un (.bytes 0 4) .W64 (.var j)

/-- After the walk to iteration 1 (`stop(1)`): the result's words (59, 60); RBX the pc, R12 the
stream, R14 the stream's entries' pointer, RBP `fp0`; `n` (raw, 56) at 112 and `nf0` at 80; the
run's frame, `next_free`, streams' pointer and length now (61 to 64). -/
def w2 : Cut2 :=
  sc 98 [(.rbx, lo32 47), (.r12, lo32 51), (.r13, .ptr 3 0), (.r14, .var 55), (.r15, .ptr 4 0),
      (.rbp, lo32 57)]
    [⟨0, 1032, 8, .var 59⟩, ⟨0, 1040, 1, .var 60⟩, ⟨0, 120, 8, .var 56⟩, ⟨0, 88, 8, lo32 58⟩,
      ⟨4, 276, 4, .var 61⟩, ⟨4, 280, 4, .var 62⟩, ⟨4, 8, 8, .var 63⟩, ⟨4, 16, 8, .var 64⟩]

/-- `n`, the loop's stream's entries (`0` without entries): R14's word `112` after the test. -/
def nS : Sym := .ite (.cmp .eq .W64 (.bin .and .W64 (.var 55) (.var 55)) (.lit 0)) (.var 55) (.var 56)

/-- The words from the first `malloc` of iteration 1's cursors on: `n`, `nf0`, the streams' count
(64) and pointer (63), `at1.fp` (61, as RCX held it), `at1.next_free` (62). -/
def a1W : List Write :=
  [⟨0, 120, 8, nS⟩, ⟨0, 88, 8, lo32 58⟩, ⟨0, 24, 8, .var 64⟩, ⟨0, 32, 8, lo32 61⟩,
    ⟨0, 112, 4, lo32 62⟩, ⟨0, 208, 8, .var 63⟩]

/-- The registers kept from iteration 1 on: RBX the pc, R12 the stream, RBP `fp0`. -/
def a1R : List (Reg64 × Sym) := [(.rbx, lo32 47), (.r12, lo32 51), (.rbp, lo32 57)]

/-- After `malloc(8 len)` of iteration 1's cursors: RAX the block (65). -/
def a1m : Cut2 :=
  sc 139 ((.rax, .var 65) :: (.r14, .bin .mul .W64 (.var 64) (.lit 8)) :: (.r15, .var 64) :: a1R) a1W

/-- The words once the block is stored at `40`. -/
def a1bW : List Write := a1W ++ [⟨0, 48, 8, .var 65⟩]

/-- The 16-cursor loop (`.LBB485_23`): RAX its end (68), RCX the rest (69), RDX the source cursor
(66), RSI the index (67); the turn's source (region 13, 608 bytes from `rdx - 600`) and
destination (region 14, 128 bytes at the block's entry `rsi`). -/
def a1v : Cut2 :=
  sc 180 ([(.rax, .var 68), (.rcx, .var 69), (.rdx, .var 66), (.rsi, .var 67), (.rdi, .var 65),
      (.r10, .var 63), (.r14, .var 64), (.r15, .var 64)] ++ a1R) a1bW
    (rs := [(70, 608), (71, 128)])
    (al := [(.var 66, 13, 600), (.bin .add .W64 (.var 65) (.bin .mul .W64 (.var 67) (.lit 8)), 14, 0)])
    (ro := [13])

/-- The 4-cursor loop (`.LBB485_26`): RAX its end (72), RCX the index (73), RDX the source cursor
(74); source (region 13, 128 bytes from `rdx - 120`), destination (region 14, 32 bytes). -/
def a1q : Cut2 :=
  sc 232 ([(.rax, .var 72), (.rcx, .var 73), (.rdx, .var 74), (.rsi, .var 65), (.r10, .var 63),
      (.r14, .var 64), (.r15, .var 64)] ++ a1R) a1bW
    (rs := [(75, 128), (76, 32)])
    (al := [(.var 74, 13, 120), (.bin .add .W64 (.var 65) (.bin .mul .W64 (.var 73) (.lit 8)), 14, 0)])
    (ro := [13])

/-- The 1-cursor loop (`.LBB485_29`): RCX the index (77), RDX the source base (78), RDI the source
step (79, five words a cursor), RSI its end (80), RAX the loop's start (81). -/
def a1o : Cut2 :=
  sc 259 ([(.rax, .var 81), (.rcx, .var 77), (.rdx, .var 78), (.rdi, .var 79), (.rsi, .var 80),
      (.r9, .var 65), (.r10, .var 63), (.r14, .var 64), (.r15, .var 64)] ++ a1R) a1bW
    (rs := [(82, 8), (83, 8)])
    (al := [(.bin .add .W64 (.var 78) (.bin .mul .W64 (.var 79) (.lit 8)), 13, 0),
      (.bin .add .W64 (.var 65) (.bin .mul .W64 (.var 77) (.lit 8)), 14, 0)])
    (ro := [13])

/-- The unrolled loop (`.LBB485_32`): RAX the source cursor (84), RCX the index (85). -/
def a1u : Cut2 :=
  sc 274 ([(.rax, .var 84), (.rcx, .var 85), (.r9, .var 65), (.r10, .var 63), (.r14, .var 64),
      (.r15, .var 64)] ++ a1R) a1bW
    (rs := [(86, 128), (87, 32)])
    (al := [(.var 84, 13, 120), (.bin .add .W64 (.var 65) (.bin .mul .W64 (.var 85) (.lit 8)), 14, 0)])
    (ro := [13])

/-- After iteration 1's cursors (`.LBB485_33`). -/
def a1j : Cut2 := sc 287 a1R a1bW

/-- The words from `frame1`'s allocation on: `n`, `nf0`, the streams' count, `at1.fp`,
`at1.next_free`, iteration 1's cursors' block (`8` without cursors). -/
def a1cW : List Write :=
  [⟨0, 120, 8, nS⟩, ⟨0, 88, 8, lo32 58⟩, ⟨0, 24, 8, .var 64⟩, ⟨0, 32, 8, lo32 61⟩,
    ⟨0, 112, 4, lo32 62⟩, ⟨0, 48, 8, .var 65⟩]

/-- `frame1`'s end, `at1.fp + len` in `u32` (RBP). -/
def f1End : Sym := .un .trunc .W32 (.bin .add .W64 (.var 89) (lo32 61))

/-- After `malloc(32 len)` of `frame1` (`len`, 89): RAX the block (90). -/
def f1m : Cut2 :=
  sc 315 [(.rax, .var 90), (.rbx, lo32 47), (.r12, lo32 51), (.rbp, f1End), (.r15, .var 89),
      (.r14, .bin .shl .W32 (.un .trunc .W32 (.var 89)) (.lit 5))] a1cW

/-- The cells' loop (`.LBB485_37`): R9 the cell (94), R8 the cells left (95), RDX the destination
(96); RAX the cells' count (`Mem` word `736`, 91), RCX the pages' pointer (92), RSI their count
(93); the page's pointer (region 13, its word 97), the cell (region 14), the destination (15). -/
def f1l : Cut2 :=
  sc 339 [(.rax, .var 91), (.rcx, .var 92), (.rsi, .var 93), (.r9, .var 94), (.r8, .var 95),
      (.rdx, .var 96), (.r14, .var 64), (.rbx, lo32 47), (.r12, lo32 51), (.rbp, f1End)]
    (a1cW ++ [⟨0, 56, 8, .var 90⟩, ⟨0, 264, 8, .var 89⟩, ⟨3, 736, 8, .var 91⟩, ⟨3, 8, 8, .var 92⟩,
      ⟨3, 16, 8, .var 93⟩, ⟨13, 0, 8, .var 97⟩])
    (rs := [(98, 8), (99, 32), (100, 32)])
    (al := [(.bin .add .W64 (.var 92) (.bin .mul .W64 (.bin .shr .W64 (.var 94) (.lit 16)) (.lit 8)), 13, 0),
      (.bin .add .W64 (.var 97) (.bin .shl .W32 (.un (.zext .W16) .W32 (.var 94)) (.lit 5)), 14, 0),
      (.var 96, 15, 0)])
    (ro := [13, 14])

/-- The words from the walk to iteration 2 on: `frame1`'s flag (101), block (90) and length (102). -/
def w3W : List Write := a1cW ++ [⟨0, 15, 1, .var 101⟩, ⟨0, 56, 8, .var 90⟩, ⟨0, 264, 8, .var 102⟩]

/-- After the walk to iteration 2 (`stop(2)`): the result's words (103, 104); the run's frame,
`next_free`, streams' pointer and count now (105 to 108). -/
def w3 : Cut2 :=
  sc 373 [(.rbx, lo32 47), (.r12, lo32 51), (.rbp, f1End), (.r14, .var 64)]
    (w3W ++ [⟨0, 1032, 8, .var 103⟩, ⟨0, 1040, 1, .var 104⟩, ⟨4, 276, 4, .var 105⟩,
      ⟨4, 280, 4, .var 106⟩, ⟨4, 8, 8, .var 107⟩, ⟨4, 16, 8, .var 108⟩])

/-- The words from iteration 2's cursors' allocation on: `at2.fp` (as `u64`), `at2.next_free`,
the streams' count. -/
def a2W : List Write := w3W ++ [⟨0, 208, 8, lo32 105⟩, ⟨0, 108, 4, lo32 106⟩, ⟨0, 136, 8, .var 108⟩]

/-- The registers kept from iteration 2 on: RBX the pc, R12 the stream. -/
def a2R : List (Reg64 × Sym) := [(.rbx, lo32 47), (.r12, lo32 51)]

/-- After `malloc(8 len)` of iteration 2's cursors: RAX the block (109), R13 the streams' pointer,
R15 their count, R14 `8 len`. -/
def a2m : Cut2 :=
  sc 392 ((.rax, .var 109) :: (.r13, .var 107) :: (.r15, .var 108) ::
    (.r14, .bin .mul .W64 (.var 108) (.lit 8)) :: a2R) a2W

/-- The words once the block is stored at `144`. -/
def a2bW : List Write := a2W ++ [⟨0, 152, 8, .var 109⟩]

/-- The 16-cursor loop (`.LBB485_54`): as `a1v`, the block in RDI, the streams in R13. -/
def a2v : Cut2 :=
  sc 437 ([(.rax, .var 110), (.rcx, .var 111), (.rdx, .var 112), (.rsi, .var 113), (.rdi, .var 109),
      (.r13, .var 107), (.r15, .var 108)] ++ a2R) a2bW
    (rs := [(114, 608), (115, 128)])
    (al := [(.var 112, 13, 600), (.bin .add .W64 (.var 109) (.bin .mul .W64 (.var 113) (.lit 8)), 14, 0)])
    (ro := [13])

/-- The 4-cursor loop (`.LBB485_57`). -/
def a2q : Cut2 :=
  sc 490 ([(.rax, .var 116), (.rcx, .var 117), (.rdx, .var 118), (.rsi, .var 109), (.r13, .var 107),
      (.r15, .var 108)] ++ a2R) a2bW
    (rs := [(119, 128), (120, 32)])
    (al := [(.var 118, 13, 120), (.bin .add .W64 (.var 109) (.bin .mul .W64 (.var 117) (.lit 8)), 14, 0)])
    (ro := [13])

/-- The 1-cursor loop (`.LBB485_60`). -/
def a2o : Cut2 :=
  sc 517 ([(.rax, .var 121), (.rcx, .var 122), (.rdx, .var 123), (.rdi, .var 124), (.rsi, .var 125),
      (.r9, .var 109), (.r13, .var 107), (.r15, .var 108)] ++ a2R) a2bW
    (rs := [(126, 8), (127, 8)])
    (al := [(.bin .add .W64 (.var 123) (.bin .mul .W64 (.var 124) (.lit 8)), 13, 0),
      (.bin .add .W64 (.var 109) (.bin .mul .W64 (.var 122) (.lit 8)), 14, 0)])
    (ro := [13])

/-- The unrolled loop (`.LBB485_63`): RDI the count. -/
def a2u : Cut2 :=
  sc 534 ([(.rax, .var 128), (.rcx, .var 129), (.rsi, .var 109), (.rdi, .var 108), (.r13, .var 107),
      (.r15, .var 108)] ++ a2R) a2bW
    (rs := [(130, 128), (131, 32)])
    (al := [(.var 128, 13, 120), (.bin .add .W64 (.var 109) (.bin .mul .W64 (.var 129) (.lit 8)), 14, 0)])
    (ro := [13])

/-- After iteration 2's cursors (`.LBB485_65`): R13 the `Run`. -/
def a2j : Cut2 := sc 549 ((.r13, .ptr 4 0) :: (.r15, .var 108) :: a2R) a2bW

/-- `at2.next_free - at1.next_free` in `u32`, the `dnf` candidate at `156`. -/
def dnfS : Sym := .bin .sub .W32 (lo32 106) (lo32 62)

/-- The words from the cursors' steps on: the count `min(len1, len2)` (132) at 216, `dnf` at 156. -/
def dW : List Write := a2bW ++ [⟨0, 224, 8, .var 132⟩, ⟨0, 164, 4, dnfS⟩]

/-- Before the first step (directive 566): RCX the count; the cursors' first entries (regions 13,
14: iteration 2's, iteration 1's). -/
def d0 : Cut2 :=
  sc 566 ((.rcx, .var 132) :: (.r13, .ptr 4 0) :: a2R) dW
    (rs := [(133, 8), (134, 8)]) (al := [(.var 109, 13, 0), (.var 65, 14, 0)]) (ro := [13, 14])

/-- After `malloc(32)` of the steps' `Vec`: RAX the block (135), R14 the first step (136). -/
def dm : Cut2 := sc 583 ((.rax, .var 135) :: (.r14, .var 136) :: (.r13, .ptr 4 0) :: a2R) dW

/-- The block not null (directive 585): its 32 bytes (region 13). -/
def dm2 : Cut2 :=
  sc 585 ((.rax, .ptr 13 0) :: (.r14, .var 136) :: (.r13, .ptr 4 0) :: a2R) dW (rs := [(135, 32)])

/-- The steps' `Vec` in the frame at `1024`: capacity (138), pointer (139), length (137). -/
def dVecW : List Write := [⟨0, 1032, 8, .var 138⟩, ⟨0, 1040, 8, .var 139⟩, ⟨0, 1048, 8, .var 137⟩]

/-- The steps' loop (`.LBB485_80`): R14 the index (137), RBP the count; the cursors' entries `r14`
(regions 13, 14). -/
def dl : Cut2 :=
  sc 611 ((.r14, .var 137) :: (.rbp, .var 132) :: (.r13, .ptr 4 0) :: a2R) (dW ++ dVecW)
    (rs := [(142, 8), (143, 8)])
    (al := [(.bin .add .W64 (.var 109) (.bin .mul .W64 (.var 137) (.lit 8)), 13, 0),
      (.bin .add .W64 (.var 65) (.bin .mul .W64 (.var 137) (.lit 8)), 14, 0)]) (ro := [13, 14])

/-- After `do_reserve_and_handle`: RBP, R14, R15 the step (144). -/
def dr : Cut2 :=
  sc 625 ((.r14, .var 137) :: (.rbp, .var 132) :: (.r15, .var 144) :: (.r13, .ptr 4 0) :: a2R)
    (dW ++ dVecW)

/-- The step's store (`.LBB485_79`): RCX the `Vec`'s pointer, R15 the step (144); its entry
`r14` (region 13). -/
def ds : Cut2 :=
  sc 605 ((.rcx, .var 139) :: (.r14, .var 137) :: (.rbp, .var 132) :: (.r15, .var 144) ::
      (.r13, .ptr 4 0) :: a2R) (dW ++ dVecW)
    (rs := [(145, 8)]) (al := [(.bin .add .W64 (.var 139) (.bin .mul .W64 (.var 137) (.lit 8)), 13, 0)])

/-- After the steps (`.LBB485_87`): RAX the `Vec`'s capacity (141), its pointer (140) at 208. -/
def dj : Cut2 :=
  sc 642 ((.rax, .var 141) :: (.r13, .ptr 4 0) :: a2R)
    (a2bW ++ [⟨0, 224, 8, .var 132⟩, ⟨0, 164, 4, dnfS⟩, ⟨0, 216, 8, .var 140⟩])

/-- The words from the steps' `Vec` on: the count, `dnf`, its pointer (140) and capacity (141). -/
def pW : List Write :=
  a2bW ++ [⟨0, 224, 8, .var 132⟩, ⟨0, 164, 4, dnfS⟩, ⟨0, 216, 8, .var 140⟩, ⟨0, 272, 8, .var 141⟩]

/-- Past the stream's bound (directive 647): RCX `at1.fp`; the stream's step (region 13). -/
def p0 : Cut2 :=
  sc 647 ((.rcx, lo32 61) :: (.r13, .ptr 4 0) :: a2R) pW
    (rs := [(145, 8)]) (al := [(.bin .add .W64 (.var 140) (.bin .mul .W64 (lo32 51) (.lit 8)), 13, 0)])
    (ro := [13])

/-- The words of `predict`'s loop: the stride (146) at 96, the arguments' `Vec` (capacity 150,
pointer 151 also at 424, length 152 also at 240), memory's cells' count (153), pages' pointer
(154) and count (155). -/
def plW : List Write :=
  pW ++ [⟨0, 104, 4, .var 146⟩, ⟨0, 1032, 8, .var 150⟩, ⟨0, 1040, 8, .var 151⟩,
    ⟨0, 1048, 8, .var 152⟩, ⟨0, 432, 8, .var 151⟩, ⟨0, 248, 8, .var 152⟩, ⟨0, 320, 8, .var 153⟩,
    ⟨0, 656, 8, .var 154⟩, ⟨0, 528, 8, .var 155⟩]

/-- `frame1`'s cell's words (region 13 from its byte 0): its word's limbs (159 to 161), count
(162), state (163). -/
def c1W : List Write :=
  [⟨13, 0, 8, .var 159⟩, ⟨13, 8, 8, .var 160⟩, ⟨13, 16, 8, .var 161⟩, ⟨13, 24, 4, .var 162⟩,
    ⟨13, 28, 1, .var 163⟩]

/-- `predict`'s loop over the offsets (`.LBB485_95`): RBP the offset (156), R14 `frame1`'s cell's
state byte (157); the cell (region 13, 32 bytes from `r14 - 28`). -/
def pl : Cut2 :=
  sc 704 ((.rbp, .var 156) :: (.r14, .var 157) :: a2R) (plW ++ c1W)
    (rs := [(158, 32)]) (al := [(.var 157, 13, 28)]) (ro := [13])

/-- `at2.fp + o` in `u32`: the offset's cell in iteration 2's frame. -/
def c2S : Sym := .un .trunc .W32 (.bin .add .W64 (lo32 105) (.var 156))

/-- The registers holding `frame1`'s cell: its word's limbs (RDX, RAX, RCX), count (R13), state
(RSI). -/
def c1R : List (Reg64 × Sym) :=
  [(.rdx, .var 159), (.rax, .var 160), (.rcx, .var 161), (.r13, lo32 162),
    (.rsi, .un (.zext .W8) .W32 (.un (.bytes 0 1) .W64 (.var 163)))]

/-- The cell `at2.fp + o` below the cells' count (directive 718): its page's pointer (region 14,
its word 164) and the cell (region 15). -/
def pc : Cut2 :=
  sc 718 ([(.rbp, .var 156), (.r14, .var 157), (.r8, c2S), (.rdi, .bin .shr .W32 c2S (.lit 16))] ++
      c1R ++ a2R) (plW ++ c1W ++ [⟨14, 0, 8, .var 164⟩])
    (rs := [(158, 32), (165, 8), (166, 32)])
    (al := [(.var 157, 13, 28),
      (.bin .add .W64 (.var 154) (.bin .mul .W64 (.bin .shr .W32 c2S (.lit 16)) (.lit 8)), 14, 0),
      (.bin .add .W64 (.var 164) (.bin .shl .W32 (.un (.zext .W16) .W32 c2S) (.lit 5)), 15, 0)])
    (ro := [13, 14, 15])

/-- The cell `at2.fp + o` past the cells' count (`.LBB485_100`): unwritten. -/
def pv : Cut2 :=
  sc 752 ([(.rbp, .var 156), (.r14, .var 157), (.r8, c2S), (.rdi, lo32 105)] ++ c1R ++ a2R)
    (plW ++ c1W) (rs := [(158, 32)]) (al := [(.var 157, 13, 28)]) (ro := [13])

def stops : List Nat := [44, 56, 98, 139, 180, 232, 259, 274, 287, 315, 339, 373, 392, 437, 490,
  517, 534, 549, 566, 583, 585, 605, 611, 625, 642, 647, 677, 704, 718, 752, 798, 895, 975, 985, 989, 1007, 1011, 1015, 1051, 1086, 1021, 1026, 1591, 1873, 4821, 4827, 4833, 4839, 4843]

end

sym_walk wHead := run code jt stops head.i head.S
sym_walk wW1 := run code jt stops w1.i w1.S
sym_walk wW2 := run code jt stops w2.i w2.S
sym_walk wA1m := run code jt stops a1m.i a1m.S
sym_walk wA1v := run code jt stops a1v.i a1v.S
sym_walk wA1q := run code jt stops a1q.i a1q.S
sym_walk wA1o := run code jt stops a1o.i a1o.S
sym_walk wA1u := run code jt stops a1u.i a1u.S
sym_walk wA1j := run code jt stops a1j.i a1j.S
sym_walk wF1m := run code jt stops f1m.i f1m.S
sym_walk wF1l := run code jt stops f1l.i f1l.S
sym_walk wW3 := run code jt stops w3.i w3.S
sym_walk wA2m := run code jt stops a2m.i a2m.S
sym_walk wA2v := run code jt stops a2v.i a2v.S
sym_walk wA2q := run code jt stops a2q.i a2q.S
sym_walk wA2o := run code jt stops a2o.i a2o.S
sym_walk wA2u := run code jt stops a2u.i a2u.S
sym_walk wA2j := run code jt stops a2j.i a2j.S
sym_walk wD0 := run code jt stops d0.i d0.S
sym_walk wDm := run code jt stops dm.i dm.S
sym_walk wDm2 := run code jt stops dm2.i dm2.S
sym_walk wDl := run code jt stops dl.i dl.S
sym_walk wDr := run code jt stops dr.i dr.S
sym_walk wDs := run code jt stops ds.i ds.S
sym_walk wDj := run code jt stops dj.i dj.S
sym_walk wP0 := run code jt stops p0.i p0.S
sym_walk wPl := run code jt stops pl.i pl.S
sym_walk wPc := run code jt stops pc.i pc.S
sym_walk wPv := run code jt stops pv.i pv.S

end ProverX64V3Clmul.Execute.SegRun.Top.Serial

