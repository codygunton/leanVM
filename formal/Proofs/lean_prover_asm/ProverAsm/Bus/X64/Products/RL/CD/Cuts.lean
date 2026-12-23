module

public import ProverAsm.Bus.X64.Products.RL.Cuts
public import ProverAsm.Bus.X64.Products.Ghosts

/-!
# `gkr::prove_products_with`'s cuts: `RL`'s vertical message, its setup and runs (parts c and d)

Part c (`fold_and_message`'s vertical path, the first tree's values at least `1024`, from
`.LBB384_719`, directive 6253, to `.LBB384_890`, 7429): per tree `t` (its state at `tb t`) the
vertical job's descriptor at `1216 + 40 t` (whether the tree is grouped, its values' pointer and
length, its runs' pointer and length), its groups' count halved (`⌈g / 2⌉`, `g` the state's count
at `+40`, else `⌈len / 64⌉`) at `1416 + 8 t`, then its groups' block (the `Vec` at `+48`): kept when
its capacity holds the halved count, else freed (`free`) and allocated anew by `posix_memalign` of
`1536` bytes a group, 64-aligned (`64` dangling when empty; `.LBB384_1064`, 8825, on overflow,
`.LBB384_1079`, 8893, on failure). The `free` after `posix_memalign` (7234, 7288, 7419) is dead:
the `Vec`'s capacity was just set to `0`.

Part d (7429 to 7659): the job's chunks (`Vec<(usize, usize)>`, one entry for each 32 groups of
each tree, `__rust_alloc` of `16 · max(4, n)` bytes, grown by `__rust_realloc` in the loop
`.LBB384_902`; panics `.LBB384_1078`, `_1080`, `_1158`, `_1159`, `_1079`), the challenge broadcast
at 1472, and each tree's runs `coarsen`ed (`gkr::coarsen`, at 1344, then copied to `672 + 24 t`),
up to part e's entry `ve` (7659).

A call whose return differs from its walk's other calls' (`Stop.RetOk`) is a stop of its own: the
`free`s (`cf0`, `cf1`, `cf2`) and tree 0's `coarsen` (`cc0`). The chunks' loop has a cut for each
next tree `k` (1 to 3), a literal, so that its read of the next count (`1416 + 8 k`) is a word.

Ghosts: tree `t`'s `1200 + 10 t + k`: `k = 0` to `4` its descriptor's words, `5` its halved
count, `7` its groups' block's pointer (`6` unused), `8` its count before halving; 1230 to 1232
`posix_memalign`'s status, block and bytes (1233 unused); `1700 + 10 t + i` tree `t`'s state's words
(`wSt`; `i = 7`, `8` its groups' `Vec`'s capacity and old block, which its `free` reads). Part d: 1300 to 1308 the
coarsened runs' `Vec`s, 1309 R13 from the chunks' loop on, 1310 to 1312 the chunks' `Vec`, 1313
to 1315 the challenge, 1316 and 1317 tree 0's runs at its `coarsen`; the chunks' loop: 1320 the
block, 1321 the groups left, 1324 the chunk's start, 1325 the length, 1326 the slot's offset plus
8, 1327 the capacity, 1328 and 1329 the grown block and capacity, 1330 the slot's region (1322
and 1323 unused).
-/

namespace ProverAsm.Bus.X64.Products

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

namespace RL.CD

open R BIN RL

/-- `c` with its calls' return directive `n` (a walk's call leaves all return there, `Stop.RetOk`). -/
def withRet (c : Cut2) (n : Nat) : Cut2 := { c with ret := n }

/-- Tree `t`'s ghost `k`. -/
def g (t k : Nat) : Sym := v (1200 + 10 * t + k)

/-- Tree `t`'s descriptor at `1216 + 40 t`. -/
def wDesc (t : Nat) : List Write :=
  (List.range 5).map fun k => ⟨8, 1216 + 40 * t + 8 * k, 8, g t k⟩

/-- The halved counts at 1416. -/
def wH : List Write := (List.range 3).map fun t => ⟨8, 1416 + 8 * t, 8, g t 5⟩

/-- The words of part c: the `SplitEq`, the descriptors, the halved counts. -/
def wC : List Write := wSE ++ wDesc 0 ++ wDesc 1 ++ wDesc 2 ++ wH

/-- Before the chunks: tree 0's runs at 160 and 224 too. -/
def wC0 : List Write := wC ++ [⟨8, 160, 8, g 0 3⟩, ⟨8, 224, 8, g 0 4⟩]

/-- Tree `t`'s groups' block's length (its capacity and pointer are written only when it is
allocated anew: the pointer is carried in a register or at 2312, the capacity is not). -/
def grp (t : Nat) : List Write := [⟨8, tb t + 64, 8, g t 5⟩]

/-- Tree `t`'s groups' block emptied before `posix_memalign`. -/
def grp0 (t : Nat) : List Write :=
  [⟨8, tb t + 48, 8, .lit 0⟩, ⟨8, tb t + 56, 8, .lit 64⟩, ⟨8, tb t + 64, 8, .lit 0⟩]

/-- The halved counts in R14, R13, RBX. -/
def hR : List (Reg64 × Sym) := [(.r14, g 0 5), (.r13, g 1 5), (.rbx, g 2 5)]

/-- `posix_memalign`'s status (EAX), bytes (R15), block (at 672). -/
def pmR : List (Reg64 × Sym) := [(.rax, v 1230), (.r15, v 1232)]
def pmW : List Write := [⟨8, 672, 8, v 1231⟩]

/-- The trees' states (`wTrees 0`) but the groups' `Vec`s (capacity and pointer, `tb t + 48`, `+ 56`)
of the trees before `k`, whose old blocks are freed or kept by then. -/
def wSt (k : Nat) : List Write :=
  (wTrees 0).filter fun w => (List.range k).all fun t => w.off != tb t + 48 && w.off != tb t + 56

/-- **Part c's entry** (`.LBB384_719`'s body, 6253), from part a's `eqA`: the trees' states too
(`wTrees 0`), which the `free`s read. -/
def c0 : Cut2 := cutL 6253 [] (wSE ++ wTrees 0)

/-- The counts before halving (`.LBB384_721`, 6312; ghosts `1200 + 10 t + 8`), RSI `2^63`, the
descriptors written, the trees' states. -/
def h721 : Cut2 :=
  cutL 6312 [(.r14, g 0 8), (.r13, g 1 8), (.rbx, g 2 8), (.rsi, .lit 9223372036854775808)]
    (wSE ++ wDesc 0 ++ wDesc 1 ++ wDesc 2 ++ [⟨8, 160, 8, g 0 3⟩, ⟨8, 224, 8, g 0 4⟩] ++ wTrees 0)

/-- Tree 0: after the old block's `free` (`.LBB384_724`, 6335). -/
def fr0 : Cut2 := withRet (cutL 6335 hR (wC0 ++ wSt 1)) 6352

/-- The old block's `free` (6334, 7248, 7306), a stop of its own: RAX the groups' capacity, RDI
their block, the tree's state's words (ghosts `1700 + 10 t + 7`, `+ 8`). -/
def cf0 : Cut2 := withRet (cutL 6334 (hR ++ [(.rax, v 1707), (.rdi, v 1708)]) (wC0 ++ wSt 0)) 6335

/-- Tree 0: after `posix_memalign` (6352). -/
def pm0 : Cut2 := cutL 6352 (hR ++ pmR) (wC0 ++ grp0 0 ++ pmW ++ wSt 1)

/-- Tree 1: after the old block's `free` (`.LBB384_863`, 7249): R12 tree 0's block. -/
def fr1 : Cut2 := withRet (cutL 7249 (hR ++ [(.r12, g 0 7)]) (wC0 ++ grp 0 ++ wSt 2)) 7267

/-- Tree 1's old block's `free` (7248). -/
def cf1 : Cut2 :=
  withRet (cutL 7248 (hR ++ [(.r12, g 0 7), (.rax, v 1717), (.rdi, v 1718)]) (wC0 ++ grp 0 ++ wSt 1)) 7249

/-- Tree 1: after `posix_memalign` (7267): tree 0's block at 96. -/
def pm1 : Cut2 := cutL 7267 (hR ++ pmR) (wC0 ++ grp 0 ++ grp0 1 ++ [⟨8, 96, 8, g 0 7⟩] ++ pmW ++ wSt 2)

/-- Tree 2: after the old block's `free` (`.LBB384_878`, 7307): tree 1's block at 48. -/
def fr2 : Cut2 :=
  withRet (cutL 7307 (hR ++ [(.r12, g 0 7)]) (wC0 ++ grp 0 ++ grp 1 ++ [⟨8, 48, 8, g 1 7⟩] ++ wSt 3)) 7325

/-- Tree 2's old block's `free` (7306). -/
def cf2 : Cut2 :=
  withRet (cutL 7306 (hR ++ [(.r12, g 0 7), (.rax, v 1727), (.rdi, v 1728)])
    (wC0 ++ grp 0 ++ grp 1 ++ [⟨8, 48, 8, g 1 7⟩] ++ wSt 2))
    7307

/-- Tree 2: after `posix_memalign` (7325). -/
def pm2 : Cut2 :=
  cutL 7325 (hR ++ pmR)
    (wC0 ++ grp 0 ++ grp 1 ++ grp0 2 ++ [⟨8, 48, 8, g 1 7⟩, ⟨8, 96, 8, g 0 7⟩] ++ pmW ++ wSt 3)

/-- The three groups' blocks. -/
def wG : List Write := grp 0 ++ grp 1 ++ grp 2

/-- **Part d's entry** (`.LBB384_890`, 7429): R12, RCX, RAX the three blocks, RSI `2^63`. -/
def d0 : Cut2 := withRet (
  cutL 7429 (hR ++ [(.r12, g 0 7), (.rcx, g 1 7), (.rax, g 2 7), (.rsi, .lit 9223372036854775808)])
    (wC0 ++ wG ++ wSt 3)) 7500

/-- The chunks' words: the blocks at 2312, the bounds at 160 (`2^60 - 1`) and 224 (`2^63 - 8`). -/
def wD : List Write :=
  wC ++ wG ++ [⟨8, 2312, 8, g 0 7⟩, ⟨8, 2320, 8, g 1 7⟩, ⟨8, 2328, 8, g 2 7⟩,
    ⟨8, 160, 8, .lit 1152921504606846975⟩, ⟨8, 224, 8, .lit 9223372036854775800⟩]

/-- The chunks' registers after `__rust_alloc`: RAX the block (1320), RBX the groups left, R12 the
next tree `k` (1 to 3), R13 the tree `k - 1`, R14 the capacity. -/
def alR (k : Nat) : List (Reg64 × Sym) :=
  [(.rax, v 1320), (.rbx, v 1321), (.r12, .lit k), (.r13, .lit (k - 1)), (.r14, v 1327)]

/-- After `__rust_alloc` of the chunks (7500). -/
def chA (k : Nat) : Cut2 := cutL 7500 (alR k) wD

/-- The block not null (7502): its first slot own region 1, born. -/
def chB (k : Nat) : Cut2 := cutL 7502 (alR k) wD [(1330, 16)] [(v 1320, own 1, 0)] (born := [own 1])

/-- The chunks' loop (`.LBB384_902`, 7526): RAX and RDI the block, RDX the chunk's start, R8 the
length, R9 the next slot's offset plus 8 (the slot own region 1, born). -/
def chL (k : Nat) : Cut2 := withRet (
  cutL 7526 [(.rax, v 1320), (.rdi, v 1320), (.rbx, v 1321), (.r12, .lit k), (.r13, .lit (k - 1)),
      (.rdx, v 1324), (.r8, v 1325), (.r9, v 1326), (.r14, v 1327)] wD
    [(1330, 16)] [(.bin .add .W64 (v 1320) (v 1326), own 1, 8)] (born := [own 1])) 7597

/-- The growth's spills: the groups left, the tree, the next tree, the chunk's start, the old
block. -/
def wGr (k : Nat) : List Write :=
  wD ++ [⟨8, 40, 8, v 1321⟩, ⟨8, 48, 8, .lit (k - 1)⟩, ⟨8, 96, 8, .lit k⟩, ⟨8, 56, 8, v 1324⟩,
    ⟨8, 128, 8, v 1320⟩]

/-- After `__rust_realloc` (7597): RAX the grown block (1328), RBX its capacity (1329), R12 the
length, R13 the slot's offset. -/
def chG (k : Nat) : Cut2 :=
  cutL 7597 [(.rax, v 1328), (.rbx, v 1329), (.r12, v 1325), (.r13, v 1326)] (wGr k)

/-- The grown block not null (`.LBB384_900`, 7509): its next slot own region 1, born. -/
def chN (k : Nat) : Cut2 :=
  cutL 7509 [(.rax, v 1328), (.rbx, v 1329), (.r12, v 1325), (.r13, v 1326)] (wGr k)
    [(1330, 16)] [(.bin .add .W64 (v 1328) (v 1326), own 1, 8)] (born := [own 1])

/-- The challenge broadcast at 1472 (`1472 + 32 j + 8 l`, and again from 1568). -/
def wB : List Write :=
  ((List.range 6).flatMap fun j => (List.range 4).map fun l =>
    (⟨8, 1472 + 32 * j + 8 * l, 8, v (1313 + j % 3)⟩ : Write))

/-- From the `coarsen`s on: the descriptors, counts, blocks, the chunks' `Vec` at 648, the
broadcast. -/
def wE : List Write :=
  wC ++ wG ++ [⟨8, 2312, 8, g 0 7⟩, ⟨8, 2320, 8, g 1 7⟩, ⟨8, 2328, 8, g 2 7⟩,
    ⟨8, 648, 8, v 1310⟩, ⟨8, 656, 8, v 1311⟩, ⟨8, 664, 8, v 1312⟩] ++ wB

/-- A `Vec`'s three words at `o`, ghosts from `k`. -/
def vecW (o k : Nat) : List Write := [⟨8, o, 8, v k⟩, ⟨8, o + 8, 8, v (k + 1)⟩, ⟨8, o + 16, 8, v (k + 2)⟩]

/-- After tree 0's `coarsen` (7629): its result at 1344. -/
def co0 : Cut2 := withRet (cutL 7629 [(.r13, v 1309), (.r15, .lit 0)] (wE ++ vecW 1344 1300)) 7640

/-- Tree 0's `coarsen` (7628), a stop of its own: RSI, RDX its runs (1316, 1317). -/
def cc0 : Cut2 :=
  withRet (cutL 7628 [(.r13, v 1309), (.r15, .lit 0), (.rdi, .ptr 8 1344), (.rsi, v 1316), (.rdx, v 1317)] wE) 7629

/-- After tree 1's (7640): tree 0's at 672 and 992. -/
def co1 : Cut2 :=
  withRet (cutL 7640 [(.r13, v 1309), (.r15, .lit 1)] (wE ++ vecW 672 1300 ++ vecW 992 1300 ++ vecW 1344 1303)) 7652

/-- After tree 2's (7652). -/
def co2 : Cut2 :=
  cutL 7652 [(.r13, v 1309), (.r15, .lit 2)] (wE ++ vecW 672 1300 ++ vecW 696 1303 ++ vecW 992 1303 ++ vecW 1344 1306)

/-- Part e's entry's words (7659, after the three `coarsen`s): the coarsened runs at `672 + 24 t`
(1300 to 1308), the last at 992 and 1344. -/
def wVe : List Write :=
  wE ++ vecW 672 1300 ++ vecW 696 1303 ++ vecW 720 1306 ++ vecW 992 1306 ++ vecW 1344 1306

/-- **Part e's entry** (7659): `IN_TASK`'s byte clear (`cutD`'s, `task` `0`: the dispatch has not
begun), R13 the chunks' loop's left-over (1309); its walk's call, `TOPOLOGY`'s initialization,
returns to 8531. -/
def ve : Cut2 := withRet (cutD 7659 [(.r13, v 1309)] wVe (task := .lit 0)) 8531

/-! ### The edges' ghosts, read off a leaf (`srcσ`) -/

/-- The halved counts. -/
def gsH : List (Nat × Src) := [(1205, .reg .r14), (1215, .reg .r13), (1225, .reg .rbx)]

/-- Into `h721`: the descriptors, the counts before halving. -/
def gs721 : List (Nat × Src) :=
  ((List.range 3).flatMap fun t => (List.range 5).map fun k => (1200 + 10 * t + k, .word (1216 + 40 * t + 8 * k))) ++
    [(1208, .reg .r14), (1218, .reg .r13), (1228, .reg .rbx)]

/-- Into `pm0`, `fr1`, `pm1`, `fr2`, `pm2`, `d0`. -/
def gsPm0 : List (Nat × Src) := gsH ++ [(1232, .reg .r15)]
def gsFr1 : List (Nat × Src) := gsH ++ [(1207, .reg .r12)]
def gsPm1 : List (Nat × Src) := gsH ++ [(1207, .word 96), (1232, .reg .r15)]
def gsFr2 : List (Nat × Src) := gsH ++ [(1207, .reg .r12), (1217, .word 48)]
def gsPm2 : List (Nat × Src) := gsH ++ [(1207, .word 96), (1217, .word 48), (1232, .reg .r15)]
def gsCf0 : List (Nat × Src) := gsH
def gsCf1 : List (Nat × Src) := gsFr1
def gsCf2 : List (Nat × Src) := gsFr2
def gsD0 : List (Nat × Src) := gsH ++ [(1207, .reg .r12), (1217, .reg .rcx), (1227, .reg .rax)]

/-- Into `chA k`, `chL k`, `chG k`, `co0`. -/
def gsAl : List (Nat × Src) := [(1321, .reg .rbx), (1327, .reg .r14)]
def gsLp : List (Nat × Src) :=
  [(1320, .reg .rax), (1321, .reg .rbx), (1324, .reg .rdx), (1325, .reg .r8), (1326, .reg .r9), (1327, .reg .r14)]
def gsGr : List (Nat × Src) :=
  [(1329, .reg .rbx), (1325, .reg .r12), (1326, .reg .r13), (1321, .word 40), (1324, .word 56), (1320, .word 128)]
def gsCo : List (Nat × Src) :=
  [(1309, .reg .r13), (1310, .word 648), (1311, .word 656), (1312, .word 664), (1313, .word 1472),
    (1314, .word 1504), (1315, .word 1536)]

/-- Into `cc0`: the runs. -/
def gsCc : List (Nat × Src) := gsCo ++ [(1316, .reg .rsi), (1317, .reg .rdx)]

/-- The ranges the leaves write: the local area, its return slot, a chunk's slot. -/
def lims : List (Nat × Nat × Nat) := [(8, 0, 3072), (9, 0, 8), (own 1, 0, 16)]

/-- Parts c's and d's cuts. -/
def cdCuts : List Cut2 := [c0, h721, cf0, fr0, pm0, cf1, fr1, pm1, cf2, fr2, pm2, d0] ++
    ([1, 2, 3].flatMap fun k => [chA k, chB k, chL k, chG k, chN k]) ++ [cc0, co0, co1, co2]

/-- Their stops: the cuts, part e's entry, the panics' calls of `handle_error` (8896, 8906; `panicSites`),
and the chunks' failed growth (`.LBB384_1080`, 8898), which writes the error through the pointer at
640 before its call. -/
def stopsCD : List Nat :=
  [6253, 6312, 6334, 6335, 7248, 7306, 7628, 6352, 7249, 7267, 7307, 7325, 7429, 7500, 7502, 7526, 7597, 7509, 7629, 7640, 7652, 7659,
    8896, 8906, 8898]

end RL.CD

end

end ProverAsm.Bus.X64.Products
