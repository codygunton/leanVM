module

public import ProverAsm.Bus.X64.Products.CH.Cuts
public import ProverAsm.Bus.X64.LayoutTables.Pair.Cuts

/-!
# `gkr::prove_products_with`'s cuts: `RL`, the round loop

`for round in first..round_count` (`gkr.rs:892–914`), inlined from `.LBB384_589` (directive 5159)
to its back edge (`jne .LBB384_589`, 8497) and its exit to `CH` (`jmp .LBB384_335`, 8498): per
round the batched message's four coefficients by `ProverState::add_scalar`, the challenge sampled
(inlined: the ground taken, else `duplex`) and pushed on the round point (`2184`: its cap,
pointer, length; `grow_one` when full), then either the next message
(`fold_and_message`: `SplitEq::new` by `eq_table`, `leave_groups`, the scalar or the vertical
kernels and their dispatches) or, in the last round, the trees' `fold` (`.LBB384_606`). RBX holds
`round` at the head, `2864(%rsp)` `round + 1`, `2880(%rsp)` `round_count`.

`RL` also owns the out-of-line extension of the point by the round point in `CH`
(`.LBB384_1034`, directives 8643–8662: `do_reserve_and_handle`, then `memcpy`, back at `ch368` or
`ch369`); the stubs before it (8603–8642) are `QuaternaryLayerState::new`'s, `Q`'s.

Every cut is `BIN.cutB`'s (R13 `2^59`) with `BIN.wLoop`'s words and the `ProverState` (own region
0, `R.psR`); the other words are the invariants'. The cuts of the round's transcript part:

- `rl` (5159): RBX `round`;
- `bt j` (`.LBB384_590`, 5277), the batch's turn `j < 4` (RCX `24 j`): the messages' sum so far
  (XMM3, RAX), `lambda`'s products (XMM0 to XMM2), the reduction table `.LCPI384_6` (XMM11);
- `asR` (5391, 5394, 5397, 5400), after each `add_scalar` of the four coefficients: R14 `ps`;
- `dx` (`.LBB384_598`, 5414), the challenge at `2256` (inline or after `duplex`);
- `pu` (`.LBB384_600`, 5420; `grow_one` returns here): the round point's pointer and length, its
  slot (own region 1, born);
- `eqr` (5454), after `eq_table` of the point's tail;
- `ft t` (`.LBB384_608`, 5485), the last round's fold of tree `t` (RBX `104 t`).

Ghosts: 280 `round`; 281 to 289 the batch's registers; 290 to 292 the round point's length,
pointer and slot; 293 to 295 `eq_table`'s arguments; 281 to 283 also the `CH` stub's registers;
1700 to 1729 the trees' states' words (`wTrees 0`, on the cuts from `rl` to `eqA`; the edges into
`rl` set them, the others keep them); 300 to 329 the last round's fold; 330 to 345 its dispatch; from 380 a walk's divisions' quotients
and remainders (`afterDiv`).
-/

namespace ProverAsm.Bus.X64.Products

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

namespace RL

open R BIN

/-- The directive the calls of the walk from RL's cut at `i` return to (`Cut2.ret`; `0` where the
walk makes no call). -/
def retOf (i : Nat) : Nat :=
  ([(5277, 5391), (5391, 5394), (5394, 5397), (5397, 5400), (5400, 5414), (5414, 5420), (5420, 5454),
    (5454, 5468), (5485, 5495), (5495, 5514), (5532, 5546), (5556, 5590), (5591, 5595), (5616, 5658),
    (5769, 5772), (5840, 5887), (5897, 6062), (5914, 6062), (6062, 6077), (6087, 6105), (6106, 6108),
    (6109, 6111), (6112, 6114), (6115, 6118), (6122, 6124), (6130, 6133), (6137, 6139), (6144, 6152),
    (6156, 6164), (6168, 6171), (6176, 6179), (6228, 6237), (6237, 6359), (6359, 6361), (6361, 6363),
    (8350, 8356), (8356, 8362), (8362, 8368), (8368, 8374), (8374, 8388), (8388, 8398), (8398, 8402),
    (8402, 8421), (8421, 8431), (8431, 8435), (8435, 8454), (8454, 8464), (8464, 8468), (8474, 8480),
    (8480, 8486), (8486, 8492), (8643, 8650), (8650, 8658)] : List (Nat × Nat)).lookup i |>.getD 0

/-- A cut of `RL`: `BIN.cutB`'s, the loop's words, the `ProverState`, then `rs` from own region 1;
its calls return to `retOf i`; `IN_TASK`'s byte `task`. -/
def cutL (i : Nat) (regs : List (Reg64 × Sym)) (words : List Write := []) (rs : List (Nat × Nat) := [])
    (al : List (Sym × Nat × Int) := []) (ro born : List Nat := []) (dirty : List (Nat × Nat × Nat) := [])
    (task : Sym := .lit 0) : Cut2 :=
  cutB i regs (wLoop ++ words) (psR ++ rs) (psA ++ al) ro born (retOf i) dirty task

/-- Tree `t`'s state's offset in the local area (`1808 + 104 t`). -/
def tb (t : Nat) : Nat := 1808 + 104 * t

/-- Tree `t`'s state. -/
def tp (t : Nat) : Sym := .ptr 8 (tb t)

/-- The offsets of a tree's state's words that the round's message carries: the values' `Vec`, the
runs' `Vec`, the width, the groups' `Vec`'s capacity and pointer. -/
def stOffs : List Nat := [0, 8, 16, 72, 80, 88, 96, 48, 56]

/-- The states of trees `k` to 2: tree `t`'s word at `tb t + o` the ghost `1700 + 10 t + i`, `i` the
index of `o` in `stOffs`. -/
def wTrees (k : Nat) : List Write :=
  ((List.range 3).filter (k ≤ ·)).flatMap fun t =>
    stOffs.zipIdx.map fun (o, i) => ⟨8, tb t + o, 8, v (1700 + 10 * t + i)⟩

/-- The round, in RBX. -/
def rd : Reg64 × Sym := (.rbx, v 280)

/-- `.LCPI384_6`'s two words (region 16), the reduction table. -/
def lcpi6 : List Sym := ((constW 10).filter (·.r == 16)).map (·.v)

/-- The batch's turn `j`. -/
def bt (j : Nat) : Cut2 :=
  { cutL 5277 [rd, (.rcx, .lit (24 * j)), (.rax, v 281)] (wTrees 0) with
    vregs := [(.mm0, [v 282, v 283]), (.mm1, [v 284, v 285]), (.mm2, [v 286, v 287]),
      (.mm3, [v 288, v 289]), (.mm11, lcpi6)] }

/-- After an `add_scalar` of a coefficient (back at `i`). -/
def asR (i : Nat) : Cut2 := cutL i [rd, (.r14, v 3)] (wTrees 0)

/-- The challenge at `2256`. -/
def dx : Cut2 := cutL 5414 [rd] (wTrees 0)

/-- The round point's pointer and length (`2192`, `2200`), the slot at its end (own region 1, born). -/
def pu : Cut2 :=
  cutL 5420 [rd, (.r14, v 290)] ([⟨8, 2192, 8, v 291⟩, ⟨8, 2200, 8, v 290⟩] ++ wTrees 0) [(292, 24)]
    [(LayoutTables.Pair.slotAt 291 290, own 1, 0)] (born := [own 1])


/-- The last round's fold of tree `t`. -/
def ft (t : Nat) : Cut2 := cutL 5485 [(.rbx, .lit (104 * t))]

/-- The transcript part's stops: its cuts, the next ones, the panic `.LBB384_1109` (9091). -/
def stopsA : List Nat := [5159, 5277, 5391, 5394, 5397, 5400, 5414, 5420, 5454, 5468, 5485, 6184, 9091]

/-! ### The last round's fold of tree `t` (`tree.fold(challenge)`, `gkr.rs:911`)

`leave_groups`, the new values' block (`__rust_alloc`, 24 bytes a value, `8` when empty), the
identity's runs halved (`(lo - lo / 2, hi / 2)`, the empty ones dropped: a first loop to the first
kept run, `malloc(64)`, a second loop pushing onto the `Vec` at `1472`, through
`__rust_realloc`/`__rust_alloc` when full), `fold_scalar`'s windows (serial below `16384` values,
else the `chunks_mut` job's dispatch), the four values left over, the old values' and runs' frees. -/

/-- After `eq_table` of the point's tail: R12 the tail, R14 its length, R15 `loBits`; the trees'
states (`wTrees 0`, as from `rl` on), which part c's frees read. -/
def eqr : Cut2 := cutL 5454 [(.r12, v 293), (.r14, v 294), (.r15, v 295)] (wTrees 0)

/-- The values' length after `leave_groups` (304). -/
def n : Sym := v 304

/-- The values left over, `n & 4` (as the code computes it: on the low 32 bits). -/
def rem : Sym := .bin .and .W32 (.un .trunc .W32 n) (.lit 4)

/-- The groups of eight, `n / 8`. -/
def q8 : Sym := .bin .shr .W64 n (.lit 3)

/-- The folded values of the groups, `4 (n / 8)`. -/
def half : Sym := .bin .mul .W64 q8 (.lit 4)

/-- The folded values, `4 (n / 8) + (n & 4)`. -/
def nn : Sym := .bin .add .W64 rem half

/-- The new block's bytes, `24 nn` as `8 nn + 16 nn`. -/
def nnB : Sym := .bin .add .W64 (.bin .mul .W64 nn (.lit 8)) (.bin .mul .W64 (.bin .mul .W64 nn (.lit 8)) (.lit 2))

/-- The challenge's copy at 1216 (300 to 302). -/
def wCh : List Write := [⟨8, 1216, 8, v 300⟩, ⟨8, 1224, 8, v 301⟩, ⟨8, 1232, 8, v 302⟩]

/-- The state's values after `leave_groups`: capacity (327), pointer (326), length. -/
def wV (t : Nat) : List Write := [⟨8, tb t, 8, v 327⟩, ⟨8, tb t + 8, 8, v 326⟩, ⟨8, tb t + 16, 8, n⟩]

/-- The fold's words from the new block's size on. -/
def wF (t : Nat) : List Write :=
  wCh ++ wV t ++ [⟨8, 40, 8, rem⟩, ⟨8, 96, 8, nn⟩, ⟨8, 464, 8, half⟩, ⟨8, 128, 8, q8⟩, ⟨8, 160, 8, n⟩,
    ⟨8, 56, 8, .lit (104 * t)⟩]

/-- From the runs' loops on: the runs' `Vec`'s address, the state, the new block (303). -/
def wFj (t : Nat) : List Write :=
  wF t ++ [⟨8, 1440, 8, .ptr 8 (tb t + 72)⟩, ⟨8, 224, 8, tp t⟩, ⟨8, 48, 8, v 303⟩]

/-- From the fold on: the halved runs' `Vec` at 1472 (317, 315, 316: capacity, pointer, length) and
`fold_scalar`'s environment (2128: the runs and the state with the challenge; 2448 its address). -/
def wJ (t : Nat) : List Write :=
  wFj t ++ [⟨8, 1472, 8, v 317⟩, ⟨8, 1480, 8, v 315⟩, ⟨8, 1488, 8, v 316⟩, ⟨8, 1680, 8, tp t⟩,
    ⟨8, 1688, 8, .ptr 8 1216⟩, ⟨8, 2128, 8, .ptr 8 1472⟩, ⟨8, 2136, 8, .ptr 8 1680⟩,
    ⟨8, 2448, 8, .ptr 8 2128⟩]

/-- After `leave_groups`: R14 the state. -/
def lg (t : Nat) : Cut2 := cutL 5495 [(.rbx, .lit (104 * t)), (.r14, tp t)] (wCh ++ wV t)

/-- After `__rust_alloc` of the new block: RAX it (303), R15 its bytes. -/
def al (t : Nat) : Cut2 := cutL 5514 [(.rax, v 303), (.r14, tp t), (.r15, nnB)] (wF t)

/-- The block (303, or the dangling `8`) in R12. -/
def j613 (t : Nat) : Cut2 := cutL 5520 [(.r12, v 303), (.r14, tp t)] (wF t)

/-- The first runs' loop's head (`.LBB384_614`): RAX the bytes left (305), RCX the run (306), RDX
the end (307). -/
def h1 (t : Nat) : Cut2 := cutL 5529 [(.rax, v 305), (.rcx, v 306), (.rdx, v 307), (.r12, v 303)] (wFj t)

/-- Its body: the run (own region 1, read-only). -/
def b1 (t : Nat) : Cut2 :=
  cutL 5532 [(.rax, v 305), (.rcx, .ptr (own 1) 0), (.rdx, v 307), (.r12, v 303)] (wFj t) [(306, 16)]
    (ro := [own 1])

/-- The first kept run (311, 312) and the next (313), the end at 336 (314). -/
def kR : List (Reg64 × Sym) := [(.r14, v 311), (.r15, v 312), (.rbx, v 313), (.r12, v 303)]

/-- After `malloc(64)`: RAX the runs' block (310). -/
def pm (t : Nat) : Cut2 := cutL 5546 ((.rax, v 310) :: kR) (wFj t ++ [⟨8, 336, 8, v 314⟩])

/-- The block (own region 1, born). -/
def bk (t : Nat) : Cut2 :=
  cutL 5548 ((.rax, .ptr (own 1) 0) :: kR) (wFj t ++ [⟨8, 336, 8, v 314⟩]) [(310, 64)] (born := [own 1])

/-- The runs' `Vec` being built: RAX its pointer (315), RDI its length (316), RSI its capacity (317). -/
def vR : List (Reg64 × Sym) := [(.rax, v 315), (.rdi, v 316), (.rsi, v 317), (.rdx, v 314)]

/-- The second runs' loop's head (`.LBB384_618`): RBX the run (318). -/
def h2 (t : Nat) : Cut2 := cutL 5553 ((.rbx, v 318) :: vR) (wFj t ++ [⟨8, 336, 8, v 314⟩])

/-- Its body: the run (own region 1, read-only). -/
def b2 (t : Nat) : Cut2 :=
  cutL 5556 ((.rbx, .ptr (own 1) 0) :: vR) (wFj t ++ [⟨8, 336, 8, v 314⟩]) [(318, 16)] (ro := [own 1])

/-- The run to push (321, 322) and the next (323). -/
def pR : List (Reg64 × Sym) := [(.r12, v 321), (.r15, v 322), (.r14, v 323)]

/-- After the growth (`__rust_realloc` back at 5590, `__rust_alloc` at 5595): RAX the new pointer
(319), RBX the new capacity (320); the old pointer, capacity, length and the new size kept. -/
def gr (t i : Nat) : Cut2 :=
  cutL i ([(.rax, v 319), (.rbx, v 320)] ++ pR)
    (wFj t ++ [⟨8, 336, 8, v 314⟩, ⟨8, 2856, 8, v 315⟩, ⟨8, 2872, 8, v 317⟩, ⟨8, 2848, 8, v 316⟩,
      ⟨8, 2840, 8, .bin .shl .W64 (v 320) (.lit 4)⟩])

/-- `__rust_alloc`'s block (`.LBB384_624`, 5591), the first growth: RCX the new size. -/
def ga (t : Nat) : Cut2 :=
  cutL 5591 ([(.rbx, v 320), (.rcx, .bin .shl .W64 (v 320) (.lit 4))] ++ pR)
    (wFj t ++ [⟨8, 336, 8, v 314⟩, ⟨8, 2856, 8, v 315⟩, ⟨8, 2872, 8, v 317⟩, ⟨8, 2848, 8, v 316⟩,
      ⟨8, 2840, 8, .bin .shl .W64 (v 320) (.lit 4)⟩])

/-- The push (`.LBB384_627`): the slot at the pointer plus `16 ·` the length (own region 1, born). -/
def st (t : Nat) : Cut2 :=
  cutL 5601 (vR ++ pR) (wFj t ++ [⟨8, 336, 8, v 314⟩]) [(324, 16)]
    [(.bin .add .W64 (v 315) (.bin .shl .W64 (v 316) (.lit 4)), own 1, 0)] (born := [own 1])

/-- The runs' join (`.LBB384_630`). -/
def jn (t : Nat) : Cut2 := cutL 5616 [(.rax, v 315), (.rsi, v 317), (.rdi, v 316), (.r12, v 303)] (wFj t)

/-- The fold's registers: the state, the block, the folded values of the groups, `n`. -/
def fR (t : Nat) : List (Reg64 × Sym) := [(.rbx, tp t), (.r12, v 303), (.r14, half), (.r15, n)]

/-- After the fold: `wJ` but the groups at 128 (the dispatch's panic flag's on its path). -/
def wK (t : Nat) : List Write := (wJ t).filter fun w => !(w.r == 8 && w.off == 128)

/-- After the serial `fold_scalar` window (5658), and the fold's join (`.LBB384_679`, 5897). -/
def sr (t i : Nat) : Cut2 := cutL i (fR t) (wK t)

/-- The values left over's index, `n & !7` (as the code computes it, by `2^59 - 8`). -/
def idx : Sym := .bin .and .W64 n (.lit 576460752303423480)

/-- `3 x`, as the code computes it. -/
def x3 (x : Sym) : Sym := .bin .add .W64 x (.bin .mul .W64 x (.lit 2))

/-- The old value `idx + k`'s address, `v326 + 8 · 3 (idx + k)` as the code computes it. -/
def oldAt (k : Nat) : Sym :=
  .bin .add .W64 (v 326) (.bin .mul .W64 (x3 (if k = 0 then idx else .bin .add .W64 idx (.lit k))) (.lit 8))

/-- The four values left over (`.LBB384_679`'s tail, 5914): the old ones at `idx` (own region 1,
read-only; one alias per value, `24 k` into it), the new ones' slots at `half` (own region 2, born);
RDI, RDX, RAX the next indices. -/
def vt (t : Nat) : Cut2 :=
  cutL 5914 (fR t |>.filter (·.1 != .r15) |>.append [(.r15, idx), (.rdi, .bin .add .W64 idx (.lit 1)),
      (.rdx, .bin .add .W64 idx (.lit 2)), (.rax, .bin .add .W64 idx (.lit 3))]) (wK t) [(328, 96), (329, 96)]
    ((List.range 4).map (fun k => (oldAt k, own 1, (24 * k : Int))) ++
      [(.bin .add .W64 (v 303) (.bin .mul .W64 (x3 half) (.lit 8)), own 2, 0)]) [own 1] [own 2]

/-- After the old values' `free` (`.LBB384_690`, 6062). -/
def fr1 (t : Nat) : Cut2 := cutL 6062 [(.rbx, tp t), (.r12, v 303)] (wK t)

/-- After the old runs' `free` (6077): the new values' header and the runs' `Vec` at 672. -/
def fr2 (t : Nat) : Cut2 :=
  cutL 6077 [] ((wK t).filter (fun w => w.off != tb t && w.off != tb t + 8 && w.off != tb t + 16) ++ [⟨8, tb t, 8, nn⟩, ⟨8, tb t + 8, 8, v 303⟩, ⟨8, tb t + 16, 8, nn⟩,
    ⟨8, 672, 8, v 317⟩, ⟨8, 680, 8, v 315⟩, ⟨8, 688, 8, v 316⟩])

/-! ### The fold's dispatch (`fold_scalar`'s `chunks_mut` job, at least `16384` values, 5635)

`TOPOLOGY`'s threads (initialized out of line, `.LBB384_698`, `_699`), the chunks' size
`clamp(⌈q8 / 16 threads⌉, 64, 1024)` (1416) and count (R12) by divisions (a walk goes on through
them, `afterDiv`), the job at 648 (`992`: the environment at 2312, the slices at 672), `IN_TASK`
set (else `.LBB384_1104`); with one chunk or one thread the serial windows (`.LBB384_670`), else
`POOL` (initialized out of line, `_700`), its mutex at 536 (`lock_contended` out of line), the job
published at 512, the sleepers woken (`.LBB384_694`, `futex` wakes), `drain`, the workers awaited
(`.LBB384_655`, `_657`), the result's mutex at 544, its payload taken (552, 560; `resume_unwind`
unless empty), both mutexes released (`futex` wakes out of line), `IN_TASK` cleared (`.LBB384_678`). -/

/-- A cut of the dispatch: `IN_TASK`'s byte (`cut3`'s region 24) `task`, set (`1`) from 5721 on. -/
def cutD (i : Nat) (regs : List (Reg64 × Sym)) (words : List Write) (rs : List (Nat × Nat) := [])
    (al : List (Sym × Nat × Int) := []) (ro born : List Nat := []) (task : Sym := .lit 1) : Cut2 :=
  cutL i regs words rs al ro born (task := task)

/-- A cut of the dispatch from `POOL`'s load on: also the `Pool` (own region 1, ghost 331, 640
bytes, born and dirty throughout: an inherited region's born flag is the source's; its base the
loaded word, which the edge into `pb` sets), then `rs` from own region 2. -/
def cutP (i : Nat) (regs : List (Reg64 × Sym)) (words : List Write) (rs : List (Nat × Nat) := [])
    (al : List (Sym × Nat × Int) := []) (ro born : List Nat := []) : Cut2 :=
  cutL i regs words ((331, 640) :: rs) al ro (own 1 :: born) [(own 1, 0, 640)] (.lit 1)

/-- The job's words: the chunk's size (332) at 1416 and its address at 1352, the environment's at
1344 and 2312, the slices (the block, `4 ·` the size (333), the folded values of the groups) at
672, the job at 992 and its address at 648. -/
def wDj (t : Nat) : List Write :=
  wJ t ++ [⟨8, 1416, 8, v 332⟩, ⟨8, 1344, 8, .ptr 8 2448⟩, ⟨8, 1352, 8, .ptr 8 1416⟩,
    ⟨8, 2312, 8, .ptr 8 1344⟩, ⟨8, 672, 8, v 303⟩, ⟨8, 680, 8, v 333⟩, ⟨8, 688, 8, half⟩]

def wD0 (t : Nat) : List Write :=
  wDj t ++ [⟨8, 992, 8, .ptr 8 2312⟩, ⟨8, 1000, 8, .ptr 8 672⟩, ⟨8, 648, 8, .ptr 8 992⟩]

/-- The job's words from `IN_TASK`'s test on. -/
def wD (t : Nat) : List Write := wD0 t

/-- From the mutex on: the panic flag (344, 4 bytes) over the groups at 128. -/
def wP (t : Nat) : List Write := (wD t).filter (fun w => !(w.r == 8 && w.off == 128)) ++ [⟨8, 128, 4, v 344⟩]

/-- The `Pool`, its mutex, its result's mutex. -/
def pool : Sym := .ptr (own 1) 0
def m536 : Sym := .ptr (own 1) 536
def m544 : Sym := .ptr (own 1) 544

/-- The dispatch's start (5635), and after `TOPOLOGY`'s initialization (6108): R12 the block, R14
the folded values of the groups. -/
def dp (t i : Nat) : Cut2 := cutD i [(.r12, v 303), (.r14, half)] (wJ t) (task := .lit 0)

/-- The divisions' joins (a walk reaches each through a division, `afterDiv`): `.LBB384_637`
(5664), the threads' quotient (RCX, 346) and remainder (RDX, 347); `.LBB384_640` (5697), the chunks
so far (R12, 348), the chunk's size (RCX) and `4 ·` it (RSI); `.LBB384_643` (5709), the remainder
(RDX, 349). -/
def d637 (t : Nat) : Cut2 :=
  cutD 5664 [(.rcx, v 346), (.rdx, v 347), (.rdi, q8), (.r12, v 303), (.r14, half)] (wJ t) (task := .lit 0)
def d640 (t : Nat) : Cut2 := cutD 5697 [(.r12, v 348), (.rcx, v 332), (.rsi, v 333), (.r14, half)] (wDj t) (task := .lit 0)
def d643 (t : Nat) : Cut2 := cutD 5709 [(.r12, v 348), (.rdx, v 349)] (wDj t) (task := .lit 0)

/-- After the divisions (5718, before `IN_TASK`'s test): R12 the chunks (334). -/
def dj (t : Nat) : Cut2 := cutD 5718 [(.r12, v 334)] (wD0 t) (task := .lit 0)

/-- After `POOL`'s load (5737): RBX the `Pool`. -/
def pb (t : Nat) : Cut2 := cutP 5737 [(.r12, v 334), (.rbx, pool)] (wD t)

/-- After `TOPOLOGY`'s (6111) or `POOL`'s (6114) initialization: R12 the chunks (334). -/
def dq (t i : Nat) : Cut2 := cutD i [(.r12, v 334)] (wD t)

/-- After the mutex's `lock_contended` (6118) or the panic count's slow path (6124). -/
def dlk (t i : Nat) : Cut2 := cutP i [(.r12, v 334), (.rbx, pool), (.r14, m536)] (wD t)

/-- Before (5769) and after (5772) `drain`. -/
def dr (t i : Nat) : Cut2 := cutP i [(.rbx, pool)] (wP t)

/-- The workers' count's `cmpxchg` loop (`.LBB384_655`, 5775): RAX the count (342). -/
def dcx (t : Nat) : Cut2 :=
  cutP 5775 [(.rax, v 342), (.rdx, .lit 9223372036854775808), (.rbx, pool), (.r14, m536)] (wP t)

/-- The wait for the workers (`.LBB384_657`, 5785): RAX the count (343). -/
def dw (t : Nat) : Cut2 := cutP 5785 [(.rax, v 343), (.rbx, pool), (.r14, m536)] (wP t)

/-- After the result's mutex's `lock_contended` (6133) or the panic count's slow path (6139). -/
def dm (t i : Nat) : Cut2 := cutP i [(.r12, m544), (.rbx, pool), (.r14, m536)] (wP t)

/-- After the result's mutex's `futex` wake (6152) or the panic count's slow path (6171): R15 the
payload (340), its second word (341) at 336. -/
def du (t i : Nat) : Cut2 :=
  cutP i [(.r12, m544), (.rbx, pool), (.r14, m536), (.r15, v 340)] (wP t ++ [⟨8, 336, 8, v 341⟩])

/-- After the panic count's slow path before the mutex's release (6179): R12 the payload's second
word. -/
def dv (t : Nat) : Cut2 := cutP 6179 [(.r12, v 341), (.rbx, pool), (.r14, m536), (.r15, v 340)] (wP t)

/-- After the mutex's `futex` wake (6164): RBX the payload's second word. -/
def dz (t : Nat) : Cut2 := cutP 6164 [(.rbx, v 341), (.r15, v 340)] (wP t)

/-- The sleepers' loop (`.LBB384_694`, 6087): R15 the sleepers (335), R12 the offset (336), R14 the
last's (337); the sleeper (own region 2, read-only, 24 bytes from `R15 + R12 + 24`) and its thread
(own region 3, 48 bytes). -/
def dk (t : Nat) : Cut2 :=
  cutP 6087 [(.rbx, pool), (.r15, v 335), (.r12, v 336), (.r14, v 337)] (wP t) [(338, 24), (339, 48)]
    [(.bin .add .W64 (v 335) (v 336), own 2, -24), (.load (own 2) 0 8, own 3, 0)] [own 2]

/-- After a sleeper's `futex` wake (6105). -/
def dk2 (t : Nat) : Cut2 := cutP 6105 [(.rbx, pool), (.r15, v 335), (.r12, v 336), (.r14, v 337)] (wP t)

/-- The serial windows (`.LBB384_670`, 5840) and after a window (5887): RBX the job, R14 the window
(345), R12 the chunks. -/
def ds (t i : Nat) : Cut2 := cutD i [(.rbx, .ptr 8 992), (.r14, v 345), (.r12, v 334)] (wD t)

/-! The out-of-line calls' blocks, each a cut of its own so that a walk's calls return to one place
(`Cut2.ret`): `TOPOLOGY`'s (`.LBB384_698`, `_699`) and `POOL`'s (`_700`) initializations, the
mutexes' `lock_contended` (`_701`, `_703`) and `futex` wakes (`_705`, `_706`), the panic count's slow
paths (`_702`, `_704`, `_707`, `_709`), `drain` (`.LBB384_653`). Each states its return cut's
registers, the payload's second word in RSI before the call keeps it. -/

/-- The payload's second word in RSI, before the call that keeps it. -/
def rsiP : Reg64 × Sym := (.rsi, v 341)

/-- The stub at directive `i`. -/
def dStub (t i : Nat) : Cut2 :=
  match i with
  | 6106 => dp t 6106 | 6109 => dq t 6109 | 6112 => dq t 6112 | 6115 => dlk t 6115
  | 6122 => dlk t 6122 | 5769 => dr t 5769 | 6130 => dm t 6130 | 6137 => dm t 6137
  | 6144 => cutP 6144 [(.r12, m544), (.rbx, pool), (.r14, m536), (.r15, v 340), rsiP] (wP t)
  | 6156 => cutP 6156 [(.r14, m536), (.r15, v 340), rsiP] (wP t)
  | 6168 => cutP 6168 [(.r12, m544), (.rbx, pool), (.r14, m536), (.r15, v 340), rsiP] (wP t)
  | _ => cutP i [(.rbx, pool), (.r14, m536), (.r15, v 340), rsiP] (wP t)

/-- The stubs' directives. -/
def dStubSites : List Nat := [6106, 6109, 6112, 6115, 6122, 5769, 6130, 6137, 6144, 6156, 6168, 6176]

def dStubs (t : Nat) : List Cut2 := dStubSites.map (dStub t)

/-- The dispatch's cuts. -/
def dCuts (t : Nat) : List Cut2 :=
  [dp t 5635, dp t 6108, d637 t, d640 t, d643 t, dj t, dq t 6111, dq t 6114, pb t, dlk t 6118, dlk t 6124, dr t 5772, dcx t, dw t, dm t 6133,
    dm t 6139, du t 6152, du t 6171, dv t, dz t, dk t, dk2 t, ds t 5840, ds t 5887] ++ dStubs t

/-- The dispatch's stops: its cuts, the fold's join, the panics. -/
def stopsD : List Nat :=
  [5635, 6108, 5664, 5697, 5709, 5718, 6111, 6114, 5737, 6118, 6124, 5772, 5775, 5785, 6133, 6139, 6152, 6171, 6179, 6164, 6087, 6105,
    5840, 5887, 5897, 9046, 9063, 9074, 9081, 9175, 9221, 9241] ++ dStubSites

/-- The fold's stops: its cuts, the next tree's, `RL`'s head, `CH`'s entry, the panics. -/
def stopsF : List Nat :=
  [5159, 2689, 5485, 5495, 5514, 5520, 5529, 5532, 5546, 5548, 5553, 5556, 5590, 5591, 5595, 5601, 5616, 5635, 5658,
    5897, 5914, 6062, 6077, 9046, 9063, 9074, 9081, 9175, 9190, 9203, 9208, 9211, 9214, 9216, 9221, 9225, 9228,
    9230, 9241, 9276, 8794]

/-! ### A round's message, its start (part a, `fold_and_message`'s `SplitEq::new`, 5454–6370)

After `eq_table` of the point's tail (`eqr`): the `lo` table (`1472`: its pointer and length) laid
out by groups of eight (`posix_memalign` of `192 ⌈len / 8⌉` bytes, 64-aligned, `64` dangling when
`len < 8`; the copy loop `.LBB384_715`, 192 bytes a turn), `eq_table` of the point's head (the `hi`
table at 672), the `SplitEq` at 1728; then by the first tree's values' length (`1904`) the vertical
kernels (`.LBB384_719`, 6253, part c) or `leave_groups` of the three trees and the scalar message's
loop (`.LBB384_732`, 6371, part b). Ghosts 1000 to 1099. -/

/-- The `lo` table's length (1000) and its groups, `len / 8`. -/
def loLen : Sym := v 1000
def loQ : Sym := .bin .shr .W64 loLen (.lit 3)

/-- The words from `eqr` on: the `lo` table's length at 224, its groups at 128, the point's tail's
length (`eqr`'s R14) at 160. -/
def wA : List Write := [⟨8, 224, 8, loLen⟩, ⟨8, 128, 8, loQ⟩, ⟨8, 160, 8, v 294⟩]

/-- Before `leave_groups`: also the trees' states (`wTrees 0`). -/
def wAT : List Write := wA ++ wTrees 0

/-- `eqr`'s R12, R15: the point's tail and `loBits`. -/
def eA : List (Reg64 × Sym) := [(.r12, v 293), (.r15, v 295)]

/-- After `posix_memalign` (5468): EAX its status (1001), RBX the `lo` table (1002), the block's
bytes at 96 (1003). -/
def pmA : Cut2 := cutL 5468 ([(.rax, v 1001), (.rbx, v 1002)] ++ eA) (wAT ++ [⟨8, 96, 8, v 1003⟩])

/-- `.LBB384_713` (6189): R14 the block (1004, or none). -/
def j713 : Cut2 := cutL 6189 ([(.rbx, v 1002), (.r14, v 1004)] ++ eA) (wAT ++ [⟨8, 96, 8, v 1003⟩])

/-- The copy loop (`.LBB384_715`, 6194): RAX the turn's end (1005), RCX the turns left (1006); the
turn's 192 bytes of the table (own region 1, read-only, ghost 1007) and of the block (own region 2,
born, ghost 1008, 32-aligned: the block is 64-aligned and a turn 192 bytes), each `160` below
`base + RAX`. -/
def cpA : Cut2 :=
  let c := cutL 6194 ([(.rax, v 1005), (.rcx, v 1006), (.rbx, v 1002), (.r14, v 1004)] ++ eA) wAT
    [(1007, 192), (1008, 192)]
    [(.bin .add .W64 (v 1002) (v 1005), own 1, 160), (.bin .add .W64 (v 1004) (v 1005), own 2, 160)]
    [own 1] [own 2]
  { c with bounds := c.bounds ++ [alignFact (own 2) 32] }

/-- `.LBB384_716` (6228): R14 the block (1004, or the dangling `64`). -/
def j716 : Cut2 := cutL 6228 ([(.rbx, v 1002), (.r14, v 1004)] ++ eA) wAT

/-- The `SplitEq` at 1728: `lo` (the `lo` table's block, the table's pointer, its length), `hi`
(1009 to 1011, `eq_table`'s), `loBits`, the groups (twice) and the block. -/
def wSE : List Write :=
  [⟨8, 1728, 8, v 1012⟩, ⟨8, 1736, 8, v 1002⟩, ⟨8, 1744, 8, loLen⟩, ⟨8, 1752, 8, v 1009⟩,
    ⟨8, 1760, 8, v 1010⟩, ⟨8, 1768, 8, v 1011⟩, ⟨8, 1800, 8, v 295⟩, ⟨8, 1776, 8, loQ⟩,
    ⟨8, 1784, 8, v 1004⟩, ⟨8, 1792, 8, loQ⟩]

/-- After `eq_table` of the point's head (6237): R12 the `lo` table's block (`1472`, 1012), the `hi`
table `eq_table`'s `Vec` at 672 (1009 to 1011), which part a then copies to the `SplitEq` at 1752. -/
def eqA : Cut2 :=
  cutL 6237 [(.rbx, v 1002), (.r12, v 1012), (.r14, v 1004), (.r15, v 295)]
    (wAT ++ [⟨8, 672, 8, v 1009⟩, ⟨8, 680, 8, v 1010⟩, ⟨8, 688, 8, v 1011⟩])

/-- After each `leave_groups` (6359, 6361, 6363). -/
def lgA (i : Nat) : Cut2 := cutL i [] (wA ++ wSE)

/-- Part a's cuts. -/
def aCuts : List Cut2 := [eqr, pmA, j713, cpA, j716, eqA, lgA 6359, lgA 6361, lgA 6363]

/-- Part a's stops: its cuts, parts b's and c's starts, the panics. -/
def stopsA2 : List Nat := [5454, 5468, 6189, 6194, 6228, 6237, 6359, 6361, 6363, 6253, 6371, 9287, 9091]

/-! ### A round's message, its end (part f, 8350–8497)

The message's buffers freed (`.LBB384_977` to `_985`), then per tree its values' block freed, its
runs `coarsen`ed by two (`8397`, `8430`, `8463`) and the old runs freed; the `SplitEq`'s three
tables freed (`.LBB384_1001`, also the scalar path's exit `.LBB384_884`); R13 `2^59` again, and the
next round (`rl`) or `CH` (`ch`). Before 8493 R13 is the kernels' (1500). Ghosts 1500 to 1599. -/

/-- The teardown's entry (8350), the `SplitEq`'s frees (8474), and the calls' returns. -/
def fSites : List Nat :=
  [8350, 8356, 8362, 8368, 8374, 8388, 8398, 8402, 8421, 8431, 8435, 8454, 8464, 8468, 8474, 8480,
    8486, 8492]

/-- A cut of the teardown: R13 the kernels' (1500). -/
def cutF (i : Nat) : Cut2 := cutL i [(.r13, v 1500)]

/-- Part f's cuts. -/
def fCuts : List Cut2 := fSites.map cutF

/-- Part f's stops: its cuts, `RL`'s head, `CH`'s entry. -/
def stopsF2 : List Nat := fSites ++ [5159, 2689]

/-- `CH`'s round point's block and length (`2192(%rsp)` and `2200(%rsp)`; ghosts 281, 282). -/
def rpR : List (Reg64 × Sym) := [(.rbx, v 281), (.r14, v 282)]

/-- `.LBB384_1034` (8643), from `CH`'s 3023: the point (`488(%rsp)`) reserved for the round
point's length more. -/
def rv1034 : Cut2 := cutL 8643 rpR

/-- After its `do_reserve_and_handle` (8650). -/
def rt1034 : Cut2 := cutL 8650 rpR

/-- After `memcpy` of the round point to the point's end (8658): R12 the point's old length
(`504(%rsp)`, ghost 283); back at `ch368` or `ch369`. -/
def mc1034 : Cut2 := cutL 8658 ((.r12, v 283) :: rpR)

/-- The stub's walks' stops: its cuts and the cuts it returns to. -/
def stubStops : List Nat := [8643, 8650, 8658, 3028, 3031]

end RL

open RL in
/-- **`RL`'s head** (`.LBB384_589`, directive 5159), `Q`'s exit and the back edge's target: RBX
`round` (280). -/
def rl : Cut2 := cutL 5159 [rd] (wTrees 0)

end

end ProverAsm.Bus.X64.Products
