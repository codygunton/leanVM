module

public import ProverAsm.Bus.X64.Products.RL.CD.Cuts
public import ProverAsm.Bus.X64.Products.WalkOk
public import ProverAsm.Bus.X64.Products.Stops

/-!
# `gkr::prove_products_with`'s cuts: `RL`'s part e, the vertical fold's `map_reduce`

From `ve` (7659, part d's last cut: the three trees' coarsened runs' `Vec`s at 672) to the
teardown (`.LBB384_977`, 8350, part f's `cutF`): the `Vec`s copied to 992, the fold's environment
at 2128, then by the trees' values (`1416 + 1424 + 1432`) either the serial fold (at most 256: the
chunks one by one, `vertical::fold`'s closure (`folds2_0`) into the 36 words at 672, each added into
the message's accumulators) or `map_reduce` (`TOPOLOGY`'s threads, initialized out of line; a slot
of 384 bytes per thread by `posix_memalign` (`.LBB384_1090` on overflow, `_1091` on failure), the
slots' tags cleared four at a time (`.LBB384_938`) then one at a time (`_941`); the slots' view at
672 and the job at 1680; `IN_TASK` set (else `.LBB384_1145`); with fewer than two chunks or one
thread `drain_into_slots` on this thread (`.LBB384_967`), else `POOL` (initialized out of line), its
mutex at 536 (`lock_contended` and the panic count's slow path out of line), the job published at
512, the sleepers woken (`.LBB384_1011`, `futex` wakes), `drain`, the workers awaited
(`.LBB384_954`, `_956`), the result's mutex at 544, its payload taken (552, 560;
`resume_unwind` unless empty, `.LBB384_1160`), both mutexes released (`futex` wakes out of line);
`IN_TASK` cleared (`.LBB384_969`), the slots' results added into the accumulators
(`.LBB384_972`, the slots whose tag is `1`), the slots freed (`.LBB384_975`)).

Every cut is `cutL`'s (`IN_TASK`'s byte `cut3`'s region 24: `0` in `cutE`'s, `1` from its setting
(8007) to its clearing (8132) in `cutT`'s), from `POOL`'s load to the mutex's release `cutP`'s (the
`Pool` own region 1, born and dirty); each with the directive its walk's calls return to.
Ghosts: 1400 R13 before the slots, 1401 the chunks (`664(%rsp)`), 1402 the serial chunk, 1403 to
1408 the slots (their count at 128, `TOPOLOGY`'s counts at 160 and 224, `posix_memalign`'s status,
the block, its capacity at 96), 1409 to 1414 the tags' loops (1412 the tags' region), 1415 to
1425 the pool's dispatch, 1426 and 1427 the slots' reduction (1429 its slot's region), 1428 to
1463 the closure's results at 672, 1464 to 1499 the accumulators.
-/

namespace ProverAsm.Bus.X64.Products

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

namespace RL.E

open R BIN RL

/-- The bytes part e writes before it reads them again: the closure's results and the slots' view
at 672, the `Vec`s' copy at 992, `TOPOLOGY`'s counts at 160 and 224, the slots at 128, their capacity
at 96, the serial environment at 1344. -/
def clob : List (Nat × Nat) := [(672, 960), (992, 1064), (160, 168), (224, 232), (128, 144), (96, 104),
  (1344, 1400)]

/-- A cut of part e with `IN_TASK`'s byte `0`, its walk's calls returning to `ret`. -/
def cutE (i : Nat) (regs : List (Reg64 × Sym)) (words : List Write) (rs : List (Nat × Nat) := [])
    (al : List (Sym × Nat × Int) := []) (ro born : List Nat := []) (dirty : List (Nat × Nat × Nat) := [])
    (ret : Nat := 0) : Cut2 :=
  { cutL i regs words rs al ro born dirty with ret := ret }

/-- A cut of part e with `IN_TASK`'s byte set. -/
def cutT (i : Nat) (regs : List (Reg64 × Sym)) (words : List Write) (ret : Nat := 0) : Cut2 :=
  { cutL i regs words (task := .lit 1) with ret := ret }

/-- A cut of part e from `POOL`'s load on (`cutP`). -/
def cutQ (i : Nat) (regs : List (Reg64 × Sym)) (words : List Write) (rs : List (Nat × Nat) := [])
    (al : List (Sym × Nat × Int) := []) (ro born : List Nat := []) (ret : Nat := 0) : Cut2 :=
  { cutP i regs words rs al ro born with ret := ret }

/-- `ve`'s words (`CD.wVe`) that part e keeps. -/
def wIn : List Write :=
  CD.wVe.filter fun w => w.r == 8 && clob.all (fun q => w.off + w.n ≤ q.1 || q.2 ≤ w.off) || w.r != 8

/-- The three `Vec`s copied from 672 to 992. -/
def wCopy : List Write :=
  (CD.wVe.filter fun w => w.r == 8 && 672 ≤ w.off && w.off < 744).map fun w => { w with off := w.off + 320 }

/-- The fold's environment at 2128: the jobs, the `SplitEq`, the halves, the runs, the trees, the
challenge, the groups. -/
def wEnv : List Write :=
  [⟨8, 2128, 8, .ptr 8 648⟩, ⟨8, 2136, 8, .ptr 8 1728⟩, ⟨8, 2144, 8, .ptr 8 1416⟩,
    ⟨8, 2152, 8, .ptr 8 992⟩, ⟨8, 2160, 8, .ptr 8 1216⟩, ⟨8, 2168, 8, .ptr 8 1472⟩,
    ⟨8, 2176, 8, .ptr 8 2312⟩]

/-- The words from the environment on. -/
def w0 : List Write := wIn ++ wCopy ++ wEnv

/-- The accumulators' words (zeroed at `.LBB384_926`, `_930`, `_969`, `_974`), in that order. -/
def accO : List Nat :=
  [1152, 1120, 2208, 328, 2464, 2496, 216, 288, 424, 376, 2528, 448, 528, 536, 544, 368, 552, 560,
    568, 408, 416, 432, 272, 440, 1088, 456, 280, 296, 608, 32, 576, 80, 352, 512, 304, 384]

/-- The accumulators over the ghosts 1464 to 1499. -/
def wAcc : List Write := (accO.zip (List.range 36)).map fun (o, k) => ⟨8, o, 8, v (1464 + k)⟩

/-- The closure's 36 results at 672 (1428 to 1463). -/
def wOut : List Write := (List.range 36).map fun k => ⟨8, 672 + 8 * k, 8, v (1428 + k)⟩

/-! ### The serial fold (`.LBB384_926`, at most 256 values) -/

/-- The closure's environment copied to 1344 (its `Vec`s' copy's address twice: 1368 last). -/
def w1344 : List Write :=
  [⟨8, 1344, 8, .ptr 8 648⟩, ⟨8, 1352, 8, .ptr 8 1728⟩, ⟨8, 1360, 8, .ptr 8 1416⟩,
    ⟨8, 1368, 8, .ptr 8 992⟩, ⟨8, 1376, 8, .ptr 8 1216⟩, ⟨8, 1384, 8, .ptr 8 1472⟩,
    ⟨8, 1392, 8, .ptr 8 2312⟩]

/-- The serial loop's registers: RBX the chunk, R14 the chunks, R13 the kernels'. -/
def sR : List (Reg64 × Sym) := [(.rbx, v 1402), (.r14, v 1401), (.r13, v 1400)]

/-- The serial loop's head (`.LBB384_928`, 7774). -/
def sl : Cut2 := cutE 7774 sR (w0 ++ w1344 ++ wAcc) (ret := 7780)

/-- After the closure (7780): its results at 672. -/
def sf : Cut2 := cutE 7780 sR (w0 ++ w1344 ++ wAcc ++ wOut)

/-! ### `map_reduce` (more than 256 values)

A walk's calls return to one directive (the cut's `ret`), so a block that calls is a cut's. -/

/-- The job's environment's address at 2448, the reduction's at 2456. -/
def w2448 : List Write := [⟨8, 2448, 8, .ptr 8 2128⟩, ⟨8, 2456, 8, .ptr 8 95⟩]

/-- R13 the kernels', R14 the chunks. -/
def kR : List (Reg64 × Sym) := [(.r13, v 1400), (.r14, v 1401)]

/-- After `TOPOLOGY`'s initialization (8531). -/
def ti0 : Cut2 := cutE 8531 kR (w0 ++ w2448)

/-- `TOPOLOGY` ready (`.LBB384_922`, 7692). -/
def tq : Cut2 := cutE 7692 kR (w0 ++ w2448) (ret := 7714)

/-- The slots' count (1403) at 128, `TOPOLOGY`'s counts at 160 and 224. -/
def wN : List Write := [⟨8, 128, 8, v 1403⟩, ⟨8, 160, 8, v 1404⟩, ⟨8, 224, 8, v 1405⟩]

/-- After the slots' `posix_memalign` (7714): EAX its status (1406), the block (1407) at 672. -/
def pm : Cut2 := cutE 7714 ((.rax, v 1406) :: kR) (w0 ++ w2448 ++ wN ++ [⟨8, 672, 8, v 1407⟩])

/-- R13 the block (1407, or the dangling `128`), R14 the chunks. -/
def bR : List (Reg64 × Sym) := [(.r13, v 1407), (.r14, v 1401)]

/-- From the block on: its capacity (1408) at 96. -/
def wB : List Write := w0 ++ w2448 ++ wN ++ [⟨8, 96, 8, v 1408⟩]

/-- The tags' setup (`.LBB384_934`, 7952). -/
def zs : Cut2 := cutE 7952 bR wB

/-- Four tags at once (`.LBB384_938`, 7971): RSI the first slot's (own region 1, born and dirty, four slots'
tags), RCX the slots done (1409), RDX the slots to do so (1410), RAX the slots left over (1411). -/
def z4 : Cut2 :=
  cutE 7971 (bR ++ [(.rsi, .ptr (own 1) 0), (.rcx, v 1409), (.rdx, v 1410), (.rax, v 1411)]) wB
    [(1412, 1160)] (born := [own 1]) (dirty := [(own 1, 0, 1160)])

/-- One tag (`.LBB384_941`, 7989): at RCX plus RDX (own region 1, born and dirty, 8 bytes), RAX the end. -/
def z1 : Cut2 :=
  cutE 7989 (bR ++ [(.rcx, v 1413), (.rdx, v 1414), (.rax, v 1411)]) wB [(1412, 8)]
    [(.bin .add .W64 (v 1413) (v 1414), own 1, 0)] (born := [own 1]) (dirty := [(own 1, 0, 8)])

/-- The tags cleared (`.LBB384_942`, 7994). -/
def zj : Cut2 := cutE 7994 bR wB (ret := 8535)

/-- The job: the slots' view at 672 (the block, `1`, the slots), the job at 1680. -/
def wQ : List Write :=
  wB ++ [⟨8, 672, 8, v 1407⟩, ⟨8, 680, 8, .lit 1⟩, ⟨8, 688, 8, v 1403⟩, ⟨8, 1680, 8, .ptr 8 672⟩,
    ⟨8, 1688, 8, .ptr 8 2448⟩]

/-- After `TOPOLOGY`'s (8535) or `POOL`'s (8539) initialization. -/
def ti (i : Nat) : Cut2 := cutT i bR wQ

/-- `TOPOLOGY` ready (`.LBB384_944`, 8011). -/
def c944 : Cut2 := cutT 8011 bR wQ (ret := 8539)

/-- One chunk or one thread (`.LBB384_967`, 8122): `drain_into_slots` here. -/
def c967 : Cut2 := cutT 8122 bR wQ (ret := 8130)

/-- `POOL` ready (`.LBB384_947`, 8021). -/
def c947 : Cut2 := cutT 8021 bR wQ

/-- R15 the `Pool` (own region 1). -/
def pR : List (Reg64 × Sym) := [(.r13, v 1407), (.r15, pool)]

/-- From the lock on: the mutex's address at 48. -/
def wL : List Write := wQ ++ [⟨8, 48, 8, m536⟩]

/-- After the mutex's `lock_contended` (8544), the panic count's slow path (`.LBB384_1019`, 8548),
the mutex held (`.LBB384_949`, 8033). -/
def lk (i : Nat) : Cut2 := cutQ i ((.r14, v 1401) :: pR) wL

/-- After `POOL`'s load (8023): R15 the `Pool` (own region 1, its base the loaded word). -/
def pb : Cut2 := cutQ 8023 ((.r14, v 1401) :: pR) wQ (ret := 8544)

def c1019 : Cut2 := cutQ 8548 ((.r14, v 1401) :: pR) wL (ret := 8551)

/-- After the panic count's slow path (8551): AL its result (1425). -/
def pz1 : Cut2 := cutQ 8551 ((.r14, v 1401) :: (.rax, v 1425) :: pR) wL

/-- From the poison's test on: the panicking flag (1415) at 40. -/
def wF : List Write := wL ++ [⟨8, 40, 4, v 1415⟩]

/-- The sleepers' loop (`.LBB384_1011`, 8508): R12 the sleepers (1416), RBX the offset (1417), R14
the last's (1418); the sleeper (own region 2, read-only, 24 bytes from `R12 + RBX + 24`) and its
thread (own region 3, 48 bytes). -/
def sk : Cut2 :=
  cutQ 8508 (pR ++ [(.r12, v 1416), (.rbx, v 1417), (.r14, v 1418)]) wF [(1419, 24), (1420, 48)]
      [(.bin .add .W64 (v 1416) (v 1417), own 2, -24), (.load (own 2) 0 8, own 3, 0)] [own 2] (ret := 8527)

/-- After a sleeper's `futex` wake (8527). -/
def sk2 : Cut2 := cutQ 8527 (pR ++ [(.r12, v 1416), (.rbx, v 1417), (.r14, v 1418)]) wF

/-- `drain` (`.LBB384_952`, 8055). -/
def c952 : Cut2 := cutQ 8055 pR wF (ret := 8059)

/-- After `drain` (8059). -/
def drn : Cut2 := cutQ 8059 pR wF

/-- The workers' count's `cmpxchg` loop (`.LBB384_954`, 8061): RAX the count (1421). -/
def cx : Cut2 := cutQ 8061 (pR ++ [(.rax, v 1421), (.rdx, .lit 9223372036854775808)]) wF

/-- The wait for the workers (`.LBB384_956`, 8071): RAX the count (1422). -/
def wt : Cut2 := cutQ 8071 (pR ++ [(.rax, v 1422)]) wF

/-- The workers done (`.LBB384_957`, 8076): the result's mutex. -/
def c957 : Cut2 := cutQ 8076 pR wF (ret := 8560)

/-- R12 the result's mutex. -/
def mR : List (Reg64 × Sym) := pR ++ [(.r12, m544)]

/-- After the result's mutex's `lock_contended` (8560), the result's mutex held (`.LBB384_959`,
8086). -/
def lk2 (i : Nat) : Cut2 := cutQ i mR wF

/-- The panic count's slow path (`.LBB384_1021`, 8564). -/
def c1021 : Cut2 := cutQ 8564 mR wF (ret := 8566)

/-- After it (8566): AL its result. -/
def pz2 : Cut2 := cutQ 8566 ((.rax, v 1425) :: mR) wF

/-- The payload: R14 its first word (1423), RBX its second (1424). -/
def yR : List (Reg64 × Sym) := [(.r14, v 1423), (.rbx, v 1424)]

/-- The panic count's slow path with the result's mutex held (`.LBB384_1024`, 8591). -/
def c1024 : Cut2 := cutQ 8591 (mR ++ yR) wF (ret := 8593)

/-- After it (8593). -/
def pz3 : Cut2 := cutQ 8593 ((.rax, v 1425) :: mR ++ yR) wF

/-- The result's mutex's release (`.LBB384_962`, 8101). -/
def c962 : Cut2 := cutQ 8101 (mR ++ yR) wF (ret := 8578)

/-- After its `futex` wake (8578). -/
def fw1 : Cut2 := cutQ 8578 (mR ++ yR) wF

/-- The panic count's slow path before the mutex's release (`.LBB384_964`, 8108). -/
def c964 : Cut2 := cutQ 8108 (pR ++ yR) wF (ret := 8599)

/-- After it (8599). -/
def pz4 : Cut2 := cutQ 8599 ((.rax, v 1425) :: pR ++ yR) wF

/-- The mutex's release (`.LBB384_965`, 8113). -/
def c965 : Cut2 := cutQ 8113 ((.r13, v 1407) :: yR) wF (ret := 8588)

/-- After its `futex` wake (8588). -/
def fw2 : Cut2 := cutQ 8588 ((.r13, v 1407) :: yR) wF

/-- `IN_TASK` cleared (`.LBB384_969`, 8130; `drain_into_slots` returns here): to the reduction, or
with no slot to `c975`. -/
def j969 : Cut2 := cutT 8130 [(.r13, v 1407)] wQ (ret := 8350)

/-- The words from the reduction on: the slots' capacity at 96, the accumulators. -/
def wR : List Write := w0 ++ w2448 ++ [⟨8, 96, 8, v 1408⟩] ++ wAcc

/-- The slots' reduction (`.LBB384_972`, 8184): RCX the slot's offset (1426), RAX the end (1427);
the slot (own region 1, read-only and born: the block came from `posix_memalign`, 296 bytes at
`R13 + RCX`), the accumulators. -/
def rd : Cut2 :=
  cutE 8184 [(.r13, v 1407), (.rcx, v 1426), (.rax, v 1427)] wR [(1429, 296)]
      [(.bin .add .W64 (v 1407) (v 1426), own 1, 0)] [own 1] [own 1] (ret := 8350)

/-- The slots' block's `free` unless its capacity is `0` (`.LBB384_975`, 8344), after the reduction
or with no slot. -/
def c975 : Cut2 := cutE 8344 [(.r13, v 1407)] wR (ret := 8350)

/-- Part e's cuts. -/
def eCuts : List Cut2 :=
  [sl, sf, ti0, tq, pm, zs, z4, z1, zj, ti 8535, ti 8539, c944, c967, c947, pb, lk 8544, c1019, lk 8033,
    pz1, sk, sk2, c952, drn, cx, wt, c957, lk2 8560, lk2 8086, c1021, pz2, c1024, pz3, c962, fw1, c964,
    pz4, c965, fw2, j969, rd, c975]

/-- The calls of stop entries part e's walks reach (`handle_error` at 8951, `panic_fmt` at 9239,
`slice_index_fail` at 9251, `unwrap_failed` at 9264 and 9274, `resume_unwind` at 9327), each a
`panic_site` (`Products/Stops`). -/
def eStops : List Nat := [8951, 9239, 9251, 9264, 9274, 9327]

theorem eStops_sub : ∀ d ∈ eStops, d ∈ panicSites := by decide

/-- Part e's walks' stops: `ve`, its cuts, the teardown (part f's 8350), the calls of stop
entries. -/
def stopsE : List Nat := 7659 :: eCuts.map (·.i) ++ 8350 :: eStops

/-- The cuts part e's walks end at: its cuts and the teardown's entry. -/
def eTgts : List Cut2 := eCuts ++ [cutF 8350]

/-- Part e's callees, by the directive their call returns to: `posix_memalign` (7714: EAX its
status, the block at 672), `vertical::fold`'s closure (7780: its 36 results at 672),
`lock_contended` (8544, 8560: the mutex's word), the panic count's slow path (8551, 8566, 8593,
8599: AL its result), `drain` (8059: the `Pool`). The others (`TOPOLOGY`'s and `POOL`'s
initialization, the `futex` wakes, `drain_into_slots`, `free`) write none of the cuts' ranges. -/
def callee : Nat → Callee
  | 7714 => { res := [(.rax, 1406)], resM := [(8, 672, 1407)], clim := [(8, 672, 680)] }
  | 7780 => { resM := (List.range 36).map (fun k => (8, 672 + 8 * k, 1428 + k)), clim := [(8, 672, 960)] }
  | 8544 => { clim := [(own 1, 536, 540)] }
  | 8560 => { clim := [(own 1, 544, 548)] }
  | 8551 | 8566 | 8593 | 8599 => { res := [(.rax, 1425)] }
  | 8059 => { clim := [(own 1, 0, 640)] }
  | _ => {}

end RL.E

end

end ProverAsm.Bus.X64.Products
