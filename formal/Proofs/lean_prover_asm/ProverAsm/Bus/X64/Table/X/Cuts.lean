module

public import ProverAsm.Bus.X64.Table.M.Keep

/-!
# `table_sumcheck::prove`'s cuts: `X`, `expand`'s dispatch from eight rows a half

`M` (`table_sumcheck.rs`, `Table::message`) prepares `expand` from eight rows a half (from
`.LBB336_238`): the state's buffer, the chunks' view, the closure's environment, `TOPOLOGY`'s
counts and the slots' `posix_memalign(1280 T, 128)`. `X` takes over after that call, at one of three
cuts: `x2148` (`.LBB336_303`, no slot: `T = 0`), `x2154` (`.LBB336_304`, the call failed) and
`x2156` (`.LBB336_305`, RAX the slots' block). Then:

- the slots' discriminants set to `None` (the word `-1`): four slots a turn (`x2179`), then one a
  turn (`x2197`), to `x2202` (`.LBB336_314`): the slots' `Vec` at 1064, the job's slots view at
  640 (`{slots, 1, T}`), the job's data at 1472 (`{&640, &976}`);
- the publication (`Runtime/Publish`): `IN_TASK` checked clear and set, `TOPOLOGY`, with fewer than
  two chunks or threads the trampoline inline (`x2202`'s call, back at `M`'s `.LBB336_341`, directive
  2351); else `POOL` read (`x2235`, the pool region 24), the dispatch lock, the job's words, the
  wake loop (`x2797`, `x2805`, `x2816`), `drain` (`x2270`, after it `x2275`), the wait (`x2277`,
  `x2287`), the locks' release (after the dispatch lock's futex wake, `x2885`), to directive 2351.

Every cut is a function of the table `t < 6` (`M`'s tables' loop is unrolled): region 23 is the
tables' buffer (`keepRs`), RBX table `t` in it (`tabS t`), `M`'s words and registers `keepW t`,
`keepR t`. The walks stop at their cuts, at `M`'s 2351, at the refuted stops (`refuted`: the calls that the
publication's facts make infeasible, the `OnceLock` setups, the futex's slow paths, the panic
count's; the internal panics `unwrap_failed` 5780 and 5798, a poisoned lock, `slice_index_fail`
5788, no worker, `resume_unwind` 5852, a task panicked) and at the one accepted stop
(`stopSites`, decision 14(c)): `handle_error` (5584, from `.LBB336_674`, EDI 128: the slots'
allocation failed). `panic_fmt` (5764, `IN_TASK` set) is no leaf: the cuts' `IN_TASK` byte is `0`.

Ghosts (`X` owns 100 to 139): 100, 101 `TOPOLOGY`'s counts (R13, R15 at the entry: `T` their sum,
`tS`); 102 the slots' block; 103 the chunks' count; 104 `1280 T` as `M` computes it; 105 the
four-slot loop's count; 106, 107 the one-slot loop's base and offset; 108 the pool; 109 the
workers' array; 110, 111 the wake loop's offset and end; 112 a worker's thread; 113, 114 the wait's
counts; 115, 116 the panic payload's words; 117 the slots' capacity; 120 to 128 the closure's
environment's values; 130 to 135 the own regions' bases (from region 24).
-/

namespace ProverAsm.Bus.X64.Table.X

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Bus.X64.Table.E ProverAsm.Bus.X64.Table.M

@[expose] public section

/-- A cut's first own region, after `IN_TASK`'s byte (22) and `M`'s tables' buffer (23,
`keepRs`). -/
abbrev o0 : Nat := 24

/-- `T`, the threads, as `leaq (%r15,%r13)` computes it from `TOPOLOGY`'s counts. -/
def tS : Sym := .bin .add .W64 (.var 101) (.var 100)

/-- Table `t` in the tables' buffer (region 23). -/
def tabS (t : Nat) : Sym := .ptr 23 (224 * t)

/-- The slots' block. -/
def slotsS : Sym := .var 102

/-- The chunks' count. -/
def chunksS : Sym := .var 103

/-- **The closure's environment**, as `M` writes it (`.LBB336_238` to `.LBB336_254`): `expand`'s
captures at 704 (`&1720` the blocks, the table's `form`, `&1016`, the scalars at 728 and 736,
`&1008` the half, `&1304` the width, `&1488` `entries`' environment, `eqr`'s pointer and length), the
accumulators' zeros at 1152, the chunks' view at 1536 (the state's buffer and its upper half, the
widths), the reduce closure at 1792 and the map closure at 976. -/
def envW (t : Nat) : List Write :=
  [⟨9, 1720, 8, .var 120⟩, ⟨9, 1016, 8, .var 121⟩, ⟨9, 432, 8, .var 122⟩, ⟨9, 528, 8, .var 124⟩,
    ⟨9, 704, 8, .ptr 9 1720⟩, ⟨9, 712, 8, .ptr 23 (224 * t + 56)⟩, ⟨9, 720, 8, .ptr 9 1016⟩,
    ⟨9, 728, 8, .var 123⟩, ⟨9, 736, 8, .var 121⟩, ⟨9, 744, 8, .ptr 9 1008⟩, ⟨9, 752, 8, .ptr 9 1304⟩,
    ⟨9, 760, 8, .ptr 9 1488⟩, ⟨9, 768, 8, .var 30⟩, ⟨9, 776, 8, .var 31⟩,
    ⟨9, 1536, 8, .var 124⟩, ⟨9, 1544, 8, .var 125⟩, ⟨9, 1552, 8, .var 126⟩, ⟨9, 1560, 8, .var 127⟩,
    ⟨9, 1568, 8, .var 125⟩, ⟨9, 1576, 8, .var 128⟩,
    ⟨9, 1792, 8, .ptr 9 1152⟩, ⟨9, 1800, 8, .ptr 9 1016⟩, ⟨9, 1808, 8, tabS t⟩, ⟨9, 1816, 8, .ptr 9 1536⟩,
    ⟨9, 976, 8, .ptr 9 1792⟩, ⟨9, 984, 8, .ptr 9 31⟩, ⟨9, 992, 8, .ptr 9 1808⟩] ++
    (List.range 8).map fun j => ⟨9, 1152 + 8 * j, 8, .lit 0⟩

/-- The words of every cut of `X`: `M`'s, the environment, `T` at 96, `1280 T` at 352, the
chunks' count at 32 (until the pool's dispatch writes the pool there). -/
def inW (t : Nat) : List Write := keepW t ++ envW t ++ [⟨9, 96, 8, tS⟩, ⟨9, 352, 8, .var 104⟩]

/-- `inW t` with the chunks' count at 32. -/
def inWc (t : Nat) : List Write := inW t ++ [⟨9, 32, 8, chunksS⟩]

/-- A cut of `X` for table `t`: `cut3` with `M`'s tables' buffer (region 23), words and registers,
the own regions `rs` (from 24), the call's return `ret`, the dirty ranges of the own regions
`dirty`, `IN_TASK`'s byte `task`. -/
def cX (t i : Nat) (regs : List (Reg64 × Sym)) (words : List Write) (rs : List (Nat × Nat) := [])
    (al : List (Sym × Nat × Int) := []) (born : List Nat := []) (ret : Nat := 0)
    (dirty : List (Nat × Nat × Nat) := []) (task : Sym := .lit 0) : Cut2 :=
  cut3 i (keepR t ++ regs) words (keepRs ++ rs) al [] born task ret dirty

/-! ## The slots -/

/-- `.LBB336_303` (directive 2148): no slot (`1280 T = 0`); RBX the table, R13 and R15
`TOPOLOGY`'s counts. -/
def x2148 (t : Nat) : Cut2 := cX t 2148 [(.rbx, tabS t), (.r13, .var 100), (.r15, .var 101)] (inWc t)

/-- `.LBB336_304` (directive 2154): `posix_memalign` failed. -/
def x2154 (t : Nat) : Cut2 := cX t 2154 [(.rbx, tabS t), (.r13, .var 100), (.r15, .var 101)] (inWc t)

/-- `.LBB336_305` (directive 2156): RAX the slots' block (102), null if the allocation failed. -/
def x2156 (t : Nat) : Cut2 := cX t 2156 [(.rax, slotsS), (.rbx, tabS t), (.r13, .var 100), (.r15, .var 101)] (inWc t)

/-- The slots' words, from `.LBB336_306` on: the block at 520, its capacity (117) at 1248. -/
def slotW : List Write := [⟨9, 520, 8, slotsS⟩, ⟨9, 1248, 8, .var 117⟩]

/-- `T & 3`, as `andl $3` computes it. -/
def t3S : Sym := .bin .and .W32 (.un .trunc .W32 tS) (.lit 3)

/-- `T` rounded down to four slots. -/
def t4S : Sym := .bin .and .W64 tS (.lit 9007199254740988)

/-- `.LBB336_310` (directive 2179), the four-slot loop: RSI the next four slots (region 24, born,
3848 bytes), RCX the slots done (105), RDX `T` rounded down to four, RAX `T & 3`. -/
def x2179 (t : Nat) : Cut2 :=
  cX t 2179 [(.rbx, tabS t), (.rsi, .ptr o0 0), (.rcx, .var 105), (.rdx, t4S), (.rax, t3S)] (inWc t ++ slotW)
    (rs := [(130, 3848)]) (born := [o0])

/-- `256 (T & 3)`, as `shll $8` computes it. -/
def t256S : Sym := .bin .shl .W32 t3S (.lit 8)

/-- `.LBB336_313` (directive 2197), the one-slot loop: RCX the first slot past the fours (106), RDX
the offset (107), the slot (region 24, born) at their sum, RAX `1280 (T & 3)`. -/
def x2197 (t : Nat) : Cut2 :=
  cX t 2197 [(.rbx, tabS t), (.rcx, .var 106), (.rdx, .var 107),
      (.rax, .bin .add .W64 t256S (.bin .mul .W64 t256S (.lit 4)))]
    (inWc t ++ slotW) (rs := [(131, 8)]) (al := [(.bin .add .W64 (.var 106) (.var 107), o0, 0)]) (born := [o0])

/-! ## The publication -/

/-- The trampoline: `drain_into_slots`'s closure for `expand`'s `map_reduce_chunks_mut`. -/
def trampLabel : Label :=
  "_RNCINvCsbEINLP2WzYj_8parallel16drain_into_slotsTINtNtCsgFX3jaOk65H_5alloc3vec3VecNtNtNtNtCs7VU6Pm764Vb_21primitives_x86v3clmul5field6f192x84avx25F64x8EANtB1j_5Prod8j3_ENCINvB4_21map_reduce_with_stateBK_B2p_NCNCNvNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul14table_sumcheck6expands4_00NCB3k_s_0NCINvB4_21map_reduce_chunks_mutINtNtNtCskADBYZwJmSU_4core3mem12maybe_uninit11MaybeUninitNtB1j_6F192x8EKj2_BK_B2p_B3i_B4v_NCB3k_s0_0INvB3o_3xorKB2C_EE0B6L_E0Es_0B3q_"

/-- `parallel::drain`. -/
def drainLabel : Label := "_RNvCsbEINLP2WzYj_8parallel5drain"

/-- The job's words, from `.LBB336_314` on: the slots' `Vec` at 1064, the slots' view at 640, the
job's data at 1472. -/
def jobW : List Write :=
  [⟨9, 1064, 8, .var 117⟩, ⟨9, 1072, 8, slotsS⟩, ⟨9, 1080, 8, tS⟩,
    ⟨9, 640, 8, slotsS⟩, ⟨9, 648, 8, .lit 1⟩, ⟨9, 656, 8, tS⟩,
    ⟨9, 1472, 8, .ptr 9 640⟩, ⟨9, 1480, 8, .ptr 9 976⟩]

/-- `.LBB336_314` (directive 2202): the slots set; the inline trampoline returns to `M`'s 2351. -/
def x2202 (t : Nat) : Cut2 := cX t 2202 [(.rbx, tabS t)] (inWc t ++ slotW) (ret := 2351)

/-- The words from the job's publication on: `inW t`, the slots', the job's. -/
def pW (t : Nat) : List Write := inW t ++ slotW ++ jobW

/-- The pool's frame words: the dispatch lock's address at 320, "was panicking" (`0`) at 160. -/
def poolW : List Write := [⟨9, 320, 8, .ptr o0 536⟩, ⟨9, 160, 4, .lit 0⟩]

/-- A cut with the pool (region 24, ghost 108, 640 bytes, dirty: the dispatch's shared memory) at
`32(%rsp)`, `IN_TASK` set, and the extra regions `ex` (from 24). -/
def cP (t i : Nat) (regs : List (Reg64 × Sym)) (words : List Write) (ex : List (Nat × Nat) := [])
    (exA : List (Sym × Nat × Int) := []) (ret : Nat := 0) : Cut2 :=
  cX t i regs (pW t ++ poolW ++ ⟨9, 32, 8, .ptr o0 0⟩ :: words) ((108, 640) :: ex) ((.var 108, o0, 0) :: exA)
    (ret := ret) (dirty := [(o0, 0, 640)]) (task := .lit 1)

/-- After `POOL`'s word is read (directive 2235): R15 the pool, `IN_TASK` set, the chunks' count at
32. -/
def x2235 (t : Nat) : Cut2 :=
  cX t 2235 [(.rbx, tabS t), (.r15, .ptr o0 0)] (inWc t ++ slotW ++ jobW) [(108, 640)] [(.var 108, o0, 0)]
    (dirty := [(o0, 0, 640)]) (task := .lit 1)

/-- The wake loop's head (`.LBB336_362`, directive 2797): R13 the workers (109), RBX the offset
(110), R15 the end (111), worker `RBX / 24 + 1` (region 25, 17 bytes). -/
def x2797 (t : Nat) : Cut2 :=
  cP t 2797 [(.r13, .var 109), (.rbx, .var 110), (.r15, .var 111)] [] [(132, 17)]
    [(.bin .add .W64 (.var 109) (.var 110), o0 + 1, -24)]

/-- A parked, started worker (directive 2805): RSI its thread (112), its parker word (region 25). -/
def x2805 (t : Nat) : Cut2 :=
  cP t 2805 [(.r13, .var 109), (.rbx, .var 110), (.r15, .var 111), (.rsi, .var 112)] [] [(133, 4)]
    [(.var 112, o0 + 1, -40)] (ret := 2816)

/-- After the futex wake (directive 2816). -/
def x2816 (t : Nat) : Cut2 := cP t 2816 [(.r13, .var 109), (.rbx, .var 110), (.r15, .var 111)] []

/-- `.LBB336_324` (directive 2270): `drain(pool)` (its call at 2274). -/
def x2270 (t : Nat) : Cut2 := cP t 2270 [] [] (ret := 2275)

/-- After `drain` (directive 2275): RBX the pool. -/
def x2275 (t : Nat) : Cut2 := cP t 2275 [(.rbx, .ptr o0 0)] []

/-- `CLOSED`'s loop (`.LBB336_326`, directive 2277): RAX the claims' word last read (113); the
dispatch lock's futex wake returns to 2885. -/
def x2277 (t : Nat) : Cut2 :=
  cP t 2277 [(.rbx, .ptr o0 0), (.rax, .var 113), (.rdx, .lit 9223372036854775808)] [] (ret := 2885)

/-- The wait for the workers (`.LBB336_328`, directive 2287): RAX the claims (114). -/
def x2287 (t : Nat) : Cut2 := cP t 2287 [(.rbx, .ptr o0 0), (.rax, .var 114)] [] (ret := 2885)

/-- After the futex wake of the dispatch lock (directive 2885): the panic payload's words (115 at
544, 116 in R13). -/
def x2885 (t : Nat) : Cut2 :=
  cP t 2885 [(.rbx, tabS t), (.r13, .var 116), (.r15, slotsS)] [⟨9, 544, 8, .var 115⟩]

/-! ## The stops -/

/-- `X`'s cuts for table `t`. -/
def cuts (t : Nat) : List Cut2 :=
  [x2148, x2154, x2156, x2179, x2197, x2202, x2235, x2797, x2805, x2816, x2270, x2275, x2277, x2287,
    x2885].map (· t)

/-- `M`'s cut after `expand` (`.LBB336_341`). -/
abbrev exitI : Nat := 2351

/-- **`X`'s exit, `M`'s cut after `expand`** (`.LBB336_341`, directive 2351): R15 the slots, R13
`T`, RBX the table, `IN_TASK` still set (`M` clears it). -/
def exitC (t : Nat) : Cut2 := cX t exitI [(.r15, slotsS), (.r13, tS), (.rbx, tabS t)] (pW t) (task := .lit 1)

/-- The cuts a walk of `X` ends at: its own and `exitC`. -/
def tgts (t : Nat) : List Cut2 := cuts t ++ [exitC t]

/-- The accepted stop (decision 14(c)): `handle_error` (5584, `Stops.allocSites`'), reached from
`.LBB336_674` with EDI 128 after the slots' `posix_memalign` failed. -/
def stopSites : List Nat := [5584]

/-- The calls the publication's facts make infeasible: the `OnceLock` setups (2823, 2827), the
futex's slow paths (2832, 2848) and the panic count's (2839, 2854, 2894, 2907); and the internal
panics: `unwrap_failed` (5780, 5798, a poisoned lock), `slice_index_fail` (5788, no worker),
`resume_unwind` (5852, a task's panic payload). `Refute.refTable` gives each its condition. -/
def refuted : List Nat := [2823, 2827, 2832, 2839, 2848, 2854, 2894, 2907, 5780, 5788, 5798, 5852]

/-- `X`'s walks' stops: its cuts, `M`'s 2351, the refuted stops and the accepted one. -/
def stops : List Nat := (cuts 0).map (·.i) ++ [exitI] ++ refuted ++ stopSites

end

end ProverAsm.Bus.X64.Table.X
