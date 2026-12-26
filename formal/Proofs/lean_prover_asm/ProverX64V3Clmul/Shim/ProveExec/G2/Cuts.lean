module

public import Elf.X64.Sym.Cfg.Got
public import Elf.X64.Sym.Cfg.Call2
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Got
public meta import Elf.X64.Sym.Cfg.Call2
public import ProverX64V3Clmul.Shim.ProveExec.G0.Cuts
public meta import ProverX64V3Clmul.Shim.ProveExec.G0.Cuts
public import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution
public meta import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution

/-!
# `drop(exec)`, `committed_size`, `ProverState::new` and `announce_public` in `cpu::prove_execution` (B2.7, piece G2)

From the build fragment's stop (directive 2656, assembly line 102975: the call of `drop_glue::<Trace>` on the
trace at `536(%rsp)`) to the commit fragment's start (3267, line 103586). On the way:

- `w.committed_size()` (2658 to 2950): the sum, over the layout's 24-byte entries at `1976(%rsp)` (their count at
  `1984`), of `1 << log` (the byte at `8`) where the entry's flag (the byte at `0`) is set, by a 16-entry vector
  loop (`.LBB325_459`, 2806), a 4-entry vector loop (`.LBB325_462`, 2907) and a scalar loop (`.LBB325_465`, 2941),
  stored at `896(%rsp)`;
- `public_input_bytes` (2952 to 2958): its `assert!` that both halves' top limbs are zero (the cuts hold them `0`,
  `piTopW`, so the walk never reaches its `panic_fmt` at 7834), the four low limbs stored at `912`, `1336`, `128`,
  `904`;
- `ProverState::new` (2959 to 3003): `FiatShamirState::new` builds the lanes at `480(%rsp)` (ground none, the
  program's `fiat_shamir_iv` (32 bytes at `184(%rbp)`) and the public input's four limbs) and calls `duplex(1344(%rsp),
  480(%rsp))` (2981); the state moves to `960(%rsp)`, the proof's `Vec<u8>` (capacity `0`, buffer `1`, length `0`)
  at `1200` and the openings' `Vec` (`0`, `8`, `0`) at `1224`;
- `announce_public` (3004 to 3266): eight `add_scalar`s, inlined, of `log_mem` (`2104`), the six `rows` (`2056` to
  `2096`) and `log_inv_rate` (`136`). Each checks the ground (none: else `panic_fmt` at 6804), calls `duplex(480,
  960)` when four scalars wait, stores the scalar at lane `4 c` of the state (else `slice_index_fail` at 6797),
  counts it, and appends its 24 bytes to the proof, calling `do_reserve_and_handle(1200, len, 24)` when fewer
  than 24 bytes are free (`.LBB325_1093` to `.LBB325_1107`, 6930 to 6987).

The state's count is known at every cut (`0` after each `duplex`, which leaves nothing waiting), so every lane is
known: the stores at directives 3026, 3058, 3089, 3120 (counts `0` to `3`), 3151 (`0`, after the `duplex` of the
fifth scalar at 3145), 3182, 3214, 3247 (`1` to `3`); the panics' branches are decided by the walks. So is the
proof's length (`24 k` before the `k`-th append), and the first append's growth (capacity `0`).

Region `0` is the frame (2952 bytes from ghost `17`, slot `o(%rsp)` at offset `o + 8`, as `G0`). Region `1` is the
program (RBP, 216 bytes: the `fiat_shamir_iv` at `184`), `2` the public input (`472(%rsp)`, 48 bytes), `3` to `5`
the constants `.LCPI325_2` (the dwords `0, 6, 4, 0`), `.LCPI325_3` (`63`) and `.LCPI325_4` (`1`), label regions.
A loop's cut places the entries it reads at region `6`; an append's cut the proof's 24 new bytes.

Ghosts past the entry's: `18` the program, `19` the public input, `20` to `22` the constants' addresses; the
frame's words `23` (`136`, `log_inv_rate`), `24` (`448`, `mem_used`), `25` (`920`), `26` (`1696`), `27` (`1816`,
the result), `28` (`2152`, `cycles`), `29` and `30` (`1976` and `1984`, the entries' buffer and count), `31` to
`37` (`2056` to `2104`), `38` to `40` (`1824` to `1840`, `w.q`'s `Vec`), `41` and `42` (`1992`, `2000`);
`50` the running sum (`committed_size`); the loops' `51` to `54`, the vector accumulators' lanes `55` to `70`;
`60` and `61` a `duplex`'s count and ground (its memory results, `c2982r`, `c3146r`).
-/

namespace ProverX64V3Clmul.Shim.ProveExec.G2

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Prove.CpuProveExecution (code)
open ProverX64V3Clmul.Shim.ProveExec (frameSize)
open ProverX64V3Clmul.Shim.ProveExec.G0 (keepWords)

set_option Elab.async false

@[expose] public section

/-- The jumps G2's walks take (`jumpTable code` restricted to the piece's directives and the cold blocks it
reaches). -/
def jt : List (Nat × Nat) :=
  [(2660, 2668), (2664, 2672), (2667, 2933), (2671, 2950), (2674, 2790), (2677, 2891), (2880, 2806), (2890, 2933),
    (2927, 2907), (2949, 2941), (2954, 7829), (3005, 6799), (3016, 3022), (3025, 6792), (3035, 6930), (3044, 6799),
    (3047, 3053), (3056, 6792), (3067, 6937), (3076, 6799), (3079, 3085), (3088, 6792), (3098, 6944), (3107, 6799),
    (3110, 3116), (3119, 6792), (3129, 6951), (3138, 6799), (3141, 3147), (3150, 6792), (3160, 6958), (3169, 6799),
    (3172, 3178), (3181, 6792), (3191, 6965), (3200, 6799), (3203, 3209), (3213, 6792), (3223, 6972), (3232, 6799),
    (3235, 3241), (3245, 6792), (3256, 6980), (6936, 3036), (6943, 3068), (6950, 3099), (6957, 3130), (6964, 3161),
    (6971, 3192), (6979, 3224), (6987, 3257)]

/-- The constants' labels. -/
def labs : List (Label × Nat) := [(".LCPI325_2", 3), (".LCPI325_3", 4), (".LCPI325_4", 5)]

/-- The regions of every cut: the frame, the program, the public input, the constants. -/
def rs0 : List (Nat × Nat) := [(17, frameSize + 8), (18, 216), (19, 48), (20, 16), (21, 8), (22, 8)]

/-- The constants' words: `.LCPI325_2`'s dwords `0, 6, 4, 0`, `.LCPI325_3`'s `63`, `.LCPI325_4`'s `1`. -/
def constW : List Write :=
  [⟨3, 0, 8, .lit (6 * 2 ^ 32)⟩, ⟨3, 8, 8, .lit 4⟩, ⟨4, 0, 8, .lit 63⟩, ⟨5, 0, 8, .lit 1⟩]

/-- The frame's words every cut keeps: `&public_input` (`472`), the program (`224`), the live slots of the build's
stop and the witness's words G2 and the commit read (ghosts 23 to 42). -/
def slotW : List Write :=
  [⟨0, 480, 8, .ptr 2 0⟩, ⟨0, 232, 8, .ptr 1 0⟩, ⟨0, 144, 8, .var 23⟩, ⟨0, 456, 8, .var 24⟩,
    ⟨0, 928, 8, .var 25⟩, ⟨0, 1704, 8, .var 26⟩, ⟨0, 1824, 8, .var 27⟩, ⟨0, 2160, 8, .var 28⟩,
    ⟨0, 1984, 8, .var 29⟩, ⟨0, 1992, 8, .var 30⟩, ⟨0, 1832, 8, .var 38⟩, ⟨0, 1840, 8, .var 39⟩,
    ⟨0, 1848, 8, .var 40⟩, ⟨0, 2000, 8, .var 41⟩, ⟨0, 2008, 8, .var 42⟩] ++
    (List.range 6).map (fun j => ⟨0, 2064 + 8 * j, 8, .var (31 + j)⟩) ++ [⟨0, 2112, 8, .var 37⟩]

/-- The public input's top limbs (`16` and `40`), `0`: `public_input_bytes`' `assert!` holds, so the walk from the
join never reaches its `panic_fmt`. -/
def piTopW : List Write := [⟨2, 16, 8, .lit 0⟩, ⟨2, 40, 8, .lit 0⟩]

/-- The read-only regions: the program, the public input, the constants. -/
def ro0 : List Nat := [1, 2, 3, 4, 5]

/-- The alignment of the openings' `Vec` at `1216(%rsp)` (region offset `1224`; RSP is 16-aligned past the
pushes), which `ProverState::new` zeroes by `vmovdqa`, and of `.LCPI325_2`. -/
def bounds0 : List (Sym × Nat) := [alignFactAt 0 1224 16, alignFact 3 16]

/-- The frame below the return address: the locals and the pushes. -/
def dFrame : List (Nat × Nat × Nat) := [(0, 0, 2944)]

/-- A cut of G2: `rs0` and `extra` (regions 6 on), RSP and `regs`, the pushes, the constants, `slotW` and `ws`. -/
def mk (i : Nat) (regs : List (Reg64 × Sym)) (ws : List Write := []) (ret : Nat := 0)
    (extra : List (Nat × Nat) := []) (aliases : List (Sym × Nat × Int) := []) (vregs : List (RegMm × List Sym) := [])
    (born : List Nat := []) (ro : List Nat := []) : Cut2 where
  i := i
  ret := ret
  rs := rs0 ++ extra
  regs := (.rsp, .ptr 0 8) :: regs
  vregs := vregs
  words := keepWords ++ constW ++ piTopW ++ slotW ++ ws
  dirty := dFrame ++ born.map fun r => (r, 0, 24)
  born := born
  labels := labs
  ro := ro0 ++ ro
  bounds := bounds0
  aliases := aliases

/-! ## `drop(exec)` and `committed_size` -/

/-- RBP the program. -/
def progR : List (Reg64 × Sym) := [(.rbp, .ptr 1 0)]

/-- **The build's stop** (2656): `drop_glue::<Trace>` on the trace at `536(%rsp)`; it returns to 2658. -/
def c2656 : Cut2 := mk 2656 progR (ret := 2658)

/-- **After `drop_glue::<Trace>`** (2658). -/
def c2658 : Cut2 := mk 2658 progR

/-- The loops' registers: RAX the entries' count (ghost 30), RCX their buffer (29), R9 the public input, RBP the
program. -/
def loopR : List (Reg64 × Sym) := [(.rax, .var 30), (.rcx, .var 29), (.r9, .ptr 2 0), (.rbp, .ptr 1 0)]

/-- The vector accumulators' lanes: YMM`r` the four from ghost `j`. -/
def acc (r : RegMm) (j : Nat) : RegMm × List Sym := (r, (List.range 4).map fun i => .var (j + i))

/-- `.LCPI325_3` broadcast at `192(%rsp)` (the four lanes `63`). -/
def b63W : List Write := (List.range 4).map fun i => ⟨0, 200 + 8 * i, 8, .lit 63⟩

/-- **The 16-entry loop** (`.LBB325_459`, 2806): RDI the next entries (ghost 53, region 6, 384 bytes), R8 the
entries left (54), RSI the scalar tail (52), RDX the vector part (51); YMM0, YMM4, YMM5, YMM6 the sums' lanes (55
to 70), YMM3 the lanes `1`, `192(%rsp)` the lanes `63`. -/
def c2806 : Cut2 :=
  mk 2806 (loopR ++ [(.rdx, .var 51), (.rsi, .var 52), (.rdi, .var 53), (.r8, .var 54)]) b63W
    (extra := [(53, 384)]) (aliases := [(.var 53, 6, 0)]) (ro := [6])
    (vregs := [acc .mm0 55, acc .mm4 59, acc .mm5 63, acc .mm6 67, (.mm3, [.lit 1, .lit 1, .lit 1, .lit 1])])

/-- **The 4-entry loop** (`.LBB325_462`, 2907): RDI the next entries (ghost 53, region 6, 96 bytes), RSI minus the
entries left (54), RDX the vector part (51); YMM0 the sum's lanes (55 to 58), XMM1 `.LCPI325_2`, YMM2 the lanes
`63`, YMM3 the lanes `1`. -/
def c2907 : Cut2 :=
  mk 2907 (loopR ++ [(.rdx, .var 51), (.rsi, .var 54), (.rdi, .var 53)])
    (extra := [(53, 96)]) (aliases := [(.var 53, 6, 0)]) (ro := [6])
    (vregs := [acc .mm0 55, (.mm1, [.lit (6 * 2 ^ 32), .lit 4]), (.mm2, [.lit 63, .lit 63, .lit 63, .lit 63]),
      (.mm3, [.lit 1, .lit 1, .lit 1, .lit 1])])

/-- **The scalar loop** (`.LBB325_465`, 2941): RCX the next entry's log byte (ghost 53; the entry, region 6, 24
bytes from `8` below it), RAX the entries left (54), R8 the sum (50), RDX `1`, RSI `0`. -/
def c2941 : Cut2 :=
  mk 2941 [(.rax, .var 54), (.rcx, .var 53), (.rdx, .lit 1), (.rsi, .lit 0), (.r8, .var 50), (.r9, .ptr 2 0),
    (.rbp, .ptr 1 0)]
    (extra := [(52, 24)]) (aliases := [(.var 53, 6, 8)]) (ro := [6])

/-- **The sum's join** (`.LBB325_466`, 2950): R8 `committed_size` (ghost 50); `duplex` returns to 2982. -/
def c2950 : Cut2 := mk 2950 [(.r8, .var 50), (.r9, .ptr 2 0), (.rbp, .ptr 1 0)] (ret := 2982)

/-! ## `ProverState::new` and `announce_public` -/

/-- `committed_size` at `896(%rsp)`. -/
def sizeW : List Write := [⟨0, 904, 8, .var 50⟩]

/-- **After `FiatShamirState::new`'s `duplex`** (2982), as the call leaves it: the state's count (`712`) and
ground (`480`) its memory results (ghosts 60, 61); it returns where `c2982` does, so that `At2.recut` refines it. -/
def c2982r : Cut2 := mk 2982 [] (sizeW ++ [⟨0, 720, 8, .var 60⟩, ⟨0, 488, 8, .var 61⟩]) (ret := 6935)

/-- **After `FiatShamirState::new`'s `duplex`** (2982): nothing waiting, no ground (`c2982r` with its ghosts `0`);
the first append grows the proof, `do_reserve_and_handle` returns to 6935. -/
def c2982 : Cut2 := mk 2982 [] (sizeW ++ [⟨0, 720, 8, .lit 0⟩, ⟨0, 488, 8, .lit 0⟩]) (ret := 6935)

/-- The scalars `announce_public` holds in registers from 3006: RBX, R13, R12, R15, RBP the rows `2056` to `2088`
(ghosts 31 to 35); R14 `log_mem` (37) until the second store, then `992(%rsp)`; RBP `2^61 - 1` from the last
store on. -/
def scalR (k : Nat) : List (Reg64 × Sym) :=
  [(.rbx, .var 31), (.r13, .var 32), (.r12, .var 33), (.r15, .var 35)] ++
    [(.rbp, if k = 7 then .lit (2 ^ 61 - 1) else .var 34), (.r14, if k = 0 then .var 37 else .ptr 0 1000)]

/-- The state's words after `k` stores: ground none, `c` scalars waiting; `192(%rsp)` the sixth row. -/
def stW (c : Nat) : List Write :=
  sizeW ++ [⟨0, 200, 8, .var 36⟩, ⟨0, 968, 8, .lit 0⟩, ⟨0, 1200, 8, .lit c⟩]

/-- The scalars stored before the `k`-th append's growth, mod the `duplex` of the fifth. -/
def waiting (k : Nat) : Nat := if k < 4 then k + 1 else k - 3

/-- The proof's length before the `k`-th append: `24 k`. -/
def lenW (k : Nat) : List Write := [⟨0, 1224, 8, .lit (24 * k)⟩]

/-- The `k`-th append's growth's return (`.LBB325_1093` + `7 k`, 6935 + `7 k`; 6977 and 6985 for the last two
reload a word first). -/
def resRet (k : Nat) : Nat := [6935, 6942, 6949, 6956, 6963, 6970, 6977, 6985].getD k 0

/-- The `k`-th append (`.LBB325_472` to `.LBB325_507`). -/
def appAt (k : Nat) : Nat := [3036, 3068, 3099, 3130, 3161, 3192, 3224, 3257].getD k 0

/-- **After the `k`-th growth** (`resRet k`). -/
def cR (k : Nat) : Cut2 := mk (resRet k) (scalR k) (stW (waiting k) ++ lenW k)

/-- The proof's 24 new bytes at its buffer (`1208(%rsp)`) plus its length `24 k`: region 6, born. -/
def appAl (k : Nat) : List (Sym × Nat × Int) := [(.load 0 1216 8, 6, -(24 * k : Int))]

/-- **The `k`-th append**: RSI the proof's length; the next growth returns to `resRet (k + 1)`, the fifth
scalar's `duplex` (after the fourth append) to 3146. -/
def cA (k : Nat) : Cut2 :=
  mk (appAt k) (scalR k ++ [(.rsi, .lit (24 * k))]) (stW (waiting k) ++ lenW k)
    (ret := if k = 3 then 3146 else resRet (k + 1)) (extra := [(62, 24)]) (aliases := appAl k) (born := [6])

/-- **After the fifth scalar's `duplex`** (3146), as the call leaves it: the count (`1192`) and the ground
(`960`) its memory results (ghosts 60, 61); it returns where `c3146` does. -/
def c3146r : Cut2 :=
  mk 3146 (scalR 4) (sizeW ++ [⟨0, 200, 8, .var 36⟩, ⟨0, 968, 8, .var 61⟩, ⟨0, 1200, 8, .var 60⟩] ++ lenW 4)
    (ret := 6963)

/-- **After the fifth scalar's `duplex`** (3146): nothing waiting, no ground; the growth returns to 6963. -/
def c3146 : Cut2 := mk 3146 (scalR 4) (stW 0 ++ lenW 4) (ret := 6963)

/-- **The commit fragment's start** (3267): RBP `2^61 - 1`, R14 `992(%rsp)`; the proof's length `192`, the eight
scalars counted (four waiting); `848(%rsp)` `2`, `880` `0`. -/
def c3267 : Cut2 :=
  mk 3267 [(.rbp, .lit (2 ^ 61 - 1)), (.r14, .ptr 0 1000)]
    (stW 4 ++ lenW 8 ++ [⟨0, 856, 8, .lit 2⟩, ⟨0, 888, 8, .lit 0⟩])

/-- The cuts of G2's walks. -/
def cuts : List Nat :=
  [2658, 2806, 2907, 2941, 2950, 2982, 3146, 3267] ++ (List.range 8).map resRet ++ (List.range 8).map appAt

/-! ## The walks -/

sym_walk w2656 := run code jt cuts c2656.i c2656.S
sym_walk w2658 := run code jt cuts c2658.i c2658.S
sym_walk w2806 := run code jt cuts c2806.i c2806.S
sym_walk w2907 := run code jt cuts c2907.i c2907.S
sym_walk w2941 := run code jt cuts c2941.i c2941.S
sym_walk w2950 := run code jt cuts c2950.i c2950.S
sym_walk w2982 := run code jt cuts c2982.i c2982.S
sym_walk wR0 := run code jt cuts (cR 0).i (cR 0).S
sym_walk wR1 := run code jt cuts (cR 1).i (cR 1).S
sym_walk wR2 := run code jt cuts (cR 2).i (cR 2).S
sym_walk wR3 := run code jt cuts (cR 3).i (cR 3).S
sym_walk wR4 := run code jt cuts (cR 4).i (cR 4).S
sym_walk wR5 := run code jt cuts (cR 5).i (cR 5).S
sym_walk wR6 := run code jt cuts (cR 6).i (cR 6).S
sym_walk wR7 := run code jt cuts (cR 7).i (cR 7).S
sym_walk wA0 := run code jt cuts (cA 0).i (cA 0).S
sym_walk wA1 := run code jt cuts (cA 1).i (cA 1).S
sym_walk wA2 := run code jt cuts (cA 2).i (cA 2).S
sym_walk wA3 := run code jt cuts (cA 3).i (cA 3).S
sym_walk wA4 := run code jt cuts (cA 4).i (cA 4).S
sym_walk wA5 := run code jt cuts (cA 5).i (cA 5).S
sym_walk wA6 := run code jt cuts (cA 6).i (cA 6).S
sym_walk wA7 := run code jt cuts (cA 7).i (cA 7).S
sym_walk w3146 := run code jt cuts c3146.i c3146.S

/-! ## The edge checks

Each leaf against its target cut, in the walks' module (the kernel does not unfold another module's walk
states). A loop's new ghosts are the leaf's own values (`rg`, `lane`): what they are is the next stage's. The
leaves' writes lie in the frame (`limF`) and, at an append, in the proof's 24 new bytes (`limA`). The calls: no
register result; `drop_glue::<Trace>` and `do_reserve_and_handle` write none of the regions but the `RawVecInner`
at `1200(%rsp)`; `duplex` writes the state and the challenge, the state's count and ground its memory results. -/

/-- A leaf's register `r` (`0` if unknown). -/
def rg (S : SState) (r : Reg64) : Sym := (S.reg r).getD (.lit 0)

/-- Lane `i` of a leaf's vector register `m`. -/
def lane (S : SState) (m : RegMm) (i : Nat) : Sym := ((S.vreg m).getD []).getD i (.lit 0)

/-- The ghosts of YMM`m`'s four lanes from `j`, the leaf's. -/
def accσ (S : SState) (m : RegMm) (j : Nat) : List (Nat × Sym) := (List.range 4).map fun i => (j + i, lane S m i)

/-- The 16-entry loop's ghosts at a leaf: the registers and the four accumulators. -/
def σ2806 (S : SState) : List (Nat × Sym) :=
  [(51, rg S .rdx), (52, rg S .rsi), (53, rg S .rdi), (54, rg S .r8)] ++ accσ S .mm0 55 ++ accσ S .mm4 59 ++
    accσ S .mm5 63 ++ accσ S .mm6 67

/-- The 4-entry loop's ghosts at a leaf. -/
def σ2907 (S : SState) : List (Nat × Sym) :=
  [(51, rg S .rdx), (54, rg S .rsi), (53, rg S .rdi)] ++ accσ S .mm0 55

/-- The scalar loop's ghosts at a leaf: the entries left, the log byte's address and the entry's, the sum. -/
def σ2941 (S : SState) : List (Nat × Sym) :=
  [(54, rg S .rax), (53, rg S .rcx), (52, .bin .sub .W64 (rg S .rcx) (.lit 8)), (50, rg S .r8)]

/-- The frame's writes. -/
def limF : List (Nat × Nat × Nat) := dFrame

/-- The frame's and the append's writes. -/
def limA : List (Nat × Nat × Nat) := dFrame ++ [(6, 0, 24)]

/-- **`drop_glue::<Trace>`** on the trace at `536(%rsp)`. -/
theorem w2656_ok : w2656.S0.reg .rdi = some (.ptr 0 544) ∧ w2656.S0.reg .rsp = some (.ptr 0 0) ∧
    callOk2 [] [] [] c2656 c2658 6 w2656.S0 limF [] [] = true := by
  decide +kernel

/-- `drop_glue::<Trace>`'s leaf writes only the return slot. -/
theorem w2656_wl : writesWithin w2656.S0 [(0, 0, 8)] = true := by
  decide +kernel

/-- `drop_glue::<Trace>`'s call leaf covers the frame. -/
theorem c2656_cov : (c2656.dirty ++ limF ++ []).all (covered [] (exOf [] []) c2656 c2658) = true := by
  decide +kernel

/-- **No entry: to the join**, the sum `0`. -/
theorem w2658_2950 : edgeOk2 [(50, .lit 0)] c2658 c2950 6 w2658.S0 limF = true := by
  decide +kernel

/-- **To the 16-entry loop** (16 entries or more). -/
theorem w2658_2806 : edgeOk2 (σ2806 w2658.S1) c2658 c2806 6 w2658.S1 limF = true := by
  decide +kernel

/-- **To the 4-entry loop** (5 to 16 entries). -/
theorem w2658_2907 : edgeOk2 (σ2907 w2658.S2) c2658 c2907 6 w2658.S2 limF = true := by
  decide +kernel

/-- **To the scalar loop** (1 to 4 entries). -/
theorem w2658_2941 : edgeOk2 (σ2941 w2658.S3) c2658 c2941 6 w2658.S3 limF = true := by
  decide +kernel

/-- **The 16-entry loop's next round, and its ends** (to the scalar loop or the 4-entry loop). -/
theorem w2806_ok : edgeOk2 (σ2806 w2806.S0) c2806 c2806 6 w2806.S0 limF = true ∧
    edgeOk2 (σ2941 w2806.S1) c2806 c2941 6 w2806.S1 limF = true ∧
    edgeOk2 (σ2907 w2806.S2) c2806 c2907 6 w2806.S2 limF = true := by
  decide +kernel

/-- **The 4-entry loop's next round, and its end** (to the scalar loop). -/
theorem w2907_ok : edgeOk2 (σ2907 w2907.S0) c2907 c2907 6 w2907.S0 limF = true ∧
    edgeOk2 (σ2941 w2907.S1) c2907 c2941 6 w2907.S1 limF = true := by
  decide +kernel

/-- **The scalar loop's next round, and its end** (to the join). -/
theorem w2941_ok : edgeOk2 (σ2941 w2941.S0) c2941 c2941 6 w2941.S0 limF = true ∧
    edgeOk2 [(50, rg w2941.S0 .r8)] c2941 c2950 6 w2941.S0 limF = true := by
  decide +kernel

/-- `FiatShamirState::new`'s `duplex(1344(%rsp), 480(%rsp))`, the walk's only leaf: `public_input_bytes`' `assert!`
holds (`piTopW`), so its `panic_fmt` is not reached. -/
theorem w2950_dup : w2950.S0.reg .rdi = some (.ptr 0 1352) ∧ w2950.S0.reg .rsi = some (.ptr 0 488) ∧
    w2950.S0.reg .rsp = some (.ptr 0 0) ∧
    callOk2 [] [] [(0, 720, 60), (0, 488, 61)] c2950 c2982r 6 w2950.S0 limF [(0, 488, 728), (0, 1352, 1376)] [] =
      true := by
  decide +kernel

/-- `duplex`'s call leaf covers the frame, the state at `480(%rsp)` and the challenge's slot. -/
theorem c2950_cov : (c2950.dirty ++ limF ++ [(0, 488, 728), (0, 1352, 1376)]).all
    (covered [] (exOf [] [(0, 720, 60), (0, 488, 61)]) c2950 c2982r) = true := by
  decide +kernel

/-- The `k`-th growth's call: `do_reserve_and_handle(1200(%rsp), 24 k, 24)`. -/
def ResArgs (S : SState) (k : Nat) : Prop :=
  S.reg .rdi = some (.ptr 0 1208) ∧ S.reg .rsi = some (.lit (24 * k)) ∧ S.reg .rdx = some (.lit 24) ∧
    S.reg .rsp = some (.ptr 0 0)

instance (S : SState) (k : Nat) : Decidable (ResArgs S k) := by unfold ResArgs; infer_instance

/-! ### The state's bytes the walks write (probes) -/

/-- `FiatShamirState::new`'s writes to the state at `480(%rsp)` (region offset `488`): the ground's tag `0`, the
IV (`184(%rbp)`), the public input's four low limbs, zeros to the count. -/
def rawW (j : Nat) : Option (Sym × Nat) :=
  if j < 8 then some (.lit 0, j)
  else if j < 32 then none
  else if j < 64 then some (.load 1 (184 + (j - 32) / 8 * 8) 8, j % 8)
  else if j < 96 then some (.load 2 ([0, 8, 24, 32].getD ((j - 64) / 8) 0) 8, j % 8)
  else some (.lit 0, j % 8)

theorem w2950_raw : ∀ j < 240, findWrite 0 (488 + j) w2950.S0.mem = rawW j := by
  decide +kernel

/-- The state copied from `480(%rsp)` to `960(%rsp)`: the ground's tag `0`, the rest as loaded. -/
def copyW (j : Nat) : Option (Sym × Nat) :=
  if j < 8 then some (.lit 0, j) else some (.load 0 (488 + j / 8 * 8) 8, j % 8)

/-- The copy with the first scalar stored at lane `0` (`log_mem`, ghost 37) and counted (`cnt`). -/
def firstW (cnt : Sym) (j : Nat) : Option (Sym × Nat) :=
  if 232 ≤ j then some (cnt, j - 232)
  else if j < 32 ∨ 64 ≤ j then copyW j
  else if j < 40 then some (.var 37, j - 32)
  else if j < 48 then some (.lit 0, j - 40)
  else if j < 56 then some (.lit 0, j - 48)
  else some (.lit 1, j - 56)

theorem w2982_first1 : ∀ j < 240, findWrite 0 (968 + j) w2982.S0.mem = firstW (.lit 1) j := by
  decide +kernel

/-- **The first append's growth** (the proof's capacity `0`). -/
theorem w2982_ok : ResArgs w2982.S0 0 ∧ callOk2 [] [] [] c2982 (cR 0) 6 w2982.S0 limF [(0, 1208, 1224)] [] = true := by
  decide +kernel

/-- The `k`-th append's region base: the proof's buffer plus `24 k`. -/
def appσ (k : Nat) : List (Nat × Sym) := [(62, mkAdd64 (.load 0 1216 8) (.lit (24 * k)))]

/-- **After each growth, to its append.** -/
theorem wR_ok : edgeOk2 (appσ 0) (cR 0) (cA 0) 6 wR0.S0 limF = true ∧
    edgeOk2 (appσ 1) (cR 1) (cA 1) 6 wR1.S0 limF = true ∧ edgeOk2 (appσ 2) (cR 2) (cA 2) 6 wR2.S0 limF = true ∧
    edgeOk2 (appσ 3) (cR 3) (cA 3) 6 wR3.S0 limF = true ∧ edgeOk2 (appσ 4) (cR 4) (cA 4) 6 wR4.S0 limF = true ∧
    edgeOk2 (appσ 5) (cR 5) (cA 5) 6 wR5.S0 limF = true ∧ edgeOk2 (appσ 6) (cR 6) (cA 6) 6 wR6.S0 limF = true ∧
    edgeOk2 (appσ 7) (cR 7) (cA 7) 6 wR7.S0 limF = true := by
  decide +kernel

/-- **The `k`-th append, then the next scalar: its growth or its append.** -/
theorem wA_ok :
    (ResArgs wA0.S0 1 ∧ callOk2 [] [] [] (cA 0) (cR 1) 6 wA0.S0 limA [(0, 1208, 1224)] [] = true ∧
      edgeOk2 (appσ 1) (cA 0) (cA 1) 6 wA0.S1 limA = true) ∧
    (ResArgs wA1.S0 2 ∧ callOk2 [] [] [] (cA 1) (cR 2) 6 wA1.S0 limA [(0, 1208, 1224)] [] = true ∧
      edgeOk2 (appσ 2) (cA 1) (cA 2) 6 wA1.S1 limA = true) ∧
    (ResArgs wA2.S0 3 ∧ callOk2 [] [] [] (cA 2) (cR 3) 6 wA2.S0 limA [(0, 1208, 1224)] [] = true ∧
      edgeOk2 (appσ 3) (cA 2) (cA 3) 6 wA2.S1 limA = true) ∧
    (ResArgs wA4.S0 5 ∧ callOk2 [] [] [] (cA 4) (cR 5) 6 wA4.S0 limA [(0, 1208, 1224)] [] = true ∧
      edgeOk2 (appσ 5) (cA 4) (cA 5) 6 wA4.S1 limA = true) ∧
    (ResArgs wA5.S0 6 ∧ callOk2 [] [] [] (cA 5) (cR 6) 6 wA5.S0 limA [(0, 1208, 1224)] [] = true ∧
      edgeOk2 (appσ 6) (cA 5) (cA 6) 6 wA5.S1 limA = true) ∧
    (ResArgs wA6.S0 7 ∧ callOk2 [] [] [] (cA 6) (cR 7) 6 wA6.S0 limA [(0, 1208, 1224)] [] = true ∧
      edgeOk2 (appσ 7) (cA 6) (cA 7) 6 wA6.S1 limA = true) := by
  decide +kernel

/-- **The fourth append, then the fifth scalar's `duplex(480(%rsp), 960(%rsp))`**, four scalars waiting. -/
theorem wA3_dup : wA3.S0.reg .rdi = some (.ptr 0 488) ∧ wA3.S0.reg .rsi = some (.ptr 0 968) ∧
    wA3.S0.reg .rsp = some (.ptr 0 0) ∧
    callOk2 [] [] [(0, 1200, 60), (0, 968, 61)] (cA 3) c3146r 6 wA3.S0 limA [(0, 968, 1208), (0, 488, 512)] [] =
      true := by
  decide +kernel

/-- **After the `duplex`, the fifth scalar: its growth or its append.** -/
theorem w3146_ok : ResArgs w3146.S0 4 ∧ callOk2 [] [] [] c3146 (cR 4) 6 w3146.S0 limF [(0, 1208, 1224)] [] = true ∧
    edgeOk2 (appσ 4) c3146 (cA 4) 6 w3146.S1 limF = true := by
  decide +kernel

/-- **The last append, to the commit fragment's start.** -/
theorem wA7_ok : edgeOk2 [] (cA 7) c3267 6 wA7.S0 limA = true := by
  decide +kernel

end

end ProverX64V3Clmul.Shim.ProveExec.G2
