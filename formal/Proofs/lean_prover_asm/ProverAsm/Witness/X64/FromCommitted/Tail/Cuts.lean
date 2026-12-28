module

public import Elf.X64.Sym.Cfg.Cut2
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.WitnessFromCommitted

/-!
# `from_committed` after the tasks: the cuts

The last part of `Witness::from_committed`, from `.LBB205_30` (directive `331`) to the return: `IN_TASK`
cleared; the padding block, if blocks follow the inputs (`malloc` of a one-block extent, `block_lanes_into` with
`Some` of its slot, the lanes freed); the `Vec<Extent>`'s buffer; the `Witness` written at the result; the slots'
`Vec` freed. The cuts are of a function entered with the memory of directive `331` (`Facts.lean`).

The regions (`rs`), by the ghosts that name their bases:

- `0`, the frame: the `224` bytes below the entry's RSP and the return address (ghost `17`, `8` bytes below RSP, which
  take a call's return address);
- `1`, the result (ghost `5`, RDI at the entry, 88 bytes); `2`, `IN_TASK` (ghost `22`, one byte);
- `3`, `4`: the GOT slots of `malloc` and `free` (ghosts `18`, `19`), read only;
- `5`, from directive `368` on: the `Vec<Extent>`'s buffer (ghost `36`, 40 bytes, `malloc`'s).

The other ghosts: `23` the extent's words and `24` its buffer; `25` `n_log`, `26` `depth`; `27` the slots' `Vec`'s
capacity and `28` its buffer; `29` `written`; `30` the shape's blocks; `31` and `32` the padding's capacity (or
`-1`, no padding) and buffer; `33` the padding's extent; `34` and `35` the lanes' capacity and buffer.

The frame's words (offsets from RSP, the region's plus `8`): `0` `IN_TASK`'s address, `8` the extent's words, `32` its
buffer, `40` the lanes' `Vec`, `64` `n_log`, `72` `depth`, `80` the padding's `Option<Slot>`, then the extents' `Vec`,
`128` the slots' `Vec`, `152` the result.
-/

namespace ProverAsm.Witness.X64.FromCommitted.Tail

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- The jump table of `code`, written out (`jumpTable code`): each direct jump's index with the index of its
target's first label. A walk takes it as a hint and checks each target. -/
def jt : List (Nat × Nat) := [
  (19, 462), (21, 466), (32, 471), (43, 45), (51, 66), (60, 604), (68, 94), (78, 608), (88, 98),
  (93, 160), (97, 181), (158, 121), (173, 455), (179, 171), (199, 476), (205, 483), (208, 323),
  (212, 323), (215, 509), (223, 513), (227, 521), (232, 529), (245, 542), (249, 425), (261, 257),
  (266, 273), (272, 268), (278, 550), (282, 557), (287, 563), (293, 298), (297, 592), (302, 573),
  (304, 310), (309, 598), (315, 583), (317, 331), (322, 618), (325, 331), (339, 360), (345, 613),
  (356, 362), (359, 362), (367, 487), (379, 492), (388, 506), (393, 506), (399, 502), (413, 416),
  (429, 435), (434, 250), (438, 431), (441, 431), (446, 431), (454, 431), (461, 618), (465, 22),
  (482, 618), (486, 206), (491, 618), (501, 618), (508, 618), (512, 216), (520, 228), (528, 233),
  (541, 618), (549, 618), (556, 283), (562, 288), (572, 618), (581, 305), (582, 310), (590, 331),
  (591, 318), (595, 298), (597, 298), (601, 310), (603, 310), (612, 618), (622, 651), (625, 651),
  (632, 700), (636, 713), (646, 653), (655, 686), (663, 659), (668, 641), (673, 669), (674, 641),
  (680, 700), (683, 700), (688, 700), (693, 696), (702, 705), (707, 713), (708, 716), (715, 719)]

/-- The cuts the walks stop at: the cuts below, the failed allocations' calls of `handle_error` and
`handle_alloc_error` (`617`, `487`), the failed `assert!`s of `from_extents` (`492`, `506`, `502`). -/
def cuts : List Nat := [331, 344, 354, 359, 362, 366, 368, 416, 617, 487, 492, 506, 502]

/-- `block_lanes_into`'s label. -/
abbrev blockLanesSym : Label :=
  "_RNvNtCsgcXrHLfkoV6_21keccak_gkr_x86v3clmul7witness16block_lanes_into"

/-- The pushed registers and the return address. -/
def savedWords : List Write :=
  [⟨0, 224, 8, .var 16⟩, ⟨0, 176, 8, .var 1⟩, ⟨0, 184, 8, .var 12⟩, ⟨0, 192, 8, .var 13⟩,
    ⟨0, 200, 8, .var 14⟩, ⟨0, 208, 8, .var 15⟩, ⟨0, 216, 8, .var 7⟩]

/-- The GOT slots' words. -/
def gotWs : List Write := [⟨3, 0, 8, .label "malloc"⟩, ⟨4, 0, 8, .label "free"⟩]

/-- The GOT slots' labels. -/
def labs : List (Label × Nat) := [("malloc@GOTPCREL", 3), ("free@GOTPCREL", 4)]

/-- The regions. -/
def rs : List (Nat × Nat) := [(17, 232), (5, 88), (22, 1), (18, 8), (19, 8)]

/-- RSP plus `64`, where the code loads the shape with an aligned move, is a multiple of `16`. -/
def frameAlign : Sym × Nat := alignFactAt 0 72 16

/-- A frame word: offset `o` of the code, region offset `o + 8`. -/
def fw (o : Nat) (v : Sym) : Write := ⟨0, o + 8, 8, v⟩

/-- The words that stay to the end: the extent, the shape, the slots' `Vec`, the result. -/
def wT : List Write :=
  [fw 8 (.var 23), fw 32 (.var 24), fw 64 (.var 25), fw 72 (.var 26), fw 128 (.var 27), fw 136 (.var 28),
    fw 152 (.ptr 1 0)]

/-- `IN_TASK` is clear from directive `344` on. -/
def itW : Write := ⟨2, 0, 1, .lit 0⟩

/-- The common fields of the cuts. -/
def base (i : Nat) (regs : List (Reg64 × Sym)) (words : List Write) (ret : Nat := 0) : Cut2 where
  i := i
  rs := rs
  regs := (.rsp, .ptr 0 8) :: regs
  words := savedWords ++ gotWs ++ words
  dirty := [(0, 0, 224), (1, 0, 88), (2, 0, 1)]
  labels := labs
  bounds := [frameAlign]
  ro := [3, 4]
  ret := ret

/-- **After the tasks** (`.LBB205_30`): R15 `written`. -/
def t331 : Cut2 := base 331 [(.r15, .var 29)] (fw 0 (.ptr 2 0) :: wT) 344

/-- After the `malloc` of the padding's extent: RAX the extent. -/
def t344 : Cut2 := base 344 [(.rax, .var 33), (.r12, .var 30), (.r14, .var 26), (.r15, .var 29)] (itW :: wT) 354

/-- After `block_lanes_into`: RBX the extent, the lanes' `Vec` at `40`. -/
def t354 : Cut2 :=
  base 354 [(.rbx, .var 33), (.r12, .var 30), (.r15, .var 29)] (itW :: wT ++ [fw 40 (.var 34), fw 48 (.var 35)]) 359

/-- After the lanes' `free`. -/
def t359 : Cut2 :=
  base 359 [(.rbx, .var 33), (.r12, .var 30), (.r14, .lit 320000), (.r15, .var 29)] (itW :: wT)

/-- The padding built, or none (`.LBB205_102`): R14 its capacity or `-1`, RBX its buffer. -/
def t362 : Cut2 :=
  base 362 [(.rbx, .var 32), (.r12, .var 30), (.r14, .var 31), (.r15, .var 29)] (itW :: wT) 366

/-- After the `malloc` of the `Vec<Extent>`'s buffer: RAX the buffer. -/
def t366 : Cut2 :=
  base 366 [(.rax, .var 36), (.rbx, .var 32), (.r12, .var 30), (.r14, .var 31), (.r15, .var 29)] (itW :: wT)

/-- The buffer allocated: a region of its own. -/
def t368 : Cut2 :=
  { base 368 [(.rax, .ptr 5 0), (.rbx, .var 32), (.r12, .var 30), (.r14, .var 31), (.r15, .var 29)] (itW :: wT) 416 with
    rs := rs ++ [(36, 40)]
    dirty := [(0, 0, 224), (1, 0, 88), (2, 0, 1), (5, 0, 40)]
    born := [5] }

/-- The `Witness` at the result and the extent in the `Vec`'s buffer. -/
def outWords : List Write :=
  [itW, ⟨1, 0, 8, .lit 1⟩, ⟨1, 8, 8, .ptr 5 0⟩, ⟨1, 16, 8, .lit 1⟩, ⟨1, 24, 8, .var 31⟩, ⟨1, 32, 8, .var 32⟩,
    ⟨1, 40, 8, .lit 320000⟩, ⟨1, 48, 8, .var 29⟩, ⟨1, 56, 8, .lit 1⟩, ⟨1, 64, 8, .var 25⟩, ⟨1, 72, 8, .var 26⟩,
    ⟨1, 80, 8, .var 29⟩, ⟨5, 0, 8, .var 23⟩, ⟨5, 8, 8, .var 24⟩, ⟨5, 16, 8, .var 23⟩, ⟨5, 24, 8, .lit 0⟩,
    ⟨5, 32, 8, .var 29⟩]

/-- The epilogue (`.LBB205_116`): the slots' `Vec` freed. -/
def t416 : Cut2 :=
  { base 416 [] outWords with
    rs := rs ++ [(36, 40)]
    dirty := [(0, 0, 224), (1, 0, 88), (2, 0, 1), (5, 0, 40)]
    born := [5] }

/-- The shape's blocks, as the code computes them: `(1 << (n_log mod 256)) >> 9`. -/
def blocksS : Sym :=
  .bin .shr .W64 (.bin .shl .W64 (.lit 1) (.un (.zext .W8) .W32 (.un (.bytes 0 1) .W64 (.var 25)))) (.lit 9)

/-- The edge to `t344`: the shape's blocks. -/
def σ344 : List (Nat × Sym) := [(30, blocksS)]

/-- The edge to `t362` without padding: the shape's blocks, the tag `-1`, RBX as it is. -/
def σNone : List (Nat × Sym) := [(30, blocksS), (31, .lit 18446744073709551615), (32, .reg .rbx)]

/-- The edge to `t362` with the padding: its capacity `320000`, its buffer the extent. -/
def σPad : List (Nat × Sym) := [(31, .lit 320000), (32, .var 33)]

end

end ProverAsm.Witness.X64.FromCommitted.Tail
