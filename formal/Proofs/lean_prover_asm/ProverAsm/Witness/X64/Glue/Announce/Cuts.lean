module

public import Elf.X64.Sym.Cfg.Got
public import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution

/-!
# The transcript prologue inlined into `cpu::prove_execution`: the cuts of its chain

The chain of `ProverAsm.Statement.Glue.proveAnnounceLoc`'s fragment from directive 2950 (`.LBB325_466`,
`committed_size`'s sum in R8) to the stop, directive 3267: `FiatShamirState::new` (the IV and the public input in
lanes `0..8`, `duplex` at 2981), `ProverState::from_fs` (the copy to `960(%rsp)`), and `announce_public`'s eight
`add_scalar`s. The number of scalars waiting is a constant at every step: `0` after `new`, so only the fifth
scalar's `absorb` permutes (`duplex` at 3145). Each scalar's push on the proof calls `do_reserve_and_handle` when the
proof is full (the out-of-line blocks `.LBB325_1093` to `_1107`, directives 6930 to 6987, which jump back).

The cuts: `c0` the start (2950); `cD1` after the seed's `duplex` (2982); `cM j` the push of scalar `j`
(`.LBB325_472` to `_507`: 3036, 3068, 3099, 3130, 3161, 3192, 3224, 3257); `cR j` after its `do_reserve_and_handle`
(6935, 6942, 6949, 6956, 6963, 6970, 6977, 6985); `cD2` after the fifth scalar's `duplex` (3146); `cE` the stop
(3267).

The regions: 0 the enclosing frame from the callees' return slot, 8 bytes below RSP, to `2888` above it, so that
frame slot `o(%rsp)` is offset `o + 8` of region 0 (ghost 17 is RSP − 8, `fsz = 8`); 1 the public input's 48
bytes (ghost 18); 2 the IV's 32 bytes (ghost 19, at `184(%rbp)`); at scalar `j`'s push and after its
`do_reserve_and_handle`, 3 the slot the scalar goes to, the 24 bytes `24 (j - 1)` into the proof's block (ghost 20,
the block ghost 21: `RAX + RSI` aliases it). The proof's bytes before the slot are no region: the cut proof carries
them as a fact (`ProofSoFar`), and each edge into a push's cut makes the slot fresh. After the seed's `duplex`,
`1216(%rsp)` is 16-aligned (`frameAlign`, for the `vmovdqa` there).

The ghosts from 22: the scalars, the memory's log-size (`2104(%rsp)`, 22), the row counts (`2056(%rsp)` to
`2096(%rsp)`, 23 to 28) and the rate (`136(%rsp)`, 29); the public input's words (30 to 33); the IV's (34 to 37);
the proof's capacity (50) and block (21); after the seed's `duplex` the state's 30 words (64 to 93: the spare words
65 to 67, the capacity's lanes 84 to 92), after the fifth scalar's those of the `ProverState`'s (94 to 123: 95 to 97,
114 to 122).
-/

namespace ProverAsm.Witness.X64.Glue.Announce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- The jumps of the chain, its pushes' blocks and its panic blocks. -/
def jt : List (Nat × Nat) :=
  [(2954, 7829), (3005, 6799), (3016, 3022), (3025, 6792), (3035, 6930), (3044, 6799), (3047, 3053), (3056, 6792),
    (3067, 6937), (3076, 6799), (3079, 3085), (3088, 6792), (3098, 6944), (3107, 6799), (3110, 3116),
    (3119, 6792), (3129, 6951), (3138, 6799), (3141, 3147), (3150, 6792), (3160, 6958), (3169, 6799),
    (3172, 3178), (3181, 6792), (3191, 6965), (3200, 6799), (3203, 3209), (3213, 6792), (3223, 6972),
    (3232, 6799), (3235, 3241), (3245, 6792), (3256, 6980), (6798, 8023), (6805, 8023), (6936, 3036),
    (6943, 3068), (6950, 3099), (6957, 3130), (6964, 3161), (6971, 3192), (6979, 3224), (6987, 3257),
    (7835, 8023)]

/-- The pushes' labels, scalar `j` at `mI j`. -/
def mI (j : Nat) : Nat := [3036, 3068, 3099, 3130, 3161, 3192, 3224, 3257].getD (j - 1) 0

/-- The directives after the pushes' calls of `do_reserve_and_handle`, scalar `j`'s at `rI j`. -/
def rI (j : Nat) : Nat := [6935, 6942, 6949, 6956, 6963, 6970, 6977, 6985].getD (j - 1) 0

/-- The cuts' directives. -/
def cuts : List Nat :=
  [2982, 3146, 3267] ++ (List.range 8).map (mI ∘ (· + 1)) ++ (List.range 8).map (rI ∘ (· + 1))

/-- The regions of every cut: the frame, the public input, the IV. -/
def rs0 : List (Nat × Nat) := [(17, 2896), (18, 48), (19, 32)]

/-- The regions at scalar `j`'s push: with its slot. -/
def rsJ : List (Nat × Nat) := rs0 ++ [(20, 24)]

/-- `1216(%rsp)` is 16-aligned (RSP is): the frame region's offset `1224`, which `vmovdqa` stores to. -/
def frameAlign : Sym × Nat := alignFactAt 0 1224 16

/-- Scalar `j`'s slot is RAX + RSI: the block (ghost 21) `24 (j - 1)` bytes before it. -/
def slotAlias (j : Nat) : Sym × Nat × Int := (.var 21, 3, -(24 * ((j : Int) - 1)))

/-- The frame word `o(%rsp)`. -/
def fw (o : Nat) (v : Sym) : Write := ⟨0, o + 8, 8, v⟩

/-- The live-in words: the memory's log-size, the row counts and the rate in the frame; the public input's
words, its halves' third limbs zero; the IV's words. -/
def inW : List Write :=
  [fw 2104 (.var 22), fw 2056 (.var 23), fw 2064 (.var 24), fw 2072 (.var 25), fw 2080 (.var 26),
    fw 2088 (.var 27), fw 2096 (.var 28), fw 136 (.var 29),
    ⟨1, 0, 8, .var 30⟩, ⟨1, 8, 8, .var 31⟩, ⟨1, 16, 8, .lit 0⟩, ⟨1, 24, 8, .var 32⟩, ⟨1, 32, 8, .var 33⟩,
    ⟨1, 40, 8, .lit 0⟩, ⟨2, 0, 8, .var 34⟩, ⟨2, 8, 8, .var 35⟩, ⟨2, 16, 8, .var 36⟩, ⟨2, 24, 8, .var 37⟩]

/-- The slots the chain's first block writes that the code after the fragment reads: `committed_size` (R8 at the
start, ghost 51) and the public input's words. -/
def slotW : List Write :=
  [fw 896 (.var 51), fw 912 (.var 30), fw 1336 (.var 31), fw 128 (.var 32), fw 904 (.var 33)]

/-- The 30 words of a `FiatShamirState`: no grind's challenge, the spare words `spare` (three), the rate's lanes
`rate`, then zeros, the capacity's lanes `cap` (nine), `n` scalars waiting. -/
def stSyms (spare : List Sym) (rate : List Sym) (cap : List Sym) (n : Nat) : List Sym :=
  .lit 0 :: spare ++ (List.range 16).map (fun i ↦ rate.getD i (.lit 0)) ++ cap ++ [.lit n]

/-- A `FiatShamirState` at frame offset `o`: its 30 words (`stSyms`). -/
def stW (o : Nat) (spare : List Sym) (rate : List Sym) (cap : List Sym) (n : Nat) : List Write :=
  (List.range 30).map fun i ↦ fw (o + 8 * i) ((stSyms spare rate cap n).getD i (.lit 0))

/-- The ghosts `a`, `a + 1`, ..., `n` of them. -/
def vars (a n : Nat) : List Sym := (List.range n).map fun i ↦ .var (a + i)

/-- The rate's lanes of the scalars `xs` waiting: each its first limb, two zero limbs and the tag `1`. -/
def rateOf (xs : List Sym) : List Sym := xs.flatMap fun x ↦ [x, .lit 0, .lit 0, .lit 1]

/-- The scalars announced, in order: the memory's log-size, the row counts, the rate. -/
def scalars : List Sym := vars 22 8

/-- The `ProverState`'s sponge at scalar `j`'s push: the scalars `1..j` absorbed since the seed (for `j ≤ 4`), or
`5..j` since the fifth scalar's `duplex`. -/
def psStW (j : Nat) : List Write :=
  if j ≤ 4 then stW 960 (vars 65 3) (rateOf (scalars.take j)) (vars 84 9) j
  else stW 960 (vars 95 3) (rateOf ((scalars.drop 4).take (j - 4))) (vars 114 9) (j - 4)

/-- A `FiatShamirState` at frame offset `o` as a call left it: its 30 words the ghosts from `a` (`callOk2`'s memory
results). -/
def stRaw (o a : Nat) : List Write := (List.range 30).map fun i ↦ fw (o + 8 * i) ((vars a 30).getD i (.lit 0))

/-- The memory results of a call that leaves a `FiatShamirState` at frame offset `o`: its words, ghosts from
`a`. -/
def stRes (o a : Nat) : List (Nat × Nat × Nat) := (List.range 30).map fun i ↦ (0, o + 8 + 8 * i, a + i)

/-- The proof's `Vec` (capacity ghost 50, block ghost 21, `len` bytes) and the openings' empty `Vec`. -/
def vecW (len : Nat) : List Write :=
  [fw 1200 (.var 50), fw 1208 (.var 21), fw 1216 (.lit len), fw 1224 (.lit 0), fw 1232 (.lit 8), fw 1240 (.lit 0)]

/-- The callee-saved registers holding the scalars after the first: RBX, R13, R12, RBP, R15 (scalars 2 to 6);
R14 the first scalar until the second's lanes, then `992(%rsp)`. -/
def savedR (j : Nat) : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 8), (.rbx, .var 23), (.r13, .var 24), (.r12, .var 25),
    (.rbp, if j < 8 then .var 26 else .lit 2305843009213693951), (.r15, .var 27),
    (.r14, if j ≤ 1 then .var 22 else .ptr 0 1000)]

/-- The frame's ranges `(0, lo, hi)` the fragment may change (`proveAnnounceLoc`'s `frame` and the `ProverState`,
each `+ 8`), and the callees' return slot at `0`. -/
def dirtyF : List (Nat × Nat × Nat) :=
  [(0, 0, 8), (0, 120, 128), (0, 136, 144), (0, 152, 160), (0, 200, 232), (0, 488, 728), (0, 856, 864),
    (0, 888, 896), (0, 904, 928), (0, 968, 1256), (0, 1344, 1376)]

/-- The row count `2096(%rsp)` kept at `192(%rsp)` from the loads on. -/
def keptW : List Write := [fw 192 (.var 28)]

/-- **The chain's start**, `.LBB325_466` (2950): R8 `committed_size` (ghost 51), R9 the public input, RBP the
`Program` (as at the entry, the IV `184` bytes on); `192(%rsp)` dirty (the vector loop's constant); the seed's
`duplex` returns to 2982. -/
def c0 : Cut2 where
  i := 2950
  rs := rs0
  regs := [(.rsp, .ptr 0 8), (.rbp, .var Reg64.rbp.idx), (.r8, .var 51), (.r9, .ptr 1 0)]
  words := inW
  aliases := [(.var Reg64.rbp.idx, 2, -184)]
  dirty := [(0, 200, 232)]
  ret := 2982

/-- **After the seed's `duplex`**, as the call leaves it (2982): the state at `480(%rsp)` its ghosts from 64. -/
def cD1r : Cut2 where
  i := 2982
  rs := rs0
  regs := [(.rsp, .ptr 0 8)]
  words := inW ++ slotW ++ stRaw 480 64
  bounds := [frameAlign]
  dirty := dirtyF
  ret := rI 1

/-- **After the seed's `duplex`** (2982): the state at `480(%rsp)` the permutation's sponge, no scalar waiting, its
rate zero (`cD1r`'s words restated); scalar 1's push calls `do_reserve_and_handle`, which returns to 6935. -/
def cD1 : Cut2 := { cD1r with words := inW ++ slotW ++ stW 480 (vars 65 3) [] (vars 84 9) 0 }

/-- **After scalar `j`'s `do_reserve_and_handle`** (`rI j`): the proof's `24 (j - 1)` bytes in a block of at least
`24 j`, which the edge to the push's cut makes its slot's region. -/
def cR (j : Nat) : Cut2 where
  i := rI j
  rs := rs0
  regs := savedR j
  words := inW ++ slotW ++ keptW ++ psStW j ++ vecW (24 * (j - 1))
  dirty := dirtyF
  ret := rI (j + 1)

/-- **Scalar `j`'s push** (`mI j`): RSI the proof's length `24 (j - 1)`, the scalar in its register (RCX for the
seventh). -/
def cM (j : Nat) : Cut2 where
  i := mI j
  rs := rsJ
  regs := savedR j ++ [(.rsi, .lit (24 * (j - 1)))] ++ (if j = 7 then [(.rcx, .var 28)] else [])
  words := inW ++ slotW ++ keptW ++ psStW j ++ vecW (24 * (j - 1))
  aliases := [slotAlias j]
  dirty := dirtyF ++ [(3, 0, 24)]
  born := [3]
  ret := if j = 4 then 3146 else rI (j + 1)

/-- **After the fifth scalar's `duplex`**, as the call leaves it (3146): the state at `960(%rsp)` its ghosts from
94. -/
def cD2r : Cut2 where
  i := 3146
  rs := rs0
  regs := savedR 5
  words := inW ++ slotW ++ keptW ++ stRaw 960 94 ++ vecW 96
  dirty := dirtyF
  ret := rI 5

/-- **After the fifth scalar's `duplex`** (3146): the state at `960(%rsp)` the permutation's sponge, its rate
zero; the proof's four scalars. -/
def cD2 : Cut2 := { cD2r with words := inW ++ slotW ++ keptW ++ stW 960 (vars 95 3) [] (vars 114 9) 0 ++ vecW 96 }

/-- **The stop** (3267): the eighth scalar pushed, `848(%rsp)` `2` and `880(%rsp)` `0`, RBP `2^61 - 1`. -/
def cE : Cut2 where
  i := 3267
  rs := rs0
  regs := [(.rsp, .ptr 0 8), (.rbp, .lit 2305843009213693951)]
  words := inW ++ slotW ++ keptW ++ psStW 8 ++ vecW 192 ++ [fw 848 (.lit 2), fw 880 (.lit 0)]
  dirty := dirtyF

end

end ProverAsm.Witness.X64.Glue.Announce
