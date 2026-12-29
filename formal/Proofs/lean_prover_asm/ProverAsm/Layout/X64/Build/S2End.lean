module

public import ProverAsm.Layout.X64.Build.S2BCuts
public import ProverAsm.Layout.X64.Build.Past
public import ProverAsm.Layout.X64.Build.D1Inline
public import ProverAsm.Model.Witness.Columns.Model

/-!
# What `split_stack` (S2) leaves at the pad tail's dispatch (D2) (x86-64)

**The regions of all later cuts** (`rsE`): the dispatch's (0 to `rD - 1`, S1's and `.LCPI325_0`), the output words'
`Vec`s (`rOut`), the input
words' (`rIn`), `.LCPI325_1` (`rCon1`), the windows (`rWin`). A later cut can add regions from `rE` on; it does not
change these. No region is
the pool: with one thread there is none. `rsE` is the regions of `c1038` (`c1038_rs`).

`PE` is the facts at `c1038` (`.LBB325_164`, 1038), where S2 ends and D2 starts, for every thread count:

- the start's ghosts (`PB`), the thread's block (ghost 23), `TOPOLOGY`'s counts (84, 85), the constants' places (87,
165);
- `g_powers`' buffer holds its words (`Done`);
- the runtime and the pool from the start (`Past`): S2 does not dispatch, and changes no worker's line;
- the model: `q`'s length `committed_len` (ghost 94), `carve`'s windows on `placedOrder`, `q`'s rest at ghosts 182 and
183, the steps (96);
- the buffers and the windows in memory (`BufMem`): the blocks are handed out along the fragment (`FreshK`), and with
`g_powers`' buffer they are
  pairwise apart (`blocksE`).

`PS` is the same after D2: `splitStack`'s buffers, with the tail zeroed. D2 has to give it.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Commit.X64.Keep (FreshK)
open ProverAsm.Model.Witness.Columns (Buf Win Bufs splitStack committedLen carve placedOrder)
open LeanVM.Protocol.Verifier (keccakOutputWords keccakInputWords opKeccak)
open LeanVM.Parameters

@[expose] public section

/-! ## The regions -/

/-- `N_COLUMNS`: the windows' number, `nColumnsRs`. -/
def nCols : Nat := 210

/-- The output words' `Vec`s' region (ghost 98). -/
abbrev rOut : Nat := rD

/-- The input words' `Vec`s' region (ghost 99). -/
abbrev rIn : Nat := rD + 1

/-- `.LCPI325_1`'s region (ghost 165). -/
abbrev rCon1 : Nat := rD + 2

/-- The windows' region (ghost 173). -/
abbrev rWin : Nat := rD + 3

/-- The first region that is free for a later cut. -/
abbrev rE : Nat := rD + 4

/-- **The regions from S2's end on.** -/
def rsE : List (Nat × Nat) := rsD ++ [(98, 864), (99, 648), (165, 16), (173, 16 * nCols)]

theorem c1038_rs : c1038.rs = rsE := rfl

/-! ## The model's buffers in memory -/

/-- The model's buffers' addresses: the stack `q`'s, output word `w`'s (`words w`), input word `v`'s (`inputs v`). -/
structure BufAddrs where
  q : BitVec 64
  words : Nat → BitVec 64
  inputs : Nat → BitVec 64

/-- A buffer's address. -/
def BufAddrs.at (ba : BufAddrs) : Buf → BitVec 64
  | .stack => ba.q
  | .word w => ba.words w
  | .input v => ba.inputs v

/-- The buffers' blocks, 8 bytes a slot: the stack's, then the output words', then the input words'. -/
def BufAddrs.blocks (ba : BufAddrs) (b : Bufs) : List (BitVec 64 × Nat) :=
  (ba.q, 8 * b.q.size) :: (List.range b.words.size).map (fun w ↦ (ba.words w, 8 * (b.words.getD w #[]).size)) ++
    (List.range b.inputs.size).map (fun v ↦ (ba.inputs v, 8 * (b.inputs.getD v #[]).size))

/-- **The windows** at `wa` (`nCols` slices, 16 bytes each), the model's `wins`: window `c`'s length at `16 c + 8`
and, when nonempty, its address (its buffer's, `8 off` on) at `16 c`; an empty window's address is any. -/
def WinsAt (d : DataMem) (wa : BitVec 64) (ba : BufAddrs) (wins : Array Win) : Prop :=
  wins.size = nCols ∧ ∀ c (h : c < wins.size), UsizeAt d (off wa (16 * c + 8)) wins[c].len ∧
    (wins[c].len ≠ 0 → UsizeAt d (off wa (16 * c)) (ba.at wins[c].buf + BitVec.ofNat 64 (8 * wins[c].off)).toNat)

/-- **The buffers** at `ba`, the model's `b`: each written slot (`some v`) holds `v`'s word. -/
def BufsAt (d : DataMem) (ba : BufAddrs) (b : Bufs) : Prop :=
  (∀ j v, b.q[j]? = some (some v) → KsAt d (off ba.q (8 * j)) [v]) ∧
    (∀ w j v, (b.words.getD w #[])[j]? = some (some v) → KsAt d (off (ba.words w) (8 * j)) [v]) ∧
    ∀ i j v, (b.inputs.getD i #[])[j]? = some (some v) → KsAt d (off (ba.inputs i) (8 * j)) [v]

/-- `build`'s slots of each output and input word: `2^{taus[KECCAK]}`. -/
def stepsOf (a : BuildArgs) : Nat := 2 ^ a.stackLayout.taus.getD opKeccak 0

/-- **`build`'s buffers before `split_stack`**: `qLen` unwritten slots of the stack, `steps` of each output and input
word. -/
def bufs0 (qLen steps : Nat) : Bufs :=
  ⟨Array.replicate qLen none, Array.replicate keccakOutputWords (Array.replicate steps none),
    Array.replicate keccakInputWords (Array.replicate steps none)⟩

/-- Two blocks share no byte. -/
def BlockApart (x y : BitVec 64 × Nat) : Prop := ∀ q, InRange x.1 x.2 q → ¬ InRange y.1 y.2 q

/-- `g_powers`' buffer: its `n` words (ghost 26) at ghost 22. -/
def gbOf (g : Nat → BitVec 64) : BitVec 64 × Nat := (g 22, 8 * (g 26).toNat)

/-- The blocks of the build from S2's end on: `g_powers`' buffer, the two arrays of `Vec`s, the windows, the model's
buffers. -/
def blocksE (g : Nat → BitVec 64) (ba : BufAddrs) (b : Bufs) : List (BitVec 64 × Nat) :=
  gbOf g :: (g 98, 864) :: (g 99, 648) :: (g 173, 16 * nCols) :: ba.blocks b

/-- A `Vec` of `len` words at `x` whose capacity is its length. -/
def VecX (d : DataMem) (x ptr : BitVec 64) (len : Nat) : Prop := VecAt d x ptr len ∧ UsizeAt d x len

/-- **The model's buffers `b` and windows `wins` in memory**, at the addresses `ba`, with the runtime at `σ` in `d`:
`q` at ghost 95; output word
`w`'s buffer is the pointer of the `Vec` at `24 w` into ghost 98, input word `v`'s at `24 v` into ghost 99. -/
structure BufMem [Kraken.Labels] (σ0 : RtState) (m0 : MachineData) (a : BuildArgs) (g : Nat → BitVec 64)
    (ba : BufAddrs) (b : Bufs) (wins : Array Win)
    (σ : RtState) (d : MachineData) : Prop where
  q : ba.q = g 95
  words : ∀ w < keccakOutputWords, VecX d.dmem (off (g 98) (24 * w)) (ba.words w) (stepsOf a)
  inputs : ∀ v < keccakInputWords, VecX d.dmem (off (g 99) (24 * v)) (ba.inputs v) (stepsOf a)
  fresh : ∀ x ∈ blocksE g ba b, 0 < x.2 → FreshK σ0 σ m0 x d
  apart : (blocksE g ba b).Pairwise BlockApart
  wins : WinsAt d.dmem (g 173) ba wins
  bufs : BufsAt d.dmem ba b

/-! ## The facts -/

section
variable [Host]

/-- **What all facts from S2's end on have**: the start's ghosts, the constants' places, the steps (ghost 96),
`g_powers`' words,
the memory's length's trailing zeros (ghost 100), the addresses of
`q` (ghost 95) and of the words' arrays (ghosts 98, 99). -/
structure BaseE (T k : Nat) (a : BuildArgs) (tb it : BitVec 64) (m0 : MachineData) (g : Nat → BitVec 64)
    (d : MachineData) : Prop where
  base : PB k it m0 g d
  tls : g 23 = tb
  counts : (g 84).toNat + (g 85).toNat = T
  con0 : g 87 = addrOf ".LCPI325_0"
  con1 : g 165 = addrOf ".LCPI325_1"
  steps : g 96 = BitVec.ofNat 64 (stepsOf a) ∧ stepsOf a < 2 ^ 61
  log : g 93 = BitVec.ofNat 64 (a.stackLayout.taus.getD opKeccak 0)
  qlen : committedLen a.stackLayout.mu a.stackLayout.nLanes = some (g 94).toNat
  gpow : Done g d (nOf g)
  mlog : g 100 = UnOp.apply .ctz .W64 (g 24)
  addrs : ∀ j ∈ [95, 98, 99], g j ≠ 0 ∧ (g j).toNat % 8 = 0

variable (cold : Option Nat) (rt : Runtime) (S : Nat) (σ0 : RtState) (T : Nat) (pool wp cell : BitVec 64)
    (sc : Scratches) (a : BuildArgs) (k : Nat)
  (tb it : BitVec 64) (m0 : MachineData)

/-- **The facts at `c1038`**, S2's end: `q`'s rest starts at ghost 182, past the `placed` slots, and has ghost 183
slots. -/
def PEAt (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  BaseE (threadsOf cold T) k a tb it m0 g d ∧ ∃ wins placed,
    carve (g 94).toNat (placedOrder a.stackLayout.placements)
        (Array.replicate a.stackLayout.placements.length Win.empty) 0 = some (wins, placed) ∧
    g 182 = g 95 + BitVec.ofNat 64 (8 * placed) ∧ (g 183).toNat = (g 94).toNat - placed ∧
    ∃ σ ba, PastAt cold rt S σ0 T pool wp cell sc a it m0 σ d ∧ BufMem σ0 m0 a g ba (bufs0 (g 94).toNat (stepsOf a))
        wins σ d

/-- **`PEAt` for a pool that is ready.** -/
abbrev PE (g : Nat → BitVec 64) (d : MachineData) : Prop := PEAt none rt S σ0 T pool wp cell sc a k tb it m0 g d

/-- **The facts after D2**: `splitStack`'s buffers and windows. -/
def PS (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  BaseE (threadsOf cold T) k a tb it m0 g d ∧ ∃ b wins, splitStack (bufs0 (g 94).toNat
      (stepsOf a)) a.stackLayout.placements = some (b, wins) ∧
    ∃ σ ba, PastAt cold rt S σ0 T pool wp cell sc a it m0 σ d ∧ BufMem σ0 m0 a g ba b wins σ d

end

/-! ## What the parts from S2's end on give -/

section
variable [Kraken.Labels] {σ0 σ : RtState} {m0 d : MachineData} {a : BuildArgs} {g : Nat → BitVec 64} {ba : BufAddrs} {b
    : Bufs} {wins : Array Win}

/-- A byte of a block is the runtime's at the start or was not data memory then, so no cut's region from the start
holds it. -/
theorem BufMem.byte (h : BufMem σ0 m0 a g ba b wins σ d) {x : BitVec 64 × Nat} (hx : x ∈ blocksE g ba b) {q : BitVec 64}
    (hq : InRange x.1 x.2 q) : x ∈ σ.live ∧ (σ0.own q ∨ Unm m0 q) ∧ (d.dmem.get? q).isSome := by
  obtain ⟨i, hi, rfl⟩ := inRange_eq hq
  have hf := h.fresh x hx (by omega)
  exact ⟨hf.1, hf.2.2.2.2 i hi, hf.2.2.1 i hi⟩

end

end

end ProverAsm.Layout.X64.Build
