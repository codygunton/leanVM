module

public import Bridge.ProverAsm.Statement.Commit.X64
public import Bridge.ProverAsm.Statement.TranscriptTier.Reserve

/-!
# `cpu::prove_execution`'s transcript prologue, a fragment

The glue between the witness's build (lane A's fragment, which ends with `drop(exec)`) and the commitment
(`commit_keeping`, lane A's `CommitSpec` at `proveCommitLoc`): `cpu/mod.rs`'s

```rust
let committed_size = w.committed_size();
let mut ps = ProverState::new(
    verifier::Digest(program.bytecode().fiat_shamir_iv()).words(),
    verifier::Digest(public_input_bytes(&public_input)).words(),
);
announce_public(&mut ps, w.log_mem, w.layout.rows, log_inv_rate);
```

all inlined into `prove_execution` (directives 2658 to 3266 of `ProverX64V3Clmul.Prove.CpuProveExecution.code`,
lines 102977 to 103585 of the pinned assembly): `committed_size`'s sum over the placements;
`FiatShamirState::new` (the IV and the public input in lanes `0..8`, one `duplex`); `ProverState::from_fs` (an
empty proof and no openings); and `announce_public`'s eight `add_scalar`s, each `absorb` (a `duplex` when four
scalars wait) and the scalar's 24 bytes pushed on the proof (`do_reserve_and_handle` when it is full). Its callees
are `FiatShamirState::duplex` (nine calls) and `do_reserve_and_handle` (eight sites, out of line); its stops are
`panic_fmt` (a public-input half wider than 128 bits, `public_input_bytes`'s assert; a grind's challenge waiting,
`absorb`'s), `slice_index_fail` (unreachable: at most four scalars wait) and those of `do_reserve_and_handle`.

The contract has lane A's fragment shape (`Commit.X64`: `FragmentOrStop`, `FragmentFrame`, a `Loc` of where the
arguments and results are): from `start`, the machine reaches `stop` with the `ProverState` at `ps` holding the
sponge seeded from the IV and the public input that has observed the eight announced scalars, and the proof their
bytes: the honest script's `Script.sendList (W.announce ρ)` (`Spec/Prover/Prove.lean`) from the seed
`spongeSeedWith` gives (`Spec/Verifier/Lib.lean`), the IV the program's.
-/

@[expose] public section

namespace ProverAsm.Statement.Glue

open NativeRustcX64 LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier ProverAsm.Runtime ProverAsm.Statement.Commit
open ProverAsm.Statement.Commit.X64

/-! ## The model -/

/-- The eight scalars `announce_public` sends: the memory's log-size, the six tables' row counts, the rate, each
the word in limb `0` (`Witness.announce`'s). -/
def announceScalars (logMem : Nat) (rows : List Nat) (ρ : Nat) : List E :=
  (logMem :: rows ++ [ρ]).map eOfNat

/-- The sponge after the scalars `xs` are observed, one after the other, from the sponge
`FiatShamirState::new(iv, public_input)` leaves (`Transcript.seeded`, the verifier's seed). -/
def announcedSponge (iv publicInput : Digest256) (xs : List E) : Sponge :=
  xs.foldl Transcript.observed (Transcript.seeded iv publicInput)

/-- `committed_size`: `2^variables` summed over the placed columns, modulo `2^64` (the shift takes `variables`
modulo `64`, as the pinned code's `shlx` does). -/
def placedWords (pl : List (Option Nat)) : Nat :=
  (pl.filterMap id |>.map fun v ↦ 2 ^ (v % 64)).sum % 2 ^ 64

/-! ## Layouts -/

/-- The `Vec<Option<Placement>>`'s elements at `a`: 24 bytes each, the tag's word at `0` (`0` for `None`, `1` for
`Some`) and `variables` at `8` (`index`, at `16`, is not read). -/
def PlacementsAt (d : DataMem) (a : BitVec 64) (pl : List (Option Nat)) : Prop :=
  ∀ i (hi : i < pl.length), WordAt d (off a (24 * i)) 8 (if pl[i].isSome then 1 else 0) ∧
    ∀ v, pl[i] = some v → WordAt d (off a (24 * i + 8)) 8 v

/-- The public input's two `F192` halves at `a` (48 bytes): limbs `c0`, `c1` of each the digest's words, `c2`
zero (`public_input_bytes`' assert). -/
def PublicInputAt (d : DataMem) (a : BitVec 64) (publicInput : Digest256) : Prop :=
  WordAt d a 8 publicInput[0].toNat ∧ WordAt d (off a 8) 8 publicInput[1].toNat ∧ WordAt d (off a 16) 8 0 ∧
    WordAt d (off a 24) 8 publicInput[2].toNat ∧ WordAt d (off a 32) 8 publicInput[3].toNat ∧
    WordAt d (off a 40) 8 0

/-- The IV's four words at `a`. -/
def IvAt (d : DataMem) (a : BitVec 64) (iv : Digest256) : Prop :=
  ∀ i (hi : i < 4), WordAt d (off a (8 * i)) 8 iv[i].toNat

/-- The read-only data `committed_size`'s vector loops read: the dword permutation `vpermd` takes
(`.LCPI325_2`, `0, 6, 4, 0`, read by `vmovdqa`), the shift's mask `63` (`.LCPI325_3`) and the `1` shifted
(`.LCPI325_4`), each broadcast by `vpbroadcastq`. -/
def announceTables : List (Label × List UInt8) :=
  [(".LCPI325_2", wordBytes 0x600000000 ++ wordBytes 4), (".LCPI325_3", wordBytes 63), (".LCPI325_4", wordBytes 1)]

/-- **The pool apart from the fragment**: the pool's memory (`PoolMem`, `POOL`'s 12 bytes, `GLOBAL_PANIC_COUNT`'s 8),
the dispatcher's `WORKER_ID` at `cell` and the workers' scratches are none of the runtime's and none of the `S`
bytes of stack below RSP or the `size` bytes of the frame from it. The fragment's calls into the runtime write the
runtime's memory and their stack, and the fragment writes its frame: the pool stays set up (`PoolReady`). The code
before the fragment, `layout::build`'s fragment (lane A's), is to supply it in its postcondition. -/
def PoolApart [Kraken.Labels] (σ : RtState) (pool wp : BitVec 64) (T : Nat) (cell : BitVec 64) (sc : Scratches)
    (S size : Nat) (m : MachineData) : Prop :=
  ∀ p, (PoolMem pool wp T m.dmem p ∨ InRange (addrOf poolLabel) 12 p ∨ InRange (addrOf globalPanicCountLabel) 8 p ∨
    InRange cell 8 p ∨ InRegions (sc.regions T) p) →
    ¬ σ.own p ∧ ¬ InRange (rspOf m - BitVec.ofNat 64 S) (S + size) p

/-! ## The fragment -/

/-- Where the fragment's arguments and results are at its start: the IV's address (the program's cached
`fiat_shamir_iv`), the public input's address, the placements' buffer and length, the memory's log-size, the six
row counts and the rate; the `ProverState` it builds (`ps`, `288` bytes) and the slot of `committed_size`; the
enclosing frame's slots it clobbers (`frame`); the registers live at `stop` with their values (`regs`); the frame's
slots it writes that the code after it reads, with their values (`slots`); the enclosing frame's size from RSP
(`frameBytes`) and the functions whose GOT slots are apart from the frame (`got`). -/
structure AnnounceLoc where
  iv : MachineData → BitVec 64
  publicInput : MachineData → BitVec 64
  placements : MachineData → BitVec 64
  placementsLen : MachineData → Nat
  logMem : MachineData → Nat
  rows : MachineData → List Nat
  rate : MachineData → Nat
  ps : MachineData → BitVec 64
  committedSize : MachineData → BitVec 64
  frame : MachineData → List (BitVec 64 × Nat)
  regs : LiveRegs
  slots : LiveSlots
  frameBytes : Nat
  got : List Label

/-- The regions the fragment reads beyond the frame: the IV, the public input, the placements and the round
constants (`duplex`'s). -/
def AnnounceLoc.reads [Kraken.Labels] (loc : AnnounceLoc) (m : MachineData) : List (BitVec 64 × Nat) :=
  [(loc.iv m, 32), (loc.publicInput m, 48), (loc.placements m, 24 * loc.placementsLen m),
    (TranscriptTier.rcAddr, TranscriptTier.rcSize)]

/-- The fragment's entry state, with `S` bytes of stack below RSP for its callees: the direction flag clear and RSP
`0` modulo `16` (the body of `prove_execution`); the enclosing frame (`FragmentFrame`); the runtime at `σ`; the
pool set up with the workers' scratches `sc` (`PoolReady`, which the commitment after the fragment needs and the
fragment keeps), apart from the runtime's memory, the stack and the frame (`PoolApart`); the vector loops'
constants (`announceTables`) and the round constants, none of them the runtime's or the pool's (`RodataSafe`); the
IV `iv`, the public input `publicInput` and the placements `pl`, each mapped; the stack and the frame (the `S` bytes
below RSP and the `frameBytes` from it), what the fragment reads and the constants apart; what it reads none of the
runtime's. -/
def AnnouncePre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp cell : BitVec 64)
    (sc : Scratches) (loc : AnnounceLoc) (iv publicInput : Digest256) (pl : List (Option Nat))
    (m : MachineData) : Prop :=
  let rs := loc.reads m
  m.df = false ∧ (rspOf m).toNat % 16 = 0 ∧ FragmentFrame σ pool wp T sc S loc.frameBytes loc.got m ∧
    RtPre rt S σ m ∧ PoolReady σ T pool wp cell sc m.dmem ∧ PoolApart σ pool wp T cell sc S loc.frameBytes m ∧
    TablesAt m S announceTables ∧
    TranscriptTier.RcAt m.dmem ∧ IvAt m.dmem (loc.iv m) iv ∧
    PublicInputAt m.dmem (loc.publicInput m) publicInput ∧ loc.placementsLen m = pl.length ∧
    PlacementsAt m.dmem (loc.placements m) pl ∧
    (∀ r ∈ rs, Mapped m.dmem r.1 r.2 ∧ NoWrap r.1 r.2) ∧
    TranscriptTier.Disjoint ((rspOf m - BitVec.ofNat 64 S, S + loc.frameBytes) :: rs ++ tableRegions announceTables) ∧
    TranscriptTier.NotOwned σ rs ∧
    RodataSafe σ pool wp T m.dmem (tableRegions announceTables ++ [(TranscriptTier.rcAddr, TranscriptTier.rcSize)])

/-- The fragment's result: RSP as at the start, the live registers and slots holding their values, the direction
flag clear; the runtime at some `σ'` that owns only what `σ` owned or was unmapped, the pool still set up
(`PoolReady σ'`); memory changed only in the
`ProverState`, the frame's clobbered slots, the runtime's memory, the scratch stack and unmapped memory; at `ps`
a `ProverState` holding the seed's sponge after the eight announced scalars, the proof their bytes and no
opening, its proof's block (if any) a new live block; `committed_size`, `placedWords pl`, at its slot. -/
def AnnouncePost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp cell : BitVec 64)
    (sc : Scratches) (loc : AnnounceLoc)
    (iv publicInput : Digest256) (pl : List (Option Nat)) (m m' : MachineData) : Prop :=
  let xs := announceScalars (loc.logMem m) (loc.rows m) (loc.rate m)
  ∃ (σ' : RtState) (h : TranscriptTier.PsHeap), rspOf m' = rspOf m ∧ RegsAt loc.regs m m' ∧
    SlotsAt (loc.slots m) m'.dmem ∧ WordAt m'.dmem (loc.committedSize m) 8 (placedWords pl) ∧ m'.df = false ∧
    RtAt rt σ' m'.dmem ∧ PoolReady σ' T pool wp cell sc m'.dmem ∧ Kept m.dmem m'.dmem ∧
    SameOutside m.dmem m'.dmem (fun p ↦ σ.own p ∨ scratch m S p ∨ (m.dmem.get? p).isNone ∨
      InRange (loc.ps m) TranscriptTier.psSize p ∨ InRegions (loc.frame m) p) ∧
    (∀ p, σ'.own p → σ.own p ∨ (m.dmem.get? p).isNone) ∧
    TranscriptTier.ProverStateAt σ' m'.dmem (loc.ps m) (announcedSponge iv publicInput xs) (xs.flatMap E.toBytes)
      [] h ∧
    TranscriptTier.LiveSwap σ σ' [] (h.proof.block 1) ∧ TranscriptTier.Moved S σ σ' m m' [] (h.proof.block 1) ∧
    TranscriptTier.NotOwned σ' [(loc.ps m, TranscriptTier.psSize)]

/-- **The transcript prologue's contract**, as a fragment of `cpu::prove_execution`, from `start` to `stop`. -/
def AnnounceSpec [Host] (rt : Runtime) (S : Nat) (cell : BitVec 64) (start stop : Int64) (loc : AnnounceLoc) :
    Prop :=
  ∀ σ T pool wp (sc : Scratches) iv publicInput pl,
    FragmentOrStop start stop (AnnouncePre rt S σ T pool wp cell sc loc iv publicInput pl)
      (AnnouncePost rt S σ T pool wp cell sc loc iv publicInput pl)

/-- **The transcript prologue inlined into `cpu::prove_execution`**, from the instruction at line 102977 of the
pinned assembly (`movq 1984(%rsp), %rax`, after `drop_glue::<Trace>`, directive 2658) to the one at line 103586
(`movq 1992(%rsp), %r13`, directive 3267, `proveCommitLoc`'s start). Lines 102997 to 103108 (directives 2678 to
2789: the witness build's `.LBB325_441` and a futex wake) lie between and the fragment never reaches them.

- arguments: the placements' buffer at `1976(%rsp)` and length at `1984(%rsp)`; the public input's address at
  `472(%rsp)`; the IV at `184(%rbp)` (`%rbp` the `Program`, the 32 bytes `vmovups 184(%rbp)` moves); the memory's
  log-size at `2104(%rsp)`, the row counts at `2056(%rsp)` to `2096(%rsp)` (`w.log_mem`, `w.layout.rows`); the
  rate at `136(%rsp)`;
- results: the `ProverState` at `960(%rsp)` (its sponge at `960`, the proof's `Vec` at `1200`, the openings' at
  `1224`); `committed_size` at `896(%rsp)`;
- clobbered slots: `112`, `144` (the addresses `1344` and `480`), `128`, `904`, `912`, `1336` (the public input's
  four words), `192..224` (the sum's vector constant, then a row count), `480..720` (`FiatShamirState::new`'s
  state, then `duplex`'s challenges), `848`, `880`, `896`, `1344..1368` (the seed's challenge);
- live at `stop`: `%rbp`, `2^61 - 1` (line 103563; `proveCommitLoc`'s live-in); slots `896` (`committed_size`,
  the `Stats`), `912`, `1336`, `128`, `904` (the public input's words), `848` (`2`) and `880` (`0`);
- the frame: `prove_execution`'s `2888` bytes, as for `proveCommitLoc`, apart from every runtime GOT slot
  (`runtimeSyms`): the fragment calls nothing through the GOT (`duplex` and `do_reserve_and_handle` are direct
  calls), but it writes its frame and its postcondition keeps the slots (`RtAt`). -/
def proveAnnounceLoc : AnnounceLoc where
  iv m := reg m .rbp + 184#64
  publicInput m := BitVec.ofNat 64 (frameWord m 472)
  placements m := BitVec.ofNat 64 (frameWord m 1976)
  placementsLen m := frameWord m 1984
  logMem m := frameWord m 2104
  rows m := [2056, 2064, 2072, 2080, 2088, 2096].map (frameWord m)
  rate m := frameWord m 136
  ps m := frameAt m 960
  committedSize m := frameAt m 896
  frame m := [(112, 8), (128, 8), (144, 8), (192, 32), (480, 240), (848, 8), (880, 8), (896, 24), (1336, 32)].map
    fun r ↦ (frameAt m r.1, r.2)
  regs := [(.rbp, fun _ ↦ BitVec.ofNat 64 (2 ^ 61 - 1))]
  slots m :=
    let pi := BitVec.ofNat 64 (frameWord m 472)
    [(frameAt m 912, 8, wordOf m.dmem pi 8), (frameAt m 1336, 8, wordOf m.dmem (off pi 8) 8),
      (frameAt m 128, 8, wordOf m.dmem (off pi 24) 8), (frameAt m 904, 8, wordOf m.dmem (off pi 32) 8),
      (frameAt m 848, 8, 2), (frameAt m 880, 8, 0)]
  frameBytes := 2888
  got := runtimeSyms

end ProverAsm.Statement.Glue

end
