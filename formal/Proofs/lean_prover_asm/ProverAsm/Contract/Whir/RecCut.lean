module

public import ProverAsm.Contract.Whir.RecEntry
public import ProverAsm.Contract.Prove.Cut

/-!
# The cuts inside the recursive prover

`recursive_prover_with_prepared_basis` is proved in stretches, each from a cut to the next. Here are the states at the cuts, one structure for each, so that each stretch is a theorem of its
own: from one structure to the next.

| Cut | Directive | State |
|---|---|---|
| a later level starts | 2246, `_339` | `AtLevel` |
| the rounds of level `0` are done | 2453, `_343` | `AtFirst` |
| the level's rounds are done, the next commitment starts | 2456, `_370` | `AtCommit` |
| the call of `grind` | 3209 | `AtGrind` |
| the return of `powers` | 3244 | `AtQueried` |
| the level's rows are opened, its algebra starts | 4367, `_712` | `AtOpened` |
| the last level's rounds are done | 7680, `_1292` | `AtLast` |
| the last level's queries are drawn | 7712 | `AtLastQueried` |
| the last level's rows are opened | 7730 | `AtLastOpened` |

Each structure names the buffers of its objects (`levelBufs` and the list that it gives to `RecBase`): they are held blocks, and no two of them are one.

The structures have all that the code after the cut reads. The words come from a search backwards from the returns. What the search finds and no structure names is one of these: a word that
only a move of a whole vector reads, and a word of an object that `OpenedHeld`, `CommitmentHeld` or a `Vec` already describes.
-/

@[expose] public section

namespace ProverAsm.Contract.Whir

open NativeRustcX64 Kraken.X64
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash LeanVM.Prover
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64
open ProverAsm.Contract.Prove.Cut
open ProverAsm.Model.Transcript (ProverState Holds)
open ProverAsm.Model.Whir.Recursive (LevelState wordAt ligeroCommitExt)

/-! ## The words that no code writes after the setup -/

/-- A number as a machine word, for one that may be negative. -/
def wordOfInt (i : Int) : Nat := (BitVec.ofInt 64 i).toNat

/-- The kept words by their offset from the body's RSP, for `n` lanes of the stack. First the sizes, then the addresses and the argument on the stack, then the vector constants `4`, `63`, `12`, `8`, four words each. -/
def recFixed (a : RecArgs) : List (Nat × Nat) :=
  let n := a.nLanes
  [(368, n), (536, (2 ^ 63 - 1) / 24), (672, n % 4), (680, 8 * n), (728, a.levels.length - 1), (736, 64), (832, 64 - n), (920, n + 1), (928, a.levels.length), (2016, 8 * 64),
    (2024, 8 * (n / 16 * 16)), (2032, 8 * (n / 4 * 4)), (2040, a.levels.length), (2048, a.levels.length - 1),
    (2056, 2 ^ ((a.levels.map (·.logInvRate)).headD 0 + a.μ - (a.levels.map (·.fold)).headD 0)), (2584, wordOfInt (96 - 8 * n)), (2592, n / 16 * 16), (2600, n / 4 * 4),
    (2608, wordOfInt (-n)), (2624, wordOfInt (64 - n - 1)), (2632, wordOfInt (-(n % 4 : Nat))), (2640, n - 1),
    (280, (off a.ps 8).toNat), (2072, a.config.toNat), (2080, a.configBufs.folds.toNat), (2616, a.configBufs.queries.toNat), (2648, a.configBufs.rates.toNat), (7824, a.ps.toNat)] ++
  (List.range 4).flatMap fun i ↦ [(2976 + 8 * i, 4), (3008 + 8 * i, 63), (3040 + 8 * i, 12), (3072 + 8 * i, 8)]

/-- The words of the committed witness that the setup copies: the offset in the frame, the offset in the `ProverData`. -/
def recWitnessWords : List (Nat × Nat) :=
  [(2928, 8), (2936, 16), (2944, 24), (2952, 32), (2960, 40), (592, 48), (808, 56), (2912, 64), (2920, 72), (912, 72), (816, 80), (2896, 88), (2904, 96), (896, 96), (824, 104),
    (2880, 112), (2888, 120), (904, 120), (208, 128), (3104, 136), (3112, 144), (3120, 152), (3128, 160)]

/-- **The kept part of the frame** at a state `m` of the body, RSP at the frame's start, for the call that entered at `m0`. -/
structure RecFixed (a : RecArgs) (m0 m : MachineData) : Prop where
  rsp : rspOf m = rspOf m0 - BitVec.ofNat 64 recFrame
  words : ∀ w ∈ recFixed a, WordAt m.dmem (off (rspOf m) w.1) 8 w.2
  witness : ∀ w ∈ recWitnessWords, WordAt m.dmem (off (rspOf m) w.1) 8 (wordOf m0.dmem (off a.data w.2) 8)

/-- A step that leaves RSP and the kept words keeps `RecFixed`. -/
theorem RecFixed.mono {a : RecArgs} {m0 m m' : MachineData} (h : RecFixed a m0 m) (rsp : rspOf m' = rspOf m)
    (same : ∀ o v, (o ∈ (recFixed a).map (·.1) ∨ o ∈ recWitnessWords.map (·.1)) → WordAt m.dmem (off (rspOf m) o) 8 v → WordAt m'.dmem (off (rspOf m) o) 8 v) :
    RecFixed a m0 m' where
  rsp := rsp.trans h.rsp
  words w hw := rsp ▸ same _ _ (.inl (List.mem_map_of_mem hw)) (h.words w hw)
  witness w hw := rsp ▸ same _ _ (.inr (List.mem_map_of_mem hw)) (h.witness w hw)

/-! ## The state forms of the cuts -/

/-- The executable state stores the next permutation input, rather than the verifier's pending list. -/
def transcriptState (sp : Sponge) (proof : List UInt8) (openings : List (List UInt8)) : ProverState :=
  ⟨⟨duplexInput sp, sp.pending.length, sp.ground⟩, proof, openings⟩

/-- Extension-field codeword/tree backing. Layout addresses come from the concrete caller;
`codeword`, `ntt` and `tree` are separate inline fields of its `LigeroWitness`. Only full and
before-deep backing are allowed, not `Nothing`: deeper `rows` is called with the empty message. -/
def ExtBacking (m : MachineData) (codeword ntt tree : BitVec 64) (b : DataBufs)
    (p : Array E) (cols k rate : Nat) : Prop :=
  let N := cols + rate
  let words := 3 * 2 ^ k
  wordOf m.dmem codeword 8 < 2 ∧
  CodewordAt m.dmem codeword N rate words
    (fun c ↦ (List.range (2 ^ cols)).toArray.map fun x ↦ wordAt p (x * words + c)) [] ∧
  NttAt m.dmem ntt b.ev b.tb N ∧ CutTreeAt m.dmem tree b.nodes N (cutOf N) (ligeroCommitExt p cols k rate)

/-- Word `o` of the body's frame, for the call entered at `m0`. -/
def fr (m0 : MachineData) (o : Nat) : BitVec 64 := rspOf m0 - BitVec.ofNat 64 recFrame + BitVec.ofNat 64 o

/-- The prover's state at the start of the levels: the weight table `W`, the stack's table, the transcript so far, the stack's tree. -/
def recStart (a : RecArgs) (W : Array E) : LevelState :=
  ⟨a.μ, W, stackTableA a.μ a.stack.toArray, [], transcriptState a.sponge a.proof a.openings, [(stackTree a.μ a.ρ a.stack, a.nLanes)]⟩

/-- The registers that the opening's three functions push, each with its address: the same six pushes at the entry of each. -/
def pushed (m0 : MachineData) : List (Reg64 × BitVec 64) :=
  [(.rbx, rspOf m0 - 48#64), (.r12, rspOf m0 - 40#64), (.r13, rspOf m0 - 32#64), (.r14, rspOf m0 - 24#64), (.r15, rspOf m0 - 16#64), (.rbp, rspOf m0 - 8#64)]

/-- **What a cut keeps of the call entered at `m0`**, at a state `m` with the runtime at `σ'`, the scratches' lines `lines'` and the heap blocks `own`. `frame`: how much RSP is below the entry's;
`blocks`: the caller's blocks that the call takes or may free; `ps`: the caller's `ProverState`. The frame, the registers to restore and the return address; the runtime, the pool and the scratches after the
dispatches so far, no block gone but of `blocks`; what may have changed, and what stays data memory (`run`); the held blocks live, pairwise apart and off the stack, each new since the
entry or one of the call's (`old`), and no thread's scratch (`offLines`). -/
structure CallKept [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (frame : Nat) (blocks : List (BitVec 64 × Nat)) (ps : BitVec 64)
    (m0 : MachineData) (σ' : RtState) (lines' : Nat → BitVec 64 × Nat) (own : List (BitVec 64 × Nat)) (m : MachineData) : Prop where
  rsp : rspOf m = rspOf m0 - BitVec.ofNat 64 frame
  df : m.df = false
  saved : Saved (pushed m0) m0 m.dmem
  ret : retOf {m with regs := m0.regs} = retOf m0
  run : ∃ freed, (∀ b ∈ freed, b ∈ blocks) ∧ DispatchRt rt σ σ' pool wp cell T sc freed lines' m0 m ∧
    KeptOff (fun q ↦ RtMem σ T sc.lines m0.dmem q ∨ InRegions freed q) m0.dmem m.dmem
  inTask : WordAt m.dmem (tb + addrOf inTaskDtpoffLabel) 1 0
  mem : SameOutside m0.dmem m.dmem fun p ↦ DispatchMem S σ pool wp T sc m0 p ∨ InRange (tb + addrOf inTaskDtpoffLabel) 1 p ∨ InRegions ((ps, proverStateBytes) :: blocks) p
  old : ∀ b ∈ own, b ∈ σ.live → b ∈ blocks ∨ b ∈ sc.blocks T
  offLines : ∀ b ∈ own, b ∉ ({ sc with lines := lines' } : Scratches).blocks T
  own : OwnOk S m0 σ' own

/-- `CallKept` for the recursive prover's call `a`, in its body. -/
def RecKept [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (a : RecArgs) (m0 : MachineData) (σ' : RtState)
    (own : List (BitVec 64 × Nat)) (m : MachineData) : Prop :=
  ∃ lines', CallKept rt S σ T pool wp tb cell sc recFrame (a.owned ++ a.psBufs.blocks) a.ps m0 σ' lines' own m

/-- **The transcript `ps` in the `ProverState` at `p`**: its sponge, the proof's bytes, the openings, their buffers held. -/
def TranscriptAt (own : List (BitVec 64 × Nat)) (p : BitVec 64) (ps : ProverState) (m : MachineData) : Prop :=
  ∃ sp bufs, Holds ps.fs sp ∧ ProverStateAt m.dmem p sp ps.proof ps.openings bufs ∧ ∀ b ∈ bufs.blocks, b ∈ own

/-- **A level's tables after its rounds**: the folded polynomial, the weight and the rounds' challenges of the state `s`. -/
def TablesHeld (own : List (BitVec 64 × Nat)) (m0 : MachineData) (s : LevelState) (m : MachineData) : Prop :=
  VecHeld own m.dmem (fr m0 496) s.p.toList ∧ VecHeld own m.dmem (fr m0 688) s.rs ∧
    ∃ ptr : BitVec 64, WordAt m.dmem (fr m0 464) 8 ptr.toNat ∧ EsAt m.dmem ptr s.w.toList ∧ Held own ptr (24 * s.w.size)

/-- A codeword and its tree of a level's word, at `p`: the codeword, the NTT's tables and the tree, their buffers `b` held, each with all its bytes. `poly` is the committed polynomial. -/
def CommitmentHeld (own : List (BitVec 64 × Nat)) (p : BitVec 64) (b : DataBufs) (poly : Array E) (cols : Nat) (level : Whir.Level) (m : MachineData) : Prop :=
  ExtBacking m p (off p 72) (off p 120) b poly cols level.fold level.logInvRate ∧ (∀ x ∈ CodewordBuf m.dmem p, ∃ n, x.2 ≤ n ∧ (x.1, n) ∈ own) ∧
    (∀ q ∈ [b.ev, b.tb, b.nodes], ∃ n, (q, n) ∈ own) ∧
    let N := cols + level.logInvRate
    Held own b.ev (8 * (nttEvals N).length) ∧ Held own b.tb (tableBytes * N) ∧ Held own b.nodes (32 * (cutNodes N (cutOf N) (ligeroCommitExt poly cols level.fold level.logInvRate)).length) ∧
    SubBlocks m.dmem p N (3 * 2 ^ level.fold)

/-- The blocks of the stack's commitment that the rounds of level `0` leave: of those that the stack and the `ProverData` hold at `d`, all but the stack's, and that one too where the codeword keeps nothing (tag 2). -/
def RecArgs.openedBlocks (a : RecArgs) (d : DataMem) : List (BitVec 64 × Nat) := (a.taken d).filter fun b ↦ b.1 ≠ a.stackBuf ∨ wordOf d a.data 8 = 2

/-- **The commitment that level `l` opens**: at level `0` the stack's, in the `ProverData` of the caller (with the stack, where the codeword keeps nothing); at a later level the one that
the level before made, of the polynomial `poly` with which level `l` starts. -/
def OpenedHeld (own : List (BitVec 64 × Nat)) (a : RecArgs) (m0 : MachineData) (l : Nat) (level : Whir.Level) (before : LevelState) (m : MachineData) : Prop :=
  if l = 0 then ProverDataAt m.dmem a.data a.dataBufs a.μ a.ρ a.stack ∧ (wordOf m.dmem a.data 8 = 2 → VecKAt m.dmem a.stackVec a.stackBuf a.stack) ∧ ∀ b ∈ a.openedBlocks m0.dmem, b ∈ own
  else ∃ b, CommitmentHeld own (fr m0 1680) b before.p (before.mu - level.fold) level m

/-- **The queries in the order of the draws**, with the repeated ones, in the `Vec<usize>` at `p`, its buffer held. -/
def QueriesHeld (own : List (BitVec 64 × Nat)) (p : BitVec 64) (qs : List Nat) (m : MachineData) : Prop := ∃ ptr, VecUsizesAt m.dmem p ptr qs ∧ Held own ptr (8 * qs.length)

/-- **What a level that is not the last keeps from its queries to its glue**: the queries, `λ`, its powers, the out-of-domain point's equality table, and the new commitment. -/
def QueriedHeld (own : List (BitVec 64 × Nat)) (m0 : MachineData) (s : LevelState) (z : List E) (qs : List Nat) (lam : E) (next : Whir.Level) (m : MachineData) : Prop :=
  QueriesHeld own (fr m0 1856) qs m ∧ EAt m.dmem (fr m0 2656) lam ∧ VecHeld own m.dmem (fr m0 2152) (powers lam qs.length) ∧ VecHeld own m.dmem (fr m0 2104) (eqTable z).toList ∧
    ∃ b, CommitmentHeld own (fr m0 2688) b s.p (s.mu - next.fold) next m

/-! ## The parts that the cuts share -/

section
variable [Kraken.Labels]

/-- A word of the frame. -/
def FrWord (m0 : MachineData) (o v : Nat) (m : MachineData) : Prop := WordAt m.dmem (fr m0 o) 8 v

/-- An empty `Vec` at `o`, `p`, `n`: capacity, address, length. -/
def NoVec (m0 : MachineData) (o p n : Nat) (m : MachineData) : Prop := FrWord m0 o 0 m ∧ FrWord m0 p 8 m ∧ FrWord m0 n 0 m

/-- The buffer that a capacity word at `c` and an address word at `p` name, where the capacity is not 0. -/
def bufAt (d : DataMem) (c p : BitVec 64) : List (BitVec 64) := if wordOf d c 8 = 0 then [] else [BitVec.ofNat 64 (wordOf d p 8)]

/-- The buffer of the frame's words `c` and `p`. -/
def frBuf (m0 : MachineData) (c p : Nat) (m : MachineData) : List (BitVec 64) := bufAt m.dmem (fr m0 c) (fr m0 p)

/-- The buffers of a level's tables: the weight, the folded polynomial, the challenges. -/
def levelBufs (m0 m : MachineData) : List (BitVec 64) := frBuf m0 184 464 m ++ frBuf m0 496 504 m ++ frBuf m0 688 696 m

/-- The buffers of a later commitment at `o`: its codeword's, its NTT's two, its tree's. -/
def laterBufs (m0 : MachineData) (o : Nat) (m : MachineData) : List (BitVec 64) :=
  (if wordOf m.dmem (fr m0 o) 8 < 2 then frBuf m0 (o + 48) (o + 56) m else []) ++ frBuf m0 (o + 72) (o + 80) m ++ frBuf m0 (o + 96) (o + 104) m ++ frBuf m0 (o + 120) (o + 128) m

/-- The buffers of the commitment that level `i` opens. -/
def openedBufs (a : RecArgs) (m0 : MachineData) (i : Nat) (m : MachineData) : List (BitVec 64) := if i = 0 then (a.openedBlocks m0.dmem).map (·.1) else laterBufs m0 1680 m

/-- The buffers that the commitment of the next level adds: the equality table's and the new commitment's. -/
def freshBufs (m0 m : MachineData) : List (BitVec 64) := frBuf m0 2104 2112 m ++ laterBufs m0 2688 m

/-- The buffers that the queries add: the queries' and the powers'. -/
def queryBufs (m0 m : MachineData) : List (BitVec 64) := frBuf m0 1856 1864 m ++ frBuf m0 2152 2160 m

/-- **What each cut keeps**, in level `i`, with the model's state `s`; `bufs` are the buffers of the cut's other objects. `transcript`: the transcript, and that the buffers are held and no two of them one. `capW`: the weight's buffer is one to free. `none`: in level `0` no later commitment is opened. -/
structure RecBase (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (a : RecArgs) (m0 : MachineData) (σ' : RtState) (own : List (BitVec 64 × Nat))
    (bufs : List (BitVec 64)) (i : Nat) (s : LevelState) (m : MachineData) : Prop where
  kept : RecKept rt S σ T pool wp tb cell sc a m0 σ' own m
  fixed : RecFixed a m0 m
  inTask : FrWord m0 8 (tb + addrOf inTaskDtpoffLabel).toNat m
  transcript : ∃ sp pb, Holds s.ps.fs sp ∧ ProverStateAt m.dmem a.ps sp s.ps.proof s.ps.openings pb ∧ (∀ b ∈ pb.blocks, b ∈ own) ∧
    (levelBufs m0 m ++ bufs ++ pb.blocks.map (·.1)).Nodup ∧ ∀ q ∈ levelBufs m0 m ++ bufs, ∃ n, (q, n) ∈ own
  tables : TablesHeld own m0 s m
  capW : ∃ c, c ≠ 0 ∧ FrWord m0 184 c m
  none : i = 0 → FrWord m0 1680 (2 ^ 64 - 1) m

/-- **The commitment that level `i` opens, with its words in the frame**; `before` is the model's state at the level's start, `n` the number of its rows.

- `tag`: the stack's codeword tag in level `0`, all ones later.
- `msg`: the `Vec` of the stack where its codeword keeps nothing (tag 2), else an empty one.
- `rows`: the two last words of a later commitment, its rows and the scalars of a row. -/
structure RecOpened (a : RecArgs) (m0 : MachineData) (own : List (BitVec 64 × Nat)) (i : Nat) (level : Whir.Level) (before : LevelState) (n : Nat) (m : MachineData) : Prop where
  held : OpenedHeld own a m0 i level before m
  tag : FrWord m0 72 (if i = 0 then wordOf m0.dmem a.data 8 else 2 ^ 64 - 1) m
  msg : if i = 0 ∧ wordOf m0.dmem a.data 8 = 2 then
      FrWord m0 448 (wordOf m0.dmem a.stackVec 8) m ∧ FrWord m0 664 a.stackBuf.toNat m ∧ FrWord m0 560 a.stack.length m
    else NoVec m0 448 664 560 m
  rows : i ≠ 0 → FrWord m0 1840 n m ∧ FrWord m0 1848 (2 ^ level.fold) m

/-- **The sizes that the commitment of the next level leaves in the frame**: the scalars of the folded polynomial, their logarithm, the leading zeros of that number, the rows of the opened commitment,
the next level's number. -/
structure RecSizes (m0 : MachineData) (i : Nat) (level : Whir.Level) (s : LevelState) (m : MachineData) : Prop where
  size : FrWord m0 88 (2 ^ s.mu) m
  log : FrWord m0 160 s.mu m
  lz : FrWord m0 720 (63 - s.mu) m
  domain : FrWord m0 656 (2 ^ (s.mu + level.logInvRate)) m
  next : FrWord m0 2576 (i + 1) m

/-- The two last words of the new commitment: its rows and the scalars of a row. -/
def NewRows (m0 : MachineData) (s : LevelState) (next : Whir.Level) (m : MachineData) : Prop :=
  FrWord m0 2848 (2 ^ (s.mu - next.fold + next.logInvRate)) m ∧ FrWord m0 2856 (2 ^ next.fold) m

/-- The out-of-domain value that the level sent, at the point `z`. -/
def oodSent (s : LevelState) (z : List E) : E := dotA s.p (eqTable z)

/-- Word `k` of a scalar. -/
def eWord (x : E) (k : Nat) : Nat := (ProverAsm.Statement.limbWords x).getD k 0

/-! ## The cuts -/

section
variable (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (a : RecArgs) (m0 : MachineData) (σ' : RtState) (own : List (BitVec 64 × Nat))
  (i : Nat) (level next : Whir.Level) (before s : LevelState) (z : List E) (qs : List Nat) (lam : E) (rows : List E) (m : MachineData)

/-- **Directive 2246, block `_339`: level `i ≥ 1` starts**, in the state `s`. R15 is the number of the folded polynomial's scalars, R9 the level, R13 a scratch place of the frame. -/
structure AtLevel : Prop where
  base : RecBase rt S σ T pool wp tb cell sc a m0 σ' own (openedBufs a m0 i m) i s m
  opened : RecOpened a m0 own i level s (2 ^ (s.mu - level.fold + level.logInvRate)) m
  pos : 1 ≤ i
  size : (reg m .r15).toNat = 2 ^ s.mu
  reg9 : (reg m .r9).toNat = i
  reg13 : reg m .r13 = fr m0 3136
  index : FrWord m0 48 i m

/-- **Directive 2453, block `_343`: the rounds of level `0` are done**, in the state `s`; the level began in `before`. It is `AtCommit` before the two moves that set R12 and R13. -/
structure AtFirst : Prop where
  base : RecBase rt S σ T pool wp tb cell sc a m0 σ' own (openedBufs a m0 0 m) 0 s m
  opened : RecOpened a m0 own 0 level before (2 ^ (s.mu + level.logInvRate)) m
  size : (reg m .r15).toNat = 2 ^ s.mu
  reg9 : (reg m .r9).toNat = 0
  rdx : WordAt m.dmem (fr m0 2056) 8 (reg m .rdx).toNat
  rcx : WordAt m.dmem (fr m0 2048) 8 (reg m .rcx).toNat
  index : FrWord m0 48 0 m

/-- **Directive 2456, block `_370`: the rounds of level `i` are done**, in the state `s`; the level began in `before`. Level 0 comes here through block `_343`, each later level through block `_369`, so the cut
is where the two ways meet. RDX is the rows of the stack's codeword, RCX the number of levels without the last, and R12 the word at 728. -/
structure AtCommit : Prop where
  base : RecBase rt S σ T pool wp tb cell sc a m0 σ' own (openedBufs a m0 i m) i s m
  opened : RecOpened a m0 own i level before (2 ^ (s.mu + level.logInvRate)) m
  size : (reg m .r15).toNat = 2 ^ s.mu
  reg9 : (reg m .r9).toNat = i
  rdx : WordAt m.dmem (fr m0 2056) 8 (reg m .rdx).toNat
  rcx : WordAt m.dmem (fr m0 2048) 8 (reg m .rcx).toNat
  r12 : WordAt m.dmem (fr m0 728) 8 (reg m .r12).toNat
  one : reg m .r13 = 1
  index : FrWord m0 48 i m

/-- **Directive 3209, the call of `grind` in a level that is not the last**: the root of the new commitment and the out-of-domain value at `z` are sent. The value is still in registers and in the frame:
the level's algebra uses it. -/
structure AtGrind : Prop where
  base : RecBase rt S σ T pool wp tb cell sc a m0 σ' own (openedBufs a m0 i m ++ freshBufs m0 m) i s m
  opened : RecOpened a m0 own i level before (2 ^ (s.mu + level.logInvRate)) m
  sizes : RecSizes m0 i level s m
  eq : VecHeld own m.dmem (fr m0 2104) (eqTable z).toList
  fresh : ∃ b, CommitmentHeld own (fr m0 2688) b s.p (s.mu - next.fold) next m
  freshRows : NewRows m0 s next m
  rdi : reg m .rdi = a.ps
  value0 : (reg m .r14).toNat = eWord (oodSent s z) 0
  value1 : FrWord m0 1944 (eWord (oodSent s z) 1) m
  value2 : (reg m .r13).toNat = eWord (oodSent s z) 2
  one : reg m .r12 = 1
  rbx : reg m .rbx = fr m0 336
  r15 : reg m .r15 = fr m0 3136
  index : FrWord m0 48 i m

/-- **Directive 3244, after `powers`**: the nonce, the queries `qs`, `λ` and its powers. RBP is the number of the queries. -/
structure AtQueried : Prop where
  base : RecBase rt S σ T pool wp tb cell sc a m0 σ' own (openedBufs a m0 i m ++ freshBufs m0 m ++ queryBufs m0 m) i s m
  opened : RecOpened a m0 own i level before (2 ^ (s.mu + level.logInvRate)) m
  sizes : RecSizes m0 i level s m
  queried : QueriedHeld own m0 s z qs lam next m
  freshRows : NewRows m0 s next m
  value0 : FrWord m0 2568 (eWord (oodSent s z) 0) m
  value1 : FrWord m0 1944 (eWord (oodSent s z) 1) m
  value2 : (reg m .r13).toNat = eWord (oodSent s z) 2
  count : (reg m .rbp).toNat = qs.length
  one : reg m .r12 = 1
  rbx : reg m .rbx = fr m0 336
  r15 : reg m .r15 = fr m0 3136
  index : FrWord m0 48 i m

/-- **Directive 4367, block `_712`: the rows of level `i` are opened.** `rows` are the scalars of the queried rows, in the order of the queries: R13 the capacity of their `Vec`, R14 its length, frame word 224 its
address. In level `0` the stack's commitment is gone, in a later level the opened one is still there. The two `tracing` spans at 400 are of no subscriber. -/
structure AtOpened : Prop where
  base : RecBase rt S σ T pool wp tb cell sc a m0 σ' own ((if i = 0 then [] else laterBufs m0 1680 m) ++ freshBufs m0 m ++ queryBufs m0 m ++ if reg m .r13 = 0 then [] else [BitVec.ofNat 64 (wordOf m.dmem (fr m0 224) 8)]) i s m
  opened : i ≠ 0 → RecOpened a m0 own i level before (2 ^ (s.mu + level.logInvRate)) m
  sizes : RecSizes m0 i level s m
  queried : QueriedHeld own m0 s z qs lam next m
  freshRows : NewRows m0 s next m
  noMsg : NoVec m0 448 664 560 m
  value0 : FrWord m0 2568 (eWord (oodSent s z) 0) m
  value1 : FrWord m0 1944 (eWord (oodSent s z) 1) m
  value2 : FrWord m0 2560 (eWord (oodSent s z) 2) m
  len : rows.length = 2 ^ level.fold * qs.length
  rowsLen : (reg m .r14).toNat = rows.length
  rowsCap : rows.length ≤ (reg m .r13).toNat
  rowsAt : ∃ ptr : BitVec 64, FrWord m0 224 ptr.toNat m ∧ EsAt m.dmem ptr rows ∧ Held own ptr (24 * rows.length)
  span : FrWord m0 400 2 m ∧ FrWord m0 432 0 m
  one : reg m .r12 = 1
  r15 : reg m .r15 = fr m0 3136

/-- **Directive 7680, block `_1292`: the rounds of the last level `i` are done.** R12 is the level, R14 the opened codeword's tag, RSI its rows. -/
structure AtLast : Prop where
  base : RecBase rt S σ T pool wp tb cell sc a m0 σ' own (openedBufs a m0 i m) i s m
  opened : RecOpened a m0 own i level before (2 ^ (s.mu + level.logInvRate)) m
  pos : 1 ≤ i
  last : i + 1 = a.levels.length
  size : (reg m .r15).toNat = 2 ^ s.mu
  sizeAt : FrWord m0 88 (2 ^ s.mu) m
  reg12 : (reg m .r12).toNat = i
  tag : WordAt m.dmem (fr m0 1680) 8 (reg m .r14).toNat
  rsi : (reg m .rsi).toNat = 2 ^ (s.mu + level.logInvRate)

/-- **Directive 7712, after the last level's query sampler**: the folded polynomial's scalars and the nonce are sent, the queries `qs` drawn. -/
structure AtLastQueried : Prop where
  base : RecBase rt S σ T pool wp tb cell sc a m0 σ' own (openedBufs a m0 i m ++ frBuf m0 136 144 m) i s m
  opened : RecOpened a m0 own i level before (2 ^ (s.mu + level.logInvRate)) m
  pos : 1 ≤ i
  last : i + 1 = a.levels.length
  sizeAt : FrWord m0 88 (2 ^ s.mu) m
  queries : QueriesHeld own (fr m0 136) qs m
  tag : WordAt m.dmem (fr m0 1680) 8 (reg m .r14).toNat
  rbx : reg m .rbx = a.ps

/-- **Directive 7730, after the last level's openings**: the opening is in the transcript. The `Vec` of the opened rows is in the frame twice, the second time as its capacity at 40 and its address at 176: that is
what the code frees. -/
structure AtLastOpened : Prop where
  base : RecBase rt S σ T pool wp tb cell sc a m0 σ' own (openedBufs a m0 i m ++ frBuf m0 136 144 m ++ frBuf m0 3136 3144 m) i s m
  opened : RecOpened a m0 own i level before (2 ^ (s.mu + level.logInvRate)) m
  pos : 1 ≤ i
  last : i + 1 = a.levels.length
  sizeAt : FrWord m0 88 (2 ^ s.mu) m
  queries : QueriesHeld own (fr m0 136) qs m
  rowsAt : VecHeld own m.dmem (fr m0 3136) rows
  rowsCap : FrWord m0 40 (wordOf m.dmem (fr m0 3136) 8) m
  rowsPtr : FrWord m0 176 (wordOf m.dmem (fr m0 3144) 8) m

end
end

end ProverAsm.Contract.Whir

end
