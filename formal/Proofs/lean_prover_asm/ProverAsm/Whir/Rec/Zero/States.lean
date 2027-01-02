module

public import ProverAsm.Contract.Whir.RecCut
public import ProverAsm.Whir.Rec.Kit.Frame
public import ProverAsm.Whir.Rec.Commit.Root2
public import ProverAsm.Model.Whir.Induce.Lanes
public import ProverX64V3Clmul.Whir.Project.Contract
public import ProverX64V3Clmul.KeccakGkr.RowsSums.Contract

/-!
# The cuts of level `0`, before its weight and its folded polynomial are there (x86-64)

Level `0` never writes its weight over the stack: it projects the stack's lanes onto the terms of the weight, folds the rows of the projections `P` and of the table `A` six times, and then lifts the last row of
`A` and adds up the lanes. The states between these steps, each from the entry state `m0` of the call:

| Cut | Directive | State |
|---|---|---|
| the sizes are checked, the output of the projection's job is allocated | 250 | `AtProject` |
| the projection's job is done | 411 | `AtProjected` |
| its rows are added up to `P` and freed | 621 | `AtLanes` |
| round `j` of the lanes starts | 697, `_110` | `AtRound` |
| the round's message is added up, unreduced | 745, `_117` | `AtMessage` |
| the six rounds are done | 1128, `_163` | `AtLift` |
| the ring's tables are made | 1333, `_187` | `AtRings` |
| the job of the patterns' weights is laid out | 1397 | `AtPatterns` |
| the patterns' weights are there | 1533 | `AtWeights` |
| the job of the lifted weight is laid out | 1593 | `AtBlocks` |
| the lifted weight is there | 1725 | `AtLifted` |
| the job of the folded lanes is laid out | 1930 | `AtFolding` |
| the folded polynomial is there, what follows frees | 2065 | `AtFolded` |

`ZeroBase`: what they share. The blocks of the stack, of the commitment and of the terms are those of the entry, with the entry's bytes; so what they hold is said once, of `m0`. The held blocks are named by the words that
hold their addresses (`blkAt`).
-/

namespace ProverAsm.Whir.Rec.Zero

open NativeRustcX64 Kraken.X64
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash LeanVM.Prover
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir ProverAsm.Whir.Rec.Kit
open ProverAsm.Model.Transcript (ProverState Holds)
open ProverAsm.Model.Whir.Induce (LaneRounds)
open ProverX64V3Clmul.KeccakGkr.RowsSums (unredByte)
open ProverAsm.FieldE (F192Unreduced)

@[expose] public section

/-! ## The blocks -/

/-- The block of the `Vec` at `x` of elements of `s` bytes: its address and the bytes of its capacity; nothing where the capacity is 0. -/
def blkAt (d : DataMem) (x : BitVec 64) (s : Nat) : List (BitVec 64 × Nat) := if wordOf d x 8 = 0 then [] else [(BitVec.ofNat 64 (wordOf d (off x 8) 8), s * wordOf d x 8)]

/-- The blocks of the `Pattern` at `x`: its factors, claims, tables and active blocks. -/
def patternBlocks (d : DataMem) (x : BitVec 64) : List (BitVec 64 × Nat) := blkAt d x 32 ++ blkAt d (off x 24) 8 ++ blkAt d (off x 48) 192 ++ blkAt d (off x 72) 192 ++ blkAt d (off x 96) 1

/-- The blocks of the `BitFold` at `x`: its byte tables and its nibble tables. -/
def foldBlocks (d : DataMem) (x : BitVec 64) : List (BitVec 64 × Nat) := blkAt d x (24 * 259) ++ blkAt d (off x 24) 64

/-- The blocks of the `Ring` at `x`. -/
def ringBlocks (d : DataMem) (x : BitVec 64) : List (BitVec 64 × Nat) := foldBlocks d x ++ blkAt d (off x 56) 24 ++ blkAt d (off x 80) 24

/-- The blocks of the elements of the `Vec` at `x`, each of `s` bytes and with the blocks `f`. -/
def eachBlocks (d : DataMem) (x : BitVec 64) (s : Nat) (f : BitVec 64 → List (BitVec 64 × Nat)) : List (BitVec 64 × Nat) :=
  (List.range (wordOf d (off x 16) 8)).flatMap fun i ↦ f (off (BitVec.ofNat 64 (wordOf d (off x 8) 8)) (s * i))

/-- **The blocks of the `Terms` at `x`**, in the order of their drop. -/
def termsBlocks (d : DataMem) (x : BitVec 64) : List (BitVec 64 × Nat) :=
  blkAt d x 24 ++ blkAt d (off x 24) 16 ++ eachBlocks d (off x 48) 120 (patternBlocks d) ++ blkAt d (off x 48) 120 ++ eachBlocks d (off x 72) 120 (ringBlocks d) ++ blkAt d (off x 72) 120 ++ blkAt d (off x 96) 1

/-- **The blocks that stay as they are at the entry**: the stack's, the commitment's, the terms'. -/
def stayBlocks (a : RecArgs) (d : DataMem) : List (BitVec 64 × Nat) := a.taken d ++ termsBlocks d (off a.basis 24)

/-- **The blocks of the basis are among those that the call takes**, and no two of the stack's, the commitment's and the basis's are one. A caller gives it beside `RecEntry`: the call frees them all. -/
structure BasisTaken (a : RecArgs) (d : DataMem) : Prop where
  owned : ∀ b ∈ blkAt d a.basis 24 ++ termsBlocks d (off a.basis 24), b ∈ a.owned
  apart : ((blkAt d a.basis 24 ++ stayBlocks a d).map (·.1)).Nodup

/-! ## The model's rounds -/

/-- The bits of a lane's index of a word, and the number of blocks of a lane. -/
def _root_.ProverAsm.Contract.Whir.RecArgs.laneVars (a : RecArgs) : Nat := a.μ - 6
def _root_.ProverAsm.Contract.Whir.RecArgs.nTerms (a : RecArgs) : Nat := a.B.terms.nTerms

/-- How many blocks a task of the projection takes, and how many tasks a lane has, for `threads` threads. -/
def perOf (threads nL nB : Nat) : Nat := max (nB / ((8 * threads + max nL 1 - 1) / max nL 1).nextPowerOfTwo) (min 32 nB)
def partsOf (per nB : Nat) : Nat := (nB + per - 1) / per

section
variable (π : KeccakState → KeccakState)

/-- One round of the lanes beside its transcript: the message's two values are sent, the challenge is drawn, the rows are folded. -/
def laneStep (x : LaneRounds × ProverState) : LaneRounds × ProverState :=
  let r := ((x.2.addScalar π x.1.message.1).addScalar π x.1.message.2).sample π
  (x.1.fold r.1, r.2)

/-- After `j` rounds. -/
def laneIter (x : LaneRounds × ProverState) : Nat → LaneRounds × ProverState
  | 0 => x
  | j + 1 => laneStep π (laneIter x j)

/-- Before the rounds, `P` the projections. -/
def laneStart (a : RecArgs) (P : Array E) : LaneRounds × ProverState := (LaneRounds.new a.stack.toArray (2 ^ a.laneVars) a.nTerms a.B.a P, transcriptState a.sponge a.proof a.openings)

/-- **The lanes after `j` rounds**, the projections made by `threads` threads. -/
def lanesAfter (a : RecArgs) (threads j : Nat) : LaneRounds × ProverState := laneIter π (laneStart a (a.B.terms.project threads a.stack.toArray)) j

end

/-! ## The words that stay -/

/-- The words that are in the frame from `AtProject` on, and the four that come right after it. -/
def zeroWords1 (a : RecArgs) : List (Nat × Nat) :=
  [(216, 6), (368, a.nLanes), (536, (2 ^ 63 - 1) / 24), (544, a.data.toNat), (736, 64), (2064, a.levels.length), (2072, a.config.toNat), (2080, a.configBufs.folds.toNat), (2648, a.configBufs.rates.toNat), (7824, a.ps.toNat)]
def zeroWords2 [Kraken.Labels] (a : RecArgs) (tb : BitVec 64) : List (Nat × Nat) :=
  [(8, (tb + addrOf inTaskDtpoffLabel).toNat), (160, a.nLanes - 1), (680, (a.levels.map (·.logInvRate)).headD 0 + a.μ - (a.levels.map (·.fold)).headD 0), (928, a.levels.length)]

section
variable [Kraken.Labels]

/-- Words of the frame from offset `o` on. -/
def FrWords (m0 : MachineData) (o : Nat) (vs : List Nat) (m : MachineData) : Prop := ∀ i < vs.length, FrWord m0 (o + 8 * i) (vs.getD i 0) m

/-- The address of a word of the frame, as a number. -/
def frA (m0 : MachineData) (o : Nat) : Nat := (fr m0 o).toNat

section
variable (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (a : RecArgs) (m0 : MachineData) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (pb : PsBufs) (sp : Sponge)

/-- **What the cuts of level `0` share**: `X` are the held blocks besides those of the entry and the transcript's, `ps` the transcript. -/
structure ZeroBase (X : List (BitVec 64 × Nat)) (ps : ProverState) (m : MachineData) : Prop where
  kept : CallKept rt S σ T pool wp tb cell sc recFrame (a.owned ++ a.psBufs.blocks) a.ps m0 σ' lines (X ++ (stayBlocks a m0.dmem ++ pb.blocks)) m
  same : OwnSame (stayBlocks a m0.dmem) m0.dmem m.dmem
  words : ∀ w ∈ zeroWords1 a, FrWord m0 w.1 w.2 m
  tag : FrWord m0 72 (wordOf m0.dmem a.data 8) m
  holds : Holds ps.fs sp
  state : ProverStateAt m.dmem a.ps sp ps.proof ps.openings pb

/-- **The sizes and the addresses** that the projection leaves in the frame: the words 336 to 376 are the job's arguments too. -/
structure ProjectWords (m : MachineData) : Prop where
  terms : Commit.Moves m0.dmem m.dmem (off a.basis 24) (fr m0 3136) 136
  words : ∀ w ∈ [(16, a.stack.length), (48, a.stackBuf.toNat), (88, a.nTerms), (96, a.B.a.size), (184, 2 ^ a.laneVars), (208, wordOf m0.dmem (off a.basis 8) 8), (280, wordOf m0.dmem a.basis 8), (376, a.nTerms), (560, wordOf m0.dmem a.stackVec 8)], FrWord m0 w.1 w.2 m

/-- **Directive 250: the projection's job is laid out**, for `threads` threads: `per` blocks a task, `nR` tasks a lane. R13 is the number of the tasks, RBX the address of the output, R15 its capacity. -/
structure AtProject (threads : Nat) (m : MachineData) : Prop where
  base : ZeroBase rt S σ T pool wp tb cell sc a m0 σ' lines pb sp (blkAt m.dmem (fr m0 960) 24 ++ blkAt m0.dmem a.basis 24) (transcriptState a.sponge a.proof a.openings) m
  sameA : OwnSame (blkAt m0.dmem a.basis 24) m0.dmem m.dmem
  sizes : ProjectWords a m0 m
  tasks : reg m .r13 = BitVec.ofNat 64 (a.nLanes * partsOf (perOf threads a.nLanes a.B.terms.nBlocks) a.B.terms.nBlocks)
  rbx : FrWord m0 968 (reg m .rbx).toNat m ∧ reg m .rbx ≠ 0 ∧ (reg m .rbx).toNat % 8 = 0
  r15 : reg m .r15 = reg m .r13
  r14 : reg m .r14 = BitVec.ofNat 64 a.levels.length
  r12 : reg m .r12 = BitVec.ofNat 64 (a.nLanes - 1)
  rbp : reg m .rbp = BitVec.ofNat 64 ((a.levels.map (·.logInvRate)).headD 0 + a.μ - (a.levels.map (·.fold)).headD 0)
  cap : FrWord m0 960 (reg m .r13).toNat m
  bytes : FrWord m0 176 (24 * (reg m .r13).toNat) m
  nums : FrWord m0 136 a.B.terms.nBlocks m ∧ FrWord m0 256 a.B.terms.lowVars m ∧ FrWord m0 288 (partsOf (perOf threads a.nLanes a.B.terms.nBlocks) a.B.terms.nBlocks) m ∧ FrWord m0 336 (2 ^ a.laneVars) m ∧
    FrWord m0 752 (perOf threads a.nLanes a.B.terms.nBlocks) m
  lanes : FrWord m0 464 a.nLanes m
  closure : FrWords m0 1168 [frA m0 288, frA m0 752, frA m0 136, a.stackBuf.toNat, a.stack.length, frA m0 336, frA m0 256, frA m0 3136, frA m0 376] m
  chain : FrWord m0 400 (reg m .rbx).toNat m ∧ FrWords m0 1680 [frA m0 400, frA m0 1168] m ∧ FrWord m0 1504 (frA m0 1680) m

/-- **Directive 411: the projection's job is done**, `IN_TASK` cleared: task `t` left its row at `pn t`, and the `Vec` of it at place `t` of the output, whose address is in word 224 and whose capacity in word 40. R12 is the length of `P`. -/
structure AtProjected (threads : Nat) (pn : Nat → BitVec 64) (out : BitVec 64) (m : MachineData) : Prop where
  base : let n := a.nLanes * partsOf (perOf threads a.nLanes a.B.terms.nBlocks) a.B.terms.nBlocks
    ZeroBase rt S σ T pool wp tb cell sc a m0 σ' lines pb sp ((List.range n).map (fun t ↦ (pn t, 24 * a.nTerms)) ++ ((out, 24 * n) :: blkAt m0.dmem a.basis 24)) (transcriptState a.sponge a.proof a.openings) m
  more : ∀ w ∈ zeroWords2 a tb, FrWord m0 w.1 w.2 m
  sameA : OwnSame (blkAt m0.dmem a.basis 24) m0.dmem m.dmem
  sizes : ProjectWords a m0 m
  tasks : reg m .r13 = BitVec.ofNat 64 (a.nLanes * partsOf (perOf threads a.nLanes a.B.terms.nBlocks) a.B.terms.nBlocks)
  len : reg m .r12 = BitVec.ofNat 64 (a.nLanes * a.nTerms)
  lanes : FrWord m0 464 a.nLanes m
  parts : FrWord m0 288 (partsOf (perOf threads a.nLanes a.B.terms.nBlocks) a.B.terms.nBlocks) m
  buf : FrWord m0 224 out.toNat m ∧ FrWord m0 40 (reg m .r13).toNat m ∧ FrWord m0 176 (24 * (reg m .r13).toNat) m
  rows : ∀ t < (reg m .r13).toNat, ProverX64V3Clmul.Whir.Project.RowAt m.dmem (out + BitVec.ofNat 64 (24 * t)) (pn t)
    (ProverX64V3Clmul.Whir.Project.partRow a.B.terms a.stack.toArray (perOf threads a.nLanes a.B.terms.nBlocks) (partsOf (perOf threads a.nLanes a.B.terms.nBlocks) a.B.terms.nBlocks) t)

/-- **Directive 621: the projections `P`** are at RBX, the jobs' rows freed. -/
structure AtLanes (threads : Nat) (m : MachineData) : Prop where
  base : ZeroBase rt S σ T pool wp tb cell sc a m0 σ' lines pb sp ((reg m .rbx, 24 * (a.nLanes * a.nTerms)) :: blkAt m0.dmem a.basis 24) (transcriptState a.sponge a.proof a.openings) m
  more : ∀ w ∈ zeroWords2 a tb, FrWord m0 w.1 w.2 m
  sameA : OwnSame (blkAt m0.dmem a.basis 24) m0.dmem m.dmem
  sizes : ProjectWords a m0 m
  rbx : reg m .rbx ≠ 0 ∧ (reg m .rbx).toNat % 8 = 0
  len : reg m .r12 = BitVec.ofNat 64 (a.nLanes * a.nTerms)
  cap : FrWord m0 464 (a.nLanes * a.nTerms) m
  rows : EsAt m.dmem (reg m .rbx) (a.B.terms.project threads a.stack.toArray).toList

/-- **The `LaneRounds` at word `q` of the frame**: the stack's `Vec` and the terms as at the entry, the rows of `A` and of `P`, the challenges. -/
structure LanesAt (q : Nat) (lr : LaneRounds) (m : MachineData) : Prop where
  stack : Commit.Moves m0.dmem m.dmem a.stackVec (fr m0 q) 24
  terms : Commit.Moves m0.dmem m.dmem (off a.basis 24) (fr m0 (q + 24)) 136
  rowsA : ∃ p, VecEAt m.dmem (fr m0 (q + 160)) p lr.a.toList
  rowsP : ∃ p, VecEAt m.dmem (fr m0 (q + 184)) p lr.p.toList
  rs : ∃ p, VecEAt m.dmem (fr m0 (q + 208)) p lr.rs
  block : FrWord m0 (q + 232) (2 ^ a.laneVars) m
  nTerms : FrWord m0 (q + 240) a.nTerms m

/-- The blocks of the `LaneRounds` at word `q`, and that of the challenges' second copy at word 688. -/
def laneBlocks (q : Nat) (m : MachineData) : List (BitVec 64 × Nat) := blkAt m.dmem (fr m0 (q + 160)) 24 ++ blkAt m.dmem (fr m0 (q + 184)) 24 ++ blkAt m.dmem (fr m0 (q + 208)) 24 ++ blkAt m.dmem (fr m0 688) 24

/-- **The lanes after `j` rounds**, at word `q`. R13 is the address of `IN_TASK`. -/
structure LanesBase (threads j q : Nat) (X : List (BitVec 64 × Nat)) (m : MachineData) : Prop where
  base : ZeroBase rt S σ T pool wp tb cell sc a m0 σ' lines pb sp (X ++ laneBlocks m0 q m) (lanesAfter keccakF1600 a threads j).2 m
  more : ∀ w ∈ zeroWords2 a tb, FrWord m0 w.1 w.2 m
  lanes : LanesAt a m0 q (lanesAfter keccakF1600 a threads j).1 m
  rs : ∃ p, VecEAt m.dmem (fr m0 688) p (lanesAfter keccakF1600 a threads j).1.rs ∧ FrWord m0 688 6 m
  r13 : reg m .r13 = tb + addrOf inTaskDtpoffLabel

/-- **Directive 697, block `_110`: round `j` of the lanes starts**, `j < 6`. -/
structure AtRound (threads j : Nat) (m : MachineData) : Prop extends LanesBase rt S σ T pool wp tb cell sc a m0 σ' lines pb sp threads j 2176 [] m where
  lt : j < 6
  rdi : reg m .rdi = BitVec.ofNat 64 j
  ps8 : FrWord m0 920 (off a.ps 8).toNat m

/-- An unreduced sum `u` in the frame, in three parts: its bytes 0 to 8 at `o0`, 8 to 16 at `o1`, 16 to 48 at `o2`. -/
def SumAt (o0 o1 o2 : Nat) (u : F192Unreduced) (m : MachineData) : Prop :=
  (∀ i < 8, m.dmem.get? (fr m0 (o0 + i)) = some (unredByte u i)) ∧ (∀ i < 8, m.dmem.get? (fr m0 (o1 + i)) = some (unredByte u (8 + i))) ∧ ∀ i < 32, m.dmem.get? (fr m0 (o2 + i)) = some (unredByte u (16 + i))

/-- **Directive 745, block `_117`: the message of round `j`** is there as two unreduced sums. -/
structure AtMessage (threads j : Nat) (u0 u2 : F192Unreduced) (m : MachineData) : Prop extends LanesBase rt S σ T pool wp tb cell sc a m0 σ' lines pb sp threads j 2176 [] m where
  lt : j < 6
  round : FrWord m0 448 j m
  ps8 : FrWord m0 920 (off a.ps 8).toNat m
  low : SumAt m0 208 280 560 u0 m
  high : SumAt m0 184 96 464 u2 m
  msg : u0.reduce.toE = (lanesAfter keccakF1600 a threads j).1.message.1 ∧ u2.reduce.toE = (lanesAfter keccakF1600 a threads j).1.message.2

/-- **Directive 1128, block `_163`: the six rounds are done.** One row of `A` and one of `P` are left. -/
def AtLift (threads : Nat) (m : MachineData) : Prop := LanesBase rt S σ T pool wp tb cell sc a m0 σ' lines pb sp threads 6 2176 [] m

/-! ## The lift -/

/-- How many of a window's `v` variables go to the low factor. -/
def lowHalf (v : Nat) : Nat := max (min v 4) (v / 2)

/-- The blocks of an entry of the rings' tables, 176 bytes at `x`. -/
def entryBlocks (d : DataMem) (x : BitVec 64) : List (BitVec 64 × Nat) := blkAt d x 24 ++ blkAt d (off x 24) 24 ++ foldBlocks d (off x 48) ++ foldBlocks d (off x 104)

/-- **A ring's tables at `x`** for the row `row`: the two factors of `eq` of its point, its weights' tables, its window. -/
structure RingEntry (T : ProverAsm.Model.Whir.StackOpen.Terms) (row : Array E) (r : ProverAsm.Model.Whir.StackOpen.Ring) (d : DataMem) (x : BitVec 64) : Prop where
  lo : VecEOf d x (eqTable ((r.point.take (min r.point.length T.laneVars)).take (lowHalf (min r.point.length T.laneVars)))).toList
  hi : VecEOf d (off x 24) (eqTable ((r.point.take (min r.point.length T.laneVars)).drop (lowHalf (min r.point.length T.laneVars)))).toList
  fold0 : BitFoldAt d (off x 48) (row.extract r.first (r.first + 128))
  fold1 : BitFoldAt d (off x 104) (row.extract (r.first + 128) (r.first + 192))
  offset : UsizeAt d (off x 160) r.xOffset
  len : UsizeAt d (off x 168) (2 ^ min r.point.length T.laneVars)

/-- The last row of `A`. -/
def lastRow (threads : Nat) : Array E := (lanesAfter keccakF1600 a threads 6).1.a

/-- **The rings' tables** in the buffer at `x`. -/
def RingsAt (threads : Nat) (x : BitVec 64) (m : MachineData) : Prop := x ≠ 0 ∧ x.toNat % 8 = 0 ∧ ∀ i, ∀ r ∈ a.B.terms.rings[i]?, RingEntry a.B.terms (lastRow a threads) r m.dmem (off x (176 * i))

/-- The blocks of the rings' tables, whose `Vec` has its capacity at word `q` and its address after it: the entries', then the buffer. -/
def ringsBlocks (q : Nat) (m : MachineData) : List (BitVec 64 × Nat) :=
  (List.range a.B.terms.rings.length).flatMap (fun i ↦ entryBlocks m.dmem (off (BitVec.ofNat 64 (wordOf m.dmem (fr m0 (q + 8)) 8)) (176 * i))) ++ blkAt m.dmem (fr m0 q) 176

/-- **What the cuts of the lift share**: the lanes after the rounds, at word 1168, the rings' tables at word `q`; `X` are the cut's other blocks. -/
structure LiftBase (threads q : Nat) (X : List (BitVec 64 × Nat)) (m : MachineData) : Prop extends LanesBase rt S σ T pool wp tb cell sc a m0 σ' lines pb sp threads 6 1168 (X ++ ringsBlocks a m0 q m) m where
  rings : ∃ x : BitVec 64, FrWords m0 q [a.B.terms.rings.length, x.toNat] m ∧ RingsAt a threads x m
  size : FrWord m0 336 (2 ^ a.B.terms.lowVars) m
  vars : FrWord m0 208 a.laneVars m

/-- **Directive 1333, block `_187`: the rings' tables are made.** RCX is their number. -/
structure AtRings (threads : Nat) (m : MachineData) : Prop extends LiftBase rt S σ T pool wp tb cell sc a m0 σ' lines pb sp threads 400 [] m where
  rcx : reg m .rcx = BitVec.ofNat 64 a.B.terms.rings.length
  row : FrWord m0 280 (wordOf m.dmem (fr m0 1336) 8) m ∧ FrWord m0 560 a.nTerms m ∧ FrWord m0 40 a.B.terms.lowVars m

/-- The number of the patterns' weights. -/
def _root_.ProverAsm.Contract.Whir.RecArgs.weights (a : RecArgs) : Nat := a.B.terms.nBlocks * a.B.terms.patterns.length

/-- **Directive 1397: the job of the patterns' weights is laid out.** RBP is the address of its output, R15 the number of the weights, R14 that of the tasks. -/
structure AtPatterns (threads : Nat) (m : MachineData) : Prop extends LiftBase rt S σ T pool wp tb cell sc a m0 σ' lines pb sp threads 1504 [(reg m .rbp, 24 * a.weights)] m where
  rbp : reg m .rbp ≠ 0 ∧ (reg m .rbp).toNat % 8 = 0
  r15 : reg m .r15 = BitVec.ofNat 64 a.weights
  r14 : reg m .r14 = BitVec.ofNat 64 a.B.terms.nBlocks
  pats : FrWord m0 256 a.B.terms.patterns.length m
  ringsLen : FrWord m0 1520 a.B.terms.rings.length m
  closure : FrWords m0 960 [frA m0 1192, wordOf m.dmem (fr m0 1336) 8, a.nTerms] m ∧ FrWord m0 752 (frA m0 960) m
  chain : FrWords m0 3136 [(reg m .rbp).toNat, max a.B.terms.patterns.length 1, a.weights] m ∧ FrWords m0 400 [frA m0 752, frA m0 3136] m ∧ FrWord m0 288 (frA m0 400) m

/-- **Directive 1533: the patterns' weights are there**, at RBP, `IN_TASK` cleared. -/
structure AtWeights (threads : Nat) (m : MachineData) : Prop extends LiftBase rt S σ T pool wp tb cell sc a m0 σ' lines pb sp threads 1504 [(reg m .rbp, 24 * a.weights)] m where
  rbp : reg m .rbp ≠ 0 ∧ (reg m .rbp).toNat % 8 = 0
  r15 : reg m .r15 = BitVec.ofNat 64 a.weights
  pats : FrWord m0 256 a.B.terms.patterns.length m
  ringsLen : FrWord m0 1520 a.B.terms.rings.length m
  weights : EsAt m.dmem (reg m .rbp) (a.B.terms.patternWeights (lastRow a threads)).toList

/-- **Directive 1593: the job of the lifted weight is laid out**; its output is at `w`. RBX is its length, R14 the number of the tasks. -/
structure AtBlocks (threads : Nat) (w g : BitVec 64) (m : MachineData) : Prop extends LiftBase rt S σ T pool wp tb cell sc a m0 σ' lines pb sp threads 1504 [(w, 24 * 2 ^ a.laneVars), (g, 24 * a.weights)] m where
  ptrs : (w ≠ 0 ∧ w.toNat % 8 = 0) ∧ g ≠ 0 ∧ g.toNat % 8 = 0
  rbx : reg m .rbx = BitVec.ofNat 64 (2 ^ a.laneVars)
  r14 : reg m .r14 = BitVec.ofNat 64 a.B.terms.nBlocks
  out : FrWord m0 464 w.toNat m
  pats : FrWord m0 256 a.B.terms.patterns.length m
  ringsLen : FrWord m0 1520 a.B.terms.rings.length m
  gs : FrWords m0 1680 [a.weights, g.toNat, a.weights] m
  weights : EsAt m.dmem g (a.B.terms.patternWeights (lastRow a threads)).toList
  closure : FrWords m0 3136 [frA m0 1192, frA m0 1680, frA m0 256, frA m0 1504, frA m0 336] m ∧ FrWord m0 136 (frA m0 3136) m
  chain : FrWords m0 960 [w.toNat, 2 ^ a.B.terms.lowVars, 2 ^ a.laneVars] m ∧ FrWords m0 288 [frA m0 136, frA m0 960] m ∧ FrWord m0 752 (frA m0 288) m

/-- **The weight**, at `w`, for the `AtSetup` that follows. -/
structure LiftedAt (threads : Nat) (w : BitVec 64) (m : MachineData) : Prop where
  ptr : FrWord m0 464 w.toNat m ∧ w ≠ 0 ∧ w.toNat % 8 = 0
  size : FrWord m0 88 (2 ^ a.laneVars) m
  values : EsAt m.dmem w (a.B.terms.lift (lastRow a threads)).toList

/-- **Directive 1725: the lifted weight is there**, `IN_TASK` cleared. The patterns' weights are freed next. -/
structure AtLifted (threads : Nat) (w g : BitVec 64) (m : MachineData) : Prop extends LiftBase rt S σ T pool wp tb cell sc a m0 σ' lines pb sp threads 1504 [(w, 24 * 2 ^ a.laneVars), (g, 24 * a.weights)] m where
  lifted : LiftedAt a m0 threads w m
  ringsLen : FrWord m0 1520 a.B.terms.rings.length m
  gs : FrWords m0 1680 [a.weights, g.toNat, a.weights] m

/-! ## The folded lanes -/

/-- The weights of the lanes: `eq` of the six challenges. -/
def laneWeights (threads : Nat) : Array E := eqTable (lanesAfter keccakF1600 a threads 6).1.rs

/-- **The vector of the lanes** at `x`, 40 bytes each: the lane's weight, the address of its words, their number in eights. -/
def LaneVec (threads : Nat) (x : BitVec 64) (m : MachineData) : Prop := ∀ l < a.nLanes, EAt m.dmem (off x (40 * l)) ((laneWeights a threads).getD l 0) ∧
  UsizeAt m.dmem (off x (40 * l + 24)) (off a.stackBuf (8 * (l * 2 ^ a.laneVars))).toNat ∧ UsizeAt m.dmem (off x (40 * l + 32)) (2 ^ a.laneVars / 8)

/-- **What the cuts of the folded lanes share**: the lanes after the rounds at word 1168, the lifted weight at `w`, the output at R12, the vector of the lanes at `v`. -/
structure FoldBase (threads : Nat) (w v : BitVec 64) (m : MachineData) : Prop where
  base : ZeroBase rt S σ T pool wp tb cell sc a m0 σ' lines pb sp ([(reg m .r12, 24 * 2 ^ a.laneVars), (v, 40 * a.nLanes), (w, 24 * 2 ^ a.laneVars)] ++ blkAt m.dmem (fr m0 1680) 24 ++ laneBlocks m0 1168 m)
    (lanesAfter keccakF1600 a threads 6).2 m
  more : ∀ w ∈ zeroWords2 a tb, FrWord m0 w.1 w.2 m
  lanes : LanesAt a m0 1168 (lanesAfter keccakF1600 a threads 6).1 m
  rs : ∃ p, VecEAt m.dmem (fr m0 688) p (lanesAfter keccakF1600 a threads 6).1.rs ∧ FrWord m0 688 6 m
  lifted : LiftedAt a m0 threads w m
  r12 : reg m .r12 ≠ 0 ∧ (reg m .r12).toNat % 8 = 0
  weights : ∃ p, VecEAt m.dmem (fr m0 1680) p (laneWeights a threads).toList
  vec : FrWords m0 960 [a.nLanes, v.toNat, a.nLanes] m ∧ v ≠ 0 ∧ v.toNat % 8 = 0

/-- **Directive 1930: the job of the folded lanes is laid out.** RBP is the length of the output. -/
structure AtFolding (threads : Nat) (w v : BitVec 64) (m : MachineData) : Prop extends FoldBase rt S σ T pool wp tb cell sc a m0 σ' lines pb sp threads w v m where
  rbp : reg m .rbp = BitVec.ofNat 64 (2 ^ a.laneVars)
  r15 : reg m .r15 = fr m0 3136
  laneVec : LaneVec a threads v m
  closure : FrWord m0 136 (frA m0 960) m ∧ FrWord m0 752 (frA m0 136) m
  chain : FrWords m0 3136 [(reg m .r12).toNat, 512, 2 ^ a.laneVars] m ∧ FrWords m0 400 [frA m0 752, frA m0 3136] m ∧ FrWord m0 288 (frA m0 400) m

/-- **Directive 2065: the folded polynomial is there**, at R12, `IN_TASK` cleared. RBX is the tag of the stack's codeword. -/
structure AtFolded (threads : Nat) (w v : BitVec 64) (m : MachineData) : Prop extends FoldBase rt S σ T pool wp tb cell sc a m0 σ' lines pb sp threads w v m where
  rbx : (reg m .rbx).toNat = wordOf m0.dmem a.data 8
  poly : EsAt m.dmem (reg m .r12) (ProverAsm.Model.Whir.Induce.foldLanes a.stack.toArray (2 ^ a.laneVars) (laneWeights a threads)).toList

end
end

end

end ProverAsm.Whir.Rec.Zero
