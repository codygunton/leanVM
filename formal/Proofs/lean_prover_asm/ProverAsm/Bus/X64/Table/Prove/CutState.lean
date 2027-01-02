module

public import ProverAsm.Contract.Prove.Body
public import ProverAsm.Contract.Bus.Callees
public import ProverAsm.Bus.X64.Table.Prove.Driver
public import ProverX64V3Clmul.Mle.EqEval.Contract
public import ProverAsm.Runtime.X64.AllocStop
import ProverAsm.Heavy

/-!
# The machine at the cuts of `table_sumcheck::prove` (x86-64)

The full state at the places where the proof of the body is cut. Each has every register and every word of the frame that the code after it reads, the heap blocks that the frame holds with what is in them, and
the model's own state there (`Driver.lean`), which is the specification's.

| cut | directive | where |
| --- | --- | --- |
| `Entry` | 0 | the call |
| `FormCut i` | 84 | the head of the loop that builds the tables, `i` of them built |
| `FormsCut` | 1180 | the six tables are built |
| `RoundCut r` | 1303 | the head of the loop over the rounds, `r` of them done |
| `MsgCut r i` | 1331 | in the round after them, the head of the loop over the messages, `i` tables done |
| `MsgsCut r` | 2931 | the messages are summed |
| `DrawnCut r` | 3402 | the round's scalars are sent, its challenge is drawn and stored in the point |
| `BindCut r i` | 3499 | the head of the loop that binds the challenge, `i` tables done |
| `BoundCut r` | 4697 | all tables are bound |
| `FinalCut` | 5066 | all rounds are done |
| `ClaimCut i` | 5090 | the head of the loop over the tables' claims, `i` of them built |
| `EvalsCut i` | 5302 | the values of table `i`'s columns are computed |
| `SendCut i j` | 5307 | the head of the loop that sends them, `j` of them sent |
| `SentCut i` | 5392 | all are sent |
| `DoneCut` | 5523 | the six claims are built |

`Body` is what they share: RSP, RBP, the saved registers, the runtime and the pool, the transcript.

**An offset is the assembly's**: `tf m0 o` is the address that the code writes as `o(%rsp)`.

**An element of the field** is in the frame in one of three forms: three words in a row (`EAt`); the two low limbs, which an `xmm` register holds, and the high limb elsewhere (`SplitAt`); or the sums of limbs that
a product by Karatsuba's rule takes (`KarAt`).

**Conditions not shown together**: no example state of a cut is given here.

**What is dead is not stated.** The `Location`s at 1688, 1696 and 1704 are read on the way to a panic only. Before the challenge is drawn, the words at 448 to 464 are written by a callee before
they are read, and so are those at 1152 to 1168. R13 at the head of the loop that binds is read only as the upper bytes of a register whose low byte the code then sets.
-/

namespace ProverAsm.Bus.X64.Table.Prove

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Statement.TranscriptTier (VecHdr ProverStateAt)
open ProverAsm.Contract.Bus ProverAsm.Contract.Bus.Callees ProverAsm.Contract.Prove.Cut ProverAsm.Model.Table
open ProverAsm.Mle (F192.ofE)
open ProverX64V3Clmul.Mle.EqEval (EAt)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash LeanVM.Prover

@[expose] public section

/-- Word `o` of the body's frame, for the call entered at `m0`. -/
def tf (m0 : MachineData) (o : Nat) : BitVec 64 := areaAt m0 3840 o

/-- **A call of `table_sumcheck::prove`**: the runtime, the pool, the workers' scratches, the arguments, and the machine at the entry. `tb` is the thread's block of thread-local storage. -/
structure TCall where
  rt : Runtime
  S : Nat
  σ : RtState
  T : Nat
  pool : BitVec 64
  wp : BitVec 64
  tb : BitVec 64
  cell : BitVec 64
  sc : Scratches
  a : TableArgs
  m0 : MachineData

/-- **The entry**: the precondition of the contract, with `tb` the thread's block; fewer than `2 ^ 56` threads, a short proof, few products in each table and few words, so that no size of an allocation
overflows, which would be an end without a refused allocation; no data in the hole, as a claim that allocates asks. These are the clauses of the row's `TableCall`. -/
structure Entry [Kraken.Labels] (c : TCall) : Prop where
  pre : TablePre c.rt c.S c.σ c.T c.pool c.wp c.cell c.sc c.a c.m0
  tbs : c.sc.tbs 0 = c.tb
  threads : FewThreads c.T
  proof : c.a.ps.proof.length < 2 ^ 32
  prods : ∀ t ∈ c.a.ts, t.prods.length < 2 ^ 32
  size : ∀ t ∈ c.a.ts, t.cols.length * 2 ^ t.tau < 2 ^ 56
  hole : HoleUnmapped c.m0.dmem

/-! ## Values in memory -/

/-- The frame's word at `o(%rsp)` is `v`. -/
abbrev FW (c : TCall) (m : MachineData) (o v : Nat) : Prop := WordAt m.dmem (tf c.m0 o) 8 v

/-- The two low limbs of the element `x` at `p`. -/
def LowAt (d : DataMem) (p : BitVec 64) (x : E) : Prop := WordAt d p 8 (F192.ofE x).c0.toNat ∧ WordAt d (p + 8#64) 8 (F192.ofE x).c1.toNat

/-- The element `x` with its low limbs at `lo` and its high limb at `hi`. -/
def SplitAt (d : DataMem) (lo hi : BitVec 64) (x : E) : Prop := LowAt d lo x ∧ WordAt d hi 8 (F192.ofE x).c2.toNat

/-- The operands of a product by `x`: the limbs `0`, `1` at `lo`; the limb `2` and the sum of `0`, `1` at `mid`; the sums of `0`, `2` and of `1`, `2` at `cross`. -/
def KarAt (d : DataMem) (lo mid cross : BitVec 64) (x : E) : Prop :=
  SplitAt d lo mid x ∧ WordAt d (mid + 8#64) 8 ((F192.ofE x).c0 ^^^ (F192.ofE x).c1).toNat ∧
    WordAt d cross 8 ((F192.ofE x).c0 ^^^ (F192.ofE x).c2).toNat ∧ WordAt d (cross + 8#64) 8 ((F192.ofE x).c1 ^^^ (F192.ofE x).c2).toNat

/-- A `Vec` at `p` of `n` elements in the buffer `v`: its address and its capacity. -/
def BufAt (d : DataMem) (p : BitVec 64) (v : BitVec 64 × Nat) (n : Nat) : Prop := VecAt d p v.1 n ∧ UsizeAt d p v.2

/-! ## A `Table` -/

/-- Bytes of a `Table`. -/
abbrev tableBytes : Nat := 224

/-- The heap blocks of a `Table`, each `Vec`'s buffer with its capacity: of its form the linear part, the groups, each group's right side, the columns read; its state's, if it has one. -/
structure TableBufs where
  lin : BitVec 64 × Nat
  groups : BitVec 64 × Nat
  rights : List (BitVec 64 × Nat)
  used : BitVec 64 × Nat
  state : Option (BitVec 64 × Nat)
  deriving Inhabited

/-- The blocks (address, bytes), those of nonzero capacity. -/
def TableBufs.blocks (b : TableBufs) : List (BitVec 64 × Nat) :=
  ((b.lin.1, 32 * b.lin.2) :: (b.rights.map fun r : BitVec 64 × Nat ↦ (r.1, 32 * r.2)) ++ [(b.groups.1, 32 * b.groups.2), (b.used.1, 8 * b.used.2)] ++ b.state.toList.map fun r : BitVec 64 × Nat ↦ (r.1, 192 * r.2)).filter fun r : BitVec 64 × Nat ↦ 0 < r.2

/-- A linear form's terms from `p`, 32 bytes each: the column, then the coefficient. -/
def LinAt (d : DataMem) (p : BitVec 64) (l : Lin) : Prop := ∀ i (h : i < l.length), UsizeAt d (off p (32 * i)) l[i].1 ∧ BytesAt d (off p (32 * i + 8)) l[i].2.toBytes

/-- **The `Form` at `p`** is `s`, in the buffers `b`. -/
structure FormAt (d : DataMem) (p : BitVec 64) (b : TableBufs) (s : Summand) : Prop where
  lin : BufAt d p b.lin s.lin.length ∧ LinAt d b.lin.1 s.lin
  groups : BufAt d (off p 24) b.groups s.groups.length ∧ b.rights.length = s.groups.length
  rights : ∀ g (h : g < s.groups.length), UsizeAt d (off b.groups.1 (32 * g)) s.groups[g].1 ∧
    BufAt d (off b.groups.1 (32 * g + 8)) (b.rights.getD g default) s.groups[g].2.length ∧ LinAt d (b.rights.getD g default).1 s.groups[g].2
  used : BufAt d (off p 48) b.used s.used.length ∧ ∀ i (h : i < s.used.length), UsizeAt d (off b.used.1 (8 * i)) s.used[i]
  constant : BytesAt d (off p 72) s.constant.toBytes

/-- The vectors of a state of `rows` rows and `w` columns: eight rows a vector, and one vector a column below eight rows. -/
def stateVecs (w rows : Nat) : Nat := max 1 (rows / 8) * w

/-- An `Option<Vec<F192x8>>` at `p`, a table's state of `rows` rows and `w` columns. `None` is the capacity `2 ^ 64 - 1`. -/
def StateAt (d : DataMem) (p : BitVec 64) (w rows : Nat) : Option (BitVec 64 × Nat) → Option State → Prop
  | none, none => UsizeAt d p (2 ^ 64 - 1)
  | some v, some X => BufAt d p v (stateVecs w rows) ∧ v.1.toNat % 64 = 0 ∧ NoWrap v.1 (192 * v.2) ∧ ∀ i < stateVecs w rows, X8At d (off v.1 (192 * i)) (X i)
  | _, _ => False

/-- An `Option<[F192; 2]>` at `p`, a table's next message. -/
def NextAt (d : DataMem) (p : BitVec 64) : Option (E × E) → Prop
  | none => UsizeAt d p 0
  | some x => UsizeAt d p 1 ∧ EAt d (off p 8) x.1 ∧ EAt d (off p 32) x.2

/-- **The `Table` at `p`** is the model's `t`, in the buffers `b`, its state of `rows` rows. Its columns are the input's own slice, at `slice`. -/
structure TableAt (d : DataMem) (p : BitVec 64) (b : TableBufs) (slice : BitVec 64) (rows : Nat) (t : Table) : Prop where
  next : NextAt d p t.nextMessage
  form : FormAt d (off p 56) b t.form
  state : StateAt d (off p 152) t.form.width rows b.state t.state
  cols : UsizeAt d (off p 176) slice.toNat ∧ UsizeAt d (off p 184) t.cols.length
  tau : UsizeAt d (off p 192) t.tau
  weight : EAt d (off p 200) t.weight

/-- **The tables `ts` from `p`**, table `i` in the buffers `bufs i`, its state of `rows i` rows, its columns those of the call's input `i`. -/
def TablesAt (d : DataMem) (p : BitVec 64) (a : TableArgs) (bufs : List TableBufs) (rows : Nat → Nat) (ts : List Table) : Prop :=
  bufs.length = ts.length ∧ ∀ i (h : i < ts.length), TableAt d (off p (tableBytes * i)) (bufs.getD i default) (a.bufs.getD i default).slice (rows i) ts[i]

/-! ## The heap blocks that the frame holds -/

/-- The blocks: the tables with their own, the weights `eqr`, the point `chi`. -/
structure Ptrs where
  tables : BitVec 64
  bufs : List TableBufs
  eqr : BitVec 64 × Nat
  chi : BitVec 64

/-- The blocks of the tables. -/
def Ptrs.tabs (P : Ptrs) : List (BitVec 64 × Nat) := (P.tables, 6 * tableBytes) :: P.bufs.flatMap TableBufs.blocks

/-- All, for a point of `n` coordinates. -/
def Ptrs.blocks (P : Ptrs) (n : Nat) : List (BitVec 64 × Nat) := P.tabs ++ [(P.eqr.1, 24 * P.eqr.2), (P.chi, 24 * n)].filter fun r ↦ 0 < r.2

/-- The heap blocks of a `Claims`: the point's buffer and the values', each with its capacity. -/
abbrev ClaimBufs := (BitVec 64 × Nat) × (BitVec 64 × Nat)

/-- The blocks of the result: the buffer of the six claims, and the buffers of those built. -/
def claimBlocks (res : BitVec 64) (cb : List ClaimBufs) : List (BitVec 64 × Nat) :=
  (res, 6 * claimsBytes) :: (cb.flatMap fun b ↦ [(b.1.1, 24 * b.1.2), (b.2.1, 24 * b.2.2)]).filter fun r ↦ 0 < r.2

/-! ## The shared parts -/

/-- **What each cut has of the call**: RSP at the frame, RBP at the saved RBP, the saved registers in their slots, the runtime and the pool, the blocks `bl` besides the proof's, and the transcript with the sponge
`sp` and `bytes` more in the proof, its block `pv`. -/
structure Body [Kraken.Labels] (c : TCall) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (bl : List (BitVec 64 × Nat)) (sp : Sponge) (bytes : List UInt8) (pv : VecHdr) (m : MachineData) : Prop where
  rbp : reg m .rbp = rspOf c.m0 - 8#64
  kept : BodyKept c.rt c.S c.σ c.T c.pool c.wp c.tb c.cell c.sc c.a.ps.proofBlock (c.a.written c.m0) (tf c.m0 0) (rbpSlots c.m0) c.m0 σ' lines (bl ++ pv.block 1) m
  ground : sp.ground = none
  ps : ProverStateAt σ' m.dmem (reg c.m0 .r8) sp (c.a.ps.proof ++ bytes) c.a.ps.openings { c.a.ps.heap with proof := pv }

/-- **The words of every cut**: the number of rounds, the transcript's address, the result's. -/
structure Words0 (c : TCall) (m : MachineData) : Prop where
  n : FW c m 632 c.a.n
  ps : FW c m 440 (reg c.m0 .r8).toNat
  out : FW c m 1936 (reg c.m0 .rdi).toNat

/-- **The bus's point**, read up to the last round: its address and its length. -/
structure WordsZ (c : TCall) (m : MachineData) : Prop where
  ptr : FW c m 1712 (reg c.m0 .rdx).toNat
  len : FW c m 672 c.a.zeta.length

/-- **The words from the rounds on**: the `Vec` of the tables, the capacity and the address of the weights, the point's buffer with its capacity; `isize::MAX / 24`, which a test of an allocation's size reads. The weights' buffer is aligned for a `u64`. -/
structure Words1 (c : TCall) (P : Ptrs) (m : MachineData) : Prop where
  tables : FW c m 1344 6 ∧ FW c m 1352 P.tables.toNat ∧ FW c m 1360 6
  eqr : FW c m 1280 P.eqr.2 ∧ FW c m 1288 P.eqr.1.toNat
  chi : FW c m 312 P.chi.toNat ∧ FW c m 1264 c.a.n
  limit : FW c m 1904 384307168202282325
  align : P.eqr.1.toNat % 8 = 0

/-- **The words that every round reads**: `IN_TASK`'s address, `ps + 8`, `n - 1`, the bus's point. -/
structure Words2 [Kraken.Labels] (c : TCall) (m : MachineData) : Prop where
  inTask : FW c m 88 (c.tb + addrOf inTaskDtpoffLabel).toNat
  fs : FW c m 1912 (reg c.m0 .r8 + 8#64).toNat
  last : FW c m 1920 (c.a.n - 1)
  zeta : WordsZ c m

/-- The weights `eqr` in their `Vec` at `1280`. -/
def EqrAt (c : TCall) (P : Ptrs) (eqr : Array E) (m : MachineData) : Prop := FW c m 1296 eqr.size ∧ eqr.size ≤ P.eqr.2 ∧ Statement.Bus.EsAt m.dmem P.eqr.1 eqr.toList

/-- The words of round `r`, which binds `varAt r`: `2 ^ m`, the address and the index of `zeta[m]`, `3 m`, and `m` itself as a shift. -/
structure RoundWords (c : TCall) (r : Nat) (m : MachineData) : Prop where
  lt : r < c.a.n
  half : FW c m 152 (2 ^ varAt c.a r)
  zetaM : FW c m 536 (off (reg c.m0 .rdx) (24 * varAt c.a r)).toNat
  var : FW c m 680 (varAt c.a r) ∧ FW c m 1944 (varAt c.a r)
  round : FW c m 1928 r

/-- The low lanes of the vector register `r` are `x` and `y`. -/
def Mm (m : MachineData) (r : RegMm) (x y : BitVec 64) : Prop := Sym.lane64 (m.zmms.get512 r) 0 = x ∧ Sym.lane64 (m.zmms.get512 r) 1 = y

/-! ## The tables are built -/

/-- **The head of the loop that builds the tables** (directive 84), `i` of them built. RDX is `i`. The three constants are spread over four lanes, for the search of the column of the greatest degree. -/
structure FormCut [Kraken.Labels] (c : TCall) (i : Nat) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (P : Ptrs) (pv : VecHdr) (m : MachineData) : Prop where
  lt : i < 6
  body : Body c σ' lines P.tabs c.a.ps.sponge [] pv m
  rdx : reg m .rdx = BitVec.ofNat 64 i
  words0 : Words0 c m
  zeta : WordsZ c m
  buf : FW c m 1064 6 ∧ FW c m 1072 P.tables.toNat ∧ FW c m 1728 P.tables.toNat
  inputs : FW c m 1760 (reg c.m0 .rsi).toNat
  four : ∀ j < 4, FW c m (896 + 8 * j) 4
  sign : ∀ j < 4, FW c m (1024 + 8 * j) (2 ^ 63)
  eight : ∀ j < 4, FW c m (1440 + 8 * j) 8
  tables : TablesAt m.dmem P.tables c.a P.bufs (fun _ ↦ 0) ((driver0 c.a).tables.take i)

/-- **The six tables are built** (directive 1180). R14 has the transcript's address. -/
structure FormsCut [Kraken.Labels] (c : TCall) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (P : Ptrs) (pv : VecHdr) (m : MachineData) : Prop where
  body : Body c σ' lines P.tabs c.a.ps.sponge [] pv m
  r14 : reg m .r14 = reg c.m0 .r8
  words0 : Words0 c m
  zeta : WordsZ c m
  buf : FW c m 1064 6 ∧ FW c m 1072 P.tables.toNat
  tables : TablesAt m.dmem P.tables c.a P.bufs (fun _ ↦ 0) (driver0 c.a).tables

/-! ## The rounds -/

/-- **What the cuts of the rounds share**: the body with all blocks, the words, the tables `ts` with states of `rows i` rows, the weights, the point. -/
structure Rounds [Kraken.Labels] (c : TCall) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (P : Ptrs) (sp : Sponge) (bytes : List UInt8) (pv : VecHdr) (rows : Nat → Nat) (ts : List Table) (eqr : Array E)
    (chi : List E) (m : MachineData) : Prop where
  body : Body c σ' lines (P.blocks c.a.n) sp bytes pv m
  words0 : Words0 c m
  words1 : Words1 c P m
  words2 : Words2 c m
  tables : TablesAt m.dmem P.tables c.a P.bufs rows ts
  eqr : EqrAt c P eqr m
  chi : Statement.Bus.EsAt m.dmem P.chi chi

/-- **The sums that pass from round to round**: the low limbs of the challenges' product `k` at `1888`, those of the running claim at `192`, and the sum of the waiting tables, its high limb at `1272`. -/
structure Sums (c : TCall) (k claim waiting : E) (m : MachineData) : Prop where
  k : LowAt m.dmem (tf c.m0 1888) k
  claim : LowAt m.dmem (tf c.m0 192) claim
  waiting : SplitAt m.dmem (tf c.m0 1872) (tf c.m0 1272) waiting

/-- The rows of a joined table's state before round `r`: it binds `varAt r`. After the last round the states are as that round left them, of two rows. -/
def rowsAt (a : TableArgs) (r : Nat) : Nat := 2 ^ (varAt a r + 1)

/-- **The head of the loop over the rounds** (directive 1303), `r` rounds done. RDX is `r`, RBX the number of rounds, RCX one. R15 has the high limb of the challenges' product, RAX the claim's. -/
structure RoundCut [Kraken.Labels] (c : TCall) (r : Nat) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (P : Ptrs) (d : Driver) (sp : Sponge) (bytes : List UInt8) (pv : VecHdr) (m : MachineData) : Prop where
  lt : r < c.a.n
  run : transcriptRun (driverAt c.a r) c.a.ps.sponge = some (d, sp, bytes)
  rounds : Rounds c σ' lines P sp bytes pv (fun _ ↦ rowsAt c.a r) d.tables d.eqr d.chi m
  rdx : reg m .rdx = BitVec.ofNat 64 r
  rbx : reg m .rbx = BitVec.ofNat 64 c.a.n
  rcx : reg m .rcx = 1#64
  sums : Sums c d.k d.claim d.waiting m
  r15 : reg m .r15 = (F192.ofE d.k).c2
  rax : reg m .rax = (F192.ofE d.claim).c2

/-- The messages of the first `i` tables in the round after `r` rounds: their weighted sum, these tables after them, and the sum of the waiting tables. -/
def msgsAt (a : TableArgs) (r i : Nat) (d : Driver) : (E × E) × List Table × E := messages d.eqr (varAt a r) (a.zeta.getD (varAt a r) 0) (d.tables.take i) d.waiting

/-- **The head of the loop over the tables' messages** (directive 1331), `i` tables done. R14 is at table `i`, R12 at the tables' end, R11 at `zeta[m]`, RSI is `m`; the claim's high limb is at `256`.

The message so far is in two elements: the endpoint, its low limbs in XMM1, and the quadratic coefficient, its low limbs at `1664`. Their high limbs are in XMM0. -/
structure MsgCut [Kraken.Labels] (c : TCall) (r i : Nat) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (P : Ptrs) (d : Driver) (sp : Sponge) (bytes : List UInt8) (pv : VecHdr) (m : MachineData) : Prop where
  le : i ≤ 6
  run : transcriptRun (driverAt c.a r) c.a.ps.sponge = some (d, sp, bytes)
  rounds : Rounds c σ' lines P sp bytes pv (fun _ ↦ rowsAt c.a r) ((msgsAt c.a r i d).2.1 ++ d.tables.drop i) d.eqr d.chi m
  words : RoundWords c r m
  triple : FW c m 576 (3 * varAt c.a r)
  r11 : reg m .r11 = off (reg c.m0 .rdx) (24 * varAt c.a r)
  rsi : reg m .rsi = BitVec.ofNat 64 (varAt c.a r)
  r14 : reg m .r14 = off P.tables (tableBytes * i)
  r12 : reg m .r12 = off P.tables (tableBytes * 6)
  sums : Sums c d.k d.claim (msgsAt c.a r i d).2.2 m
  r15 : reg m .r15 = (F192.ofE d.k).c2
  claimHi : FW c m 256 (F192.ofE d.claim).c2.toNat
  endpoint : Mm m .mm1 (F192.ofE (msgsAt c.a r i d).1.1).c0 (F192.ofE (msgsAt c.a r i d).1.1).c1
  quadratic : LowAt m.dmem (tf c.m0 1664) (msgsAt c.a r i d).1.2
  highs : Mm m .mm0 (F192.ofE (msgsAt c.a r i d).1.1).c2 (F192.ofE (msgsAt c.a r i d).1.2).c2

/-- **The messages are summed** (directive 2931). The weights are still those of this round. -/
structure MsgsCut [Kraken.Labels] (c : TCall) (r : Nat) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (P : Ptrs) (d : Driver) (sp : Sponge) (bytes : List UInt8) (pv : VecHdr) (m : MachineData) : Prop where
  run : transcriptRun (driverAt c.a r) c.a.ps.sponge = some (d, sp, bytes)
  rounds : Rounds c σ' lines P sp bytes pv (fun _ ↦ rowsAt c.a r) (roundMsg c.a.zeta (varAt c.a r) d).2.1 d.eqr d.chi m
  words : RoundWords c r m
  triple : FW c m 576 (3 * varAt c.a r)
  r11 : reg m .r11 = off (reg c.m0 .rdx) (24 * varAt c.a r)
  sums : Sums c d.k d.claim (roundMsg c.a.zeta (varAt c.a r) d).2.2 m
  r15 : reg m .r15 = (F192.ofE d.k).c2
  claimHi : FW c m 256 (F192.ofE d.claim).c2.toNat
  endpoint : Mm m .mm1 (F192.ofE (roundMsg c.a.zeta (varAt c.a r) d).1.1).c0 (F192.ofE (roundMsg c.a.zeta (varAt c.a r) d).1.1).c1
  quadratic : LowAt m.dmem (tf c.m0 1664) (roundMsg c.a.zeta (varAt c.a r) d).1.2
  highs : Mm m .mm0 (F192.ofE (roundMsg c.a.zeta (varAt c.a r) d).1.1).c2 (F192.ofE (roundMsg c.a.zeta (varAt c.a r) d).1.2).c2

/-- **The round's values that are left for its end**: the four coefficients of its polynomial, the operands of a product by `k`, the sum of the waiting tables, and the challenge `rk` with its limbs spread. -/
structure Drawn (c : TCall) (r : Nat) (d : Driver) (rk : E) (m : MachineData) : Prop where
  h0 : SplitAt m.dmem (tf c.m0 1984) (tf c.m0 2016) ((roundPoly c.a.zeta (varAt c.a r) d).getD 0 0)
  h1 : SplitAt m.dmem (tf c.m0 2400) (tf c.m0 2432) ((roundPoly c.a.zeta (varAt c.a r) d).getD 1 0)
  h2 : SplitAt m.dmem (tf c.m0 2336) (tf c.m0 2368) ((roundPoly c.a.zeta (varAt c.a r) d).getD 2 0)
  h3 : SplitAt m.dmem (tf c.m0 1664) (tf c.m0 2304) ((roundPoly c.a.zeta (varAt c.a r) d).getD 3 0)
  k : KarAt m.dmem (tf c.m0 1888) (tf c.m0 2048) (tf c.m0 2080) d.k
  waiting : SplitAt m.dmem (tf c.m0 1872) (tf c.m0 1272) (roundMsg c.a.zeta (varAt c.a r) d).2.2
  challenge : EAt m.dmem (tf c.m0 448) rk ∧ LowAt m.dmem (tf c.m0 2272) rk
  limbs : FW c m 1824 (F192.ofE rk).c0.toNat ∧ FW c m 1952 (F192.ofE rk).c1.toNat ∧ FW c m 1632 (F192.ofE rk).c2.toNat

/-- **The round's scalars are sent, its challenge `rk` is drawn and stored in the point** (directive 3402). The weights are those of the next round. R15, R12 and RBX have the limbs of `zeta[m]`; R14 has the mask
by which the fold divides a number of vectors. -/
structure DrawnCut [Kraken.Labels] (c : TCall) (r : Nat) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (P : Ptrs) (d : Driver) (rk : E) (sp : Sponge) (bytes : List UInt8) (pv : VecHdr) (m : MachineData) : Prop where
  run : transcriptRun (drawnAt c.a r) c.a.ps.sponge = some ((d, rk), sp, bytes)
  rounds : Rounds c σ' lines P sp bytes pv (fun _ ↦ rowsAt c.a r) (roundMsg c.a.zeta (varAt c.a r) d).2.1 (shrinkEqHigh d.eqr) (d.chi.set (varAt c.a r) rk) m
  words : RoundWords c r m
  drawn : Drawn c r d rk m
  r14 : reg m .r14 = 10293942005418276#64
  r15 : reg m .r15 = (F192.ofE (c.a.zeta.getD (varAt c.a r) 0)).c0
  r12 : reg m .r12 = (F192.ofE (c.a.zeta.getD (varAt c.a r) 0)).c1
  rbx : reg m .rbx = (F192.ofE (c.a.zeta.getD (varAt c.a r) 0)).c2

/-- **The numbers of the loop that binds**, from the half's `2 ^ m` rows: its sixteenth and an eighth of it, a half of it, what it lacks to eight, and the bytes of its scalars. -/
structure BindWords (c : TCall) (r : Nat) (m : MachineData) : Prop where
  blocks : FW c m 2240 (2 ^ varAt c.a r / 16) ∧ FW c m 2208 (2 * (2 ^ varAt c.a r / 16))
  next : FW c m 2176 (2 ^ varAt c.a r / 2)
  lack : FW c m 544 (8 - 2 ^ varAt c.a r)
  bytes : FW c m 896 (24 * 2 ^ varAt c.a r)

/-- The tables in the loop that binds the challenge, the first `i` bound. -/
def boundTo (a : TableArgs) (r i : Nat) (d : Driver) (rk : E) : List Table :=
  ((roundMsg a.zeta (varAt a r) d).2.1.take i).map (bindAll a.zeta (varAt a r) rk (shrinkEqHigh d.eqr)) ++ (roundMsg a.zeta (varAt a r) d).2.1.drop i

/-- **The head of the loop that binds the challenge** (directive 3499), `i` tables done. R15 is at table `i`, R12 at the tables' end. A bound table's state has the rows of the next round. The factor
`1 + zeta[m] + rk` of the active tables' weights is spread at `1376`, `1760` and `1728`. -/
structure BindCut [Kraken.Labels] (c : TCall) (r i : Nat) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (P : Ptrs) (d : Driver) (rk : E) (sp : Sponge) (bytes : List UInt8) (pv : VecHdr) (m : MachineData) :
    Prop where
  lt : i < 6
  run : transcriptRun (drawnAt c.a r) c.a.ps.sponge = some ((d, rk), sp, bytes)
  rounds : Rounds c σ' lines P sp bytes pv (fun t ↦ if t < i then rowsAt c.a (r + 1) else rowsAt c.a r) (boundTo c.a r i d rk) (shrinkEqHigh d.eqr) (d.chi.set (varAt c.a r) rk) m
  words : RoundWords c r m
  drawn : Drawn c r d rk m
  bind : BindWords c r m
  r14 : reg m .r14 = 10293942005418276#64
  r15 : reg m .r15 = off P.tables (tableBytes * i)
  r12 : reg m .r12 = off P.tables (tableBytes * 6)
  factor : KarAt m.dmem (tf c.m0 1376) (tf c.m0 1760) (tf c.m0 1728) (1 + c.a.zeta.getD (varAt c.a r) 0 + rk)

/-- **All tables are bound** (directive 4697). What is left of the round is the claim and the product of the challenges. -/
structure BoundCut [Kraken.Labels] (c : TCall) (r : Nat) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (P : Ptrs) (d : Driver) (rk : E) (sp : Sponge) (bytes : List UInt8) (pv : VecHdr) (m : MachineData) : Prop where
  lt : r < c.a.n
  run : transcriptRun (drawnAt c.a r) c.a.ps.sponge = some ((d, rk), sp, bytes)
  rounds : Rounds c σ' lines P sp bytes pv (fun _ ↦ rowsAt c.a (r + 1)) (nextDriver c.a.zeta (varAt c.a r) d rk).tables (shrinkEqHigh d.eqr) (d.chi.set (varAt c.a r) rk) m
  round : FW c m 1928 r
  drawn : Drawn c r d rk m

/-! ## The claims -/

/-- **What the cuts after the rounds share**: the words, the tables, whose columns the claims read, and the point. `bl`: the blocks of the claims built so far. -/
structure Finals [Kraken.Labels] (c : TCall) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (P : Ptrs) (d : Driver) (bl : List (BitVec 64 × Nat)) (sp : Sponge) (bytes : List UInt8) (pv : VecHdr)
    (m : MachineData) : Prop where
  body : Body c σ' lines (P.blocks c.a.n ++ bl) sp bytes pv m
  words0 : Words0 c m
  words1 : Words1 c P m
  tables : TablesAt m.dmem P.tables c.a P.bufs (fun _ ↦ rowsAt c.a c.a.n) d.tables
  chi : Statement.Bus.EsAt m.dmem P.chi d.chi

/-- **All rounds are done** (directive 5066). RBX is the number of rounds, which may be zero. -/
structure FinalCut [Kraken.Labels] (c : TCall) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (P : Ptrs) (d : Driver) (sp : Sponge) (bytes : List UInt8) (pv : VecHdr) (m : MachineData) : Prop where
  run : transcriptRun (driverAt c.a c.a.n) c.a.ps.sponge = some (d, sp, bytes)
  finals : Finals c σ' lines P d [] sp bytes pv m
  rbx : reg m .rbx = BitVec.ofNat 64 c.a.n

/-- The values of a table's columns at its point. -/
def evalsAt (d : Driver) (i : Nat) : List E := evalsOf d.chi (d.tables.getD i default)

/-- **The claims of the first tables** in the buffer `res`: claim `j` is table `j`'s point and values, in the buffers `cb[j]`. -/
def ClaimsTo (d : DataMem) (res : BitVec 64) (dr : Driver) (cb : List ClaimBufs) : Prop :=
  ∀ j (h : j < cb.length), BufAt d (off res (claimsBytes * j)) cb[j].1 (min (dr.tables.getD j default).tau dr.chi.length) ∧
    Statement.Bus.EsAt d cb[j].1.1 (dr.chi.take (dr.tables.getD j default).tau) ∧
    BufAt d (off res (claimsBytes * j + 24)) cb[j].2 (evalsAt dr j).length ∧ Statement.Bus.EsAt d cb[j].2.1 (evalsAt dr j)

/-- **The words of the loop over the claims**: `IN_TASK`'s address, the result's buffer, the number of tables, the address of the proof's `Vec`. The buffer is aligned for a `usize`. -/
structure WordsC [Kraken.Labels] (c : TCall) (res : BitVec 64) (m : MachineData) : Prop where
  align : res.toNat % 8 = 0
  inTask : FW c m 32 (c.tb + addrOf inTaskDtpoffLabel).toNat
  res : FW c m 224 res.toNat
  six : FW c m 352 6
  proof : FW c m 1120 (reg c.m0 .r8 + 240#64).toNat

/-- **The head of the loop over the claims** (directive 5090), the claims of the first `i` tables built and their values sent. R13 is `i`, R15 at the tables, RBX the number of rounds. -/
structure ClaimCut [Kraken.Labels] (c : TCall) (i : Nat) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (P : Ptrs) (d : Driver) (res : BitVec 64) (cb : List ClaimBufs) (sp : Sponge) (bytes : List UInt8)
    (pv : VecHdr) (m : MachineData) : Prop where
  lt : i < 6
  count : cb.length = i
  run : transcriptRun (sentAt c.a i 0) c.a.ps.sponge = some (d, sp, bytes)
  finals : Finals c σ' lines P d (claimBlocks res cb) sp bytes pv m
  words : WordsC c res m
  r13 : reg m .r13 = BitVec.ofNat 64 i
  r15 : reg m .r15 = P.tables
  rbx : reg m .rbx = BitVec.ofNat 64 c.a.n
  claims : ClaimsTo m.dmem res d cb

/-- **The values of table `i` in the buffer `ev`**, and the words that say so: its address and capacity, the number of values, the table's height. The buffer is aligned for a `usize`. -/
structure EvalsHeld (c : TCall) (i : Nat) (d : Driver) (ev : BitVec 64 × Nat) (m : MachineData) : Prop where
  buf : FW c m 96 ev.1.toNat ∧ FW c m 160 ev.2
  len : FW c m 256 (evalsAt d i).length ∧ (evalsAt d i).length ≤ ev.2
  tau : FW c m 576 (d.tables.getD i default).tau
  vals : Statement.Bus.EsAt m.dmem ev.1 (evalsAt d i)
  align : ev.1.toNat % 8 = 0

/-- The blocks that the frame holds while it makes the claim of a table: those of the claims built, and the values' buffer. -/
def evalBlocks (res : BitVec 64) (cb : List ClaimBufs) (ev : BitVec 64 × Nat) : List (BitVec 64 × Nat) := claimBlocks res cb ++ [(ev.1, 24 * ev.2)]

/-- **The values of table `i`'s columns are computed** (directive 5302), by the pool's claims or by the thread itself, and not yet sent. R14 is at the first, R12 has their bytes' number. -/
structure EvalsCut [Kraken.Labels] (c : TCall) (i : Nat) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (P : Ptrs) (d : Driver) (res : BitVec 64) (cb : List ClaimBufs) (ev : BitVec 64 × Nat) (sp : Sponge)
    (bytes : List UInt8) (pv : VecHdr) (m : MachineData) : Prop where
  lt : i < 6
  count : cb.length = i
  run : transcriptRun (sentAt c.a i 0) c.a.ps.sponge = some (d, sp, bytes)
  finals : Finals c σ' lines P d (evalBlocks res cb ev) sp bytes pv m
  words : WordsC c res m
  evals : EvalsHeld c i d ev m
  tables : FW c m 480 P.tables.toNat
  r13 : reg m .r13 = BitVec.ofNat 64 i
  r14 : reg m .r14 = ev.1
  r12 : reg m .r12 = BitVec.ofNat 64 (24 * (evalsAt d i).length)
  claims : ClaimsTo m.dmem res d cb

/-- **The head of the loop that sends table `i`'s values** (directive 5307), the first `j` sent. R14 is at value `j`, RCX has the transcript's address; the values' end is at `192`. -/
structure SendCut [Kraken.Labels] (c : TCall) (i j : Nat) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (P : Ptrs) (d : Driver) (res : BitVec 64) (cb : List ClaimBufs) (ev : BitVec 64 × Nat) (sp : Sponge)
    (bytes : List UInt8) (pv : VecHdr) (m : MachineData) : Prop where
  lt : i < 6 ∧ j < (evalsAt d i).length
  count : cb.length = i
  run : transcriptRun (sentAt c.a i j) c.a.ps.sponge = some (d, sp, bytes)
  finals : Finals c σ' lines P d (evalBlocks res cb ev) sp bytes pv m
  words : WordsC c res m
  evals : EvalsHeld c i d ev m
  tables : FW c m 480 P.tables.toNat
  stop : FW c m 192 (off ev.1 (24 * (evalsAt d i).length)).toNat
  r13 : reg m .r13 = BitVec.ofNat 64 i
  r14 : reg m .r14 = off ev.1 (24 * j)
  rcx : reg m .rcx = reg c.m0 .r8
  claims : ClaimsTo m.dmem res d cb

/-- **The values of table `i` are sent** (directive 5392). -/
structure SentCut [Kraken.Labels] (c : TCall) (i : Nat) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (P : Ptrs) (d : Driver) (res : BitVec 64) (cb : List ClaimBufs) (ev : BitVec 64 × Nat) (sp : Sponge)
    (bytes : List UInt8) (pv : VecHdr) (m : MachineData) : Prop where
  lt : i < 6
  count : cb.length = i
  run : transcriptRun (sentAt c.a (i + 1) 0) c.a.ps.sponge = some (d, sp, bytes)
  finals : Finals c σ' lines P d (evalBlocks res cb ev) sp bytes pv m
  words : WordsC c res m
  evals : EvalsHeld c i d ev m
  r13 : reg m .r13 = BitVec.ofNat 64 i
  r15 : reg m .r15 = P.tables
  rbx : reg m .rbx = BitVec.ofNat 64 c.a.n
  claims : ClaimsTo m.dmem res d cb

/-- **The six claims are built** (directive 5523). R14 is the result's buffer, RCX the number of claims. What is left is to write the result, to free the point, the weights and the tables, and to return. -/
structure DoneCut [Kraken.Labels] (c : TCall) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (P : Ptrs) (d : Driver) (res : BitVec 64) (cb : List ClaimBufs) (sp : Sponge) (bytes : List UInt8) (pv : VecHdr)
    (m : MachineData) : Prop where
  count : cb.length = 6
  run : transcriptRun (sentAt c.a 6 0) c.a.ps.sponge = some (d, sp, bytes)
  finals : Finals c σ' lines P d (claimBlocks res cb) sp bytes pv m
  r14 : reg m .r14 = res
  rcx : reg m .rcx = 6#64
  align : res.toNat % 8 = 0
  claims : ClaimsTo m.dmem res d cb

end

end ProverAsm.Bus.X64.Table.Prove
