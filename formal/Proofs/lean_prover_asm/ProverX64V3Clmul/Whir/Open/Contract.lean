module

public import Bridge.ProverAsm.Statement.Commit.X64
public import Bridge.ProverAsm.Statement.Whir.Layout
public import ProverAsm.Contract.Commit.Merkle
public import ProverAsm.Model.Merkle.Open.Cut
public import ProverAsm.Model.Whir.Recursive.Commit
public import ProverX64V3Clmul.Runtime.AllocAbort
public import ProverAsm.Runtime.X64.OnceState
public import Bridge.ProverX64V3Clmul.Code.Commit.CutTreeGroups
public import Bridge.ProverX64V3Clmul.Code.Commit.CutTreeGroupPositions
public import Bridge.ProverX64V3Clmul.Code.Transcript.ProverStateAddMerkleOpening
public import Bridge.ProverX64V3Clmul.Code.Whir.LigeroWitnessOpen

/-!
# The openings of WHIR's commitments: the contracts (x86-64)

What `recursive_prover_with_prepared_basis` calls to open a commitment at its queries:

- `CutTree::groups` and `CutTree::group_positions` (`PositionsPre`, `ListPost`): the leaf groups of the queries, and their leaves, ascending, in a new `Vec<usize>`;
- `LigeroWitness::open` (`OpenPre`, `OpenPost`): the opened rows in the order of the queries, and the canonical opening of the tree at them;
- `ProverState::add_merkle_opening` (`AddPre`, `AddPost`): the opening moved to the end of the transcript's openings.

Each run returns, or the process ends at a failed allocation (`SpecOrAbort`): no panic of the code is an end. `open` dispatches once, inside `AdditiveNttF64::rows`, so the C library's own end is one of its ends.
-/

namespace ProverX64V3Clmul.Whir.Open

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir
open ProverAsm.Statement (TablesAt tableRegions RodataSafe vtableRegions dispatchVtables tlsIndexRegions TlsIndexAt)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Prover LeanVM.Protocol.KeccakHash
open ProverAsm.Statement.TranscriptTier (LiveSwap)
open ProverX64V3Clmul.Runtime (SpecOrAbort)

@[expose] public section

/-! ## The groups of the queries, and their leaves -/

/-- **The entry of `groups` and of `group_positions`**, with `S` bytes of stack: the result's 24 bytes at RDI; `cut` in RSI; the positions `qs`, at least one, at RDX and RCX. Conditions not shown together: no example state meets the whole entry. -/
def PositionsPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (cut : Nat) (qs : List Nat) (m : MachineData) : Prop :=
  RtPre rt S σ m ∧ CallRule m ∧ cut < 64 ∧ (reg m .rsi).toNat = cut ∧ (reg m .rcx).toNat = qs.length ∧ qs ≠ [] ∧
    UsizesAt m.dmem (reg m .rdx) qs ∧ Mapped m.dmem (reg m .rdi) 24 ∧ Regions σ m S [(reg m .rdi, 24), (reg m .rdx, 8 * qs.length)]

/-- **The return with a new `Vec<usize>`** at RDI that holds `ns`: its buffer is a fresh live block, and no other block came or went; memory changed in the result and in what the
runtime may change; the direction flag is clear. -/
def ListPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (ns : List Nat) (m m' : MachineData) : Prop :=
  ∃ σ' ptr cap, RtPost rt S σ σ' (InRange (reg m .rdi) 24) m m' ∧ NoGift σ σ' m ∧ LiveSwap σ σ' [] [(ptr, 8 * cap)] ∧ Fresh S σ σ' m m' ptr (8 * cap) ∧
    VecUsizesAt m'.dmem (reg m .rdi) ptr ns ∧ UsizeAt m'.dmem (reg m .rdi) cap ∧ m'.df = false

/-- **`CutTree::groups`**: the distinct groups of `2 ^ cut` leaves that the positions fall in, ascending. -/
def GroupsSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ (t : ProverAsm.Model.Merkle.CutTree) qs, SpecOrAbort (Kraken.label! Commit.CutTreeGroups.entryLabel) (PositionsPre rt S σ t.cut qs)
    (ListPost rt S σ (t.groups qs))

/-- **`CutTree::group_positions`**: every leaf of the groups that the positions fall in, ascending. `small`: no end of a group wraps; `few`: the leaves are so few that the list grows with no
overflow of its layout, which would be a panic. Both hold by the count of the queries and the size of the tree. -/
def GroupPositionsSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ (t : ProverAsm.Model.Merkle.CutTree) qs, (∀ q ∈ qs, q < 2 ^ 63) → qs.length * 2 ^ t.cut < 2 ^ 51 →
    SpecOrAbort (Kraken.label! Commit.CutTreeGroupPositions.entryLabel) (PositionsPre rt S σ t.cut qs) (ListPost rt S σ (t.groupPositions qs))

/-! ## `ProverState::add_merkle_opening` -/

/-- **The entry of `add_merkle_opening`**: the `ProverState` at RDI, with the buffers `b`, and at RSI the `Vec<u8>` of `bytes` in the buffer of `cap` bytes at `ptr`, which the call takes. The
`ProverState` and the opening's `Vec` are off the stack, none of the runtime's and apart; the buffers of a positive capacity are live blocks, off the stack and apart from these two, and the
openings' buffer is none of the others. The openings are so few that the vector grows with no overflow. Conditions not shown together: no example state meets the whole entry. -/
def AddPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (sponge : Sponge) (proof : List UInt8) (openings : List (List UInt8)) (b : PsBufs)
    (ptr : BitVec 64) (cap : Nat) (bytes : List UInt8) (m : MachineData) : Prop :=
  RtPre rt S σ m ∧ CallRule m ∧ ProverStateAt m.dmem (reg m .rdi) sponge proof openings b ∧ VecBytesAt m.dmem (reg m .rsi) ptr cap bytes ∧
    Regions σ m S [(reg m .rdi, proverStateBytes), (reg m .rsi, 24)] ∧ (∀ x ∈ (ptr, cap) :: b.proof :: (b.openings.1, 24 * b.openings.2) :: b.each, 0 < x.2 →
      x ∈ σ.live ∧ OffStack m S x.1 x.2 ∧ Apart x.1 x.2 (reg m .rdi) proverStateBytes ∧ Apart x.1 x.2 (reg m .rsi) 24) ∧
    (b.proof :: (ptr, cap) :: b.each).Forall (fun x ↦ 0 < x.2 → x ≠ (b.openings.1, 24 * b.openings.2)) ∧ openings.length < 2 ^ 51

/-- **The return of `add_merkle_opening`**: the same transcript with `bytes` after the other openings, the opening's buffer among the `ProverState`'s; its openings' vector is in the buffer `v`,
the old one or a new one in its place. Nothing but the vector's 24 bytes and its buffer changed. -/
def AddPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (sponge : Sponge) (proof : List UInt8) (openings : List (List UInt8)) (b : PsBufs)
    (ptr : BitVec 64) (cap : Nat) (bytes : List UInt8) (m m' : MachineData) : Prop :=
  let old := (b.openings.1, 24 * b.openings.2)
  ∃ (σ' : RtState) (v : BitVec 64 × Nat), RtPostRel rt S σ σ' (fun p ↦ InRange (off (reg m .rdi) 264) 24 p ∨ InRange old.1 old.2 p) (InRange old.1 old.2) m m' ∧
    (∀ p, InRange (off (reg m .rdi) 264) 24 p → ¬ σ'.own p) ∧
    ProverStateAt m'.dmem (reg m .rdi) sponge proof (openings ++ [bytes]) ⟨b.proof, v, b.each ++ [(ptr, cap)]⟩ ∧ (v.1, 24 * v.2) ∈ σ'.live ∧
    LiveSwap σ σ' [old] [(v.1, 24 * v.2)] ∧ (v = b.openings ∨ Handed S σ σ' (InRange old.1 old.2) m m' v.1 (24 * v.2)) ∧ m'.df = false

/-- **`ProverState::add_merkle_opening`.** -/
def AddOpeningSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ sponge proof openings b ptr cap bytes, SpecOrAbort (Kraken.label! Transcript.ProverStateAddMerkleOpening.entryLabel)
    (AddPre rt S σ sponge proof openings b ptr cap bytes) (AddPost rt S σ sponge proof openings b ptr cap bytes)

/-! ## `LigeroWitness::open` -/

/-- Lanes of a later commitment, `2 ^ 4` as its level folds four variables, and the words of a row. -/
abbrev lanes : Nat := 16
abbrev rowWords : Nat := 48

/-- Bytes of a `LigeroWitness`: the codeword at `0`, the NTT's table at `72`, the tree at `120`, the rows' number at `160`, the lanes' at `168`. -/
abbrev witnessBytes : Nat := 176

/-- **What a call of `open` opens**: the witness at `w` with the buffers `b`, a codeword of `2 ^ N` rows from layer `start`, of the lanes' messages `lane`; `word` is the leaf of each row; the
queries `qs` at `q`. -/
structure OpenArgs where
  w : BitVec 64
  b : DataBufs
  N : Nat
  start : Nat
  lane : Nat → Array K
  word : Word
  q : BitVec 64
  qs : List Nat

/-- The read-only tables: those of `run_layers`, which the dispatch of `rows` reads, those of `hash_many_from_state_uninit`, and the zero sponge state. -/
def openTables : List (Label × List UInt8) := runLayersTables ++ ProverAsm.Contract.Commit.Merkle.absorbTables

/-- The caller's regions: the result, the witness, the queries, the empty message that `rows` takes, the codeword's buffer, the NTT's and the tree's. -/
def OpenArgs.regions (a : OpenArgs) (m : MachineData) : List (BitVec 64 × Nat) :=
  [(reg m .rdi, 48), (a.w, witnessBytes), (a.q, 8 * a.qs.length), (8#64, 0)] ++ (CodewordBuf m.dmem a.w).toList ++
    [(a.b.ev, 8 * (nttEvals a.N).length), (a.b.tb, tableBytes * a.N), (a.b.nodes, 32 * (cutNodes a.N (cutOf a.N) a.word).length)]

/-- The read-only data that the dispatch of `rows` reads besides its tables: the two `tls_index`es and the vtables. -/
def openRo [Kraken.Labels] : List (BitVec 64 × Nat) :=
  tlsIndexRegions [addrOf inTaskTlsIndexLabel, addrOf scratchTlsIndexLabel] ++ vtableRegions (dispatchVtables rowsVtables)

/-- **The commitment that `open` reads**: the codeword, whole or before its deep layers (a `LigeroWitness` keeps one of the two), the table of `standard(N)`, the cut tree of the rows, and the
lanes' number. `sub`: a codeword kept before its deep layers is a whole number of sub-blocks. -/
structure WitnessAt (a : OpenArgs) (d : DataMem) : Prop where
  codeword : CodewordAt d a.w a.N a.start rowWords a.lane []
  tag : UsizeAt d a.w 0 ∨ UsizeAt d a.w 1
  sub : UsizeAt d a.w 1 → ∀ deep, UsizeAt d (off a.w 32) deep → rowWords * 2 ^ (a.N - deep) ≤ 2 ^ 55 ∧ ∃ e, a.N - deep ≤ e ∧ wordOf d (off a.w 64) 8 = rowWords * 2 ^ e
  ntt : NttAt d (off a.w 72) a.b.ev a.b.tb a.N
  tree : CutTreeAt d (off a.w 120) a.b.nodes a.N (cutOf a.N) a.word
  lanes : UsizeAt d (off a.w 168) lanes
  mapped : Mapped d a.w witnessBytes

/-- **The entry of `LigeroWitness::open`**, with `S` bytes of stack.

- the calling rule, the runtime at `σ`, the pool of `T` threads set up with the workers' scratches `sc`;
- the result's 48 bytes at RDI, the witness at RSI, the queries, at least one and each a row, at RDX and RCX, ending below the last address (`high`);
- the commitment (`WitnessAt`), its leaves the codeword's rows;
- the sizes: a domain of `2` rows or more whose codeword has fewer than `2 ^ 60` words, and so few queries that neither a list nor the bytes of the opening overflow their layout;
- the constants: the tables with their bytes, the vtables and the `tls_index`es of the dispatch, `SCRATCH`'s linked offset;
- what is apart: the regions from each other, the stack, the runtime and its GOT slots, the scratches, the pool and what its threads read; the dispatcher's `IN_TASK` and the read-only data of
  the dispatch from all that the call may write. Conditions not shown together: no example state meets the whole entry. -/
structure OpenPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches) (a : OpenArgs) (m : MachineData) : Prop where
  rt : RtPre rt S σ m
  rule : CallRule m
  ready : PoolReady σ T pool wp cell sc m.dmem
  rsi : reg m .rsi = a.w
  rdx : reg m .rdx = a.q
  rcx : (reg m .rcx).toNat = a.qs.length
  some : a.qs ≠ []
  queries : UsizesAt m.dmem a.q a.qs
  high : a.q.toNat + 8 * a.qs.length < 2 ^ 64
  rows : ∀ q ∈ a.qs, q < 2 ^ a.N
  witness : WitnessAt a m.dmem
  leaf : ∀ q < 2 ^ a.N, a.word q = (List.range rowWords).map fun l ↦ codewordAt a.N a.start a.lane q l
  result : Mapped m.dmem (reg m .rdi) 48
  dim : 0 < a.N
  fits : rowWords * 2 ^ a.N < 2 ^ 60
  few : a.qs.length * 2 ^ cutOf a.N < 2 ^ 38
  tables : TablesAt m S openTables
  vtables : VtablesAt m.dmem rowsVtables
  rodata : RodataSafe σ pool wp T m.dmem (tableRegions openTables ++ [(ProverAsm.Statement.TranscriptTier.panicCountAddr, 8)])
  apart : RegionsRo σ m S (a.regions m) (tableRegions openTables)
  scratches : ScratchPre T sc (a.regions m ++ tableRegions openTables)
  panic : PanicFree S (a.regions m ++ tableRegions openTables ++ sc.regions T) m
  shared : SharedApart σ S pool wp T cell sc (a.regions m ++ tableRegions openTables) m (tableRegions openTables)
  dispatch : InlineDispatchPre S σ T pool wp sc rowsVtables m
  bytes : ∀ q, q = sc.tbs 0 + addrOf inTaskDtpoffLabel ∨ InRegions openRo q → (m.dmem.get? q).isSome ∧ ¬ σ.own q ∧ GotApart q 1 ∧ ¬ scratchRet m S q ∧
    ¬ InRegions (sc.regions T) q ∧ ¬ InRange (reg m .rdi) 48 q ∧
    ¬ (DispatchReads pool wp T (sc.tbs 0 + addrOf workerIdDtpoffLabel) m.dmem q ∨ WorkerMem σ wp T sc.tbs m.dmem q)
  inTask : ¬ InRegions (a.regions m ++ tableRegions openTables ++ openRo) (sc.tbs 0 + addrOf inTaskDtpoffLabel)
  inTaskRo : 2 ≤ T → ¬ ThreadRo (sc.tbs 0 + addrOf inTaskDtpoffLabel)
  index : TlsIndexAt m.dmem (addrOf inTaskTlsIndexLabel) ∧ TlsIndexAt m.dmem (addrOf scratchTlsIndexLabel)
  dtpoff : ScratchDtpoff sc.off

/-- **The return of `LigeroWitness::open`**: at RDI the rows, a `Vec<F192>` of the opened leaves as extension elements, in the order of the queries and with the repeated ones; at RDI `+ 24` the
opening, a `Vec<u8>`: the specification's canonical opening of the tree at the queries. Both buffers are fresh live blocks, two different ones, and none is a worker's scratch line after the call. The runtime, the pool and the scratches are after one call that
dispatches, and no block of the caller is gone; memory changed in the result and in what such a call may write. -/
def OpenPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches) (a : OpenArgs) (m m' : MachineData) : Prop :=
  ∃ σ' lines' rows capR opening capO, DispatchRt rt σ σ' pool wp cell T sc [] lines' m m' ∧ SavedOff (RtMem σ T sc.lines m.dmem) m m' ∧ m'.df = false ∧
    SameOutside m.dmem m'.dmem (fun p ↦ DispatchMem S σ pool wp T sc m p ∨ InRange (reg m .rdi) 48 p) ∧
    VecEAt m'.dmem (reg m .rdi) rows (a.qs.flatMap fun q ↦ LeanVM.Protocol.Verifier.extRow (a.word q)) ∧ UsizeAt m'.dmem (reg m .rdi) capR ∧ FreshD S σ σ' T sc.lines m m' rows (24 * capR) ∧
    VecBytesAt m'.dmem (off (reg m .rdi) 24) opening capO ((Id.run (buildTreeM (m := Id) keccakF1600 a.N a.word)).openingBytes rowWords a.qs) ∧
    FreshD S σ σ' T sc.lines m m' opening capO ∧ (rows, 24 * capR) ≠ (opening, capO) ∧ ∀ i < T, (rows, 24 * capR) ≠ lineBlock (lines' i) ∧ (opening, capO) ≠ lineBlock (lines' i)

/-- **`LigeroWitness::open`** returns, or the process ends for want of memory (`MemoryAbort`: a claim of `rows` can register a destructor), on a pool of `T` threads, the dispatcher's `WORKER_ID` at `cell`, its thread-local storage at `tb`, `SCRATCH` at its offset `o`. -/
def LigeroOpenSpec [Host] (rt : Runtime) (S : Nat) (cell tb : BitVec 64) (o : Nat) : Prop :=
  ∀ σ T pool wp (sc : Scratches) a, sc.tbs 0 = tb → sc.off = o →
    ProverAsm.Runtime.SpecOr ProverX64V3Clmul.Runtime.MemoryAbort (Kraken.label! Whir.LigeroWitnessOpen.entryLabel) (OpenPre rt S σ T pool wp cell sc a) (OpenPost rt S σ T pool wp cell sc a)

end

end ProverX64V3Clmul.Whir.Open
