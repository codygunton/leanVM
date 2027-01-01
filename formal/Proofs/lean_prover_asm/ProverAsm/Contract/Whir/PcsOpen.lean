module

public import ProverAsm.Contract.Whir.X64
public import Bridge.ProverAsm.Statement.Bus.Layout

/-!
# `lean_vm_core::pcs::open`'s contract

`pcs::open(ps, c, q, points, ring) -> Result<(), GrindFailed>` (`crates/prover/lean_vm_core/src/pcs.rs`;
RDI the `ProverState`, RSI the `Committed` (240 bytes, moved: the caller's copy), RDX the stack's
`Vec<F64>` (moved), RCX and R8 the claims' slice `&[StackClaim]`, R9 the `RingSwitchOpen`; AL `0` for
`Ok`, `1` for `Err`). The call checks that the stack is whole lanes of `2^(μ-6)` words and at most
`2^μ` words, derives the `WhirConfig` of `(μ, ρ)` (`verifier::derive_config`, inlined: the ladder
and the query counts from the read-only `WHIR_QUERIES`), clones the claims with the out-of-domain
claim last (`[points, &[c.ood]].concat()`), drops `c.ood`, calls `open_batch_mixed_whir_stacked`
(`OpenSpecOff`, which `ProverAsm.Statement.Whir.X64.OpenSpec` gives), then frees the clones and the configuration.

The contract allows a stop (`SpecOrStop`), as the opening's does. By reading, `PcsOpenPre` leaves only an allocation
failure and the opening's own stops: the two assertions hold by `1 ≤ nLanes ≤ 64` with `q.len = nLanes · 2^(μ-6)`, and
`derive_config` does not fail on an admissible `(μ, ρ)` (`PcsOpen.ladder_eq`).

The return is `OpenPostOff`'s on the claims `rest ++ [.ood z v]`, with the buffer of the `Committed`'s point freed too.
-/

@[expose] public section

namespace ProverAsm.Contract.Whir

open NativeRustcX64 LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Prover ProverAsm.Runtime ProverAsm.Statement.Commit
open ProverAsm.Statement ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64

/-! ## Labels and read-only data -/

/-- `lean_vm_core::pcs::open`. -/
def pcsOpenLabel : Label := "_RNvNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3pcs4open"

/-- `WHIR_QUERIES`: 4 rows (rate exponent `1..4`) of 15 `&[usize]` (`μ = 16..30`), each its
pointer then its length (`.data.rel.ro`, relocated). -/
def queriesTableLabel : Label := ".Lanon.94652743c5a109e45c8ff487e7f2c5e1.187"

/-- The 35 distinct query-count arrays `WHIR_QUERIES` points to, with their counts (the pinned
assembly's constants `.152` to `.186` of the group `94652743…`; some are in `.rodata.cst32`). -/
def queriesSlices : List (Label × List Nat) := [
  (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.152", [223, 56, 30]),
  (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.153", [223, 56, 31]),
  (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.154", [223, 56, 32]),
  (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.155", [223, 56, 32, 22]),
  (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.156", [224, 56, 32, 23]),
  (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.157", [224, 56, 32, 23, 17]),
  (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.158", [224, 56, 32, 23, 18]),
  (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.159", [225, 56, 32, 23, 18]),
  (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.160", [225, 56, 32, 23, 18, 14]),
  (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.161", [226, 56, 32, 23, 18, 14]),
  (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.162", [112, 45, 27]),
  (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.163", [112, 45, 28]),
  (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.164", [112, 45, 28, 20]),
  (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.165", [112, 45, 28, 21]),
  (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.166", [112, 45, 28, 21, 16]),
  (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.167", [112, 45, 28, 21, 16, 13]),
  (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.168", [113, 45, 28, 21, 16, 14]),
  (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.169", [113, 45, 28, 21, 17, 14]),
  (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.170", [75, 37, 24]),
  (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.171", [75, 37, 25]),
  (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.172", [75, 38, 25]),
  (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.173", [75, 38, 25, 18]),
  (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.174", [75, 38, 25, 19]),
  (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.175", [75, 38, 25, 19, 15]),
  (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.176", [75, 38, 25, 19, 15, 13]),
  (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.177", [75, 38, 25, 19, 16, 13]),
  (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.178", [56, 32, 22]),
  (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.179", [56, 32, 23]),
  (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.180", [56, 32, 23, 17]),
  (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.181", [56, 32, 23, 18]),
  (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.182", [56, 32, 23, 18, 14]),
  (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.183", [56, 32, 23, 18, 15]),
  (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.184", [56, 32, 23, 18, 15, 12]),
  (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.185", [57, 32, 23, 18, 15, 12]),
  (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.186", [57, 33, 23, 18, 15, 12])]

/-- `WHIR_QUERIES`'s 60 entries in row order: each the index of its array in `queriesSlices`. -/
def queriesSlots : List Nat :=
  [0, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 7, 8, 8, 9, 10, 11, 11, 11, 12, 12, 13, 13, 14, 14, 14, 14, 15, 16, 17,
    18, 19, 20, 20, 21, 22, 22, 22, 23, 23, 23, 23, 24, 24, 25, 26, 26, 27, 27, 28, 28, 29, 29, 30, 30, 30,
    31, 32, 33, 34]

/-- Entry `k`'s array: its label and its counts. -/
def querySlot (k : Nat) : Label × List Nat := queriesSlices.getD (queriesSlots.getD k 0) ("", [])

/-- The arrays' bytes, as the tables `TablesAt` holds. -/
def pcsOpenTables : List (Label × List UInt8) := queriesSlices.map fun s ↦ (s.1, Bus.wordsLE s.2)

/-- `WHIR_QUERIES`' region: 60 entries of 16 bytes. -/
def queriesRegion [Kraken.Labels] : BitVec 64 × Nat := (addrOf queriesTableLabel, 16 * queriesSlots.length)

/-- The entry of `WHIR_QUERIES` the code reads at `(μ, ρ)`. -/
def PcsOpen.slotIdx (μ ρ : Nat) : Nat := 15 * (ρ - 1) + (μ - 16)

/-- **`WHIR_QUERIES` at its label**: entry `k` the address of its array and the array's length.
The pointers are the host's relocations, so this is a fact about the image, as `VtablesAt`. -/
def QueriesAt [Kraken.Labels] (d : DataMem) : Prop :=
  ∀ k < queriesSlots.length,
    WordAt d (off (addrOf queriesTableLabel) (16 * k)) 8 (addrOf (querySlot k).1).toNat ∧
      WordAt d (off (addrOf queriesTableLabel) (16 * k + 8)) 8 (querySlot k).2.length

/-! ## The `Committed` -/

/-- Bytes of a `Committed`: its `ProverData` (168), the out-of-domain `StackClaim` (56), `mu`,
`log_inv_rate`. -/
abbrev committedBytes : Nat := 240

/-- **The `Committed` at `c`** of the stack `stack` of `2^μ` cells at the rate `2^-ρ`: its
`ProverData` (buffers `b`), the out-of-domain claim on the whole stack at the point `z` with the
value `v` (the point in the buffer at `zBuf`), `μ` and `ρ`. All its bytes are data memory, the codeword's unused ones
too. -/
def CommittedAt (d : DataMem) (c : BitVec 64) (b : DataBufs) (μ ρ : Nat) (stack : List K)
    (zBuf : BitVec 64) (z : List E) (v : E) : Prop :=
  Mapped d c committedBytes ∧ ProverDataAt d c b μ ρ stack ∧ StackClaimAt d (off c proverDataBytes) zBuf ⟨0, z, v⟩ ∧
    UsizeAt d (off c 224) μ ∧ UsizeAt d (off c 232) ρ

/-! ## The opening's contract -/

/-- **`OpenPost` where the opening may unmap what it frees**: it takes the stack's and the `ProverData`'s blocks and
frees them, and `free` may unmap a block and the runtime's own pages (`FreePost`). `OpenPost` asks that every byte of
data memory stays data memory. -/
def OpenPostOff [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp cell tb : BitVec 64)
    (sc : Scratches) (a : OpenArgs) (m m' : MachineData) : Prop :=
  ∃ σ' sponge' proof' openings' bufs',
    (∃ lines', DispatchRt rt σ σ' pool wp cell T sc (a.owned ++ a.psBufs.blocks) lines' m m') ∧
    SavedOff (fun p ↦ RtMem σ T sc.lines m.dmem p ∨ InRegions (a.owned ++ a.psBufs.blocks) p) m m' ∧
    m'.df = false ∧ WordAt m'.dmem (tb + addrOf inTaskDtpoffLabel) 1 0 ∧
    (∀ b ∈ bufs'.blocks, b ∈ σ'.live) ∧
    SameOutside m.dmem m'.dmem (fun p ↦ DispatchMem S σ pool wp T sc m p ∨
      InRange (tb + addrOf inTaskDtpoffLabel) 1 p ∨ InRegions ((a.ps, proverStateBytes)
          :: a.owned ++ a.psBufs.blocks) p) ∧
    ProverStateAt m'.dmem a.ps sponge' proof' openings' bufs' ∧
    (Accepts a.program (some a.script) a.sponge a.trees →
      match runBytes a.program a.script a.sponge a.trees with
      | some r => (reg m' .rax).toNat % 256 = 0 ∧
          intoProofBytes proof' openings' = a.proof ++ r ++ a.openings.reverse.flatten
      | none => (reg m' .rax).toNat % 256 = 1)

/-- **The opening's contract with `OpenPostOff`**, which `OpenSpec` gives (`OpenSpecOff.of_openSpec`). -/
def OpenSpecOff [Host] (rt : Runtime) (S : Nat) (cell tb : BitVec 64) (off : Nat) : Prop :=
  ∀ σ T pool wp (sc : Scratches) a, sc.tbs 0 = tb → sc.off = off → SpecOrStop (Kraken.label! openLabel)
    (OpenPre rt S σ T pool wp tb cell sc a)
    (OpenPostOff rt S σ T pool wp cell tb sc a)

section
attribute [local irreducible] runBytes

theorem OpenPostOff.of_openPost [Kraken.Labels] {rt : Runtime} {S : Nat} {σ : RtState} {T : Nat}
    {pool wp cell tb : BitVec 64} {sc : Scratches} {a : OpenArgs} {m m' : MachineData}
    (h : OpenPost rt S σ T pool wp cell tb sc a m m') : OpenPostOff rt S σ T pool wp cell tb sc a m m' := by
  unfold OpenPost at h
  unfold OpenPostOff
  obtain ⟨σ', sp, pf, op, bf, hd, hs, h1, h2, h3, h4, h5, hr⟩ := h
  refine ⟨σ', sp, pf, op, bf, hd, ⟨hs.1, fun p _ hp => hs.2 p hp⟩, h1, h2, h3, h4, h5, fun hacc => ?_⟩
  replace hr := hr hacc
  revert hr
  generalize runBytes a.program a.script a.sponge a.trees = r
  cases r <;> exact fun h => h

end

theorem OpenSpecOff.of_openSpec [Host] {rt : Runtime} {S : Nat} {cell tb : BitVec 64} {off : Nat}
    (h : OpenSpec rt S cell tb off) : OpenSpecOff rt S cell tb off := fun σ T pool wp sc a htb hoff m hm =>
  (h σ T pool wp sc a htb hoff m hm).mono fun _ h' => h'.imp_left fun h' => ⟨h'.1, h'.2.1, .of_openPost h'.2.2⟩

/-! ## `pcs::open` -/

/-- `pcs::open`'s arguments: the `ProverState` at `ps`, a state of `sponge` holding `proof` and
`openings` in `psBufs`; the `Committed` at `committed` of the stack at the rate `2^-ρ`, its
`ProverData`'s buffers `dataBufs`, its out-of-domain claim `(z, v)` with the point at `zBuf`; the
stack's `Vec<F64>` at `stackVec` holding `stack` in the buffer at `stackBuf`; the claims `rest`
(their `StackClaim`s from `claims`, their points at `claimPtrs`); the `RingSwitchOpen` at `ring` of
the Keccak reduction's `point` and its 64 `slices` on the layout `layout`; `owned`, the heap blocks
the stack and the `ProverData` hold, which the call takes. -/
structure PcsOpenArgs where
  ps : BitVec 64
  sponge : Sponge
  proof : List UInt8
  openings : List (List UInt8)
  psBufs : PsBufs
  committed : BitVec 64
  dataBufs : DataBufs
  μ : Nat
  ρ : Nat
  zBuf : BitVec 64
  z : List E
  v : E
  stackVec : BitVec 64
  stackBuf : BitVec 64
  stack : List K
  claims : BitVec 64
  claimPtrs : List (BitVec 64)
  rest : List ClaimDesc
  ring : BitVec 64
  ringBufs : RingBufs
  layout : Verifier.Layout
  point : List E
  slices : List E
  owned : List (BitVec 64 × Nat)

/-- The claims the opening receives: `points`, then the out-of-domain claim. -/
def PcsOpenArgs.all (a : PcsOpenArgs) : List ClaimDesc := a.rest ++ [.ood a.z a.v]

/-- The stack's lanes. -/
def PcsOpenArgs.nLanes (a : PcsOpenArgs) : Nat := a.stack.length / 2 ^ (a.μ - 6)

/-- The verifier's program the call's run is beside. -/
def PcsOpenArgs.program (a : PcsOpenArgs) : VerifierProgram Unit :=
  openingProgram a.μ a.ρ a.layout a.point a.slices a.all

/-- The specification's honest prover of the call. -/
def PcsOpenArgs.script (a : PcsOpenArgs) : Script Unit :=
  openingScript a.μ a.ρ a.stack.toArray a.layout a.point a.slices a.all

/-- The trees committed before the call: the stack's. -/
def PcsOpenArgs.trees (a : PcsOpenArgs) : List (Tree × Nat) := [(stackTree a.μ a.ρ a.stack, a.nLanes)]

/-- The heap block of the out-of-domain claim's point, its capacity read at `d`. -/
def PcsOpenArgs.oodBlock (a : PcsOpenArgs) (d : DataMem) : BitVec 64 × Nat :=
  (a.zBuf, 24 * wordOf d (off a.committed proverDataBytes) 8)

/-- The heap blocks the stack and the `ProverData` hold at `d` (`OpenArgs.taken`, which reads only these fields). -/
def PcsOpenArgs.taken (a : PcsOpenArgs) (d : DataMem) : List (BitVec 64 × Nat) :=
  OpenArgs.taken ⟨a.ps, a.sponge, a.proof, a.openings, a.psBufs, a.μ, a.ρ, [], a.stackVec, a.stackBuf, a.stack,
    a.committed, a.dataBufs, 0, ⟨0, 0, 0⟩, 0, [], [], a.ring, a.ringBufs, a.layout, a.point, a.slices, a.owned⟩ d

/-- The regions the call reads or writes besides the heap blocks it takes: the `ProverState`, the
`Committed`, the stack's `Vec`, the claims and their points, the `RingSwitchOpen`, its claim, the
claim's point and slices. -/
def PcsOpenArgs.regions (a : PcsOpenArgs) : List (BitVec 64 × Nat) :=
  [(a.ps, proverStateBytes), (a.committed, committedBytes), (a.stackVec, 24),
    (a.claims, stackClaimBytes * a.rest.length), (a.ring, ringOpenBytes),
    (a.ringBufs.claims, ringClaimBytes), (a.ringBufs.point, 24 * a.point.length),
    (a.ringBufs.slices, 24 * a.slices.length)] ++
    (List.zip a.claimPtrs a.rest).map fun pc ↦ (pc.1, 24 * (pointOf a.μ pc.2).lowPoint.length)

/-- The query counts' array that the call puts into the `WhirConfig`: the opening's third configuration buffer. -/
def PcsOpenArgs.queryArray [Kraken.Labels] (a : PcsOpenArgs) : BitVec 64 × Nat :=
  let q := querySlot (PcsOpen.slotIdx a.μ a.ρ)
  (addrOf q.1, 8 * q.2.length)

/-- **What the opening asks of the counts' array**, which is a region of its arguments (`OpenPre`) and read-only data
here. It is aligned as the pinned assembly's `.p2align 3`. It is apart from the runtime's GOT slots, from the tables
that the opening reads, and from what a dispatch and the pool's threads use. -/
def QueryArrayPre [Kraken.Labels] (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches)
    (a : PcsOpenArgs) (d : DataMem) : Prop :=
  let q := a.queryArray
  q.1.toNat % 8 = 0 ∧ GotApart q.1 q.2 ∧ ApartTables q.1 q.2 (openTables ++ calleeTables) ∧
    ∀ p, InRange q.1 q.2 p → ¬ TranscriptTier.GrindShared pool wp T tb cell d p ∧ ¬ WorkerMem σ wp T sc.tbs d p ∧
      (2 ≤ T → ¬ ThreadRo p)

/-- **The read-only data that the opening asks for besides its tables**: the jobs' vtables, `grind`'s, and the
`tls_index` of `IN_TASK`. The call writes its frame and allocates before the opening, so they must be off the stack and
none of the runtime's. -/
def pcsOpenRo [Kraken.Labels] : List (BitVec 64 × Nat) :=
  vtableRegions (dispatchVtables (whirVtables ++ transformVtables ++ rowsVtables ++ fillEqVtables ++ openVtables)) ++
    [(addrOf TranscriptTier.grindVtableLabel, 48)] ++ tlsIndexRegions [addrOf inTaskTlsIndexLabel]

/-- `pcs::open`'s entry state, with `S` bytes of stack: `OpenPre`'s clauses on what the caller holds, and in place of
the `WhirConfig` and the claims' `Vec` that the call builds:

- `(μ, ρ)` admissible, and the lanes at most 64;
- `WHIR_QUERIES` in place (`QueriesAt`) and off the stack: the code reads it after it wrote its frame. Its arrays are
  among the read-only data (`pcsOpenTables`), as the opening reads them through the `WhirConfig` (`QueryArrayPre`);
- the vtables and the `tls_index` that the opening asks for, off the stack and none of the runtime's (`pcsOpenRo`);
- no byte of the workers' scratches on the stack, as the `WhirConfig` is in the call's frame;
- the `Committed` in RSI, its point `z` of `μ` coordinates in a live block (`oodBlock`), which the call frees. -/
def PcsOpenPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat)
    (pool wp tb cell : BitVec 64) (sc : Scratches) (a : PcsOpenArgs) (m : MachineData) : Prop :=
  let ts := openTables ++ pcsOpenTables
  let rs := a.regions ++ a.owned ++ [a.oodBlock m.dmem] ++ a.psBufs.blocks
  RtPre rt S σ m ∧ PoolReady σ T pool wp cell sc m.dmem ∧
    (rspOf m).toNat % 16 = 8 ∧ m.df = false ∧
    CalleesPre S σ T pool wp tb cell ts (rs ++ sc.regions T) m ∧ VtablesAt m.dmem openVtables ∧
    QueriesAt m.dmem ∧ OffStack m S queriesRegion.1 queriesRegion.2 ∧
    QueryArrayPre σ T pool wp tb cell sc a m.dmem ∧
    RodataSafe σ pool wp T m.dmem pcsOpenRo ∧ (∀ r ∈ pcsOpenRo, OffStack m S r.1 r.2) ∧
    (∀ p, InRegions (sc.regions T) p → ¬ scratchRet m S p) ∧
    reg m .rdi = a.ps ∧ ProverStateAt m.dmem a.ps a.sponge a.proof a.openings a.psBufs ∧
    reg m .rsi = a.committed ∧
    CommittedAt m.dmem a.committed a.dataBufs a.μ a.ρ a.stack a.zBuf a.z a.v ∧
    Whir.Admissible a.μ a.ρ ∧ a.z.length = a.μ ∧
    reg m .rdx = a.stackVec ∧ VecKAt m.dmem a.stackVec a.stackBuf a.stack ∧
    a.stack.length = a.nLanes * 2 ^ (a.μ - 6) ∧ 1 ≤ a.nLanes ∧ a.nLanes ≤ 64 ∧
    reg m .rcx = a.claims ∧ (reg m .r8).toNat = a.rest.length ∧
    StackClaimsAt m.dmem a.claims a.claimPtrs (a.rest.map (pointOf a.μ)) ∧ (∀ d ∈ a.rest, Sliced a.μ d) ∧
    reg m .r9 = a.ring ∧
    RingOpenAt m.dmem a.ring a.ringBufs (ringBlock a.μ a.layout) a.point a.slices ∧
    a.point.length = (a.layout.placement qkeccak).variableCount ∧
    (a.layout.placement qkeccak).variableCount ≤ a.μ ∧ a.slices.length = 64 ∧
    a.layout.stackLog = a.μ ∧ a.layout.stackLanes = a.nLanes ∧
    (∀ b ∈ a.owned, b ∈ σ.live) ∧ a.oodBlock m.dmem ∈ σ.live ∧ (∀ b ∈ a.taken m.dmem, b ∈ a.owned) ∧
    (∀ b ∈ a.psBufs.blocks, b ∈ σ.live) ∧
    Regions σ m S rs ∧
    ScratchPre T sc (rs ++ tableRegions (ts ++ calleeTables)) ∧
    SharedApart σ S pool wp T cell sc rs m []  -- ro = []: each region is an argument or a block the call writes or owns

/-- `pcs::open`'s return: `OpenPostOff` on the claims `rest ++ [ood]`, the out-of-domain point's block freed with the
taken ones. -/
def PcsOpenPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat)
    (pool wp cell tb : BitVec 64) (sc : Scratches) (a : PcsOpenArgs) (m m' : MachineData) : Prop :=
  let given := a.owned ++ [a.oodBlock m.dmem] ++ a.psBufs.blocks
  ∃ σ' sponge' proof' openings' bufs',
    (∃ lines', DispatchRt rt σ σ' pool wp cell T sc given lines' m m') ∧
    SavedOff (fun p ↦ RtMem σ T sc.lines m.dmem p ∨ InRegions given p) m m' ∧
    m'.df = false ∧ WordAt m'.dmem (tb + addrOf inTaskDtpoffLabel) 1 0 ∧
    (∀ b ∈ bufs'.blocks, b ∈ σ'.live) ∧
    SameOutside m.dmem m'.dmem (fun p ↦ DispatchMem S σ pool wp T sc m p ∨
      InRange (tb + addrOf inTaskDtpoffLabel) 1 p ∨ InRegions ((a.ps, proverStateBytes) :: given) p) ∧
    ProverStateAt m'.dmem a.ps sponge' proof' openings' bufs' ∧
    (Accepts a.program (some a.script) a.sponge a.trees →
      match runBytes a.program a.script a.sponge a.trees with
      | some r => (reg m' .rax).toNat % 256 = 0 ∧
          intoProofBytes proof' openings' = a.proof ++ r ++ a.openings.reverse.flatten
      | none => (reg m' .rax).toNat % 256 = 1)

/-- **`pcs::open`'s contract**, on a pool of `T` threads, the dispatcher's `WORKER_ID` at `cell`, its
block of thread-local storage at `tb` and `SCRATCH` at its `@DTPOFF` `off`. -/
def PcsOpenSpec [Host] (rt : Runtime) (S : Nat) (cell tb : BitVec 64) (off : Nat) : Prop :=
  ∀ σ T pool wp (sc : Scratches) a, sc.tbs 0 = tb → sc.off = off → SpecOrStop (Kraken.label! pcsOpenLabel)
    (PcsOpenPre rt S σ T pool wp tb cell sc a)
    (PcsOpenPost rt S σ T pool wp cell tb sc a)

/-- What `pcs::open` puts below its entry RSP before `open_batch_mixed_whir_stacked` starts: six saved registers, 280
bytes, the two stack arguments and the return address. -/
abbrev pcsOpenFrame : Nat := 352

/-- `pcs::open`'s stack, with `calls` bytes for `open_batch_mixed_whir_stacked` (its `openStack`),
which covers the other callees' (`malloc`, `free`, `memcpy`, `grow_one`). -/
abbrev pcsOpenStack (calls : Nat) : Nat := pcsOpenFrame + calls

end ProverAsm.Contract.Whir

end
