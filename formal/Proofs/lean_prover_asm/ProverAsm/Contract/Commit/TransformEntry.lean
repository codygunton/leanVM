module

public import ProverAsm.Commit.X64.RegionsRo
public import ProverAsm.Contract.Commit.SinkRealized
public import ProverAsm.Contract.Commit.TransformAt
public import ProverAsm.Model.Ntt.Drivers.Plan

/-!
# The entry facts of `transform` that `TransformPre` does not state: `TransformEntry`

`transform`'s dispatches run jobs that call the sink while `transform`'s own data (its frame, its arguments, its
tables, the pool) must stay as it is. The proof needs facts on the sink and on the entry that `TransformPre` does not
state. They are `TransformEntry`: the extra precondition with which `transform` is proved
(`TransformSpecAt`).

`TransformEntry` is an obligation of each caller of `transform`, not an assumption: no field may become a premise of an
end theorem. Each caller proves it: `commit_keeping` with the Merkle sink
(`ProverAsm.Commit.X64.Keep.keep_entry`, `Commit/X64/Keep/Entry.lean`) and the witness with the writing sink
(`ProverAsm.Witness.Commit.transform_entry`, `Witness/CommitEntry.lean`), which meets it together with `TransformPre`
at one state.

`TransformSpec` (`Statement/Commit/X64.lean`), whose precondition is `TransformPre` alone, is NOT established by the
proofs of `transform`, and nothing consumes it.
-/

namespace ProverAsm.Contract.Commit.TransformFacts

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit
open ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit ProverAsm.Contract.Commit.SinkRealized

@[expose] public section

/-! ## The sink's facts -/

/-- **The sink's calls are admissible and change only the sink's own memory**: `SinkAdmissibleAt`, and at the same
witnesses
- the blocks the claims allocate are in `j.Fresh`, and the pointer words `P` that `Same` may rename are the job's
  bytes, `j.Fresh` or `Free`;
- a renaming puts the heap's blocks on their old bytes or on `j.Fresh`, as a call's effect does
  (`SinkJob.Composes.heap`), and the heap's list reads no byte of `Free`;
- on the race-free branch the claims' writes leave the heap's list alone (that branch allocates no block);
- on the linearizable branch each step, as the whole claim (`ConfinedB`), writes only the claim's footprint and the
  blocks of its result, and grows the heap only into `j.Fresh`; the atomic words `L` are
  bytes of `Wj` or the heap's; and the sink's code realizes the steps with the frames a trampoline needs
  (`SinkStepsRealizedIn`, which replaces the trusted `SinkStepsRealized`): its writes in `Wj`, bytes of the job's that `transform`'s regions `rs`, its read-only tables
  among them, do not hold, and the model's new heap blocks in `Place`, bytes of the hole; and at `transform`'s
  entry `d0` the hole is unmapped or the job's heap has a byte (then the model allocates nothing more:
  `SinkCodeStepsIn.placed`).
So data off `J`, `j.Fresh`, `Free` and the heap is kept at every step of every claim. `SinkFrames.admissible` gives
back `SinkAdmissibleAt`. Proved for the Merkle sink (`merkle_sinkFrames`) and the writing sink (`sinkFrames`). -/
def SinkFrames [Kraken.Labels] (exe : Executable) (rt : Runtime) (Ss : Nat) (sink : Sink) (j : SinkJob)
    (first k : Nat) (blk : Nat → List K) (σ : RtState) (T : Nat) (sc : Scratches) (cell : BitVec 64)
    (be : Nat → DataMem → DataMem) (Same : DataMem → DataMem → Prop)
    (Pre Inv : DataMem → Prop) (J : BitVec 64 → Prop) (H : DataMem → List (BitVec 64 × Nat))
    (Ready : Claim → DataMem → Prop) (Free : BitVec 64 → Prop) (rs : List (BitVec 64 × Nat)) (n : Nat)
    (d0 : DataMem) : Prop :=
  ∃ (B : DataMem → BitVec 64 → Prop) (P : BitVec 64 → Prop) (W R : Claim → BitVec 64 → Prop),
    UpToBlocks (claimEff be) Same B P ∧ ConfinedB (claimEff be) W R B cell ∧
    (∀ d p, B d p → HeapAt H d p ∧ j.Fresh p) ∧ InvFrame Inv W ∧
    InvSame Same Inv ∧ ReadySame Same Ready ∧ FreeFrame (claimEff be) Inv Ready Free ∧
    (∀ p, J p → OffRt σ T sc.tbs sc.off sc.lines p) ∧
    (∀ c p, W c p → J p ∧ ¬ InRegions rs p) ∧ (∀ p, P p → J p ∨ j.Fresh p ∨ Free p) ∧
    (∀ d d', Same d d' → ∀ p, HeapAt H d' p → HeapAt H d p ∨ j.Fresh p) ∧ HeapIgnores H Free ∧
    ((∃ A, (∀ d p, ¬ B d p) ∧ RaceFree W R A ∧ AtomicWords A ∧ CommuteUpTo Same (claimEff be) ∧
        ReadyFrame Ready W ∧ HeapIgnores H (fun p ↦ ∃ c, W c p)) ∨
      ∃ (Loc : Type) (steps : Claim → List (DataMem × Loc → DataMem × Loc)) (l0 : Claim → Loc)
        (L : DataMem → List (BitVec 64 × Nat)) (O : List (BitVec 64 × Nat)) (Place Wj : BitVec 64 → Prop),
        Linearizable Pre Same steps l0 (claimEff be) T ∧ ReadySteps Pre Inv l0 Ready steps n ∧ InvFrameB Inv W B ∧
          (∀ c, ∀ f ∈ steps c, ∀ s, SameOutside s.1 (f s).1 (fun p ↦ W c p ∨ B (f s).1 p) ∧
            ∀ p, HeapAt H (f s).1 p → HeapAt H s.1 p ∨ j.Fresh p) ∧
          (∀ d, AlignedWords (L d)) ∧ AlignedWords O ∧ (∀ q, Wj q → J q ∧ ¬ InRegions rs q) ∧
          (∀ d q, InWords (L d) q → Wj q ∨ HeapAt H d q) ∧
          (∀ p, Place p → InHole p) ∧ (HoleUnmapped d0 ∨ ∃ p, HeapAt H d0 p) ∧
          SinkStepsRealizedIn exe rt Ss sink j J H T n first k blk L O Place Wj steps l0 Pre Same)

/-- The sink's facts give `SinkAdmissibleAt`, `TransformPreAt`'s clause. -/
theorem SinkFrames.admissible [Kraken.Labels] {exe : Executable} {rt : Runtime} {Ss : Nat} {sink : Sink} {j : SinkJob}
    {first k : Nat} {blk : Nat → List K} {σ : RtState} {T : Nat} {sc : Scratches} {cell : BitVec 64}
    {be : Nat → DataMem → DataMem} {Same : DataMem → DataMem → Prop} {Pre Inv : DataMem → Prop}
    {J : BitVec 64 → Prop} {H : DataMem → List (BitVec 64 × Nat)} {Ready : Claim → DataMem → Prop}
    {Free : BitVec 64 → Prop} {rs : List (BitVec 64 × Nat)} {n : Nat} {d0 : DataMem}
    (h : SinkFrames exe rt Ss sink j first k blk σ T sc cell be Same Pre Inv J H Ready Free rs n d0) :
    SinkAdmissibleAt σ T sc cell be Same Pre Inv J H Ready Free rs n := by
  obtain ⟨B, P, W, R, hu, hc, hB, hif, his, hrs, hff, hJ, hW, -, -, -, hr⟩ := h
  refine ⟨B, P, W, R, hu, hc, fun d p hp ↦ (hB d p hp).1, hif, his, hrs, hff, hJ, hW, hr.imp ?_ ?_⟩
  · rintro ⟨A, h1, h2, h3, h4, h5, -⟩
    exact ⟨A, h1, h2, h3, h4, h5⟩
  · rintro ⟨Loc, steps, l0, L, O, Place, Wj, h1, h2, h3, -, h4, h5, -⟩
    exact ⟨Loc, steps, l0, L, O, h1, h2, h3, h4, h5⟩

/-! ## The entry's facts -/

/-- The sink's `call` slot: the word at `vtableCall` in its vtable, which the jobs that call the sink read. -/
abbrev sinkSlot (a : TransformArgs) : BitVec 64 × Nat := (a.sink.vtable + BitVec.ofNat 64 vtableCall, 8)

/-- `transform`'s writable regions: `TransformPre`'s first list. -/
abbrev entryRw [Kraken.Labels] (sc : Scratches) (a : TransformArgs) (ev tb : BitVec 64) (m : MachineData) :
    List (BitVec 64 × Nat) :=
  (off (rspOf m) 8, 8) :: (a.regions (reg m .rdi) (reg m .rsi) ev tb ++ [(sc.tbs 0 + addrOf inTaskDtpoffLabel, 1)])

/-- The regions that no code writes: the sink's `call` slot, `TransformPre`'s second list, and the table `jt`, the jump
table of its gathered passes' closure. Two of them may share bytes. -/
abbrev entryRo [Kraken.Labels] (a : TransformArgs) (jt : Label × List UInt8) : List (BitVec 64 × Nat) :=
  sinkSlot a :: (tableRegions transformTables ++ vtableRegions (dispatchVtables transformVtables) ++
    tlsIndexRegions [addrOf inTaskTlsIndexLabel, addrOf scratchTlsIndexLabel] ++ tableRegions [jt])

/-- **What `transform` and its jobs keep** at the entry `m`: the stack and the return address, the regions, and the
bytes the pool reads (`PoolReads`: the pool's blocks, the statics, `WORKER_ID` and the `SCRATCH` cells). -/
def Held [Kraken.Labels] (S T : Nat) (pool wp cell : BitVec 64) (sc : Scratches) (a : TransformArgs)
    (jt : Label × List UInt8) (ev tb : BitVec 64) (m : MachineData) (p : BitVec 64) : Prop :=
  scratchRet m S p ∨ InRegions (entryRw sc a ev tb m ++ entryRo a jt) p ∨
    PoolReads pool wp T cell sc.tbs sc.off m.dmem p

/-- **The entry's facts beyond `TransformPre`**, the table's buffers at `ev` and `tb`, `jt` the gathered passes' jump
table. `Keep.keep_entry` (`Commit/X64/Keep/Entry.lean`) proves them at `commit_keeping`'s calls and
`transform_entryAt` (`Witness/CommitEntry.lean`) at the witness. By field, with `keep_entry`'s lemmas
(`Commit/X64/Keep/`):
- `rw`, `scr`, `shared`, `jtSafe` (`hs4`, `hsW`; the jump table): the sink's `call` slot and the jump table among the
  regions, as `TransformPre` states its own. `callRo`, `entry_scr`, `entry_shared`, `entry_jtSafe`, from `CommitPre`'s
  regions and `CommitEntry`;
- `jtAt`: the jump table's bytes. `jt_tablesAt`, from `CommitEntry`;
- `offJ` (`hJA`): no byte of a writable region is the sink's. `entry_offJ`;
- `slotJ` (`hslot`): no byte of the sink's `call` slot is the sink's. `entry_slotJ`, from `CommitEntry`;
- `roJ` (what is true of lane B's `hJro`): `J` may hold read-only tables of the sink's own, which the linker may have
  merged with `transform`'s, so `J` off them is false in general. Their bytes hold in every memory that meets the
  sink's invariant, so a call of the sink keeps them. `entry_roJ`;
- `heap` (`hE`): no block of the job's heap holds a byte that `transform` keeps. `held_cases` and `j_bytes`: the flags'
  block is of what the runtime could change at the fragment's start, off the window and the table;
- `fresh` (`hF`, `hFrs`, `hFA`): no such byte, mapped at the entry, is one where the sink's model places the blocks its
  calls allocate. `held_cases`, for the same reason;
- `conv`: when the plan fuses rows, a claim's result up to `Same` is up to a change of the dispatcher's `SCRATCH` cell,
  which the deferred deep pass writes. `merkle_claimConv` (`Contract/Commit/MerkleFrames.lean`). The writing sink's
  `Same` is equality, so it fails there, and its witness does not fuse rows;
- `wNz`, `msgNz`: the window's words and the message are not at address `0` (the deep and the gathered passes test
  these pointers as the tags of `Option`s). `malloc`'s result, tested; and `CommitEntry`;
- `sink` (`hB`, `hP`, `stepW`, `stepH`, `HoGuard`): the sink's facts, `merkle_sinkFrames` and the witness's
  `sinkFrames`. -/
structure TransformEntryAt [Kraken.Labels] (exe : Executable) (rt : Runtime) (S Ss : Nat) (σ : RtState) (T : Nat)
    (pool wp cell : BitVec 64) (sc : Scratches) (a : TransformArgs) (j : SinkJob) (J : BitVec 64 → Prop)
    (H : DataMem → List (BitVec 64 × Nat)) (jt : Label × List UInt8) (ev tb : BitVec 64) (m : MachineData) :
    Prop where
  rw : RegionsRo σ m S (entryRw sc a ev tb m) (entryRo a jt)
  scr : ScratchPre T sc (entryRw sc a ev tb m ++ entryRo a jt)
  shared : ∀ q, DispatchReads pool wp T cell m.dmem q → ¬ InRegions (entryRw sc a ev tb m ++ entryRo a jt) q
  jtSafe : RodataSafe σ pool wp T m.dmem (tableRegions [jt])
  jtAt : TablesAt m S [jt]
  offJ : ∀ p, InRegions (entryRw sc a ev tb m) p → ¬ J p
  slotJ : ∀ p, InRange (sinkSlot a).1 (sinkSlot a).2 p → ¬ J p
  roJ : ∀ d p, j.Inv d → InRegions (entryRo a jt) p → J p → d.get? p = m.dmem.get? p
  heap : ∀ p, Held S T pool wp cell sc a jt ev tb m p → ¬ HeapAt H m.dmem p
  fresh : ∀ p, (m.dmem.get? p).isSome → Held S T pool wp cell sc a jt ev tb m p → ¬ j.Fresh p
  conv : (ProverAsm.Model.Ntt.Plan.new T a.N a.numNtts a.start).fusesRows = true →
    ∀ (cl : Claim) d0 d d', cl.start < cl.stop → a.claimReady j (a.blockLog T) cl d0 →
      SameOutside d d' (fun p ↦ InRange (scratchCell (sc.tbs 0) sc.off) scratchCellBytes p) →
      j.Same d' (claimEff (a.blockEff j (a.blockLog T)) cl d0) →
        j.Same d (claimEff (a.blockEff j (a.blockLog T)) cl d0)
  wNz : a.w ≠ 0
  msgNz : a.msgPtr ≠ 0
  sink : SinkFrames exe rt Ss a.sink j a.firstRow (a.blockLog T)
    (blockRows a.N a.start a.numNtts (a.blockLog T) a.lane) σ T sc cell (a.blockEff j (a.blockLog T)) j.Same
    (j.Ready a.firstRow a.windowRows (a.blockLog T) (blockRows a.N a.start a.numNtts (a.blockLog T) a.lane)) j.Inv J H
    (a.claimReady j (a.blockLog T)) (fun p ↦ ∃ i < T, InRange (scratchCell (sc.tbs i) sc.off) scratchCellBytes p)
    (a.regions (reg m .rdi) (reg m .rsi) ev tb ++ tableRegions transformTables ++ sc.regions T)
    (a.windowRows / 2 ^ a.blockLog T) m.dmem

/-- **The entry's facts beyond `TransformPre`**, at the buffers of the table `TransformPre` reads at RSI. -/
def TransformEntry [Kraken.Labels] (exe : Executable) (rt : Runtime) (S Ss : Nat) (cell : BitVec 64)
    (jt : Label × List UInt8) (σ : RtState) (T : Nat) (pool wp : BitVec 64) (sc : Scratches) (a : TransformArgs)
    (j : SinkJob) (J : BitVec 64 → Prop) (H : DataMem → List (BitVec 64 × Nat)) (m : MachineData) : Prop :=
  ∃ ev tb, NttAt m.dmem (reg m .rsi) ev tb a.N ∧
    TransformEntryAt exe rt S Ss σ T pool wp cell sc a j J H jt ev tb m

end

end ProverAsm.Contract.Commit.TransformFacts
