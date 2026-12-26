module

public import Bridge.ProverAsm.Statement.Commit.X64

/-!
# `transform`'s and `commit_keeping`'s contracts at the entries their callers make

`TransformSpec` and `CommitSpec` with one more conjunct in the precondition, a predicate `E` of the entry that the
proof needs and the trusted precondition does not state:

- `TransformSpecAt E`: `TransformSpec` for the calls that also meet `E`, with the precondition `TransformPreAt`:
  `TransformPre` without its clause on the sink's code (`SinkStepsRealized`, a part of `SinkAdmissible`); `E` states the
  sink condition of our proof in its place (`TransformEntry`, `SinkStepsRealizedIn`). And with the postcondition
  `TransformPostAt`:
  `TransformPost`, but of the blocks handed out during the call only those of the job's heap have stated contents.
  What is lost: the contents of a block that a dispatch leaks (live at the return, in no block of the heap and no
  scratch line). `commit_keeping` reads no such block. The precondition is weaker than the trusted one and so is the
  postcondition, so neither contract gives the other;
- `CommitSpecAt E`: `CommitSpec` for the starts that also meet `E` (`CommitSpec.at`; `commitSpecAt_true` is the converse
  at the trivial `E`).

A proof of `TransformSpecAt E` or `CommitSpecAt E` is no proof of the trusted contract: whoever uses it proves `E`
at its own entry.
-/

namespace ProverAsm.Contract.Commit

open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open NativeRustcX64 LeanVM.Parameters

@[expose] public section

/-- **A predicate of `transform`'s entry**: the runtime's state, the pool's threads and its memory's addresses, the
scratches, the arguments, the sink's job with its bytes and heap, the machine. -/
abbrev TransformEntryPred : Type :=
  RtState → Nat → BitVec 64 → BitVec 64 → Scratches → TransformArgs → SinkJob → (BitVec 64 → Prop) →
    (DataMem → List (BitVec 64 × Nat)) → MachineData → Prop

/-- **A predicate of `commit_keeping`'s start**: the runtime's state, the pool's threads and its memory's
addresses, the scratches, the message, the machine. -/
abbrev CommitEntryPred : Type :=
  RtState → Nat → BitVec 64 → BitVec 64 → Scratches → List K → MachineData → Prop

/-- **The sink's calls are admissible, without the clause on its code**: `SinkAdmissible` without `SinkStepsRealized`, the
clause that the sink's code in the program realizes its claims' steps. -/
def SinkAdmissibleAt [Kraken.Labels] (σ : RtState) (T : Nat) (sc : Scratches) (cell : BitVec 64) (be : Nat → DataMem → DataMem)
    (Same : DataMem → DataMem → Prop) (Pre Inv : DataMem → Prop) (J : BitVec 64 → Prop)
    (H : DataMem → List (BitVec 64 × Nat)) (Ready : Claim → DataMem → Prop) (Free : BitVec 64 → Prop)
    (rs : List (BitVec 64 × Nat)) (n : Nat) : Prop :=
  ∃ (B : DataMem → BitVec 64 → Prop) (P : BitVec 64 → Prop) (W R : Claim → BitVec 64 → Prop),
    UpToBlocks (claimEff be) Same B P ∧ ConfinedB (claimEff be) W R B cell ∧
    (∀ d p, B d p → ∃ b ∈ H d, InRange b.1 b.2 p) ∧ InvFrame Inv W ∧
    InvSame Same Inv ∧ ReadySame Same Ready ∧ FreeFrame (claimEff be) Inv Ready Free ∧
    (∀ p, J p → OffRt σ T sc.tbs sc.off sc.lines p) ∧
    (∀ c p, W c p → J p ∧ ¬ InRegions rs p) ∧
    ((∃ A, (∀ d p, ¬ B d p) ∧ RaceFree W R A ∧ AtomicWords A ∧ CommuteUpTo Same (claimEff be) ∧
        ReadyFrame Ready W) ∨
      ∃ (Loc : Type) (steps : Claim → List (DataMem × Loc → DataMem × Loc)) (l0 : Claim → Loc)
        (L : DataMem → List (BitVec 64 × Nat)) (O : List (BitVec 64 × Nat)),
        Linearizable Pre Same steps l0 (claimEff be) T ∧ ReadySteps Pre Inv l0 Ready steps n ∧ InvFrameB Inv W B ∧
          (∀ d, AlignedWords (L d)) ∧ AlignedWords O)

/-- The trusted admissibility gives ours. -/
theorem _root_.ProverAsm.Statement.Commit.X64.SinkAdmissible.toAt [Kraken.Labels] {exe : Executable} {rt : Runtime}
    {Ss : Nat} {sink : Sink} {j : SinkJob} {first k : Nat} {blk : Nat → List K} {σ : RtState} {T : Nat} {sc : Scratches}
    {cell : BitVec 64} {be : Nat → DataMem → DataMem} {Same : DataMem → DataMem → Prop} {Pre Inv : DataMem → Prop}
    {J : BitVec 64 → Prop} {H : DataMem → List (BitVec 64 × Nat)} {Ready : Claim → DataMem → Prop}
    {Free : BitVec 64 → Prop} {rs : List (BitVec 64 × Nat)} {n : Nat}
    (h : SinkAdmissible exe rt Ss sink j first k blk σ T sc cell be Same Pre Inv J H Ready Free rs n) :
    SinkAdmissibleAt σ T sc cell be Same Pre Inv J H Ready Free rs n := by
  obtain ⟨B, P, W, R, h1, h2, h3, h4, h5, h6, h7, h8, h9, hr⟩ := h
  exact ⟨B, P, W, R, h1, h2, h3, h4, h5, h6, h7, h8, h9, hr.imp_right
    fun ⟨Loc, steps, l0, L, O, k1, k2, k3, k4, k5, _⟩ ↦ ⟨Loc, steps, l0, L, O, k1, k2, k3, k4, k5⟩⟩

/-- **`transform`'s precondition with the sink's admissibility a parameter**: `TransformPre`'s text, `Adm` for its clause
`SinkAdmissible`, of the regions the sink's writes are off (`transformPreOf_iff`). -/
def TransformPreOf [Kraken.Labels] (Adm : List (BitVec 64 × Nat) → Prop) (rt : Runtime) (S : Nat) (σ : RtState)
    (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches) (a : TransformArgs) (j : SinkJob) (J : BitVec 64 → Prop)
    (H : DataMem → List (BitVec 64 × Nat)) (m : MachineData) : Prop :=
  let k := a.blockLog T
  let blk := blockRows a.N a.start a.numNtts k a.lane
  m.df = false ∧ (rspOf m).toNat % 16 = 8 ∧
  RtPre rt S σ m ∧ PoolReady σ T pool wp cell sc m.dmem ∧ j.Ready a.firstRow a.windowRows k blk m.dmem ∧
  (∀ p, scratchRet m S p → ¬ J p) ∧ (∀ p, InRegions (transformWrites m a sc) p → ¬ J p) ∧
  (∀ i < a.windowRows / 2 ^ k, j.Fits k (a.firstRow + i * 2 ^ k) (2 ^ k * a.numNtts) m.dmem) ∧
  TablesAt m S transformTables ∧ VtablesAt m.dmem transformVtables ∧
  ∃ ev tb, NttAt m.dmem (reg m .rsi) ev tb a.N ∧
    reg m .rdx = a.win ∧ WindowAt m.dmem a.win a.w (a.windowRows * a.numNtts) a.numNtts a.firstRow ∧
    (reg m .rcx).toNat = a.start ∧ 1 ≤ a.start ∧ a.start ≤ a.N ∧ a.N ≤ 63 ∧
    (a.windowRows = 2 ^ a.N ∨ a.windowRows = 2 ^ (a.N - 1) ∧ RebuildsFromLanes T a.N a.numNtts a.start) ∧
    a.firstRow % a.windowRows = 0 ∧
    a.firstRow + a.windowRows ≤ 2 ^ a.N ∧
    reg m .r8 = a.src ∧ UsizeAt m.dmem a.src 3 ∧ UsizeAt m.dmem (off a.src 8) a.msgPtr.toNat ∧
    UsizeAt m.dmem (off a.src 16) a.msg.length ∧ UsizeAt m.dmem (off a.src 24) a.nLanes ∧
    KsAt m.dmem a.msgPtr a.msg ∧ a.msg.length = a.nLanes * 2 ^ (a.N - a.start) ∧ 0 < a.nLanes ∧
    a.nLanes ≤ a.numNtts ∧
    reg m .r9 = a.sink.data ∧ a.sink.data ≠ 0 ∧ Mapped m.dmem (off (rspOf m) 8) 8 ∧
    stackArg m 1 = a.sink.vtable.toNat ∧
    VtableSlotAt m.dmem a.sink.vtable vtableCall a.sink.entry ∧
    Mapped m.dmem (reg m .rdi) 48 ∧
    RegionsRo σ m S ((off (rspOf m) 8, 8) :: (a.regions (reg m .rdi) (reg m .rsi) ev tb ++
      [(sc.tbs 0 + addrOf inTaskDtpoffLabel, 1)]))
      (tableRegions transformTables ++ vtableRegions (dispatchVtables transformVtables) ++
        tlsIndexRegions [addrOf inTaskTlsIndexLabel, addrOf scratchTlsIndexLabel]) ∧
    ScratchPre T sc ((off (rspOf m) 8, 8) :: (a.regions (reg m .rdi) (reg m .rsi) ev tb ++
      tableRegions transformTables ++ (inlineDispatchRegions sc transformVtables ++
      tlsIndexRegions [addrOf scratchTlsIndexLabel]))) ∧
    PanicFree S ((off (rspOf m) 8, 8) :: (a.regions (reg m .rdi) (reg m .rsi) ev tb ++
      tableRegions transformTables ++ (inlineDispatchRegions sc transformVtables ++
      tlsIndexRegions [addrOf scratchTlsIndexLabel])) ++ sc.regions T) m ∧
    RodataSafe σ pool wp T m.dmem (tableRegions transformTables ++ [(TranscriptTier.panicCountAddr, 8)] ++
      tlsIndexRegions [addrOf scratchTlsIndexLabel]) ∧
    InlineDispatchPre S σ T pool wp sc transformVtables m ∧ TlsIndexAt m.dmem (addrOf scratchTlsIndexLabel) ∧
    ScratchDtpoff sc.off ∧ CxaThreadAtexitLinked ∧
    SharedApart σ S pool wp T cell sc ((off (rspOf m) 8, 8) :: (a.regions (reg m .rdi) (reg m .rsi) ev tb ++
      tableRegions transformTables ++ (inlineDispatchRegions sc transformVtables ++
      tlsIndexRegions [addrOf scratchTlsIndexLabel]))) m (tableRegions transformTables ++
        vtableRegions (dispatchVtables transformVtables) ++
        tlsIndexRegions [addrOf inTaskTlsIndexLabel, addrOf scratchTlsIndexLabel]) ∧
    (∀ p, DispatchReads pool wp T cell m.dmem p ∨ WorkerMem σ wp T sc.tbs m.dmem p ∨ (2 ≤ T ∧ ThreadRo p) → ¬ J p) ∧
    Adm (a.regions (reg m .rdi) (reg m .rsi) ev tb ++ tableRegions transformTables ++ sc.regions T) ∧
    HeapReads J H ∧ HeapPre S σ T sc.tbs sc.off sc.lines H m ∧
    HeapIgnores H (InRegions (transformWrites m a sc)) ∧ StackOffLive σ (rspOf m - BitVec.ofNat 64 S) (S + 8) ∧
    (∀ p, J p → (m.dmem.get? p).isSome) ∧
    (∀ i < 8 * (a.windowRows * a.numNtts), ∀ b ∈ H m.dmem, ¬ InRange b.1 b.2 (off a.w i)) ∧
    (∀ b ∈ H m.dmem, ∀ p, InRange b.1 b.2 p → ¬ (PoolMem pool wp T m.dmem p ∨ 2 ≤ T ∧ LateMem σ T sc.tbs p)) ∧
    (∀ p, RtMem σ T sc.lines m.dmem p → j.Fresh p) ∧ a.numNtts ≤ 4096

/-- **`transform`'s precondition as our proof takes it** (`TransformSpecAt`): `TransformPre` with `SinkAdmissibleAt` for
`SinkAdmissible`, everything else the same. -/
def TransformPreAt [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp cell : BitVec 64)
    (sc : Scratches) (a : TransformArgs) (j : SinkJob) (J : BitVec 64 → Prop) (H : DataMem → List (BitVec 64 × Nat))
    (m : MachineData) : Prop :=
  let k := a.blockLog T
  TransformPreOf (fun rs ↦ SinkAdmissibleAt σ T sc cell (a.blockEff j k) j.Same
    (j.Ready a.firstRow a.windowRows k (blockRows a.N a.start a.numNtts k a.lane)) j.Inv J H (a.claimReady j k)
    (fun p ↦ ∃ i < T, InRange (scratchCell (sc.tbs i) sc.off) scratchCellBytes p) rs (a.windowRows / 2 ^ k))
    rt S σ T pool wp cell sc a j J H m

section
variable [Kraken.Labels] {exe : Executable} {rt : Runtime} {S Ss : Nat} {σ : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {a : TransformArgs} {j : SinkJob} {J : BitVec 64 → Prop} {H : DataMem → List (BitVec 64 × Nat)}
  {m : MachineData}

/-- The trusted precondition is `TransformPreOf` at `SinkAdmissible`. -/
theorem transformPreOf_iff :
    let k := a.blockLog T
    let blk := blockRows a.N a.start a.numNtts k a.lane
    TransformPreOf (fun rs ↦ SinkAdmissible exe rt Ss a.sink j a.firstRow k blk σ T sc cell (a.blockEff j k) j.Same
      (j.Ready a.firstRow a.windowRows k blk) j.Inv J H (a.claimReady j k)
      (fun p ↦ ∃ i < T, InRange (scratchCell (sc.tbs i) sc.off) scratchCellBytes p) rs (a.windowRows / 2 ^ k))
      rt S σ T pool wp cell sc a j J H m ↔ TransformPre exe rt S Ss σ T pool wp cell sc a j J H m :=
  Iff.rfl

/-- The trusted precondition gives ours, for every sink. -/
theorem _root_.ProverAsm.Statement.Commit.X64.TransformPre.toAt
    (h : TransformPre exe rt S Ss σ T pool wp cell sc a j J H m) :
    TransformPreAt rt S σ T pool wp cell sc a j J H m := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, ev, tb, k0, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13,
    k14, k15, k16, k17, k18, k19, k20, k21, k22, k23, k24, k25, k26, k27, k28, k29, k30, k31, k32, k33, k34, hA, h⟩ :=
    h
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, ev, tb, k0, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13,
    k14, k15, k16, k17, k18, k19, k20, k21, k22, k23, k24, k25, k26, k27, k28, k29, k30, k31, k32, k33, k34, hA.toAt,
    h⟩

end

/-- **`DispatchPostAt` with contents only for the job's heap**: as `DispatchPostAt`, but of the blocks handed out during
the call and still live, only those of the job's heap `H` in the final memory hold what `d` says. LOST against
`DispatchPostAt`: a block that `drain` or a claim leaked, live at the return but in no block of `H` and no scratch
line, has no stated contents. -/
def DispatchPostHeapAt [Kraken.Labels] (rt : Runtime) (S : Nat) (σ σ' : RtState) (pool wp cell : BitVec 64) (T : Nat)
    (sc : Scratches) (H : DataMem → List (BitVec 64 × Nat)) (W : BitVec 64 → Prop) (d : DataMem)
    (lines' : Nat → BitVec 64 × Nat) (m m' : MachineData) : Prop :=
  DispatchRt rt σ σ' pool wp cell T sc [] lines' m m' ∧ SavedOff (RtMem σ T sc.lines m.dmem) m m' ∧ m'.df = false ∧
    SameOutside d m'.dmem (fun p ↦ (DispatchMem S σ pool wp T sc m p ∧
      ¬ (NewLive σ σ' T sc.lines lines' p ∧ HeapAt H m'.dmem p)) ∨ W p)

/-- **`transform`'s postcondition as our proof gives it** (`TransformSpecAt`): `TransformPost` with
`DispatchPostHeapAt` for `DispatchPostAt`, everything else the same. `drain`'s race-free contract does not say that a
dispatch leaks no block, so `TransformPost`'s contents of every new live block do not follow from it. -/
def TransformPostAt [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp cell : BitVec 64)
    (sc : Scratches) (a : TransformArgs) (j : SinkJob) (H : DataMem → List (BitVec 64 × Nat)) (m m' : MachineData) :
    Prop :=
  let res := reg m .rdi
  let k := a.blockLog T
  ∃ σ' lines', ∃ deferred : Bool, ∃ deep maxG bs d, Blocks a.firstRow a.windowRows k bs ∧
    j.Same d (sinkRun j.eff a.N a.start a.numNtts k a.lane bs m.dmem) ∧
    DispatchPostHeapAt rt S σ σ' pool wp cell T sc H
      (InRegions (transformWrites m a sc)) d lines' m m' ∧
    WordAt m'.dmem (sc.tbs 0 + addrOf inTaskDtpoffLabel) 1 0 ∧
    JobHeap σ' T sc.tbs sc.off lines' H m'.dmem ∧ UsizeAt m'.dmem res a.N ∧
    UsizeAt m'.dmem (off res 8) a.numNtts ∧ UsizeAt m'.dmem (off res 16) a.start ∧
    UsizeAt m'.dmem (off res 24) deep ∧ UsizeAt m'.dmem (off res 32) maxG ∧ a.start ≤ deep ∧ deep ≤ a.N ∧
    BytesAt m'.dmem (off res 40) [if deferred = true then 1 else 0] ∧
    (deferred = true → 0 < deep ∧ deep < a.N) ∧ (a.windowRows < 2 ^ a.N → deferred = true) ∧
    ∀ r < a.windowRows, ∀ l < a.numNtts,
      BytesAt m'.dmem (off a.w (8 * (r * a.numNtts + l)))
        (if deferred = true then beforeDeepAt a.N a.start deep a.lane (a.firstRow + r) l
          else codewordAt a.N a.start a.lane (a.firstRow + r) l).toBytes

/-- The trusted postcondition gives ours. -/
theorem _root_.ProverAsm.Statement.Commit.X64.TransformPost.toAt [Kraken.Labels] {rt : Runtime} {S : Nat} {σ : RtState} {T : Nat} {pool wp cell : BitVec 64}
    {sc : Scratches} {a : TransformArgs} {j : SinkJob} {H : DataMem → List (BitVec 64 × Nat)} {m m' : MachineData}
    (h : TransformPost rt S σ T pool wp cell sc a j H m m') :
    TransformPostAt rt S σ T pool wp cell sc a j H m m' := by
  obtain ⟨σ', lines', deferred, deep, maxG, bs, d, h1, h2, ⟨h3, h4, h5, h6⟩, h7⟩ := h
  exact ⟨σ', lines', deferred, deep, maxG, bs, d, h1, h2, ⟨h3, ⟨h4.1, fun q _ hq ↦ h4.2 q hq⟩, h5, fun p hp ↦ h6 p fun hx ↦ hp
    (hx.imp_left fun hx ↦ ⟨hx.1, fun hn ↦ hx.2 hn.1⟩)⟩, h7⟩

section
variable [Host] {rt : Runtime} {S Ss : Nat} {cell tb : BitVec 64} {off : Nat}

/-- **`transform`'s contract at the entries that meet `E`**: `TransformSpec`, its precondition `TransformPreAt` with `E`,
its postcondition `TransformPostAt`. -/
def TransformSpecAt (E : TransformEntryPred) (rt : Runtime) (S Ss : Nat) (cell tb : BitVec 64) (off : Nat) : Prop :=
  ∀ σ T pool wp (sc : Scratches) a (j : SinkJob) J H, sc.tbs 0 = tb → sc.off = off →
    SinkSpec rt Ss a.sink j J H →
    j.Steps → j.Composes J H → (∀ p, InRange a.w (8 * (a.windowRows * a.numNtts)) p → ¬ j.Fresh p) →
    TransformFits S Ss →
    SpecOrStop (Kraken.label! transformLabel)
      (fun m ↦ TransformPreAt rt S σ T pool wp cell sc a j J H m ∧ E σ T pool wp sc a j J H m)
      (TransformPostAt rt S σ T pool wp cell sc a j H)

/-- **`commit_keeping`'s contract at the starts that meet `E`**: `CommitSpec`, its precondition with `E`. -/
def CommitSpecAt (E : CommitEntryPred) (rt : Runtime) (S : Nat) (cell tb : BitVec 64) (off : Nat)
    (start stop : Int64) (loc : CommitLoc) : Prop :=
  ∀ σ T pool wp (sc : Scratches) msg, sc.tbs 0 = tb → sc.off = off →
    FragmentOrStop start stop
      (fun m ↦ CommitPre rt S σ T pool wp cell sc loc msg m ∧ E σ T pool wp sc msg m)
      (CommitPost rt S σ T pool wp cell sc loc msg)

/-- A contract at the entries that meet `E` holds at those that meet a stronger `E'`. -/
theorem TransformSpecAt.mono {E E' : TransformEntryPred} (h : TransformSpecAt E rt S Ss cell tb off)
    (hE : ∀ σ T pool wp sc a j J H m, E' σ T pool wp sc a j J H m → E σ T pool wp sc a j J H m) :
    TransformSpecAt E' rt S Ss cell tb off :=
  fun σ T pool wp sc a j J H htb hoff hs h1 h2 h3 h4 m hm ↦
    h σ T pool wp sc a j J H htb hoff hs h1 h2 h3 h4 m ⟨hm.1, hE _ _ _ _ _ _ _ _ _ _ hm.2⟩

variable {start stop : Int64} {loc : CommitLoc}

/-- `commit_keeping`'s contract gives the one at the starts that meet any `E`. -/
theorem _root_.ProverAsm.Statement.Commit.X64.CommitSpec.at (h : CommitSpec rt S cell tb off start stop loc)
    (E : CommitEntryPred) :
    CommitSpecAt E rt S cell tb off start stop loc :=
  fun σ T pool wp sc msg htb hoff m hm ↦ h σ T pool wp sc msg htb hoff m hm.1

/-- At the trivial predicate the contract is `CommitSpec`. -/
theorem commitSpecAt_true :
    CommitSpecAt (fun _ _ _ _ _ _ _ ↦ True) rt S cell tb off start stop loc ↔
      CommitSpec rt S cell tb off start stop loc :=
  ⟨fun h σ T pool wp sc msg htb hoff m hm ↦ h σ T pool wp sc msg htb hoff m ⟨hm, trivial⟩,
    fun h ↦ CommitSpec.at h _⟩

end

end

end ProverAsm.Contract.Commit
