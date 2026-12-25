module

public import Bridge.ProverAsm.Statement.Commit.X64

/-!
# `transform`'s and `commit_keeping`'s contracts at the entries their callers make

`TransformSpec` and `CommitSpec` with one more conjunct in the precondition, a predicate `E` of the entry that the
proof needs and the trusted precondition does not state:

- `TransformSpecAt E`: `TransformSpec` for the calls that also meet `E`, with the postcondition `TransformPostAt`:
  `TransformPost`, but of the blocks handed out during the call only those of the job's heap have stated contents.
  What is lost: the contents of a block that a dispatch leaks (live at the return, in no block of the heap and no
  scratch line). `commit_keeping` reads no such block. `TransformSpec.at` weakens `TransformSpec` to it; there is no
  converse;
- `CommitSpecAt E`: `CommitSpec` for the starts that also meet `E` (`CommitSpec.at`; `commitSpecAt_true` is the converse
  at the trivial `E`).

A proof of `TransformSpecAt E` or `CommitSpecAt E` is no proof of the trusted contract: whoever uses it proves `E`
at its own entry.
-/

namespace ProverAsm.Contract.Commit

open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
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

/-- **`DispatchPostAt` with contents only for the job's heap**: as `DispatchPostAt`, but of the blocks handed out during
the call and still live, only those of the job's heap `H` in the final memory hold what `d` says. LOST against
`DispatchPostAt`: a block that `drain` or a claim leaked, live at the return but in no block of `H` and no scratch
line, has no stated contents. -/
def DispatchPostHeapAt [Kraken.Labels] (rt : Runtime) (S : Nat) (σ σ' : RtState) (pool wp cell : BitVec 64) (T : Nat)
    (sc : Scratches) (H : DataMem → List (BitVec 64 × Nat)) (W : BitVec 64 → Prop) (d : DataMem)
    (lines' : Nat → BitVec 64 × Nat) (m m' : MachineData) : Prop :=
  DispatchRt rt σ σ' pool wp cell T sc [] lines' m m' ∧ Saved m m' ∧ m'.df = false ∧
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
  exact ⟨σ', lines', deferred, deep, maxG, bs, d, h1, h2, ⟨h3, h4, h5, fun p hp ↦ h6 p fun hx ↦ hp
    (hx.imp_left fun hx ↦ ⟨hx.1, fun hn ↦ hx.2 hn.1⟩)⟩, h7⟩

section
variable [Host] {rt : Runtime} {S Ss : Nat} {cell tb : BitVec 64} {off : Nat}

/-- **`transform`'s contract at the entries that meet `E`**: `TransformSpec`, its precondition with `E`,
its postcondition `TransformPostAt`. -/
def TransformSpecAt (E : TransformEntryPred) (rt : Runtime) (S Ss : Nat) (cell tb : BitVec 64) (off : Nat) : Prop :=
  ∀ σ T pool wp (sc : Scratches) a (j : SinkJob) J H, sc.tbs 0 = tb → sc.off = off →
    SinkSpec rt Ss a.sink j J H →
    j.Steps → j.Composes J H → (∀ p, InRange a.w (8 * (a.windowRows * a.numNtts)) p → ¬ j.Fresh p) →
    TransformFits S Ss →
    SpecOrStop (Kraken.label! transformLabel)
      (fun m ↦ TransformPre Host.exe rt S Ss σ T pool wp cell sc a j J H m ∧ E σ T pool wp sc a j J H m)
      (TransformPostAt rt S σ T pool wp cell sc a j H)

/-- **`commit_keeping`'s contract at the starts that meet `E`**: `CommitSpec`, its precondition with `E`. -/
def CommitSpecAt (E : CommitEntryPred) (rt : Runtime) (S : Nat) (cell tb : BitVec 64) (off : Nat)
    (start stop : Int64) (loc : CommitLoc) : Prop :=
  ∀ σ T pool wp (sc : Scratches) msg, sc.tbs 0 = tb → sc.off = off →
    FragmentOrStop start stop
      (fun m ↦ CommitPre rt S σ T pool wp cell sc loc msg m ∧ E σ T pool wp sc msg m)
      (CommitPost rt S σ T pool wp cell sc loc msg)

/-- `transform`'s contract gives the one at the entries that meet any `E`. -/
theorem _root_.ProverAsm.Statement.Commit.X64.TransformSpec.at (h : TransformSpec rt S Ss cell tb off)
    (E : TransformEntryPred) :
    TransformSpecAt E rt S Ss cell tb off :=
  fun σ T pool wp sc a j J H htb hoff hs h1 h2 h3 h4 m hm ↦
    (h σ T pool wp sc a j J H htb hoff hs h1 h2 h3 h4 m hm.1).mono fun _ h' ↦
      h'.imp_left fun ⟨hpc, hsp, hQ⟩ ↦ ⟨hpc, hsp, hQ.toAt⟩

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
