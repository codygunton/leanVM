module

public import ProverAsm.Commit.X64.Keep.PubAt
public import ProverAsm.Commit.X64.Keep.PubReady
import ProverAsm.Heavy

/-!
# `SinkCodeStepsOff InHole` from facts of the sets after boundary `1`

The boundaries are `pubCall` (`Keep/PubAt.lean`).

- `CallFields`: the fields `rep`, `seg`, `stable` and `done` for `pubCall`, for the access sets that are `lr` and `lw`
  from boundary `2` on. `callFields_of` proves them from two facts of these sets: the runs of the segments are in them
  (`LaterSeg`), and the writes are of the call's stack and the nodes' buffer.
- `laterSeg_of_sets`: `LaterSeg` for sets that hold the whole buffer (`arriveRd`, `climbRd`, `arriveWr`).
- `buffer_conflict`: two calls with these sets both write each byte of the buffer, and it is a job byte. So `excl` fails
  for them. The final sets must be smaller, and `LaterSeg` is open for smaller sets.
- `LaterOpen`: the open facts of `lr` and `lw`, one field for each. `OnceExcl`: `excl` on the bytes of the `OnceLock`.
- `sinkCodeStepsOff_of_open`, `winRealizedOff_of_open`: `SinkCodeStepsOff InHole` and `WinRealizedOff InHole` from them.
  These are no proof of the sink's steps. They show that nothing else is open.

`onceExcl_of_words`: `OnceExcl` holds if the words `O` have the bytes of the `OnceLock`. No other field of the structure
reads `O`, so the choice of `O` is a premise for the proof of the dispatch, not a fact of the sink's code.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Runtime.MerkleInst ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Keccak
open ProverAsm.Keccak.X64 (HashManySpecIn)
open ProverAsm.Contract.Commit (SinkCodeStepsOff)
open ProverAsm.Contract.Commit.Merkle ProverAsm.Model.Merkle

@[expose] public section

/-! ## `SinkCodeStepsOff` from its fields -/

/-- **`SinkCodeStepsOff` from its fields**, for each job `j`: the fields but `start` read of the job only `Fresh`, so
they are those of the job with no block ready (`SinkJob.noStart`). -/
theorem sinkCodeStepsOff_mk [Kraken.Labels] {Bad : BitVec 64 → Prop} {exe : Executable} {rt : Runtime} {S : Nat}
    {sink : Sink} {j : SinkJob} {J : BitVec 64 → Prop} {H : DataMem → List (BitVec 64 × Nat)} {T n first k : Nat}
    {blk : Nat → List K} {L : DataMem → List (BitVec 64 × Nat)} {O : List (BitVec 64 × Nat)} {Loc : Type}
    {steps : Claim → List (DataMem × Loc → DataMem × Loc)}
    {bsteps : Claim → Nat → List (DataMem × Loc → DataMem × Loc)} {l0 : Claim → Loc} {Pre : DataMem → Prop}
    {Same : DataMem → DataMem → Prop} {Rep : DataMem → DataMem × (Claim → Loc) → Prop} {Bl : Claim → Nat → Loc → Prop}
    {Rd Wr : Claim → Nat → RtState → MachineData → Nat → DataMem × (Claim → Loc) → BitVec 64 → Prop}
    {segs : Claim → Nat → List (List (DataMem × Loc → DataMem × Loc))}
    {At : Claim → Nat → RtState → MachineData → Nat → MachineState → DataMem × (Claim → Loc) → Prop}
    (init : ∀ d, Pre d → Rep d (d, l0))
    (reads : ∀ M M' s, Rep M s → (∀ q, JobByte J H M q → M'.get? q = M.get? q) → Rep M' s)
    (final : ∀ M s, Rep M s → ∃ d, Same d s.1 ∧ ∀ q, JobByte J H M q → M.get? q = d.get? q)
    (split : ∀ c, steps c = (List.range' c.start (c.stop - c.start)).flatMap (bsteps c))
    (bl0 : ∀ c, Bl c c.start (l0 c)) (flat : ∀ c i, (segs c i).flatten = bsteps c i)
    (start : ∀ c i σ m0 s, ClaimOf T n c → c.start ≤ i → i < c.stop →
      SinkCallAt rt S sink J H σ (first + i * 2 ^ k) (blk (first + i * 2 ^ k)) m0 →
      RtFresh j σ m0.dmem → (∀ q, scratchRet m0 S q → ¬ Bad q) →
      Rep m0.dmem s → Bl c i (s.2 c) → j.Inv s.1 → j.Pre (first + i * 2 ^ k) (blk (first + i * 2 ^ k)) s.1 →
      ¬ j.Done s.1 (first + i * 2 ^ k) → j.Fits k (first + i * 2 ^ k) (blk (first + i * 2 ^ k)).length s.1 →
      At c i σ m0 0 ⟨m0, sink.entry⟩ s)
    (rep : ∀ c i σ m0 b st s, At c i σ m0 b st s → Rep st.data.dmem s)
    (seg : ∀ c i σ m0 b st s σ₀, b < (segs c i).length → At c i σ m0 b st s →
      SinkSees rt S j J H (blk (first + i * 2 ^ k)) σ₀ m0 st.data.dmem →
      let s' := runSteps (((segs c i).getD b []).map (liftStep c)) s
      Eventually (SegStepIn exe (rt.at σ₀) (Rd c i σ m0 b s) (Wr c i σ m0 b s))
        (fun st₁ ↦ AtStop st₁ ∨ (b + 1 < (segs c i).length ∧ AtomicAt exe (L st₁.data.dmem) st₁ ∧
          step1 exe st₁ (At c i σ m0 (b + 1) · s')) ∨ At c i σ m0 (b + 1) st₁ s') st)
    (wrIn : ∀ c i σ m0 b s q, Wr c i σ m0 b s q →
      JobByte J H s.1 q ∨ scratchRet m0 S q ∨ (j.Fresh q ∧ ¬ HeapAt H s.1 q))
    (excl : ∀ c c' i i' σ σ' m0 m0' b b' st st' s q, Concurrent c c' →
      At c i σ m0 b st s → At c' i' σ' m0' b' st' s → Wr c i σ m0 b s q → JobByte J H s.1 q →
      ¬ InWords O q → ¬ Rd c' i' σ' m0' b' s q ∧ ¬ Wr c' i' σ' m0' b' s q)
    (atomicOnly : ∀ c i σ m0 b st s q, At c i σ m0 b st s → Rd c i σ m0 b s q ∨ Wr c i σ m0 b s q →
      ¬ InWords (L st.data.dmem) q)
    (keep : ∀ c i σ m0 b st s s' q, At c i σ m0 b st s → OtherStep T n steps c s s' →
      (Rd c i σ m0 b s q → Rd c i σ m0 b s' q) ∧ (Wr c i σ m0 b s q → Wr c i σ m0 b s' q))
    (stable : ∀ c i σ m0 b st s s' M', At c i σ m0 b st s → OtherStep T n steps c s s' → Rep M' s' →
      KeptOff j.Fresh st.data.dmem M' →
      (∀ q, scratchRet m0 S q ∨ InRange (reg m0 .rdx) (8 * (blk (first + i * 2 ^ k)).length) q →
        M'.get? q = st.data.dmem.get? q) →
      (∀ σ₀, RtAt rt σ₀ st.data.dmem → (∀ b ∈ H st.data.dmem, b ∈ σ₀.live) →
        ∃ σ₁, RtAt rt σ₁ M' ∧ (∀ b ∈ H M', b ∈ σ₁.live) ∧
          (∀ q, σ₁.own q → σ₀.own q ∨ ¬ (scratchRet m0 S q ∨
            InRange (reg m0 .rdx) (8 * (blk (first + i * 2 ^ k)).length) q ∨ JobByte J H st.data.dmem q)) ∧
          RtFresh j σ₁ M' ∧
          ∀ b ∈ H M', b ∈ H st.data.dmem ∨ ∀ q, InRange b.1 b.2 q → ¬ (scratchRet m0 S q ∨
            InRange (reg m0 .rdx) (8 * (blk (first + i * 2 ^ k)).length) q)) →
      At c i σ m0 b ⟨{ st.data with dmem := M' }, st.pc⟩ s')
    (done : ∀ c i σ m0 st s, At c i σ m0 (segs c i).length st s →
      st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧
      SavedOff (fun q ↦ j.Fresh q ∧ ¬ InRange (reg m0 .rdx) (8 * (blk (first + i * 2 ^ k)).length) q) m0 st.data ∧
      st.data.df = false ∧ Bl c (i + 1) (s.2 c) ∧
      ∃ σ', RtAt rt σ' st.data.dmem ∧ ∀ b ∈ H st.data.dmem, b ∈ σ'.live) :
    SinkCodeStepsOff Bad exe rt S sink j J H T n first k blk L O steps bsteps l0 Pre Same Rep Bl Rd Wr segs At :=
  ⟨{ init := init, reads := reads, final := final, split := split, bl0 := bl0, flat := flat
     start := fun _ _ _ _ _ _ _ _ _ _ _ _ _ hp ↦ False.elim hp
     rep := rep, seg := seg, wrIn := wrIn, excl := excl, atomicOnly := atomicOnly, keep := keep, stable := stable
     done := done }, start⟩

/-! ## The representation for `readHeap` -/

section
variable [Host] {σ0 : RtState} {T : Nat} {sc : Scratches} {m0 : MachineData} {lanes : Nat} {pin : JPins} {cx : Ctx}
  {a : BitVec 64}

/-- **The field `reads`** for the heap `readHeap`: `readPRepAt_reads`. -/
theorem readPRepAt_readsH (w : Nat) (M M' : DataMem) (s : DataMem × (Claim → MLoc))
    (h : readPRepAt cx σ0 T sc lanes m0 pin a w M s)
    (hs : ∀ q, JobByte (readJ m0 lanes pin) (readHeap lanes m0 pin) M q → M'.get? q = M.get? q) :
    readPRepAt cx σ0 T sc lanes m0 pin a w M' s :=
  readPRepAt_reads w M M' s h (by rw [← jobByte_readHeap]; exact hs)

/-- **The field `final`** for the heap `readHeap`: `readPRepAt_final`. -/
theorem readPRepAt_finalH (w : Nat) (M : DataMem) (s : DataMem × (Claim → MLoc))
    (h : readPRepAt cx σ0 T sc lanes m0 pin a w M s) :
    ∃ d, MerkleSame (frameAt m0 1344) (keepArena σ0 T sc lanes m0 pin) (keepFree T sc) d s.1 ∧
      ∀ q, JobByte (readJ m0 lanes pin) (readHeap lanes m0 pin) M q → M.get? q = d.get? q := by
  rw [jobByte_readHeap]
  exact readPRepAt_final w M s h

end

/-! ## What the sets have to satisfy -/

section
variable [Host]

/-- **The runs of the segments from boundary `2` on are in the sets `lr` and `lw`**: the field `seg` for `callAt`. -/
def LaterSeg (rt : Runtime) (Ss Sc Sx S0 : Nat) (σ0 : RtState) (T : Nat) (sc : Scratches) (m0 : MachineData)
    (msg : List K) (pin : JPins) (cx : Ctx) (a : BitVec 64) (ka ki kq w : Nat) (lr lw : SegSet) :
    Prop :=
  ∀ (c : Claim) (i : Nat) (σ : RtState) (m : MachineData) (b : Nat) (st : MachineState) (s : DataMem × (Claim → MLoc))
    (σ₀ : RtState), 2 ≤ b → b < 67 → callAt rt Ss Sc Sx S0 σ0 T sc m0 msg pin cx a ka ki kq w c i m b st s →
    SinkSees rt Ss (readJobP cx σ0 T sc 4 m0 msg pin a) (readJ m0 4 pin) (readHeap 4 m0 pin)
      (callRows cx m0 msg pin w i) σ₀ m st.data.dmem →
    Eventually (SegStepIn Host.exe (rt.at σ₀) (lr c i σ m b s) (lw c i σ m b s))
      (fun st₁ ↦ AtStop st₁ ∨ (b + 1 < segCount cx σ0 T sc 4 m0 pin a w c i ∧
        AtomicAt Host.exe (sinkL m0 (ctrWords m0 pin) st₁.data.dmem) st₁ ∧
          step1 Host.exe st₁ (callAt rt Ss Sc Sx S0 σ0 T sc m0 msg pin cx a ka ki kq w c i m (b + 1) ·
            (segTo cx σ0 T sc 4 m0 pin a w c i b s))) ∨
        callAt rt Ss Sc Sx S0 σ0 T sc m0 msg pin cx a ka ki kq w c i m (b + 1) st₁
          (segTo cx σ0 T sc 4 m0 pin a w c i b s)) st

/-- **The fields `rep`, `seg`, `stable` and `done` of `SinkCodeStepsOff InHole`** at all boundaries, for `pubCall` and
the sets that are `lr` and `lw` from boundary `2` on. -/
structure CallFields (rt : Runtime) (Ss Sc Sx S0 : Nat) (σ0 : RtState) (T : Nat) (sc : Scratches) (m0 : MachineData)
    (msg : List K) (pin : JPins) (cx : Ctx) (a : BitVec 64) (ka ki kq w : Nat)
    (lr lw : SegSet) : Prop where
  rep : ∀ (c : Claim) (i : Nat) (σ : RtState) (m : MachineData) (b : Nat) (st : MachineState)
    (s : DataMem × (Claim → MLoc)), pubCall rt Ss Sc Sx S0 σ0 T sc m0 msg pin cx a ka ki kq w c i σ m b st s →
    readPRepAt cx σ0 T sc 4 m0 pin a w st.data.dmem s
  seg : ∀ (c : Claim) (i : Nat) (σ : RtState) (m : MachineData) (b : Nat) (st : MachineState)
    (s : DataMem × (Claim → MLoc)) (σ₀ : RtState), b < segCount cx σ0 T sc 4 m0 pin a w c i →
    pubCall rt Ss Sc Sx S0 σ0 T sc m0 msg pin cx a ka ki kq w c i σ m b st s →
    SinkSees rt Ss (readJobP cx σ0 T sc 4 m0 msg pin a) (readJ m0 4 pin) (readHeap 4 m0 pin)
      (callRows cx m0 msg pin w i) σ₀ m st.data.dmem →
    Eventually (SegStepIn Host.exe (rt.at σ₀) (sinkRd Ss m0 lr c i σ m b s) (sinkWr Ss m0 lw c i σ m b s))
      (fun st₁ ↦ AtStop st₁ ∨ (b + 1 < segCount cx σ0 T sc 4 m0 pin a w c i ∧
        AtomicAt Host.exe (sinkL m0 (ctrWords m0 pin) st₁.data.dmem) st₁ ∧
          step1 Host.exe st₁ (pubCall rt Ss Sc Sx S0 σ0 T sc m0 msg pin cx a ka ki kq w c i σ m (b + 1) ·
            (segTo cx σ0 T sc 4 m0 pin a w c i b s))) ∨
        pubCall rt Ss Sc Sx S0 σ0 T sc m0 msg pin cx a ka ki kq w c i σ m (b + 1) st₁
          (segTo cx σ0 T sc 4 m0 pin a w c i b s)) st
  stable : ∀ (c : Claim) (i : Nat) (σ : RtState) (m : MachineData) (b : Nat) (st : MachineState)
    (s s' : DataMem × (Claim → MLoc)) (M' : DataMem),
    pubCall rt Ss Sc Sx S0 σ0 T sc m0 msg pin cx a ka ki kq w c i σ m b st s →
    OtherStep T (2 ^ (cx.sh.h - cx.sh.b - pin.b))
      (pSteps cx (frameAt m0 1344) pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 4 m0).cut
        (keepArena σ0 T sc 4 m0 pin) (fun _ ↦ a) (winTask cx pin w)) c s s' →
    readPRepAt cx σ0 T sc 4 m0 pin a w M' s' →
    KeptOff (readJobP cx σ0 T sc 4 m0 msg pin a).Fresh st.data.dmem M' →
    (∀ q, scratchRet m Ss q ∨ InRange (reg m .rdx) (8 * (callRows cx m0 msg pin w i).length) q →
      M'.get? q = st.data.dmem.get? q) →
    (∀ σ₀, RtAt rt σ₀ st.data.dmem → (∀ b ∈ readHeap 4 m0 pin st.data.dmem, b ∈ σ₀.live) →
      ∃ σ₁, RtAt rt σ₁ M' ∧ (∀ b ∈ readHeap 4 m0 pin M', b ∈ σ₁.live) ∧
        (∀ q, σ₁.own q → σ₀.own q ∨ ¬ (scratchRet m Ss q ∨
          InRange (reg m .rdx) (8 * (callRows cx m0 msg pin w i).length) q ∨
          JobByte (readJ m0 4 pin) (readHeap 4 m0 pin) st.data.dmem q)) ∧
        RtFresh (readJobP cx σ0 T sc 4 m0 msg pin a) σ₁ M' ∧
        ∀ b ∈ readHeap 4 m0 pin M', b ∈ readHeap 4 m0 pin st.data.dmem ∨
          ∀ q, InRange b.1 b.2 q → ¬ (scratchRet m Ss q ∨
            InRange (reg m .rdx) (8 * (callRows cx m0 msg pin w i).length) q)) →
    pubCall rt Ss Sc Sx S0 σ0 T sc m0 msg pin cx a ka ki kq w c i σ m b ⟨{ st.data with dmem := M' }, st.pc⟩ s'
  done : ∀ (c : Claim) (i : Nat) (σ : RtState) (m : MachineData) (st : MachineState) (s : DataMem × (Claim → MLoc)),
    pubCall rt Ss Sc Sx S0 σ0 T sc m0 msg pin cx a ka ki kq w c i σ m (segCount cx σ0 T sc 4 m0 pin a w c i) st s →
    st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧
      SavedOff (fun q ↦ (readJobP cx σ0 T sc 4 m0 msg pin a).Fresh q ∧
        ¬ InRange (reg m .rdx) (8 * (callRows cx m0 msg pin w i).length) q) m st.data ∧
      st.data.df = false ∧ mBl (winTask cx pin w) c (i + 1) (s.2 c) ∧
      ∃ σ', RtAt rt σ' st.data.dmem ∧ ∀ b ∈ readHeap 4 m0 pin st.data.dmem, b ∈ σ'.live

/-- **`excl` on the bytes of the `OnceLock`**: a call `c` at boundary `0`, which may write them, and a concurrent call
at boundary `0` or `1`. `segs_excl_once` shows that the sets meet there. So without words `O` for these bytes this asks
that no two such calls exist. -/
def OnceExcl (rt : Runtime) (Ss Sc Sx S0 : Nat) (σ0 : RtState) (T : Nat) (sc : Scratches) (m0 : MachineData)
    (msg : List K) (pin : JPins) (cx : Ctx) (a : BitVec 64) (ka ki kq w : Nat) (lr lw : SegSet)
    (O : List (BitVec 64 × Nat)) : Prop :=
  ∀ (c c' : Claim) (i i' : Nat) (σ σ' : RtState) (m m' : MachineData) (b' : Nat) (st st' : MachineState)
    (s : DataMem × (Claim → MLoc)) (q : BitVec 64), b' < 2 → Concurrent c c' →
    pubCall rt Ss Sc Sx S0 σ0 T sc m0 msg pin cx a ka ki kq w c i σ m 0 st s →
    pubCall rt Ss Sc Sx S0 σ0 T sc m0 msg pin cx a ka ki kq w c' i' σ' m' b' st' s →
    InRange (off (frameAt m0 1344) 288) 24 q → ¬ InWords O q →
    ¬ sinkRd Ss m0 lr c' i' σ' m' b' s q ∧ ¬ sinkWr Ss m0 lw c' i' σ' m' b' s q

/-- **What is open of the sets `lr` and `lw` after boundary `1`**, one field for each fact:

- `wrSub`: the writes are of the call's stack and the nodes' buffer. It gives the field `wrIn`.
- `seg`: the runs are in the sets. `atomicOnly`, `keep`: these fields from boundary `2` on.
- `excl`: this field for two calls, one of them at boundary `2` or later. `arriveRd` and `climbRd` have the whole
  header, so with them it fails also on the bytes of the `OnceLock`, for a call at boundary `0`, if `O` has not these
  bytes. -/
structure LaterOpen (rt : Runtime) (Ss Sc Sx S0 : Nat) (σ0 : RtState) (T : Nat) (sc : Scratches) (m0 : MachineData)
    (msg : List K) (pin : JPins) (cx : Ctx) (a : BitVec 64) (ka ki kq w : Nat)
    (lr lw : SegSet) (O : List (BitVec 64 × Nat)) : Prop where
  wrSub : ∀ (c : Claim) (i : Nat) (σ : RtState) (m : MachineData) (b : Nat) (s : DataMem × (Claim → MLoc))
    (q : BitVec 64), 2 ≤ b → lw c i σ m b s q → arriveWr Ss m0 pin m q
  seg : LaterSeg rt Ss Sc Sx S0 σ0 T sc m0 msg pin cx a ka ki kq w lr lw
  atomicOnly : ∀ (c : Claim) (i : Nat) (σ : RtState) (m : MachineData) (b : Nat) (st : MachineState)
    (s : DataMem × (Claim → MLoc)) (q : BitVec 64), 2 ≤ b →
    pubCall rt Ss Sc Sx S0 σ0 T sc m0 msg pin cx a ka ki kq w c i σ m b st s → lr c i σ m b s q ∨ lw c i σ m b s q →
    ¬ InWords (sinkL m0 (ctrWords m0 pin) st.data.dmem) q
  keep : ∀ (c : Claim) (i : Nat) (σ : RtState) (m : MachineData) (b : Nat) (st : MachineState)
    (s s' : DataMem × (Claim → MLoc)) (q : BitVec 64), 2 ≤ b →
    pubCall rt Ss Sc Sx S0 σ0 T sc m0 msg pin cx a ka ki kq w c i σ m b st s →
    OtherStep T (2 ^ (cx.sh.h - cx.sh.b - pin.b))
      (pSteps cx (frameAt m0 1344) pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 4 m0).cut
        (keepArena σ0 T sc 4 m0 pin) (fun _ ↦ a) (winTask cx pin w)) c s s' →
    (lr c i σ m b s q → lr c i σ m b s' q) ∧ (lw c i σ m b s q → lw c i σ m b s' q)
  excl : ∀ (c c' : Claim) (i i' : Nat) (σ σ' : RtState) (m m' : MachineData) (b b' : Nat) (st st' : MachineState)
    (s : DataMem × (Claim → MLoc)) (q : BitVec 64), 2 ≤ b ∨ 2 ≤ b' → Concurrent c c' →
    pubCall rt Ss Sc Sx S0 σ0 T sc m0 msg pin cx a ka ki kq w c i σ m b st s →
    pubCall rt Ss Sc Sx S0 σ0 T sc m0 msg pin cx a ka ki kq w c' i' σ' m' b' st' s →
    sinkWr Ss m0 lw c i σ m b s q → JobByte (readJ m0 4 pin) (readHeap 4 m0 pin) s.1 q → ¬ InWords O q →
    ¬ sinkRd Ss m0 lr c' i' σ' m' b' s q ∧ ¬ sinkWr Ss m0 lw c' i' σ' m' b' s q

end

section
variable [Host] {rt : Runtime} {S Ss Sc Sx S0 : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {msg : List K} {m0 : MachineData} {pin : JPins} {cx : Ctx} {a : BitVec 64} {ka ki kq w : Nat}
  {lr lw : SegSet} {O : List (BitVec 64 × Nat)}

/-! ## The sets -/

omit [Host] in
/-- A counter's word is of the builder. -/
theorem ctrWords_in {q : BitVec 64} (hq : InWords (ctrWords m0 pin) q) :
    InBuilder pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 4 m0).cut q := by
  obtain ⟨x, hx, hin⟩ := hq
  obtain ⟨j, u, hju, rfl⟩ := ctrWords_unit hx
  exact Or.inr ⟨j, u, hju, hin⟩

/-- Each byte of the nodes' buffer is a job byte. -/
theorem buffer_job {q : BitVec 64}
    (hq : InRange pin.np (32 * ((2 * 2 ^ codeLogOf m0) >>> (builder0 4 m0).cut - 1)) q) : readJ m0 4 pin q :=
  readJ_region (lanes := 4) (m0 := m0) (pin := pin)
    (pin.np, 32 * ((2 * 2 ^ codeLogOf m0) >>> (builder0 4 m0).cut - 1)) List.mem_cons_self q hq

/-- **Two calls with the sets `arriveWr` meet at each byte of the nodes' buffer**, a job byte. So `excl` fails for these
sets, for each two concurrent calls from boundary `2` on. -/
theorem buffer_conflict {q : BitVec 64} (m m' : MachineData) (d : DataMem)
    (hq : InRange pin.np (32 * ((2 * 2 ^ codeLogOf m0) >>> (builder0 4 m0).cut - 1)) q) :
    arriveWr Ss m0 pin m q ∧ JobByte (readJ m0 4 pin) (readHeap 4 m0 pin) d q ∧ arriveWr Ss m0 pin m' q :=
  ⟨Or.inr hq, Or.inl (buffer_job hq), Or.inr hq⟩

/-- `OnceExcl` for words `O` that have the bytes of the `OnceLock`. -/
theorem onceExcl_of_words (hO : ∀ q, InRange (off (frameAt m0 1344) 288) 24 q → InWords O q) :
    OnceExcl rt Ss Sc Sx S0 σ0 T sc m0 msg pin cx a ka ki kq w lr lw O :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ q _ _ _ _ hq hn ↦ absurd (hO q hq) hn

/-- **`LaterSeg` for sets with the whole nodes' buffer**: `sinkAt2_segL` and `sinkAtX_segL`. -/
theorem laterSeg_of_sets
    (hpa : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code ka)
    (hpq : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderComplete.code kq)
    (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S) {σp : RtState} {dp : MachineData}
    (hps : PinStart rt σ0 T pool wp cell 4 sc m0 pin σp dp) (hRI : ReadImage m0) (hcx : KeepCtx cx T 4 m0 msg)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, keepArena σ0 T sc 4 m0 pin (a + BitVec.ofNat 64 i))
    {Sl : Nat} (hbl : rt.budget ≤ Sl) (hleaf : LeafHash.LeafHashSpecIn Sl) (hSl : leafHashStack Sl + Absorb.fsz ≤ Ss)
    (hSx : Sx + Absorb.fsz ≤ Ss) (hb0 : rt.budget ≤ S0) (hHM : HashManySpecIn S0)
    (hS0 : Complete.fsz + hashManyStack S0 ≤ Sx)
    (hR2 : ∀ c i σ m s q, arriveRd Ss m0 pin (callRows cx m0 msg pin w i).length m q → lr c i σ m 2 s q)
    (hR3 : ∀ c i σ m b s q, 3 ≤ b → climbRd Ss m0 pin m q → lr c i σ m b s q)
    (hW : ∀ c i σ m b s q, 2 ≤ b → arriveWr Ss m0 pin m q → lw c i σ m b s q) :
    LaterSeg rt Ss Sc Sx S0 σ0 T sc m0 msg pin cx a ka ki kq w lr lw := by
  intro c i σ m b st s σ₀ hb hb67 hA hsees
  rcases two_or_three hb with rfl | ⟨k, rfl⟩
  · exact sinkAt2_segL hpa hpq h hS hRI hps hcx hfa (by omega) hA hsees hbl hleaf hSl hSx hb0 hHM hS0
      (hR2 c i σ m s) fun q hq ↦ hW c i σ m 2 s q le_rfl hq
  · exact sinkAtX_segL (b := k + 3) (by omega) hpa hpq h hS hRI hps hcx hfa hA hsees hSx hb0 hHM hS0
      (fun q hq ↦ hR3 c i σ m (k + 3) s q (by omega) hq) fun q hq ↦ hW c i σ m (k + 3) s q (by omega) hq

/-! ## The four fields -/

/-- **The field `seg` for `pubCall`** from boundary `2` on, from the runs for `callAt`. -/
theorem pubCall_later
    (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S) {σp : RtState} {dp : MachineData}
    (hps : PinStart rt σ0 T pool wp cell 4 sc m0 pin σp dp) (hcx : KeepCtx cx T 4 m0 msg)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, keepArena σ0 T sc 4 m0 pin (a + BitVec.ofNat 64 i))
    (hsub : ∀ (c : Claim) (i : Nat) (σ : RtState) (m : MachineData) (b : Nat) (s : DataMem × (Claim → MLoc))
      (q : BitVec 64), 2 ≤ b → lw c i σ m b s q → arriveWr Ss m0 pin m q)
    (hseg : LaterSeg rt Ss Sc Sx S0 σ0 T sc m0 msg pin cx a ka ki kq w lr lw) {c : Claim} {i : Nat} (σ : RtState)
    {m : MachineData} {b : Nat} (hb : 2 ≤ b) (hb67 : b < 67) {st : MachineState} {s : DataMem × (Claim → MLoc)}
    {σ₀ : RtState} (hH : pubCall rt Ss Sc Sx S0 σ0 T sc m0 msg pin cx a ka ki kq w c i σ m b st s)
    (hsees : SinkSees rt Ss (readJobP cx σ0 T sc 4 m0 msg pin a) (readJ m0 4 pin) (readHeap 4 m0 pin)
      (callRows cx m0 msg pin w i) σ₀ m st.data.dmem) :
    Eventually (SegStepIn Host.exe (rt.at σ₀) (lr c i σ m b s) (lw c i σ m b s))
      (fun st₁ ↦ AtStop st₁ ∨ (b + 1 < segCount cx σ0 T sc 4 m0 pin a w c i ∧
        AtomicAt Host.exe (sinkL m0 (ctrWords m0 pin) st₁.data.dmem) st₁ ∧
          step1 Host.exe st₁ (pubCall rt Ss Sc Sx S0 σ0 T sc m0 msg pin cx a ka ki kq w c i σ m (b + 1) ·
            (segTo cx σ0 T sc 4 m0 pin a w c i b s))) ∨
        pubCall rt Ss Sc Sx S0 σ0 T sc m0 msg pin cx a ka ki kq w c i σ m (b + 1) st₁
          (segTo cx σ0 T sc 4 m0 pin a w c i b s)) st := by
  rcases callAt_later hb hH.base.1 with ⟨hsJ, hlo, hhi⟩ | h4
  · have hrep := callAt_rep hH.base.1
    have hno : ∀ q, readJ m0 4 pin q → ¬ σ₀.own q := fun q hq ↦ hsees.2.2.2 q (.inr (.inr (.inl hq)))
    have hWh : ∀ q, Hdr (frameAt m0 1344) q → ¬ lw c i σ m b s q := fun q hq hw ↦
      Or.elim (hsub c i σ m b s q hb hw) (hdr_not_stack hsJ hq) fun hn ↦ nodes_not_hdr h hS hps hn hq
    have hLh : ∀ d, (∀ q, Hdr (frameAt m0 1344) q → d.get? q = st.data.dmem.get? q) →
        ∀ x ∈ sinkL m0 (ctrWords m0 pin) d, ∀ q, InRange x.1 x.2 q → ¬ Hdr (frameAt m0 1344) q :=
      fun _ hd _ hx _ hq ↦ sinkL_not_hdr h hS hps (fun _ hq ↦ ctrWords_in hq) hrep hd hx hq
    exact HoleAt.run h hS hps hfa hH hrep hlo hhi hno hWh hLh
      (CallOff.run h hS hps hfa hH.base.2 hrep hno hWh hLh (hseg c i σ m b st s σ₀ hb hb67 hH.base.1 hsees))
  · -- the call returned: no machine step, and the model's state is the same
    have e : segTo cx σ0 T sc 4 m0 pin a w c i b s = s :=
      pSegs_held (by omega) (by rw [← callRow_task h hps hcx w i]; exact h4.place)
    rw [e]
    exact .done _ (.inr (.inr (hH.mono fun hA ↦ ⟨callAt_ret hb h4, hA.2⟩)))

/-- **The field `stable` at each boundary, for a list of another claim's steps** (`OtherSteps`): the premises are on the
memory `M'` after all of them. -/
theorem pubCall_stable (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S) {σp : RtState}
    {dp : MachineData} (hps : PinStart rt σ0 T pool wp cell 4 sc m0 pin σp dp) (hcx : KeepCtx cx T 4 m0 msg)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, keepArena σ0 T sc 4 m0 pin (a + BitVec.ofNat 64 i)) (hF : Absorb.fsz ≤ Ss)
    (c : Claim) (i : Nat) (σ : RtState) (m : MachineData) (b : Nat) (st : MachineState)
    (s s' : DataMem × (Claim → MLoc)) (M' : DataMem) :
    pubCall rt Ss Sc Sx S0 σ0 T sc m0 msg pin cx a ka ki kq w c i σ m b st s →
    OtherSteps T (2 ^ (cx.sh.h - cx.sh.b - pin.b))
      (pSteps cx (frameAt m0 1344) pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 4 m0).cut
        (keepArena σ0 T sc 4 m0 pin) (fun _ ↦ a) (winTask cx pin w)) c s s' →
    readPRepAt cx σ0 T sc 4 m0 pin a w M' s' →
    KeptOff (readJobP cx σ0 T sc 4 m0 msg pin a).Fresh st.data.dmem M' →
    (∀ q, scratchRet m Ss q ∨ InRange (reg m .rdx) (8 * (callRows cx m0 msg pin w i).length) q →
      M'.get? q = st.data.dmem.get? q) →
    (∀ σ₀, RtAt rt σ₀ st.data.dmem → (∀ b ∈ readHeap 4 m0 pin st.data.dmem, b ∈ σ₀.live) →
      ∃ σ₁, RtAt rt σ₁ M' ∧ (∀ b ∈ readHeap 4 m0 pin M', b ∈ σ₁.live) ∧
        (∀ q, σ₁.own q → σ₀.own q ∨ ¬ (scratchRet m Ss q ∨
          InRange (reg m .rdx) (8 * (callRows cx m0 msg pin w i).length) q ∨
          JobByte (readJ m0 4 pin) (readHeap 4 m0 pin) st.data.dmem q)) ∧
        RtFresh (readJobP cx σ0 T sc 4 m0 msg pin a) σ₁ M' ∧
        ∀ b ∈ readHeap 4 m0 pin M', b ∈ readHeap 4 m0 pin st.data.dmem ∨
          ∀ q, InRange b.1 b.2 q → ¬ (scratchRet m Ss q ∨
            InRange (reg m .rdx) (8 * (callRows cx m0 msg pin w i).length) q)) →
    pubCall rt Ss Sc Sx S0 σ0 T sc m0 msg pin cx a ka ki kq w c i σ m b ⟨{ st.data with dmem := M' }, st.pc⟩ s' := by
  intro hH hstep hM hkept hk hrt
  refine hH.stable hM fun hM ↦ ?_
  have hA := hH.base.1
  have hA' : callAt rt Ss Sc Sx S0 σ0 T sc m0 msg pin cx a ka ki kq w c i m b
      ⟨{ st.data with dmem := M' }, st.pc⟩ s' := by
    match b, hA with
    | 0, hA => exact sinkAt0_stable h hS hps hcx hfa c i σ m st s s' M' hA hstep hM hkept hk hrt
    | 1, hA => exact sinkAt1_stable h hS hps hcx hfa c i σ m st s s' M' hA hstep hM hkept hk hrt
    | 2, hA => exact sinkAt2_stable h hS hps hcx hfa c i σ m st s s' M' hA hstep hM hkept hk hrt
    | b + 3, hA => exact sinkAtX_stable h hS hps hF c i σ m st s s' M' hA hstep hM hkept hk hrt
  exact ⟨hA', callAt_offStable h hS hps hA hH.base.2 hA' fun σ₀ h1 h2 ↦
    let ⟨σ₁, h3, h4, _, _, h5⟩ := hrt σ₀ h1 h2
    ⟨σ₁, h3, h4, h5⟩⟩

/-- **The four fields at all boundaries**, from the runs after boundary `1` (`LaterSeg`) and the bound of the writes. -/
theorem callFields_of {kc kf : Nat}
    (hpc : NativeRustcX64.Placed ProverX64V3Clmul.Whir.Closure0Closure0.code kc)
    (hpa : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code ka)
    (hpi : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleProgressClosure0.code ki)
    (hpf : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleProgressClosure02.code kf)
    (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S) {σp : RtState} {dp : MachineData}
    (hps : PinStart rt σ0 T pool wp cell 4 sc m0 pin σp dp) (hRI : ReadImage m0) (hcx : KeepCtx cx T 4 m0 msg)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, keepArena σ0 T sc 4 m0 pin (a + BitVec.ofNat 64 i))
    (hbc : rt.budget ≤ Sc) (hSs : OnceInit.initStack Sc + Absorb.fsz ≤ Ss)
    (hsub : ∀ (c : Claim) (i : Nat) (σ : RtState) (m : MachineData) (b : Nat) (s : DataMem × (Claim → MLoc))
      (q : BitVec 64), 2 ≤ b → lw c i σ m b s q → arriveWr Ss m0 pin m q)
    (hseg : LaterSeg rt Ss Sc Sx S0 σ0 T sc m0 msg pin cx a ka ki kq w lr lw) :
    CallFields rt Ss Sc Sx S0 σ0 T sc m0 msg pin cx a ka ki kq w lr lw := by
  have hF : Absorb.fsz ≤ Ss := by omega
  have hlen : ∀ c i, segCount cx σ0 T sc 4 m0 pin a w c i = 67 := fun c i ↦
    pSegs_length_eq cx (frameAt m0 1344) pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 4 m0).cut
      (keepArena σ0 T sc 4 m0 pin) (fun _ ↦ a) (winTask cx pin w) c i
  refine ⟨fun c i σ m b st s hH ↦ hH.rep (callAt_rep hH.base.1), fun c i σ m b st s σ₀ hb hH hsees ↦ ?_,
    fun c i σ m b st s s' M' hH hstep ↦
      pubCall_stable h hS hps hcx hfa hF c i σ m b st s s' M' hH (otherSteps_one hstep),
    fun c i σ m st s hH ↦ ?_⟩
  · rw [hlen c i] at hb
    match b, hb, hH with
    | 0, _, hH =>
      have h0 : SinkAt0 rt Ss σ0 T sc 4 m0 msg pin cx a w c i m st s := hH.base.1
      exact pubCall_run_low h hS hps σ (b := 0 + 1) (by decide)
        (sinkAt0_segH hpc hpa hpi hpf h hS hRI hps hcx hfa hbc hSs (hH.mono And.left) hsees
          (fun q hq ↦ (h0.sets h hS hRI hps hfa q).1.mp hq) fun q hq ↦ (h0.sets h hS hRI hps hfa q).2.mp hq)
    | 1, _, hH =>
      have h1 : SinkAt1 rt Ss Sc σ0 T sc 4 m0 msg pin cx a ka ki w c i m st s := hH.base.1
      exact pubCall_run_low h hS hps σ (b := 1 + 1) (by decide)
        (sinkAt1_segH hpc hpa hpi h hS hRI hps hcx hfa hF (fun _ hq ↦ ctrWords_in hq) (hH.mono And.left) hsees
          fun q hq ↦ (sinkAt1_sets h1 h hS hRI hps hfa q).1.mp hq)
    | b + 2, hb, hH => exact pubCall_later h hS hps hcx hfa hsub hseg σ (by omega) hb hH hsees
  · have hA := hH.base.1
    rw [hlen c i] at hA
    have hX : SinkAtX rt Ss Sx S0 σ0 T sc m0 msg pin cx a ka kq w c i m 67 st s := hA
    exact sinkRet_done (sinkAtX_last hX)

/-! ## The other fields -/

/-- **The field `wrIn`** at each boundary, from the bound of the writes after boundary `1`. -/
theorem sinkWr_all
    (hsub : ∀ (c : Claim) (i : Nat) (σ : RtState) (m : MachineData) (b : Nat) (s : DataMem × (Claim → MLoc))
      (q : BitVec 64), 2 ≤ b → lw c i σ m b s q → arriveWr Ss m0 pin m q) (c : Claim) (i : Nat) (σ : RtState)
    (m : MachineData) (b : Nat) (s : DataMem × (Claim → MLoc)) (q : BitVec 64)
    (hq : sinkWr Ss m0 lw c i σ m b s q) :
    JobByte (readJ m0 4 pin) (readHeap 4 m0 pin) s.1 q ∨ scratchRet m Ss q ∨
      ((readJobP cx σ0 T sc 4 m0 msg pin a).Fresh q ∧ ¬ HeapAt (readHeap 4 m0 pin) s.1 q) := by
  by_cases hb : b < 2
  · exact sinkWr_in c i σ m hb s q hq
  · obtain ⟨k, rfl⟩ : ∃ k, b = k + 2 := ⟨b - 2, by omega⟩
    rcases hsub c i σ m (k + 2) s q (by omega) hq with hs | hn
    · exact Or.inr (Or.inl hs)
    · exact Or.inl (Or.inl (buffer_job hn))

/-- **The field `excl`** at each two boundaries: `segs_excl_hole` at `0` and `1` off the `OnceLock`, and the two open
premises. -/
theorem sinkSets_excl
    (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S) {σp : RtState} {dp : MachineData}
    (hps : PinStart rt σ0 T pool wp cell 4 sc m0 pin σp dp) (ha : ∀ q, InRange a cx.G0 q → InHole q)
    (honce : OnceExcl rt Ss Sc Sx S0 σ0 T sc m0 msg pin cx a ka ki kq w lr lw O)
    (hopen : LaterOpen rt Ss Sc Sx S0 σ0 T sc m0 msg pin cx a ka ki kq w lr lw O) (c c' : Claim) (i i' : Nat)
    (σ σ' : RtState) (m m' : MachineData) (b b' : Nat) (st st' : MachineState) (s : DataMem × (Claim → MLoc))
    (q : BitVec 64) (hcc : Concurrent c c')
    (hA : pubCall rt Ss Sc Sx S0 σ0 T sc m0 msg pin cx a ka ki kq w c i σ m b st s)
    (hA' : pubCall rt Ss Sc Sx S0 σ0 T sc m0 msg pin cx a ka ki kq w c' i' σ' m' b' st' s)
    (hw : sinkWr Ss m0 lw c i σ m b s q) (hj : JobByte (readJ m0 4 pin) (readHeap 4 m0 pin) s.1 q)
    (hO : ¬ InWords O q) :
    ¬ sinkRd Ss m0 lr c' i' σ' m' b' s q ∧ ¬ sinkWr Ss m0 lw c' i' σ' m' b' s q := by
  by_cases hbb : 2 ≤ b ∨ 2 ≤ b'
  · exact hopen.excl c c' i i' σ σ' m m' b b' st st' s q hbb hcc hA hA' hw hj hO
  have hb : b < 2 := by omega
  have hb' : b' < 2 := by omega
  have hat := callAt_seg σ hb hA.base.1
  by_cases ho : InRange (off (frameAt m0 1344) 288) 24 q
  · match b, hb, hA, hw, hat with
    | 0, _, hA, _, _ => exact honce c c' i i' σ σ' m m' b' st st' s q hb' hcc hA hA' ho hO
    | 1, hb, _, hw, hat =>
      -- at boundary `1` the call writes its stack only, which has no byte of the header
      have hs : scratchRet m Ss q := hw
      exact absurd (readJ_hdr (lanes := 4) (pin := pin) (hdr_of_sub (o := mbFlagsPtr) (n := 24) (by decide) ho))
        (segAt_stack hb hat hs).1
  · exact segs_excl_hole h hS hps ha hb hb' hat hA.place hA.off hw hj ho

/-! ## The assembly -/

/-- **`SinkCodeStepsOff InHole` for the published job on the window `w`**, from what is open: the facts of the sets
after boundary `1` (`LaterOpen`) and the exclusion on the `OnceLock` (`OnceExcl`). -/
theorem sinkCodeStepsOff_of_open {kc kf : Nat}
    (hpc : NativeRustcX64.Placed ProverX64V3Clmul.Whir.Closure0Closure0.code kc)
    (hpa : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code ka)
    (hpi : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleProgressClosure0.code ki)
    (hpf : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleProgressClosure02.code kf)
    (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S) {σp : RtState} {dp : MachineData}
    (hps : PinStart rt σ0 T pool wp cell 4 sc m0 pin σp dp) (hRI : ReadImage m0) (hcx : KeepCtx cx T 4 m0 msg)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, keepArena σ0 T sc 4 m0 pin (a + BitVec.ofNat 64 i))
    (ha : ∀ q, InRange a cx.G0 q → InHole q) (hbc : rt.budget ≤ Sc) (hSs : OnceInit.initStack Sc + Absorb.fsz ≤ Ss)
    (hopen : LaterOpen rt Ss Sc Sx S0 σ0 T sc m0 msg pin cx a ka ki kq w lr lw O)
    (honce : OnceExcl rt Ss Sc Sx S0 σ0 T sc m0 msg pin cx a ka ki kq w lr lw O) :
    SinkCodeStepsOff InHole Host.exe rt Ss (keepSink m0) (readJobP cx σ0 T sc 4 m0 msg pin a) (readJ m0 4 pin)
      (readHeap 4 m0 pin) T (2 ^ (cx.sh.h - cx.sh.b - pin.b)) (keepArgs m0 msg pin.b w pin.buf).firstRow cx.sh.b
      (blockRows (codeLogOf m0) (proveCommitLoc.rate m0) (rwOf m0) cx.sh.b (keepArgs m0 msg pin.b w pin.buf).lane)
      (sinkL m0 (ctrWords m0 pin)) O
      (pSteps cx (frameAt m0 1344) pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 4 m0).cut
        (keepArena σ0 T sc 4 m0 pin) (fun _ ↦ a) (winTask cx pin w))
      (pBsteps cx (frameAt m0 1344) pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 4 m0).cut
        (keepArena σ0 T sc 4 m0 pin) (fun _ ↦ a) (winTask cx pin w))
      MerkleInst.l0 (readPReady cx σ0 T sc 4 m0 msg pin a w)
      (MerkleSame (frameAt m0 1344) (keepArena σ0 T sc 4 m0 pin) (keepFree T sc))
      (readPRepAt cx σ0 T sc 4 m0 pin a w) (mBl (winTask cx pin w)) (sinkRd Ss m0 lr) (sinkWr Ss m0 lw)
      (pSegs cx (frameAt m0 1344) pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 4 m0).cut
        (keepArena σ0 T sc 4 m0 pin) (fun _ ↦ a) (winTask cx pin w))
      (pubCall rt Ss Sc Sx S0 σ0 T sc m0 msg pin cx a ka ki kq w) := by
  have F := callFields_of (lr := lr) (lw := lw) (S0 := S0) (kq := kq) (w := w) hpc hpa hpi hpf h hS hps hRI hcx hfa hbc
    hSs hopen.wrSub hopen.seg
  exact sinkCodeStepsOff_mk (readPRepAt_init h hS hps hcx a w) (readPRepAt_readsH w) (readPRepAt_finalH w)
    (pSplit cx (frameAt m0 1344) pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 4 m0).cut
      (keepArena σ0 T sc 4 m0 pin) (fun _ ↦ a) (winTask cx pin w))
    (mBl0 (winTask cx pin w))
    (pFlat cx (frameAt m0 1344) pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 4 m0).cut
      (keepArena σ0 T sc 4 m0 pin) (fun _ ↦ a) (winTask cx pin w))
    (fun c i σ m s h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 ↦ pubCall_of_low h hS hps σ (b := 0) (by decide)
      (sinkAt0_startH c i σ m s h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12))
    F.rep F.seg (sinkWr_all hopen.wrSub) (sinkSets_excl h hS hps ha honce hopen)
    (fun c i σ m b st s q hA hq ↦ by
      by_cases hb : b < 2
      · exact segs_atomicOnly h hS hps hfa (fun _ hq ↦ ctrWords_in hq) c i σ m hb st s q (callAt_seg σ hb hA.base.1) hq
      · obtain ⟨k, rfl⟩ : ∃ k, b = k + 2 := ⟨b - 2, by omega⟩
        exact hopen.atomicOnly c i σ m (k + 2) st s q (by omega) hA hq)
    (fun c i σ m b st s s' q hA hstep ↦ by
      by_cases hb : b < 2
      · exact sinkSets_keep c i σ m hb s s' q
      · obtain ⟨k, rfl⟩ : ∃ k, b = k + 2 := ⟨b - 2, by omega⟩
        exact hopen.keep c i σ m (k + 2) st s s' q (by omega) hA hstep)
    F.stable F.done

/-- **The premise of `pubWinAdmissible` from what is open**: `WinRealizedOff InHole`, with the words `sinkL`. -/
theorem winRealizedOff_of_open {kc kf : Nat}
    (hpc : NativeRustcX64.Placed ProverX64V3Clmul.Whir.Closure0Closure0.code kc)
    (hpa : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code ka)
    (hpi : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleProgressClosure0.code ki)
    (hpf : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleProgressClosure02.code kf)
    (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S) {σp : RtState} {dp : MachineData}
    (hps : PinStart rt σ0 T pool wp cell 4 sc m0 pin σp dp) (hRI : ReadImage m0) (hcx : KeepCtx cx T 4 m0 msg)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, keepArena σ0 T sc 4 m0 pin (a + BitVec.ofNat 64 i))
    (ha : ∀ q, InRange a cx.G0 q → InHole q) (hbc : rt.budget ≤ Sc) (hSs : OnceInit.initStack Sc + Absorb.fsz ≤ Ss)
    (hOa : AlignedWords O) (hopen : LaterOpen rt Ss Sc Sx S0 σ0 T sc m0 msg pin cx a ka ki kq w lr lw O)
    (honce : OnceExcl rt Ss Sc Sx S0 σ0 T sc m0 msg pin cx a ka ki kq w lr lw O) :
    WinRealizedOff InHole rt Ss σ0 T sc 4 m0 msg cx pin a w :=
  ⟨sinkL m0 (ctrWords m0 pin), O, sinkL_ctr_aligned hps, hOa, _, _, _, _, _, _, _,
    sinkCodeStepsOff_of_open hpc hpa hpi hpf h hS hps hRI hcx hfa ha hbc hSs hopen honce⟩

end

end

#guard_axioms sinkCodeStepsOff_mk
#guard_axioms readPRepAt_readsH
#guard_axioms readPRepAt_finalH
#guard_axioms buffer_conflict
#guard_axioms onceExcl_of_words
#guard_axioms laterSeg_of_sets
#guard_axioms pubCall_stable
#guard_axioms callFields_of
#guard_axioms sinkWr_all
#guard_axioms sinkSets_excl
#guard_axioms sinkCodeStepsOff_of_open
#guard_axioms winRealizedOff_of_open

end ProverAsm.Commit.X64.Keep
