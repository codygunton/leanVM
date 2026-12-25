module

public import ProverX64V3Clmul.Ntt.Transform.ValHoSteps

/-!
# The hand-over's trampoline: its own code's part and the sink's part

`Call.HoTramp` (`ValHoSteps`) asks for the route's own realization `w` of the sink's claims' steps
(`SinkCodeStepsOff`) and a trampoline's own code `o` meeting all of `StepsKit.TrampSteps`' fields. Some of these fields
constrain the sink's sets and segments (`w.Rd`, `w.Wr`, `w.At`, `w.segs`) beyond what `SinkCodeStepsOff` states, so the
trampoline's code gives them for no arbitrary `w`. This module splits `TrampSteps` in two:

- `TrampOwnPart`: the fields that speak only of the trampoline's own code and of the sink's boundaries as
  `SinkCodeStepsOff` gives them (`init`, `final`, `poolE`, `poolJ`, `privPool`, `start`, `own`, `ret`,
  `stableOwn`, `exclOwn` on pairs of the own code's points, `keepOwn`, `atomicOwn`, `accPool` at the own code's
  points);
- `TrampSinkPart`: the fields that need facts of the sink's side which `SinkCodeStepsOff` does not give:
  - `carry`, `stableCall`: pending the decision on `SinkCodeSteps` (`drafts/sinkcodesteps-segrt.diff`, HELD:
    the carried runtime state `segRt`; owner the sink's provider);
  - `callSets` (the call's sets fixed by the call's context), `exclCall` (`exclOwn` on a pair with a call's
    point), `accCall` (`accPool` at a call's point): `SinkCodeStepsOff` bounds the sink's `Wr` (`wrIn`) but not its
    `Rd`, and lets both depend on the call's entry machine. A sink's sets enlarged by bytes off its job's bytes
    and off the atomic words still meet `SinkCodeStepsOff`, and then these fields fail. The draft
    `sinkcodesteps-segrt.diff` does not add such a bound either (its `excl`, `keep`, `atomicOnly`, `accPool`
    hunks only add the carried state). They wait on the same decision, extended by a bound of the sink's sets.

`TrampSteps.of_parts` puts the two parts back together. `Call.HoTramp.of_parts`: the hand-over's `HoTramp` from
an own code `own w` for each realization `w`, its own part (`Call.HoTrampOwn`, for any `w`) and its sink part
(`Call.HoTrampSink`, for the route's `w`, OPEN, the decision above).

Both take `ClaimsPlaced` (gap F3, held draft for the operator): `TrampOwnPart.start` reads that the claim's stack
is inside `drain`'s scratch stack, which `CodeSteps.start` does not state. `ClaimsPlaced` asks it of every entry
that `CodeSteps.start` admits, so it does not hold of a memory with another free mapped region of the stack's size:
it names what the statement lacks, it is no fact a caller can prove. The draft adds the placement to
`CodeSteps.start`'s premises, and `ClaimsPlaced` goes.

OPEN, no race evidence yet: `TrampOwnPart.exclOwn`, `TrampSinkPart.exclCall` and the guarantee for the other claims
(`Others`) ask only of claims whose stacks are apart (`StacksApart`). With both stacks inside `drain`'s scratch stack
that is false for `S` above 112, so together with `ClaimsPlaced` these parts are vacuous. The byte forms that replace
them, of any two claims, are proved of the own code in `ValHoOwnPart` (`Call.hoOwn_exclOwn`, `Call.hoOwn_own`) and of
the sink's calls in `ValHoSinkPart` (`Call.hoOwn_exclCall`, `Call.hoOwn_carry`); the structures change with
`CodeSteps`' text.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 hiding rcAddr
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.TransformJobs LeanVM.Parameters ProverX64V3Clmul.DispKit
open ProverX64V3Clmul.Runtime.StepsKit ProverAsm.Contract.Commit.SinkRealized

@[expose] public section

section
variable [Host]

/-- A point of a claim that is not a boundary of a call. -/
def NotCall (p : Pt) : Prop := ∀ i b, p ≠ .call i b

/-- **The claims' stacks are inside `drain`'s scratch stack**, for every claim's entry that `CodeSteps.start` admits
(gap F3, see the module doc: a held draft makes it a premise of `CodeSteps.start`). -/
def ClaimsPlaced (S T : Nat) (tbs : Nat → BitVec 64) (off : Nat) (job : Job) (cell : BitVec 64)
    (J : BitVec 64 → Prop) (σ : RtState) (lines : Nat → BitVec 64 × Nat)
    (H : DataMem → List (BitVec 64 × Nat)) (m : MachineData) : Prop :=
  ∀ c m0, ClaimOf T job.tasks c → ClaimPre S job cell (fun _ ↦ True) J (fun _ _ ↦ True) c m0 →
    (∀ q, scratchRet m0 S q → OffRt σ T tbs off lines q) →
    (∀ b ∈ H m0.dmem, ∀ q, InRange b.1 b.2 q → ¬ scratchRet m0 S q) →
    ∀ q, scratchRet m0 S q → scratch m (S + drainFrame) q

/-- **The trampoline's own part of `TrampSteps`** (`TrampSteps`' fields but `sk`, `carry`, `stableCall`,
`callSets`, and `exclOwn` and `accPool` only at the own code's points; `start` with the claim's stack inside
`drain`'s scratch stack, `ClaimsPlaced`), and the job's heap's blocks where the representation holds (`heapOk`, which
`SinkTramp` asks). -/
structure TrampOwnPart (rt : Runtime) (S T : Nat) (tbs : Nat → BitVec 64) (off : Nat) (job : Job)
    (cell : BitVec 64) (L : DataMem → List (BitVec 64 × Nat)) (O : List (BitVec 64 × Nat)) {Loc : Type}
    (steps : Claim → List (DataMem × Loc → DataMem × Loc)) (l0 : Claim → Loc)
    (Same : DataMem → DataMem → Prop) (Inv : DataMem → Prop) (J : BitVec 64 → Prop)
    (Ready : Claim → DataMem → Prop) (Free : BitVec 64 → Prop) (σ : RtState)
    (lines : Nat → BitVec 64 × Nat) (H : DataMem → List (BitVec 64 × Nat)) (m : MachineData)
    (Ss : Nat) (sink : Sink) (j : SinkJob) (Js : BitVec 64 → Prop) (first k : Nat) (blk : Nat → List K)
    (Pre : DataMem → Prop) (w : SinkW Loc) (o : Own Loc) : Prop where
  init : Pre m.dmem ∧ o.E m.dmem (m.dmem, l0)
  final : ∀ M s, w.Rep M s → o.E M s → ∃ d σ' lines', Same d s.1 ∧
    SameOutside d M (fun q ↦ scratch m (S + drainFrame) q ∨
      InRange (reg m .rdi + BitVec.ofNat 64 poolCounter) 8 q ∨ Free q ∨
      (RtMem σ T lines m.dmem q ∧ ¬ NewLive σ σ' T lines lines' q)) ∧
    RtStep rt T tbs off σ lines σ' lines' m { m with dmem := M } ∧ JobHeap σ' T tbs off lines' H M
  heapOk : ∀ M s, w.Rep M s → o.E M s → HeapOk (H m.dmem) σ T lines (H M)
  poolE : ∀ M M' s, o.E M s → Kept M M' →
    SameOutside M M' (fun q ↦ scratch m (S + drainFrame) q ∨
      InRange (reg m .rdi + BitVec.ofNat 64 poolCounter) 8 q) → o.E M' s
  poolJ : ∀ M s q, o.E M s → JobByte Js H M q →
    ¬ (scratch m (S + drainFrame) q ∨ InRange (reg m .rdi + BitVec.ofNat 64 poolCounter) 8 q)
  privPool : ∀ c m0 q, o.Priv c m0 q → ¬ InRange (reg m .rdi + BitVec.ofNat 64 poolCounter) 8 q
  start : ∀ c m0 s, ClaimOf T job.tasks c → ClaimPre S job cell (fun _ ↦ True) J (fun _ _ ↦ True) c m0 →
    (∀ q, scratchRet m0 S q → OffRt σ T tbs off lines q) →
    (∀ b ∈ H m0.dmem, ∀ q, InRange b.1 b.2 q → ¬ scratchRet m0 S q) →
    (∀ q, scratchRet m0 S q → scratch m (S + drainFrame) q) →
    Rep w o m0.dmem s → s.2 c = l0 c → Inv s.1 → Ready c s.1 → o.Mid c m0 c.start ⟨m0, job.entry⟩ s
  own : ∀ c m0 i st s, c.start ≤ i → i ≤ c.stop → o.Mid c m0 i st s →
    w.Bl c i (s.2 c) → Rep w o st.data.dmem s →
    Eventually (SegStepIn Host.exe rt (o.Rd c m0 i s) (o.Wr c m0 i s))
      (fun st₁ ↦ AtStop st₁ ∨ (Others o S c m0 st st₁ ∧ Kept st.data.dmem st₁.data.dmem ∧
        (∀ q, JobByte Js H st.data.dmem q → st₁.data.dmem.get? q = st.data.dmem.get? q) ∧
        o.E st₁.data.dmem s ∧
        ((i < c.stop ∧ ClaimOf T job.tasks c ∧ st₁.pc = sink.entry ∧ ∃ σc, o.Call c m0 i σc st₁.data ∧
            o.Kf c m0 i st₁.data st₁.data.dmem s ∧
            SinkCallAt rt Ss sink Js H σc (first + i * 2 ^ k) (blk (first + i * 2 ^ k)) st₁.data ∧
            RtFresh j σc st₁.data.dmem ∧ (∀ q, scratchRet st₁.data Ss q → ¬ j.Fresh q) ∧ j.Inv s.1 ∧
            j.Pre (first + i * 2 ^ k) (blk (first + i * 2 ^ k)) s.1 ∧
            ¬ j.Done s.1 (first + i * 2 ^ k) ∧
            j.Fits k (first + i * 2 ^ k) (blk (first + i * 2 ^ k)).length s.1) ∨
          (i = c.stop ∧ st₁.pc = retOf m0 ∧ rspOf st₁.data = rspOf m0 + 8#64 ∧ Saved m0 st₁.data ∧
            st₁.data.df = false)))) st
  ret : ∀ c m0 i σc m1 st s, c.start ≤ i → i < c.stop → o.Call c m0 i σc m1 →
    w.At c i σc m1 (w.segs c i).length st s → o.Kf c m0 i m1 st.data.dmem s → o.E st.data.dmem s →
    o.Mid c m0 (i + 1) st s
  stableOwn : ∀ c m0 i st s s' M', c.start ≤ i → i ≤ c.stop → o.Mid c m0 i st s → w.Bl c i (s.2 c) →
    Rep w o st.data.dmem s → OtherStep T job.tasks steps c s s' → Rep w o M' s' →
    Kept st.data.dmem M' → (∀ q, o.Priv c m0 q → M'.get? q = st.data.dmem.get? q) →
    (∀ σ, RtAt rt σ st.data.dmem → (∀ b ∈ H st.data.dmem, b ∈ σ.live) →
      ∃ σ', RtAt rt σ' M' ∧ (∀ b ∈ H M', b ∈ σ'.live) ∧
        ∀ q, σ'.own q → σ.own q ∨ ¬ (o.Priv c m0 q ∨ J q ∨ ∃ b ∈ H st.data.dmem, InRange b.1 b.2 q)) →
    o.Mid c m0 i ⟨{ st.data with dmem := M' }, st.pc⟩ s'
  exclOwn : ∀ c c' m0 m0' p p' st st' s q, NotCall p → NotCall p' → Concurrent c c' → StacksApart S m0 m0' →
    Valid w c p → Valid w c' p' → AtP w o c m0 p st s → AtP w o c' m0' p' st' s → WrP w o c m0 p s q →
    ¬ RtMem σ T lines m.dmem q → ¬ Free q → ¬ InWords O q →
    ¬ RdP w o c' m0' p' s q ∧ ¬ WrP w o c' m0' p' s q
  keepOwn : ∀ c m0 i st s s' q, c.start ≤ i → i ≤ c.stop → o.Mid c m0 i st s →
    OtherStep T job.tasks steps c s s' →
    (o.Rd c m0 i s q → o.Rd c m0 i s' q) ∧ (o.Wr c m0 i s q → o.Wr c m0 i s' q)
  atomicOwn : ∀ c m0 i st s q, c.start ≤ i → i ≤ c.stop → o.Mid c m0 i st s → o.Rd c m0 i s q ∨ o.Wr c m0 i s q →
    ¬ InWords (L st.data.dmem) q
  accOwn : ∀ c m0 p s q, NotCall p → Valid w c p → RdP w o c m0 p s q ∨ WrP w o c m0 p s q →
    ¬ InRange (reg m .rdi + BitVec.ofNat 64 poolCounter) 8 q

/-- **The sink's part of `TrampSteps`** (OPEN, see the module doc): `carry` and `stableCall` (pending the
`SinkCodeSteps` decision, `drafts/sinkcodesteps-segrt.diff`), `callSets`, and `exclOwn` and `accPool` at a call's
points (`exclCall`, `accCall`: a bound of the sink's sets, which `SinkCodeStepsOff` does not state). -/
structure TrampSinkPart (rt : Runtime) (S T : Nat) (job : Job) (L : DataMem → List (BitVec 64 × Nat))
    (O : List (BitVec 64 × Nat)) {Loc : Type} (steps : Claim → List (DataMem × Loc → DataMem × Loc))
    (J : BitVec 64 → Prop) (Free : BitVec 64 → Prop) (σ : RtState) (lines : Nat → BitVec 64 × Nat)
    (H : DataMem → List (BitVec 64 × Nat)) (m : MachineData) (Js : BitVec 64 → Prop) (w : SinkW Loc)
    (o : Own Loc) : Prop where
  carry : ∀ c m0 i σc m1 b st s, c.start ≤ i → i < c.stop →
    b < (w.segs c i).length → o.Call c m0 i σc m1 → w.At c i σc m1 b st s → o.Kf c m0 i m1 st.data.dmem s →
    o.E st.data.dmem s →
    let s' := runSteps (((w.segs c i).getD b []).map (liftStep c)) s
    let Q := fun st₂ : MachineState ↦ w.At c i σc m1 (b + 1) st₂ s' ∧ o.Kf c m0 i m1 st₂.data.dmem s' ∧
      o.E st₂.data.dmem s' ∧ Others o S c m0 st st₂
    Eventually (SegStepIn Host.exe rt (w.Rd c i σc m1 b s) (w.Wr c i σc m1 b s))
      (fun st₁ ↦ AtStop st₁ ∨
        (b + 1 < (w.segs c i).length ∧ AtomicAt Host.exe (L st₁.data.dmem) st₁ ∧ step1 Host.exe st₁ Q) ∨
        Q st₁) st
  stableCall : ∀ c m0 i σc m1 b st s s' M', c.start ≤ i → i < c.stop → b < (w.segs c i).length →
    o.Call c m0 i σc m1 → w.At c i σc m1 b st s → o.Kf c m0 i m1 st.data.dmem s → o.E st.data.dmem s →
    OtherStep T job.tasks steps c s s' → Rep w o M' s' →
    Kept st.data.dmem M' → (∀ q, o.Priv c m0 q → M'.get? q = st.data.dmem.get? q) →
    (∀ σ, RtAt rt σ st.data.dmem → (∀ b ∈ H st.data.dmem, b ∈ σ.live) →
      ∃ σ', RtAt rt σ' M' ∧ (∀ b ∈ H M', b ∈ σ'.live) ∧
        ∀ q, σ'.own q → σ.own q ∨ ¬ (o.Priv c m0 q ∨ J q ∨ ∃ b ∈ H st.data.dmem, InRange b.1 b.2 q)) →
    o.Kf c m0 i m1 M' s' ∧ w.At c i σc m1 b ⟨{ st.data with dmem := M' }, st.pc⟩ s'
  callSets : ∀ c m0 i σ₁ m1 σ₂ m2, o.Call c m0 i σ₁ m1 → o.Call c m0 i σ₂ m2 → ∀ b s q,
    (w.Rd c i σ₁ m1 b s q → w.Rd c i σ₂ m2 b s q) ∧ (w.Wr c i σ₁ m1 b s q → w.Wr c i σ₂ m2 b s q)
  exclCall : ∀ c c' m0 m0' p p' st st' s q, ¬ (NotCall p ∧ NotCall p') → Concurrent c c' →
    StacksApart S m0 m0' →
    Valid w c p → Valid w c' p' → AtP w o c m0 p st s → AtP w o c' m0' p' st' s → WrP w o c m0 p s q →
    ¬ RtMem σ T lines m.dmem q → ¬ Free q → ¬ InWords O q →
    ¬ ((∃ i b, p = .call i b) ∧ (∃ i b, p' = .call i b) ∧ JobByte Js H s.1 q) →
    ¬ RdP w o c' m0' p' s q ∧ ¬ WrP w o c' m0' p' s q
  accCall : ∀ c m0 i b s q, Valid w c (.call i b) → RdP w o c m0 (.call i b) s q ∨ WrP w o c m0 (.call i b) s q →
    ¬ InRange (reg m .rdi + BitVec.ofNat 64 poolCounter) 8 q

variable {rt : Runtime} {S T : Nat} {tbs : Nat → BitVec 64} {off : Nat} {job : Job} {cell : BitVec 64}
  {L : DataMem → List (BitVec 64 × Nat)} {O : List (BitVec 64 × Nat)} {Loc : Type}
  {steps : Claim → List (DataMem × Loc → DataMem × Loc)} {l0 : Claim → Loc}
  {Same : DataMem → DataMem → Prop} {Inv : DataMem → Prop} {J : BitVec 64 → Prop}
  {Ready : Claim → DataMem → Prop} {Free : BitVec 64 → Prop} {σ : RtState}
  {lines : Nat → BitVec 64 × Nat} {H : DataMem → List (BitVec 64 × Nat)} {m : MachineData}
  {Ss : Nat} {sink : Sink} {j : SinkJob} {Js : BitVec 64 → Prop} {first k : Nat} {blk : Nat → List K}
  {Pre : DataMem → Prop} {w : SinkW Loc} {o : Own Loc}

/-- **`TrampSteps` from its two parts** and the sink's realization, the claims' stacks placed (`ClaimsPlaced`). -/
theorem TrampSteps.of_parts
    (sk : SinkCodeStepsOff Host.exe rt Ss sink j Js H T job.tasks first k blk L O steps w.bsteps l0 Pre Same w.Rep
      w.Bl w.Rd w.Wr w.segs w.At)
    (ho : TrampOwnPart rt S T tbs off job cell L O steps l0 Same Inv J Ready Free σ lines H m Ss sink j Js first k
      blk Pre w o)
    (hs : TrampSinkPart rt S T job L O steps J Free σ lines H m Js w o)
    (hpl : ClaimsPlaced S T tbs off job cell J σ lines H m) :
    TrampSteps rt S T tbs off job cell L O steps l0 Same Inv J Ready Free σ lines H m Ss sink j Js first k blk Pre
      w o where
  sk := sk
  init := ho.init
  final := ho.final
  poolE := ho.poolE
  poolJ := ho.poolJ
  privPool := ho.privPool
  start := fun c m0 s hcl hcp hoff hh ↦ ho.start c m0 s hcl hcp hoff hh (hpl c m0 hcl hcp hoff hh)
  own := ho.own
  carry := hs.carry
  ret := ho.ret
  stableOwn := ho.stableOwn
  stableCall := hs.stableCall
  callSets := hs.callSets
  exclOwn := fun c c' m0 m0' p p' st st' s q hcc hsa hv hv' ha ha' hw hrt hfr hO hj ↦ by
    by_cases hn : NotCall p ∧ NotCall p'
    · exact ho.exclOwn c c' m0 m0' p p' st st' s q hn.1 hn.2 hcc hsa hv hv' ha ha' hw hrt hfr hO
    · exact hs.exclCall c c' m0 m0' p p' st st' s q hn hcc hsa hv hv' ha ha' hw hrt hfr hO hj
  keepOwn := ho.keepOwn
  atomicOwn := ho.atomicOwn
  accPool := fun c m0 p s q hv hq ↦ by
    cases p with
    | call i b => exact hs.accCall c m0 i b s q hv hq
    | own i => exact ho.accOwn c m0 (.own i) s q (fun _ _ h ↦ Pt.noConfusion h) hv hq
    | ret => exact ho.accOwn c m0 .ret s q (fun _ _ h ↦ Pt.noConfusion h) hv hq

end

section
variable [Host] {c : Call}

/-- **The hand-over's trampoline's own part** (to prove from `TwiddlesAdditiveNttF64Closure0.code`), for the own
code `own w` of each realization `w` of the sink's claims' steps: `TrampOwnPart` at the hand-over's job. -/
def Call.HoTrampOwn (c : Call) (Sd : Nat) (x : HoLinW) (σc : RtState) (lines : Nat → BitVec 64 × Nat)
    (m : MachineData) (own : SinkW x.Loc → Own x.Loc) : Prop :=
  ∀ w : SinkW x.Loc, SinkCodeStepsOff Host.exe c.rt c.Ss c.a.sink c.j c.J c.H c.T c.hoJob.tasks c.a.firstRow c.kL
      (blockRows c.a.N c.a.start c.a.numNtts c.kL c.a.lane) x.L x.O x.steps w.bsteps x.l0 c.preS c.j.Same w.Rep
      w.Bl w.Rd w.Wr w.segs w.At →
    TrampOwnPart c.rt Sd c.T c.sc.tbs c.sc.off c.hoJob c.cell x.L x.O x.steps x.l0 c.j.Same c.j.Inv c.hoArgs.Jc
      c.hoReady c.cellsF σc lines c.H m c.Ss c.a.sink c.j c.J c.a.firstRow c.kL
      (blockRows c.a.N c.a.start c.a.numNtts c.kL c.a.lane) c.preS w (own w)

/-- **The hand-over's trampoline's sink part** (OPEN, see the module doc: the `SinkCodeSteps` decision,
`drafts/sinkcodesteps-segrt.diff`, extended by a bound of the sink's sets): the route's own realization `w` of the
sink's claims' steps, with `TrampSinkPart` for the own code `own w`. -/
def Call.HoTrampSink (c : Call) (Sd : Nat) (x : HoLinW) (σc : RtState) (lines : Nat → BitVec 64 × Nat)
    (m : MachineData) (own : SinkW x.Loc → Own x.Loc) : Prop :=
  ∃ w : SinkW x.Loc, SinkCodeStepsOff Host.exe c.rt c.Ss c.a.sink c.j c.J c.H c.T c.hoJob.tasks c.a.firstRow c.kL
      (blockRows c.a.N c.a.start c.a.numNtts c.kL c.a.lane) x.L x.O x.steps w.bsteps x.l0 c.preS c.j.Same w.Rep
      w.Bl w.Rd w.Wr w.segs w.At ∧
    TrampSinkPart c.rt Sd c.T c.hoJob x.L x.O x.steps c.hoArgs.Jc c.cellsF σc lines c.H m c.J w (own w)

/-- **The hand-over's claims' stacks are inside `drain`'s scratch stack** (`ClaimsPlaced` at its job; gap F3). -/
def Call.HoClaimsPlaced (c : Call) (Sd : Nat) (σc : RtState) (lines : Nat → BitVec 64 × Nat) (m : MachineData) :
    Prop :=
  ClaimsPlaced Sd c.T c.sc.tbs c.sc.off c.hoJob c.cell c.hoArgs.Jc σc lines c.H m

/-- **`Call.HoTramp` from its two parts**, for the own code `own w` of the route's realization `w`. CONDITIONAL on
`Call.HoClaimsPlaced` (gap F3). -/
theorem Call.HoTramp.of_parts {Sd : Nat} {x : HoLinW} {σc : RtState} {lines : Nat → BitVec 64 × Nat}
    {m : MachineData} {own : SinkW x.Loc → Own x.Loc} (ho : c.HoTrampOwn Sd x σc lines m own)
    (hs : c.HoTrampSink Sd x σc lines m own) (hpl : c.HoClaimsPlaced Sd σc lines m) :
    c.HoTramp Sd x σc lines m :=
  let ⟨w, sk, hw⟩ := hs
  ⟨w, own w, TrampSteps.of_parts sk (ho w sk) hw hpl, (ho w sk).heapOk⟩

end

#guard_axioms TrampSteps.of_parts
#guard_axioms Call.HoTramp.of_parts

end

end ProverX64V3Clmul.Ntt.Transform
