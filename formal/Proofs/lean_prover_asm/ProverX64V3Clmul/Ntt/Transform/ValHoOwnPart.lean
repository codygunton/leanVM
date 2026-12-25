module

public import ProverX64V3Clmul.Ntt.Transform.ValHoOwn
public import ProverX64V3Clmul.Ntt.Transform.ValHoTramp

/-!
# The hand-over closure's own code: the concrete `Own` and the fields of `TrampOwnPart`

`Call.hoOwn`: the own code (`StepsKit.Own`) of the hand-over's closure (`TwiddlesAdditiveNttF64Closure0.code`, placed
at `kH`) in the dispatch that `drain` entered from `m`, the runtime at `σc` with the scratches holding `lines`, for
the sink's witnesses `x` and a run invariant `Q` of their steps (`Call.HoQ`, `ReadySteps`' witness):

- `E`: the envelope `StepsKit.Env` and `Q`;
- `Mid`: `Call.hoMid` over the model's facts `Call.hoMo` (the claim's facts `Call.HoCl` and the claim's blocks from
  `i` ready, `Call.hoReady`), and the own code's reads off the job's bytes (`Call.HoOffJob`);
- `Call`: `Call.hoCall`, the claim's facts and the sink's entry (`SinkCallAt`); `Kf`: `hoKf` and the claim's blocks
  after the call's ready in the model's state (`Call.hoReady` from `i + 1`);
- `Rd`, `Wr`, `Priv`: `Call.hoRd`, `hoWr`, `hoPriv`.

The fields of `TrampOwnPart`: `init` (`Env.init`), `final` (`Env.final`), `poolE` (`Env.frame`), `poolJ`,
`privPool`, `start` (`Call.hoOwn_start`), `own` (`Call.hoOwn_own`: the walks of `Call.ho_own`, the envelope kept,
`SinkCallAt` by `Call.ho_sinkCallAt`), `ret` (`Call.hoOwn_ret`), `stableOwn`, `exclOwn`, `keepOwn`, `atomicOwn`,
`accOwn`. They read `drain`'s entry (`Call.HoDrainAt`, `Call.HoRsOff`) and the job's facts. They are not put together
to `Call.HoTrampOwn` here: `TrampOwnPart`'s `exclOwn` and its guarantee for the other claims (`Others`) ask only of
claims whose stacks are apart (`StacksApart`), and two claims' stacks inside `drain`'s scratch stack (`Call.HoCl`)
are never apart for `Sd` above 112, so that part would be vacuous. The lemmas here say it byte by byte, of any two
claims:

- `Call.hoOwn_exclOwn`: a byte the own code writes is in no set of another claim's own code, unless it is on
  both stacks;
- `Call.hoOwn_own`: the own code changes no byte off the claim's own stack;
- `Call.hoOwn_stk`: of `drain`'s scratch stack the own code's sets hold only the claim's own stack;
- `Call.hoOwn_off`: the own code's sets hold no byte that the runtime owns and none that is unmapped.

The claim's later blocks (F5, operator's option (c), an internal fact, no statement change): `Kf` carries the
readiness of the claim's blocks from `i + 1` across block `i`'s call, so `ret` reads it from `Kf`. The sink's part
keeps it: `Call.hoReady_runSteps` across the call's own steps, from `Call.HoQOwn` (the job's fact that a claim's
block steps keep its later blocks ready; `ValHoReady` proves it for the Merkle job's block steps), and
`Call.hoReady_other` across another claim's step, from `Call.HoQ`.

Explicit gaps (reported to Agent A):
- F3 (`Call.HoClaimsPlaced`): `CodeSteps.start` does not put the claim's stack
  inside `drain`'s scratch stack, which `CodeSteps.final` needs. `TrampOwnPart.start` takes it as a premise, so the own
  part does not depend on the gap. That the scratch stack is off the counter (F4) is a fact of `drain`'s entry
  (`HoDrainAt.ctr`), which the call site proves: no gap;
- F6 (`hL`): `HoLinOk` does not bound the atomic words `L`; here they are job's bytes (`JobByte J H`, of the
  boundary's memory). The Merkle sink's flags, which its `xchgb` claims, are bytes of its heap's block, not of `J`:
  the form "in `J`" is false for the Merkle job, the form "job's bytes" is the one its producer must give.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit
open ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit.TransformJobs LeanVM.Parameters
open ProverX64V3Clmul.Runtime.StepsKit ProverAsm.Contract.Commit.SinkRealized
open ProverX64V3Clmul.Ntt.HandOver (CallW)

@[expose] public section

section
variable [Host] (c : Call) (Sd : Nat) (σc : RtState) (lines : Nat → BitVec 64 × Nat) (m : MachineData) (kH : Nat)

/-- **The claim's stack** from `m0`: off the runtime's state at `drain`'s entry, inside `drain`'s scratch stack, off
the counter and off the job's bytes. -/
def Call.ClaimStack (m0 : MachineData) : Prop :=
  ∀ q, scratchRet m0 Sd q → OffRt σc c.T c.sc.tbs c.sc.off lines q ∧ scratch m (Sd + drainFrame) q ∧ ¬ Ctr m q ∧
    ¬ c.hoArgs.Jc q

/-- **The claim's facts** the own code keeps: one of the job's claims, its stack (`Call.ClaimStack`), RSP `8` modulo
`16` at its entry. -/
def Call.HoCl (cl : Claim) (m0 : MachineData) : Prop :=
  ClaimOf c.T c.hoN cl ∧ c.ClaimStack Sd σc lines m m0 ∧ (rspOf m0).toNat % 16 = 8

/-- **The model's facts at block `i`** of a claim: the claim's facts, its blocks from `i` ready. -/
def Call.hoMo {Loc : Type} (cl : Claim) (m0 : MachineData) (i : Nat) (s : DataMem × (Claim → Loc)) : Prop :=
  c.HoCl Sd σc lines m cl m0 ∧ c.hoReady ⟨i, cl.stop, cl.worker⟩ s.1

/-- **A run invariant of the sink's witnesses' steps** (`ReadySteps`' witness `Q`). -/
def Call.HoQ (x : HoLinW) (Q : DataMem × (Claim → x.Loc) → Prop) : Prop :=
  (∀ d, c.hoPre d → Q (d, x.l0)) ∧ (∀ s, Q s → c.j.Inv s.1) ∧
    (∀ cl, cl.stop ≤ c.hoN → ∀ f ∈ x.steps cl, ∀ s, Q s → Q (liftStep cl f s)) ∧
    ∀ cl c', cl.stop ≤ c.hoN → c'.stop ≤ c.hoN → RangesApart cl c' → ∀ f ∈ x.steps c', ∀ s, Q s →
      c.hoReady cl s.1 → c.hoReady cl (liftStep c' f s).1

/-- **A claim's block steps keep its later blocks ready** (F5, the job's fact): from a state of the run invariant
`Q`, each step of block `i` of a claim (`bsteps`, the realization's) keeps the claim's blocks from `i + 1` ready. -/
def Call.HoQOwn {Loc : Type} (Q : DataMem × (Claim → Loc) → Prop)
    (bsteps : Claim → Nat → List (DataMem × Loc → DataMem × Loc)) : Prop :=
  ∀ cl i, cl.stop ≤ c.hoN → cl.start ≤ i → i < cl.stop → ∀ f ∈ bsteps cl i, ∀ s, Q s →
    c.hoReady ⟨i + 1, cl.stop, cl.worker⟩ s.1 → c.hoReady ⟨i + 1, cl.stop, cl.worker⟩ (liftStep cl f s).1

/-- **The own code's reads are off the job's bytes** in the memory `M`: its frame (on the claim's stack, inside
`drain`'s scratch stack, which the envelope keeps off the job's bytes) and the job's regions (off `J` and the heap's
blocks). `atomicOwn` reads it: the atomic words `L` are job's bytes. -/
def Call.HoOffJob (m0 : MachineData) (M : DataMem) : Prop :=
  ∀ q, c.hoRd m m0 q → ¬ JobByte c.J c.H M q

/-- **The hand-over closure's own code** (see the module doc). -/
def Call.hoOwn (x : HoLinW) (Q : DataMem × (Claim → x.Loc) → Prop) : Own x.Loc where
  E M s := Env c.rt Sd c.T c.sc.tbs c.sc.off σc lines c.H m c.J c.cellsF c.j M s ∧ Q s
  Mid cl m0 i st s := c.hoMid Sd σc lines m kH (c.hoMo Sd σc lines m) cl m0 i st s ∧
    c.HoOffJob m m0 st.data.dmem
  Call cl m0 i σ m1 := c.hoCall Sd σc lines m kH cl m0 i σ m1 ∧ c.HoCl Sd σc lines m cl m0 ∧
    SinkCallAt c.rt c.Ss c.a.sink c.J c.H σ (c.a.firstRow + i * 2 ^ c.kL)
      (blockRows c.a.N c.a.start c.a.numNtts c.kL c.a.lane (c.a.firstRow + i * 2 ^ c.kL)) m1
  Kf cl m0 i m1 M s := hoKf m0 m1 M ∧ c.hoReady ⟨i + 1, cl.stop, cl.worker⟩ s.1
  Rd _ m0 _ _ q := c.hoRd m m0 q
  Wr _ m0 _ _ q := hoWr m m0 q
  Priv _ m0 q := hoPriv Sd m m0 q

/-- **The facts at `drain`'s entry the own code reads**: the runtime, the scratches and the job's heap in place,
the memory the runtime could hand out among the sink's `Fresh`, the job's bytes off `drain`'s scratch stack and the
counter, both of these off the runtime's state and data memory and apart, the scratch stack off `Fresh`, the run's
precondition. -/
structure Call.HoDrainAt : Prop where
  rt : RtAt c.rt σc m.dmem
  tls : TlsScratch σc c.T c.sc.tbs c.sc.off lines m.dmem
  heap : JobHeap σc c.T c.sc.tbs c.sc.off lines c.H m.dmem
  fresh : ∀ q, RtMem σc c.T lines m.dmem q → c.j.Fresh q
  pool : ∀ q, JobByte c.J c.H m.dmem q → ¬ (scratch m (Sd + drainFrame) q ∨ Ctr m q)
  off : ∀ q, scratch m (Sd + drainFrame) q ∨ Ctr m q →
    OffRt σc c.T c.sc.tbs c.sc.off lines q ∧ (m.dmem.get? q).isSome
  ctr : ∀ q, scratch m (Sd + drainFrame) q → ¬ Ctr m q
  stkFresh : ∀ q, scratch m (Sd + drainFrame) q → ¬ c.j.Fresh q
  pre : c.hoPre m.dmem

/-- **The job's regions at `drain`'s entry**: off the runtime's state and data memory, off `drain`'s scratch stack,
the counter and the workers' `SCRATCH` cells. -/
def Call.HoRsOff : Prop :=
  ∀ q, InRegions c.hoArgs.rs q → OffRt σc c.T c.sc.tbs c.sc.off lines q ∧ (m.dmem.get? q).isSome ∧
    ¬ scratch m (Sd + drainFrame) q ∧ ¬ Ctr m q ∧ ¬ c.cellsF q

end

section
variable [Host] {c : Call} {Sd : Nat} {σc : RtState} {lines : Nat → BitVec 64 × Nat} {m : MachineData} {kH : Nat}
  {x : HoLinW} {Q : DataMem × (Claim → x.Loc) → Prop}

/-- **The heap is off the job's regions** in memory related to the model's state by the sink's representation, the
guard in the model's memory: the sink's `final` gives a memory `Same` as the model's with the same heap
(`HeapReads`), where the guard holds (`HoGuard`). -/
theorem Call.heapOff_rep {w : SinkW x.Loc}
    (sk : SinkCodeStepsOff Host.exe c.rt c.Ss c.a.sink c.j c.J c.H c.T c.hoJob.tasks c.a.firstRow c.kL
      (blockRows c.a.N c.a.start c.a.numNtts c.kL c.a.lane) x.L x.O x.steps w.bsteps x.l0 c.preS c.j.Same w.Rep
      w.Bl w.Rd w.Wr w.segs w.At)
    (hcomp : c.j.Composes c.J c.H) (hreads : HeapReads c.J c.H) (hg : c.HoGuard) {M : DataMem}
    {s : DataMem × (Claim → x.Loc)} (hw : w.Rep M s) (hG : c.hoG s.1) : c.hoArgs.HeapOff M := by
  obtain ⟨d, hsd, hd⟩ := sk.final M s hw
  have hH : c.H M = c.H d := hreads M d fun p hp ↦ hd p hp
  have hGd : c.hoG d := hg.same _ _ (hcomp.symm _ _ hsd) hG
  intro q ⟨b, hb, hin⟩
  refine hGd.2.2 q ⟨b, ?_, hin⟩
  show b ∈ c.H d
  rw [← hH]
  exact hb

/-- **The job's regions in memory are the model's**, the envelope holding, memory related to the model's state by
the sink's representation, the guard in the model's memory. -/
theorem Call.rs_agree {w : SinkW x.Loc}
    (sk : SinkCodeStepsOff Host.exe c.rt c.Ss c.a.sink c.j c.J c.H c.T c.hoJob.tasks c.a.firstRow c.kL
      (blockRows c.a.N c.a.start c.a.numNtts c.kL c.a.lane) x.L x.O x.steps w.bsteps x.l0 c.preS c.j.Same w.Rep
      w.Bl w.Rd w.Wr w.segs w.At)
    (hcomp : c.j.Composes c.J c.H) (hreads : HeapReads c.J c.H) (hg : c.HoGuard)
    (hJrs : ∀ p, InRegions c.hoArgs.rs p → ¬ c.J p) (hRs : c.HoRsOff Sd σc lines m)
    {M : DataMem} {s : DataMem × (Claim → x.Loc)}
    (he : Env c.rt Sd c.T c.sc.tbs c.sc.off σc lines c.H m c.J c.cellsF c.j M s) (hw : w.Rep M s)
    (hG : c.hoG s.1) {q : BitVec 64} (hq : InRegions c.hoArgs.rs q) : M.get? q = s.1.get? q := by
  obtain ⟨σ', lines', he⟩ := he
  obtain ⟨hσ, hm, hscr, hctr, hcell⟩ := hRs q hq
  refine he.agree q (fun hj ↦ hj.elim (hJrs q hq) fun hh ↦ c.heapOff_rep sk hcomp hreads hg hw hG q hh hq) ?_
  rintro (h | h | h | ⟨h | h | ⟨i, hi, hin⟩, -⟩)
  · exact hscr h
  · exact hctr h
  · exact hcell h
  · exact hσ.1 h
  · rw [Option.isNone_iff_eq_none.mp h] at hm; cases hm
  · exact hσ.2.2 i hi (.inr hin)

omit [Host] in
/-- A claim's blocks from `i` ready, its blocks from `i + 1` are. -/
theorem Call.hoReady_succ {cl : Claim} {i : Nat} {d : DataMem} (h : c.hoReady ⟨i, cl.stop, cl.worker⟩ d) :
    c.hoReady ⟨i + 1, cl.stop, cl.worker⟩ d :=
  ⟨fun i' h1 h2 ↦ h.1 i' (Nat.le_of_succ_le h1) h2, h.2⟩

omit [Host] in
/-- **The claim's later blocks stay ready across its own block steps** (`Kf`'s readiness in the sink's `carry`):
from a state of the run invariant `Q`, the steps `fs` of block `i` of the claim `cl` (among the realization's
`bsteps cl i`, whose blocks make up the claim's steps, `hsplit`) keep `Q` and the claim's blocks from `i + 1`
ready (`Call.HoQOwn`). -/
theorem Call.hoReady_runSteps {Loc : Type} {steps : Claim → List (DataMem × Loc → DataMem × Loc)}
    {Q : DataMem × (Claim → Loc) → Prop}
    (hQs : ∀ cl, cl.stop ≤ c.hoN → ∀ f ∈ steps cl, ∀ s, Q s → Q (liftStep cl f s))
    {bsteps : Claim → Nat → List (DataMem × Loc → DataMem × Loc)} (hO : c.HoQOwn Q bsteps)
    (hsplit : ∀ cl, steps cl = (List.range' cl.start (cl.stop - cl.start)).flatMap (bsteps cl))
    {cl : Claim} {i : Nat} (hcl : cl.stop ≤ c.hoN) (hi : cl.start ≤ i) (hi' : i < cl.stop) :
    ∀ (fs : List (DataMem × Loc → DataMem × Loc)), (∀ f ∈ fs, f ∈ bsteps cl i) → ∀ s, Q s →
      c.hoReady ⟨i + 1, cl.stop, cl.worker⟩ s.1 →
      Q (runSteps (fs.map (liftStep cl)) s) ∧
        c.hoReady ⟨i + 1, cl.stop, cl.worker⟩ (runSteps (fs.map (liftStep cl)) s).1
  | [], _, _, hq, hr => ⟨hq, hr⟩
  | f :: fs, hfs, s, hq, hr => by
    have hf := hfs f List.mem_cons_self
    have hst : f ∈ steps cl := by
      rw [hsplit cl]
      exact List.mem_flatMap.mpr ⟨i, List.mem_range'_1.mpr ⟨hi, by omega⟩, hf⟩
    exact Call.hoReady_runSteps hQs hO hsplit hcl hi hi' fs (fun g hg ↦ hfs g (List.mem_cons_of_mem _ hg)) _
      (hQs cl hcl f hst s hq) (hO cl i hcl hi hi' f hf s hq hr)

/-- **The claim's later blocks stay ready across another claim's step** (`Kf`'s readiness in the sink's
`stableCall`): a concurrent claim's range is apart from the claim's blocks from `i + 1` (`Call.HoQ`). -/
theorem Call.hoReady_other (hQ : c.HoQ x Q) {cl : Claim} {i : Nat} (hcl : cl.stop ≤ c.hoN) (hi : cl.start ≤ i)
    {s s' : DataMem × (Claim → x.Loc)} (hos : OtherStep c.T c.hoJob.tasks x.steps cl s s') (hq : Q s)
    (hr : c.hoReady ⟨i + 1, cl.stop, cl.worker⟩ s.1) :
    Q s' ∧ c.hoReady ⟨i + 1, cl.stop, cl.worker⟩ s'.1 := by
  rcases hos with rfl | ⟨c', hc', hcc, f, hf, rfl⟩
  · exact ⟨hq, hr⟩
  refine ⟨hQ.2.2.1 c' hc'.2.1 f hf s hq, hQ.2.2.2 ⟨i + 1, cl.stop, cl.worker⟩ c' hcl hc'.2.1 ?_ f hf s hq hr⟩
  rcases hcc.2 with h | h
  · exact .inl h
  · exact .inr (show c'.stop ≤ i + 1 by omega)

/-- `init`. -/
theorem Call.hoOwn_init (hD : c.HoDrainAt Sd σc lines m) (hQ : c.HoQ x Q) :
    c.preS m.dmem ∧ (c.hoOwn Sd σc lines m kH x Q).E m.dmem (m.dmem, x.l0) :=
  ⟨hD.pre.1, Env.init hD.rt hD.tls hD.heap hD.fresh hD.pool x.l0, hQ.1 _ hD.pre⟩

/-- `poolE`. -/
theorem Call.hoOwn_poolE (hD : c.HoDrainAt Sd σc lines m) (hreads : HeapReads c.J c.H) {M M' : DataMem}
    {s : DataMem × (Claim → x.Loc)} (he : (c.hoOwn Sd σc lines m kH x Q).E M s) (hk : Kept M M')
    (hso : SameOutside M M' (fun q ↦ scratch m (Sd + drainFrame) q ∨
      InRange (reg m .rdi + BitVec.ofNat 64 poolCounter) 8 q)) :
    (c.hoOwn Sd σc lines m kH x Q).E M' s :=
  ⟨Env.frame hreads hD.off he.1 hk hso, he.2⟩

/-- **`exclOwn`**: at two points of the own code (`NotCall`) of two claims, a byte that one writes is none of the
other's reads or writes, unless it is on both claims' stacks (`hsa`; `Call.ho_excl`). -/
theorem Call.hoOwn_exclOwn {w : SinkW x.Loc} {cl cl' : Claim} {m0 m0' : MachineData} {p p' : Pt}
    {st st' : MachineState} {s : DataMem × (Claim → x.Loc)} {q : BitVec 64} (hn : NotCall p) (hn' : NotCall p')
    (hsa : scratchRet m0 Sd q → ¬ scratchRet m0' Sd q) (ha : AtP w (c.hoOwn Sd σc lines m kH x Q) cl m0 p st s)
    (ha' : AtP w (c.hoOwn Sd σc lines m kH x Q) cl' m0' p' st' s)
    (hw : WrP w (c.hoOwn Sd σc lines m kH x Q) cl m0 p s q) :
    ¬ RdP w (c.hoOwn Sd σc lines m kH x Q) cl' m0' p' s q ∧ ¬ WrP w (c.hoOwn Sd σc lines m kH x Q) cl' m0' p' s q := by
  cases p with
  | call i b => exact absurd rfl (hn i b)
  | ret => exact hw.elim
  | own i =>
    cases p' with
    | call i' b' => exact absurd rfl (hn' i' b')
    | ret => exact ⟨id, id⟩
    | own i' => exact Call.ho_excl ha.1.1.2.1 ha'.1.1.2.1 hsa hw

/-- A byte the own code reads is on the claim's own stack or in the job's regions. -/
theorem Call.hoRd_cases {cl : Claim} {m0 : MachineData} (h : (c.hoCC Sd σc lines cl m0).WOk) {q : BitVec 64}
    (hq : c.hoRd m m0 q ∨ hoWr m m0 q) : scratchRet m0 Sd q ∨ InRegions c.hoArgs.rs q :=
  hq.elim (fun hr ↦ hr.1.imp_left fun hf ↦ by
    obtain ⟨e, hi⟩ := HandOver.inRange_base hf
    rw [← e]
    exact h.frame_stack hi) fun hw ↦ .inl (c.hoWr_stack h hw)

/-- **No stack byte but the claim's own** is in the own code's sets: in `drain`'s scratch stack, which in the model
holds every claim's stack, they hold only bytes of the claim's own. -/
theorem Call.hoOwn_stk (hRs : c.HoRsOff Sd σc lines m) {cl : Claim} {m0 : MachineData} {i : Nat} {st : MachineState}
    {s : DataMem × (Claim → x.Loc)} {q : BitVec 64} (hmid : (c.hoOwn Sd σc lines m kH x Q).Mid cl m0 i st s)
    (hq : c.hoRd m m0 q ∨ hoWr m m0 q) (hs : scratch m (Sd + drainFrame) q) : scratchRet m0 Sd q :=
  (c.hoRd_cases hmid.1.2.1 hq).resolve_right fun hr ↦ (hRs q hr).2.2.1 hs

/-- **No runtime-owned or unmapped byte** is in the own code's sets: at the runtime state `σ'` of the envelope, each
is data memory and not the runtime's. -/
theorem Call.hoOwn_off (hD : c.HoDrainAt Sd σc lines m) (hRs : c.HoRsOff Sd σc lines m) {cl : Claim}
    {m0 : MachineData} {i : Nat} {st : MachineState} {s : DataMem × (Claim → x.Loc)} {q : BitVec 64}
    (hmid : (c.hoOwn Sd σc lines m kH x Q).Mid cl m0 i st s) {σ' : RtState} {lines' : Nat → BitVec 64 × Nat}
    (he : EnvAt c.rt Sd c.T c.sc.tbs c.sc.off σc lines c.H m c.J c.cellsF c.j σ' lines' st.data.dmem s)
    (hq : c.hoRd m m0 q ∨ hoWr m m0 q) : (st.data.dmem.get? q).isSome ∧ ¬ σ'.own q := by
  have h : OffRt σc c.T c.sc.tbs c.sc.off lines q ∧ (m.dmem.get? q).isSome :=
    (c.hoRd_cases hmid.1.2.1 hq).elim (fun hs ↦ hD.off q (.inl (hmid.1.1.1.2.1 q hs).2.1))
      fun hr ↦ ⟨(hRs q hr).1, (hRs q hr).2.1⟩
  exact ⟨he.kept q h.2, he.not_own h.1 h.2⟩

/-- `accOwn`. -/
theorem Call.hoOwn_accOwn {w : SinkW x.Loc} {cl : Claim} {m0 : MachineData} {p : Pt}
    {s : DataMem × (Claim → x.Loc)} {q : BitVec 64} (hn : NotCall p)
    (hq : RdP w (c.hoOwn Sd σc lines m kH x Q) cl m0 p s q ∨ WrP w (c.hoOwn Sd σc lines m kH x Q) cl m0 p s q) :
    ¬ InRange (reg m .rdi + BitVec.ofNat 64 poolCounter) 8 q := by
  cases p with
  | call i b => exact absurd rfl (hn i b)
  | ret => exact hq.elim (fun h ↦ False.elim h) fun h ↦ False.elim h
  | own i => exact Call.hoRd_ctr hq

/-- **The own code's reads off the job's bytes** (`Call.HoOffJob`), from the claim's facts, the walks' hypotheses,
the envelope (the job's bytes off `drain`'s scratch stack) and the heap off the job's regions. -/
theorem Call.hoOffJob_of {cl : Claim} {m0 : MachineData} {M : DataMem} {s : DataMem × (Claim → x.Loc)}
    (hcl : c.HoCl Sd σc lines m cl m0) (hw : (c.hoCC Sd σc lines cl m0).WOk)
    (hF : FrameIn Sd m m0)
    (he : Env c.rt Sd c.T c.sc.tbs c.sc.off σc lines c.H m c.J c.cellsF c.j M s) (hH : c.hoArgs.HeapOff M)
    (hJrs : ∀ p, InRegions c.hoArgs.rs p → ¬ c.J p) : c.HoOffJob m m0 M := fun q hq hjb ↦ by
  rcases hq.1 with hf | hr
  · exact Env.pool he hjb (.inl (hcl.2.1 q (Call.frame_priv hw hF hf).1).2.1)
  · rcases hjb with hJ | ⟨b, hb, hin⟩
    · exact hJrs q hr hJ
    · exact hH q ⟨b, hb, hin⟩ hr

/-- **`atomicOwn`**, the atomic words job's bytes (`hL`, F6): the own code's reads are off them (`Mid`'s
`Call.HoOffJob`), and its writes are among its reads. -/
theorem Call.hoOwn_atomicOwn (hL : ∀ d q, InWords (x.L d) q → JobByte c.J c.H d q) {cl : Claim}
    {m0 : MachineData} {i : Nat} {st : MachineState} {s : DataMem × (Claim → x.Loc)} {q : BitVec 64}
    (hmid : (c.hoOwn Sd σc lines m kH x Q).Mid cl m0 i st s) (hq : c.hoRd m m0 q ∨ hoWr m m0 q) :
    ¬ InWords (x.L st.data.dmem) q := fun hw ↦
  hmid.2 q (hq.elim id fun h ↦ ⟨.inl h.1, h.2⟩) (hL _ q hw)

/-- **`start`**, the claim's stack inside `drain`'s scratch stack (`hpl`), which is off the counter (`hctr`), the
job's data the job's environment, its entry the closure's. -/
theorem Call.hoOwn_start {w : SinkW x.Loc}
    (sk : SinkCodeStepsOff Host.exe c.rt c.Ss c.a.sink c.j c.J c.H c.T c.hoJob.tasks c.a.firstRow c.kL
      (blockRows c.a.N c.a.start c.a.numNtts c.kL c.a.lane) x.L x.O x.steps w.bsteps x.l0 c.preS c.j.Same w.Rep
      w.Bl w.Rd w.Wr w.segs w.At)
    (hcomp : c.j.Composes c.J c.H) (hreads : HeapReads c.J c.H) (hg : c.HoGuard)
    (hJrs : ∀ p, InRegions c.hoArgs.rs p → ¬ c.J p) (hRs : c.HoRsOff Sd σc lines m)
    (hlr : c.hoArgs.lr ≤ 63) (hdh : 2 ^ c.hoArgs.lr ∣ c.hoArgs.held)
    (hfh : c.hoArgs.firstRow + c.hoArgs.held < 2 ^ 64) (hs32 : 32 ≤ Sd) (hnw : ∀ r ∈ c.hoArgs.rs, NoWrap r.1 r.2)
    (hdata : c.hoJob.data = c.hoArgs.env) (hentry : c.hoJob.entry = Host.addrOf (kH + 0))
    (hctr : ∀ q, scratch m (Sd + drainFrame) q → ¬ Ctr m q)
    {cl : Claim} {m0 : MachineData} {s : DataMem × (Claim → x.Loc)} (hcl : ClaimOf c.T c.hoJob.tasks cl)
    (hcp : ClaimPre Sd c.hoJob c.cell (fun _ ↦ True) c.hoArgs.Jc (fun _ _ ↦ True) cl m0)
    (hoff : ∀ q, scratchRet m0 Sd q → OffRt σc c.T c.sc.tbs c.sc.off lines q)
    (hpl : ∀ q, scratchRet m0 Sd q → scratch m (Sd + drainFrame) q)
    (hrep : Rep w (c.hoOwn Sd σc lines m kH x Q) m0.dmem s) (hready : c.hoReady cl s.1) :
    (c.hoOwn Sd σc lines m kH x Q).Mid cl m0 cl.start ⟨m0, c.hoJob.entry⟩ s := by
  have henv : c.hoArgs.Env m0.dmem :=
    hready.2.1.of_agree fun q hq ↦ c.rs_agree sk hcomp hreads hg hJrs hRs hrep.2.1 hrep.1 hready.2 hq
  have hw : (c.hoCC Sd σc lines cl m0).WOk := c.hoCC_wOk hlr hdh hfh hs32 hnw rfl hcl hcp hdata henv
  have hstack : c.ClaimStack Sd σc lines m m0 := fun q hq ↦
    ⟨hoff q hq, hpl q hq, hctr q (hpl q hq), hcp.2.2.2.2.2.1 q hq⟩
  have hF : FrameIn Sd m m0 := fun q hq ↦ by
    obtain ⟨e, hi⟩ := HandOver.inRange_base hq
    have h1 := hstack q (by rw [← e]; exact hw.frame_stack hi)
    exact ⟨h1.2.1, h1.2.2.1⟩
  have hcl' : c.HoCl Sd σc lines m cl m0 := ⟨hcl, hstack, hcp.2.2.2.2.1⟩
  exact ⟨Call.ho_start hw hF ⟨hcl', hready⟩ hentry,
    c.hoOffJob_of hcl' hw hF hrep.2.1 (c.heapOff_rep sk hcomp hreads hg hrep.1 hready.2) hJrs⟩

/-- **`stableOwn`**: the start of a block's own code survives another claim's step or the pool's write, by
`Call.hoMid_stable`: the blocks from `i` stay ready (`Call.HoQ`), and the job's regions are kept (each memory's are
the model's, and a step of another claim writes only its footprint in `J` and blocks in `Fresh`). -/
theorem Call.hoOwn_stableOwn {w : SinkW x.Loc}
    (sk : SinkCodeStepsOff Host.exe c.rt c.Ss c.a.sink c.j c.J c.H c.T c.hoJob.tasks c.a.firstRow c.kL
      (blockRows c.a.N c.a.start c.a.numNtts c.kL c.a.lane) x.L x.O x.steps w.bsteps x.l0 c.preS c.j.Same w.Rep
      w.Bl w.Rd w.Wr w.segs w.At)
    (hx : c.HoLinOk x) (hQ : c.HoQ x Q) (hcomp : c.j.Composes c.J c.H) (hreads : HeapReads c.J c.H)
    (hg : c.HoGuard) (hJrs : ∀ p, InRegions c.hoArgs.rs p → ¬ c.J p)
    (hFrs : ∀ p, InRegions c.hoArgs.rs p → ¬ c.j.Fresh p) (hRs : c.HoRsOff Sd σc lines m)
    {cl : Claim} {m0 : MachineData} {i : Nat} {st : MachineState} {s s' : DataMem × (Claim → x.Loc)}
    {M' : DataMem} (hi : cl.start ≤ i) (hmid : (c.hoOwn Sd σc lines m kH x Q).Mid cl m0 i st s)
    (hrep : Rep w (c.hoOwn Sd σc lines m kH x Q) st.data.dmem s)
    (hos : OtherStep c.T c.hoJob.tasks x.steps cl s s') (hrep' : Rep w (c.hoOwn Sd σc lines m kH x Q) M' s')
    (hk : Kept st.data.dmem M') (hpv : ∀ q, hoPriv Sd m m0 q → M'.get? q = st.data.dmem.get? q) :
    (c.hoOwn Sd σc lines m kH x Q).Mid cl m0 i ⟨{ st.data with dmem := M' }, st.pc⟩ s' := by
  obtain ⟨hmid, -⟩ := hmid
  have hmo := hmid.1
  have hstop : cl.stop ≤ c.hoN := hmo.1.1.2.1
  have hsteps : (∀ q, InRegions c.hoArgs.rs q → s'.1.get? q = s.1.get? q) ∧
      c.hoReady ⟨i, cl.stop, cl.worker⟩ s'.1 := by
    rcases hos with rfl | ⟨c', hc', hcc, f, hf, rfl⟩
    · exact ⟨fun _ _ ↦ rfl, hmo.2⟩
    · refine ⟨fun q hq ↦ hx.stepW c' f hf (s.1, s.2 c') q fun h ↦ h.elim (fun hW ↦ hJrs q hq (hx.hWJ c' q hW))
        fun hB ↦ hFrs q hq (hx.hB _ q hB), hQ.2.2.2 ⟨i, cl.stop, cl.worker⟩ c' hstop hc'.2.1 ?_ f hf s hrep.2.2 hmo.2⟩
      rcases hcc.2 with h | h
      · exact .inl h
      · exact .inr (Nat.le_trans h hi)
  exact ⟨Call.hoMid_stable hmid ⟨hmo.1, hsteps.2⟩ hk hpv fun q hq ↦
    (c.rs_agree sk hcomp hreads hg hJrs hRs hrep'.2.1 hrep'.1 hsteps.2.2 hq).trans
      ((hsteps.1 q hq).trans (c.rs_agree sk hcomp hreads hg hJrs hRs hrep.2.1 hrep.1 hmo.2.2 hq).symm),
    c.hoOffJob_of hmo.1 hmid.2.1 hmid.2.2.1 hrep'.2.1 (c.heapOff_rep sk hcomp hreads hg hrep'.1 hsteps.2.2) hJrs⟩


/-! ## The sink's entry -/

omit [Host] in
/-- **Block `i`'s rows in memory `d`**, the window mapped in `d` (`HandOver.Ctx.Ok.ksAt_rows` on any memory). -/
theorem hoArgs_ksAt_rows {y : HandOver.HoArgs} (hdv : 2 ^ y.lr ∣ y.held)
    (hnw : y.w.toNat + 8 * (y.held * y.numNtts) ≤ 2 ^ 64) {d : DataMem}
    (hmap : Mapped d y.w (8 * (y.held * y.numNtts))) {i : Nat} (hi : i < y.held / 2 ^ y.lr) :
    KsAt d (y.w + BitVec.ofNat 64 (8 * (i * (y.numNtts * 2 ^ y.lr)))) (y.rows d i) := by
  have hlt := HandOver.HoArgs.rowIdx_lt hdv hi (y := 2 ^ y.lr * y.numNtts - 1)
  have hlen : (y.rows d i).length = 2 ^ y.lr * y.numNtts := by simp [HandOver.HoArgs.rows, handRows]
  by_cases hz : 2 ^ y.lr * y.numNtts = 0
  · refine ⟨by unfold NoWrap; rw [hlen, hz]; simp; omega, fun b hb ↦ ?_⟩
    have : y.rows d i = [] := List.eq_nil_of_length_eq_zero (by rw [hlen, hz])
    rw [this] at hb
    simp at hb
  have hlt := hlt (by omega)
  refine ⟨?_, fun b hb ↦ ?_⟩
  · unfold NoWrap
    rw [hlen, BitVec.toNat_add_of_lt (by rw [BitVec.toNat_ofNat]; omega)]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [Nat.mul_comm (2 ^ y.lr) y.numNtts] at hlt ⊢
    omega
  · have hb' : b < 8 * (2 ^ y.lr * y.numNtts) := by
      rw [ProverAsm.Contract.Commit.length_flatMap_toBytes, hlen] at hb; exact hb
    obtain ⟨v, u, hu, rfl⟩ : ∃ v u, u < 8 ∧ b = 8 * v + u :=
      ⟨b / 8, b % 8, Nat.mod_lt _ (by decide), (Nat.div_add_mod b 8).symm⟩
    have hv : v < 2 ^ y.lr * y.numNtts := by omega
    rw [← List.getElem?_eq_getElem hb, HandOver.getElem?_flatMap_toBytes _ v u (by rw [hlen]; exact hv) hu]
    have hidx := HandOver.HoArgs.rowIdx_lt hdv hi hv
    rw [Sym.addr_add, show 8 * (i * (y.numNtts * 2 ^ y.lr)) + (8 * v + u) =
      8 * (i * (y.numNtts * 2 ^ y.lr) + v) + u by omega, ← Sym.addr_add]
    have hg : (y.rows d i).getD v 0 =
        winBuf d y.w y.numNtts y.firstRow (y.firstRow + i * 2 ^ y.lr + v / y.numNtts) (v % y.numNtts) := by
      simp [HandOver.HoArgs.rows, handRows, List.getD_eq_getElem?_getD, hv]
    rw [hg, winBuf]
    simp only [winAddr]
    rw [HandOver.HoArgs.rowIdx]
    refine HandOver.byte_of_wordOf (fun t ht ↦ ?_) hu
    rw [Sym.addr_add]
    exact hmap _ (by omega)

/-- **The sink's stack is inside the claim's**: the closure's call leaves the sink `Ss` bytes below its frame. -/
theorem Call.ho_sinkStack (hSs : c.Ss + 32 ≤ Sd) {cl : Claim} {m0 : MachineData} {i : Nat} {mf : DataMem}
    {d m1 : MachineData} (hw : (c.hoCC Sd σc lines cl m0).WOk)
    (hcw : CallW ((c.hoCC Sd σc lines cl m0).loopCtx mf) kH i d m1) {p : BitVec 64} (hp : scratchRet m1 c.Ss p) :
    scratchRet m0 Sd p := by
  have hrsp : rspOf m1 = rspOf m0 - 32#64 := hcw.rsp
  have hF : (rspOf m0 - 32#64).toNat = (rspOf m0).toNat - 32 := hw.F_toNat
  have hS : Sd ≤ (rspOf m0).toNat := hw.S_le
  have hrl : (rspOf m0).toNat + 8 ≤ 2 ^ 64 := hw.rsp_lt
  have hr1 : (rspOf m1).toNat = (rspOf m0).toNat - 32 := by rw [hrsp, hF]
  rw [HandOver.scratchRet_iff' (by rw [hr1]; omega) (by rw [hr1]; omega), hr1] at hp
  exact hw.scratchRet_iff.mpr (show (rspOf m0).toNat - Sd ≤ p.toNat ∧ p.toNat < (rspOf m0).toNat + 8 by omega)

/-- **`SinkCallAt` at the sink's entry for block `i`** (`own`'s), from `HandOver.CallW`: the sink's stack inside
the claim's, the runtime at the envelope's `σ'`, the block's rows the window's words, which hold the codeword's rows
(`Call.WinCode`), off the stack, `J`, the runtime and the heap (`HoArgs.HeapOff`). -/
theorem Call.ho_sinkCallAt (hnf : c.plan.fusesRows = false) (hSs : c.Ss + 32 ≤ Sd)
    (hD : c.HoDrainAt Sd σc lines m) (hRs : c.HoRsOff Sd σc lines m)
    (hJoff : ∀ q, c.J q → OffRt σc c.T c.sc.tbs c.sc.off lines q ∧ (m.dmem.get? q).isSome)
    (hJrs : ∀ p, InRegions c.hoArgs.rs p → ¬ c.J p) {cl : Claim} {m0 : MachineData} {i : Nat}
    {mf : DataMem} {d m1 : MachineData} (hw : (c.hoCC Sd σc lines cl m0).WOk) (hcl : c.HoCl Sd σc lines m cl m0)
    (hk0 : Kept m0.dmem m1.dmem) (hi : i < cl.stop)
    (hcw : CallW ((c.hoCC Sd σc lines cl m0).loopCtx mf) kH i d m1) {σ' : RtState}
    {lines' : Nat → BitVec 64 × Nat} {s : DataMem × (Claim → x.Loc)}
    (he : EnvAt c.rt Sd c.T c.sc.tbs c.sc.off σc lines c.H m c.J c.cellsF c.j σ' lines' m1.dmem s)
    (hwin : c.WinCode m1.dmem) (hHoff : c.hoArgs.HeapOff m1.dmem) :
    SinkCallAt c.rt c.Ss c.a.sink c.J c.H σ' (c.a.firstRow + i * 2 ^ c.kL)
      (blockRows c.a.N c.a.start c.a.numNtts c.kL c.a.lane (c.a.firstRow + i * 2 ^ c.kL)) m1 := by
  have hlk : c.hoArgs.lr = c.kL := c.lr_kL hnf
  have hstop : cl.stop ≤ c.hoArgs.held / 2 ^ c.hoArgs.lr := hw.stop_le
  have hcount : i < c.hoN := Nat.lt_of_lt_of_le hi hstop
  have hxs : c.hoArgs.rows m1.dmem i = blockRows c.a.N c.a.start c.a.numNtts c.kL c.a.lane
      (c.a.firstRow + i * 2 ^ c.kL) := c.handRows_code hnf hwin hcount
  rw [← hxs]
  have hxl : (c.hoArgs.rows m1.dmem i).length = 2 ^ c.hoArgs.lr * c.a.numNtts :=
    (by simp [HandOver.HoArgs.rows, handRows] :
      (c.hoArgs.rows m1.dmem i).length = 2 ^ c.hoArgs.lr * c.hoArgs.numNtts)
  have hrsp : rspOf m1 = rspOf m0 - 32#64 := hcw.rsp
  have hF : (rspOf m0 - 32#64).toNat = (rspOf m0).toNat - 32 := hw.F_toNat
  have hS : Sd ≤ (rspOf m0).toNat := hw.S_le
  have hrl : (rspOf m0).toNat + 8 ≤ 2 ^ 64 := hw.rsp_lt
  have hs32 : 32 ≤ Sd := hw.s32
  have hr1 : (rspOf m1).toNat = (rspOf m0).toNat - 32 := by rw [hrsp, hF]
  have hsub : ∀ p, scratchRet m1 c.Ss p → scratchRet m0 Sd p := fun _ ↦ c.ho_sinkStack hSs hw hcw
  have hcs := hcl.2.1
  have hmap0 : ∀ p, scratchRet m0 Sd p → (m.dmem.get? p).isSome := fun p hp ↦
    (hD.off p (.inl (hcs p hp).2.1)).2
  have hnown : ∀ p, scratchRet m1 c.Ss p → ¬ σ'.own p := fun p hp ↦
    he.not_own (hcs p (hsub p hp)).1 (hmap0 p (hsub p hp))
  have hc0 : c.a.numNtts * 2 ^ c.hoArgs.lr ≠ 0 := hcw.c0
  have hrowb : ∀ j < 8 * (c.hoArgs.rows m1.dmem i).length,
      InRegions c.hoArgs.rs (reg m1 .rdx + BitVec.ofNat 64 j) := fun j hj ↦ by
    rw [hcw.rdx]
    refine ⟨winRegion c.a.w c.a.numNtts c.a.windowRows, Call.win_rs, ?_⟩
    show InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts))
      (c.a.w + BitVec.ofNat 64 (8 * (i * (c.a.numNtts * 2 ^ c.hoArgs.lr))) + BitVec.ofNat 64 j)
    rw [Sym.addr_add]
    rw [hxl] at hj
    have hc : 0 < 2 ^ c.hoArgs.lr * c.a.numNtts := by omega
    have hlt : i * (c.a.numNtts * 2 ^ c.hoArgs.lr) + (2 ^ c.hoArgs.lr * c.a.numNtts - 1) <
        c.a.windowRows * c.a.numNtts := HandOver.HoArgs.rowIdx_lt (x := c.hoArgs) hw.dvdHeld hcount
      (show 2 ^ c.hoArgs.lr * c.a.numNtts - 1 < 2 ^ c.hoArgs.lr * c.a.numNtts by omega)
    exact HandOver.inRange_add' (by omega)
  have hwnw : c.a.w.toNat + 8 * (c.a.windowRows * c.a.numNtts) ≤ 2 ^ 64 :=
    hw.nw (winRegion c.a.w c.a.numNtts c.a.windowRows) Call.win_rs
  have hwmap : Mapped m1.dmem c.a.w (8 * (c.a.windowRows * c.a.numNtts)) := fun j hj ↦
    he.kept _ (hRs _ ⟨winRegion c.a.w c.a.numNtts c.a.windowRows, Call.win_rs, HandOver.inRange_add' hj⟩).2.1
  have hks : KsAt m1.dmem (reg m1 .rdx) (c.hoArgs.rows m1.dmem i) := by
    rw [hcw.rdx]
    exact hoArgs_ksAt_rows hw.dvdHeld hwnw hwmap hcount
  have hpos : 0 < 8 * (c.hoArgs.rows m1.dmem i).length := by
    rw [hxl]
    have : 0 < c.a.numNtts * 2 ^ c.hoArgs.lr := Nat.pos_of_ne_zero hc0
    rw [Nat.mul_comm (2 ^ c.hoArgs.lr)]
    omega
  have hfirst : c.a.firstRow + i * 2 ^ c.hoArgs.lr < 2 ^ 64 := by
    have h1 : i * 2 ^ c.hoArgs.lr < c.a.windowRows := (hw.loop mf).mul_lt_held hcount
    have h2 : c.a.firstRow + c.a.windowRows < 2 ^ 64 := hw.fh
    omega
  have hchunk : c.a.numNtts * 2 ^ c.hoArgs.lr < 2 ^ 64 :=
    HandOver.env_chunk_lt (x := (c.hoCC Sd σc lines cl m0).loopCtx mf) hw.env
  refine ⟨⟨⟨by rw [hr1]; omega, by rw [hr1]; omega, fun j hj ↦ hk0 _ (hw.stack_mapped (hsub _
      (HandOver.inRange_add' hj)))⟩, he.rtStep.1.1, he.rtStep.1.2.1, hnown, he.rtStep.1.2.2,
      fun l hl k hk hp ↦ HandOver.GotApart.ne (hcs _ (hsub _ hp)).1.2.1 l hl k hk rfl⟩,
    hcw.rdi, ?_, ?_, hks, hcw.df, ?_, fun p hp hj ↦ (hcs p (hsub p hp)).2.2.2 (.inr hj),
    fun p hj ↦ ⟨he.not_own (hJoff p hj).1 (hJoff p hj).2, (hJoff p hj).1.2.1⟩, fun b hb ↦ (he.heap b hb).1,
    ⟨hks.1, HandOver.apart_of_ne hks.1 hpos (by omega) fun j hj k hk hjk ↦
      hw.stackRs _ (hsub _ (HandOver.inRange_add' hk)) (hjk ▸ hrowb j hj)⟩,
    fun j hj ↦ he.not_own (hRs _ (hrowb j hj)).1 (hRs _ (hrowb j hj)).2.1,
    fun l hl k hk hin ↦ ?_, fun j hj hJ ↦ hJrs _ (hrowb j hj) hJ,
    fun j hj b hb hin ↦ hHoff _ ⟨b, hb, hin⟩ (hrowb j hj),
    fun b hb p hin hp ↦ he.pool p (.inr ⟨b, hb, hin⟩) (.inl (hcs p (hsub p hp)).2.1)⟩
  · rw [hcw.rsi, BitVec.toNat_ofNat]
    show (c.a.firstRow + i * 2 ^ c.hoArgs.lr) % 2 ^ 64 = _
    rw [Nat.mod_eq_of_lt hfirst, hlk]
  · rw [hcw.rcx, BitVec.toNat_ofNat]
    show (c.a.numNtts * 2 ^ c.hoArgs.lr) % 2 ^ 64 = _
    rw [Nat.mod_eq_of_lt hchunk, hxl, Nat.mul_comm]
  · rw [hr1]
    have := hcl.2.2
    omega
  · obtain ⟨e, hj⟩ := HandOver.inRange_base hin
    exact HandOver.GotApart.ne (hRs _ (hrowb _ hj)).1.2.1 l hl k hk (by rw [e])

/-- **`own`**: from the start of block `i`'s own code, the own code (`Call.ho_own`) reaches a stop entry, or,
changing only the frame (no byte off the claim's own stack, no job's byte, the envelope kept), the sink's entry for
block `i` with `SinkCallAt` (`Call.ho_sinkCallAt`), its stack off `Fresh`, and the block's model
facts (`Call.hoMo`), or the claim's
return. -/
theorem Call.hoOwn_own (hp : Placed TwiddlesAdditiveNttF64Closure0.code kH) {w : SinkW x.Loc}
    (sk : SinkCodeStepsOff Host.exe c.rt c.Ss c.a.sink c.j c.J c.H c.T c.hoJob.tasks c.a.firstRow c.kL
      (blockRows c.a.N c.a.start c.a.numNtts c.kL c.a.lane) x.L x.O x.steps w.bsteps x.l0 c.preS c.j.Same w.Rep
      w.Bl w.Rd w.Wr w.segs w.At)
    (hnf : c.plan.fusesRows = false) (hSs : c.Ss + 32 ≤ Sd) (hQ : c.HoQ x Q) (hcomp : c.j.Composes c.J c.H)
    (hreads : HeapReads c.J c.H) (hg : c.HoGuard) (hJrs : ∀ p, InRegions c.hoArgs.rs p → ¬ c.J p)
    (hD : c.HoDrainAt Sd σc lines m) (hRs : c.HoRsOff Sd σc lines m)
    (hJoff : ∀ q, c.J q → OffRt σc c.T c.sc.tbs c.sc.off lines q ∧ (m.dmem.get? q).isSome)
    {cl : Claim} {m0 : MachineData} {i : Nat} {st : MachineState} {s : DataMem × (Claim → x.Loc)}
    (hmid : (c.hoOwn Sd σc lines m kH x Q).Mid cl m0 i st s)
    (hrep : Rep w (c.hoOwn Sd σc lines m kH x Q) st.data.dmem s) :
    Eventually (SegStepIn Host.exe c.rt ((c.hoOwn Sd σc lines m kH x Q).Rd cl m0 i s)
      ((c.hoOwn Sd σc lines m kH x Q).Wr cl m0 i s))
      (fun st₁ ↦ AtStop st₁ ∨
        ((∀ q, ¬ scratchRet m0 Sd q → st₁.data.dmem.get? q = st.data.dmem.get? q) ∧
        Kept st.data.dmem st₁.data.dmem ∧
        (∀ q, JobByte c.J c.H st.data.dmem q → st₁.data.dmem.get? q = st.data.dmem.get? q) ∧
        (c.hoOwn Sd σc lines m kH x Q).E st₁.data.dmem s ∧
        ((i < cl.stop ∧ ClaimOf c.T c.hoJob.tasks cl ∧ st₁.pc = c.a.sink.entry ∧
            ∃ σ', (c.hoOwn Sd σc lines m kH x Q).Call cl m0 i σ' st₁.data ∧
            (c.hoOwn Sd σc lines m kH x Q).Kf cl m0 i st₁.data st₁.data.dmem s ∧
            SinkCallAt c.rt c.Ss c.a.sink c.J c.H σ' (c.a.firstRow + i * 2 ^ c.kL)
              (blockRows c.a.N c.a.start c.a.numNtts c.kL c.a.lane (c.a.firstRow + i * 2 ^ c.kL)) st₁.data ∧
            RtFresh c.j σ' st₁.data.dmem ∧ (∀ q, scratchRet st₁.data c.Ss q → ¬ c.j.Fresh q) ∧ c.j.Inv s.1 ∧
            c.j.Pre (c.a.firstRow + i * 2 ^ c.kL)
              (blockRows c.a.N c.a.start c.a.numNtts c.kL c.a.lane (c.a.firstRow + i * 2 ^ c.kL)) s.1 ∧
            ¬ c.j.Done s.1 (c.a.firstRow + i * 2 ^ c.kL) ∧
            c.j.Fits c.kL (c.a.firstRow + i * 2 ^ c.kL)
              (blockRows c.a.N c.a.start c.a.numNtts c.kL c.a.lane (c.a.firstRow + i * 2 ^ c.kL)).length s.1) ∨
          (i = cl.stop ∧ st₁.pc = retOf m0 ∧ rspOf st₁.data = rspOf m0 + 8#64 ∧ Saved m0 st₁.data ∧
            st₁.data.df = false)))) st := by
  obtain ⟨hmid, -⟩ := hmid
  have hmo := hmid.1
  have hwk := hmid.2.1
  have hG : c.hoG s.1 := hmo.2.2
  have henv : c.hoArgs.Env st.data.dmem :=
    hG.1.of_agree fun q hq ↦ c.rs_agree sk hcomp hreads hg hJrs hRs hrep.2.1 hrep.1 hG hq
  have hfr : ∀ q, InRange (rspOf m0 - 32#64) 40 q → scratch m (Sd + drainFrame) q := fun q hq ↦
    (hmo.1.2.1 q (Call.frame_priv hwk hmid.2.2.1 hq).1).2.1
  refine (c.ho_own hp hmid henv fun q hq ↦ (hRs q hq).2.2.2.1).monoR fun st₁ h ↦ h.elim .inl
    fun ⟨hso, hk, hbr⟩ ↦ ?_
  have hso' : SameOutside st.data.dmem st₁.data.dmem (fun q ↦ scratch m (Sd + drainFrame) q ∨ Ctr m q) :=
    fun q hq ↦ hso q fun hin ↦ hq (.inl (hfr q hin))
  have hE1 := Env.frame hreads hD.off hrep.2.1 hk hso'
  have hjb : ∀ q, JobByte c.J c.H st.data.dmem q → st₁.data.dmem.get? q = st.data.dmem.get? q :=
    fun q hq ↦ hso' q (Env.pool hrep.2.1 hq)
  refine .inr ⟨fun q hq ↦ c.others_of_frame hwk hso hq, hk, hjb, ⟨hE1, hrep.2.2⟩, ?_⟩
  rcases hbr with ⟨hi, hpc, hcall⟩ | hret
  · obtain ⟨σ', lines', he1⟩ := hE1
    have hc := hcall σ'
    obtain ⟨-, -, hk0, mf, d, -, -, -, hcw⟩ := id hc
    have hw1 : w.Rep st₁.data.dmem s := sk.reads _ _ _ hrep.1 hk fun q hq ↦ hjb q hq
    have hag1 : ∀ q, InRegions c.hoArgs.rs q → st₁.data.dmem.get? q = s.1.get? q := fun q hq ↦
      c.rs_agree sk hcomp hreads hg hJrs hRs ⟨σ', lines', he1⟩ hw1 hG hq
    have hwin : c.WinCode st₁.data.dmem := fun r hr l hl ↦
      (winBuf_congr (fun p hp ↦ hag1 p ⟨_, Call.win_rs, hp⟩) hr hl).trans (hG.2.1 r hr l hl)
    have hHoff := c.heapOff_rep sk hcomp hreads hg hw1 hG
    obtain ⟨hd0, hf0, hp0⟩ := hmo.2.1 i (Nat.le_refl _) hi
    have hcount : i < c.hoN := Nat.lt_of_lt_of_le hi hwk.stop_le
    have hsc := c.ho_sinkCallAt hnf hSs hD hRs hJoff hJrs hwk hmo.1 hk0 hi hcw he1 hwin hHoff
    refine .inl ⟨hi, hmo.1.1, hpc, σ', ⟨hc, hmo.1, hsc⟩, ⟨fun _ _ _ ↦ rfl, Call.hoReady_succ hmo.2⟩, hsc,
      he1.fresh, fun q hq ↦ hD.stkFresh q (hmo.1.2.1 q (c.ho_sinkStack hSs hwk hcw hq)).2.1,
      hQ.2.1 s hrep.2.2, hp0, hd0, ?_⟩
    rw [← c.handRows_code hnf hwin hcount]
    have hl : (handRows c.a.numNtts c.a.firstRow c.hoArgs.lr i
        (winBuf st₁.data.dmem c.a.w c.a.numNtts c.a.firstRow)).length = 2 ^ c.kL * c.a.numNtts := by
      rw [← c.lr_kL hnf]
      simp [handRows]
    rw [hl]
    exact hf0
  · exact .inr hret

/-- **`ret`**: `Call.ho_ret` with the sink's `done`, the claim's blocks from `i + 1` ready by `Kf`. -/
theorem Call.hoOwn_ret {w : SinkW x.Loc}
    (sk : SinkCodeStepsOff Host.exe c.rt c.Ss c.a.sink c.j c.J c.H c.T c.hoJob.tasks c.a.firstRow c.kL
      (blockRows c.a.N c.a.start c.a.numNtts c.kL c.a.lane) x.L x.O x.steps w.bsteps x.l0 c.preS c.j.Same w.Rep
      w.Bl w.Rd w.Wr w.segs w.At)
    (hcomp : c.j.Composes c.J c.H) (hreads : HeapReads c.J c.H) (hg : c.HoGuard)
    (hJrs : ∀ p, InRegions c.hoArgs.rs p → ¬ c.J p) (hRs : c.HoRsOff Sd σc lines m)
    {cl : Claim} {m0 : MachineData} {i : Nat} {σ : RtState} {m1 : MachineData} {st : MachineState}
    {s : DataMem × (Claim → x.Loc)} (hc : (c.hoOwn Sd σc lines m kH x Q).Call cl m0 i σ m1)
    (hat : w.At cl i σ m1 (w.segs cl i).length st s)
    (hkf : (c.hoOwn Sd σc lines m kH x Q).Kf cl m0 i m1 st.data.dmem s)
    (he : (c.hoOwn Sd σc lines m kH x Q).E st.data.dmem s) :
    (c.hoOwn Sd σc lines m kH x Q).Mid cl m0 (i + 1) st s := by
  obtain ⟨hpc, hrsp, hsv, hdf, -⟩ := sk.done cl i σ m1 st s hat
  obtain ⟨hkf, hR⟩ := hkf
  have hw := sk.rep _ _ _ _ _ _ _ hat
  exact ⟨Call.ho_ret hc.1 ⟨hc.2.1, hR⟩ hpc hrsp hsv hdf hkf
    (hR.2.1.of_agree fun q hq ↦ c.rs_agree sk hcomp hreads hg hJrs hRs he.1 hw hR.2 hq),
    c.hoOffJob_of hc.2.1 hc.1.1 hc.1.2.1 he.1 (c.heapOff_rep sk hcomp hreads hg hw hR.2) hJrs⟩

/-! ## The job -/

/-- The hand-over's job's data is its environment's word. -/
theorem Call.hoJob_data : c.hoJob.data = c.hoArgs.env := by
  show rspOf c.m0 - BitVec.ofNat 64 fsz - 8#64 + BitVec.ofNat 64 184 = rspOf c.m0 - BitVec.ofNat 64 fsz +
    BitVec.ofNat 64 176
  generalize rspOf c.m0 - BitVec.ofNat 64 fsz = a
  bv_omega

/-- The hand-over's job's entry is the closure's, placed at `kH`. -/
theorem Call.hoJob_entry (hp : Placed TwiddlesAdditiveNttF64Closure0.code kH) :
    c.hoJob.entry = Host.addrOf (kH + 0) :=
  hp.label HandOver.code_0

end

#guard_axioms Call.hoOwn_own
#guard_axioms Call.hoOwn_exclOwn
#guard_axioms Call.hoOwn_stk
#guard_axioms Call.hoOwn_off

end

end ProverX64V3Clmul.Ntt.Transform
