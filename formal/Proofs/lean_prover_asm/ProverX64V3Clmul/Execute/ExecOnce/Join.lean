module

public import ProverX64V3Clmul.Execute.SegRun.Top.Join
public import ProverX64V3Clmul.Shim.ExecuteWith
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsRun

/-!
# `execute_once` and `execute_with` from their parts (x86-64): the join

**SKELETON.** `executeOnce_of_parts` proves `execute_once`'s contract (`ExecuteOnceSpec`) from the walks
before and after its two inner calls, `segments::run` (with segments, 1229) and `walk::<Mem>` (without,
1249), and `execute_with_of_parts` proves `execute_with`'s (`Form.ExecuteWithSpec`) from it. Applied here:
`SegRun.Top.segRun_of_parts`, `Shim.ExecuteWith.execute_with_spec`, and the model's step from the
inner run to `execute_once`'s result (`Fresh.rel_loops`, `Fresh.rel_walk`). The parts not proved are the
fields of `OnceParts` and the hypotheses of the two theorems.

`Fr` and `FrW` are what `execute_once` holds of its own frame at the two calls (its cut `c1216` or
`c1241` with the invariant of the walk before it): the same predicate ends the walk before the call and
starts the walk after it.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.TranscriptTier
open ProverAsm.Contract.Prove ProverAsm.Model.End
open ProverX64V3Clmul.Execute
open ProverX64V3Clmul.Shim (SpecOrAlloc)
open ProverAsm.Model.Execute (WalkState Mem maxCells givenTwice walk Plan)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Loops execDriver segMachine startMem run0 toExecution)
open ProverX64V3Clmul.Hints (GPowHdr GPowNewAllocSpec gpowNewFrame)
open ProverX64V3Clmul.Execute.WalkMem (MemWalkKit WalkMemPre WalkMemPost WalkMemSpec)
open ProverX64V3Clmul.Execute.SegRun.Top (Ctx Upto SegRunParts segRun_of_parts)
open ProverX64V3Clmul.Execute.SegRun.Top.Prep (CountsBy)

@[expose] public section

/-- **The state `execute_once` starts the run from**, on the plan `plan`: the memory with the public
input, the run at the program's start, no Keccak step; the plan's frame fits and no stream is given
twice. -/
structure Fresh (plan : Plan) (x : Input) (program : ProverAsm.Model.Shim.Program)
    (y : WalkState GPow) : Prop where
  small : ¬ maxCells ≤ plan.mainFrame
  once : givenTwice program.decoded.witness = false
  mem : startMem GPow plan (x.input.word0, x.input.word1) = .ok y.1
  run : y.2 = (run0 plan, #[])

/-- **The return** to the caller of the call entered at `m0`, in a state that meets `Q`. -/
def Returned [Kraken.Labels] (m0 : MachineData) (Q : MachineData → Prop) (st : MachineState) : Prop :=
  st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ Q st.data

/-- **At `segments::run`'s call** (1229), the call `c`: its precondition for a fresh run on `T` threads
with no step pushed, and what the loop's head needs beside it. -/
structure SegCall [Host] (rt : Runtime) (Ss kseg T : Nat) (x : Input)
    (program : ProverAsm.Model.Shim.Program) (Fr : Ctx → Prop) (c : Ctx) (st : MachineState) :
    Prop where
  pc : st.pc = Kraken.label! segRunLabel
  data : c.m0 = st.data
  site : c.rt = rt ∧ c.S = Ss ∧ c.k = kseg
  plan : c.plan = planOf program ∧ c.threads = T ∧ c.es0 = []
  fresh : Fresh c.plan x program c.x0
  pre : SegRunPre c.K c.E c.rt c.S c.σ0 c.plan c.prog c.threads c.x0 c.es0 c.bl0 c.tb0 c.m0
  counts : CountsBy c.x0
  planTable : ∀ q, InRange c.pl 8 q → ¬ ProverX64V3Clmul.Hints.TableMem c.tb0 q
  frame : Fr c

/-- **A call of `walk::<Mem>`** by `execute_once`: what `WalkMemSpec` quantifies. -/
structure WCall where
  σ : RtState
  prog : LeanVM.Semantics.LeanIsaProgram
  y : WalkState GPow
  bl : List Region
  tb : Option GPowHdr
  m : MachineData

/-- **At `walk::<Mem>`'s call** (1249), to the program's end. -/
structure WalkCall [Host] (K : MemWalkKit) (rt : Runtime) (Sw : Nat) (x : Input)
    (program : ProverAsm.Model.Shim.Program) (FrW : WCall → Prop) (w : WCall) (st : MachineState) :
    Prop where
  pc : st.pc = Kraken.label! ProverX64V3Clmul.Execute.ExecuteMem.entryLabel
  data : w.m = st.data
  fresh : Fresh (planOf program) x program w.y
  pre : WalkMemPre K rt Sw w.σ (planOf program) w.prog w.y [] .never w.bl w.tb w.m
  frame : FrW w

/-- **The parts of `execute_once` with no whole proof yet**, for the call entered at `m0` with
postcondition `Q`. -/
structure OnceParts [Host] (K : MemWalkKit) (rt : Runtime) (Ss Sw kseg T : Nat) (x : Input)
    (program : ProverAsm.Model.Shim.Program) (Fr : Ctx → Prop) (FrW : WCall → Prop) (seg : Bool)
    (m0 : MachineData) (Q : MachineData → Prop) : Prop where
  /-- **To `segments::run`'s call**: the checks, `Plan::new`, the memory and the profile's lookup
  (`Steps0` to `Steps7`, `EnvStep`; `SegRunPre.of_statics`), or an error's return. Owner: PlanJob4. -/
  toSeg : seg = true → Upto (fun st ↦ Returned m0 Q st ∨ ∃ c, SegCall rt Ss kseg T x program Fr c st)
    ⟨m0, Kraken.label! executeOnceLabel⟩
  /-- **To `walk::<Mem>`'s call**, the same walk without segments. Owner: PlanJob4. -/
  toWalk : seg = false → Upto (fun st ↦ Returned m0 Q st ∨ ∃ w, WalkCall K rt Sw x program FrW w st)
    ⟨m0, Kraken.label! executeOnceLabel⟩
  /-- `segments::run`'s parts at the call. Owners: `SegRunParts`' fields. -/
  segRun : ∀ c st, SegCall rt Ss kseg T x program Fr c st → SegRunParts c
  /-- **From `segments::run`'s return** (1230) to `execute_once`'s: the `Execution` built and the
  rest dropped, `None`, or the error (`Cuts8`, `Walks8` have the cuts and the walks' edges; the
  invariants are not written). Owner: WalkMemPost. -/
  fromSeg : ∀ c st st', SegCall rt Ss kseg T x program Fr c st →
    Returned c.m0 (SegRunPost c.K c.E c.rt c.S c.σ0 c.plan c.prog c.threads c.x0 c.es0 c.bl0 c.m0) st' →
    (∀ r, Loops (execDriver c.plan) (segMachine c.plan) c.threads c.x0 r →
      OnceRel T x program true (r.map (Option.map toExecution))) → Upto (Returned m0 Q) st'
  /-- **From `walk::<Mem>`'s return** (1250) to `execute_once`'s, the same walk. Owner: WalkMemPost. -/
  fromWalk : ∀ w st st', WalkCall K rt Sw x program FrW w st →
    Returned w.m (WalkMemPost K rt Sw w.σ (planOf program) w.prog w.y [] .never w.bl w.m) st' →
    OnceRel T x program false ((walk (planOf program) .never w.y.2.2 w.y.1 w.y.2.1).map
      fun q ↦ some (toExecution q.2)) → Upto (Returned m0 Q) st'

end

public section

/-! ## The model: from the inner run to `execute_once`'s result -/

section
variable {x : Input} {program : ProverAsm.Model.Shim.Program} {y : WalkState GPow} {T : Nat}

/-- A result mapped on its error only is the result. -/
private theorem ok_of_mapError {ε ε' α : Type} {f : ε → ε'} {r : Except ε α} {a : α}
    (h : r.mapError f = .ok a) : r = .ok a := by
  cases r <;> simp_all [Except.mapError]

/-- **A fresh memory has no written cell past `used`** (`SegRun.Top.segRun_of_parts`' premise). -/
theorem Fresh.clean {plan : Plan} (h : Fresh plan x program y) : y.1.Clean := by
  have hm := h.mem
  unfold startMem ProverAsm.Model.Segments.initMem at hm
  simp only [bind, Except.bind] at hm
  split at hm
  · cases hm
  rename_i m1 e1
  exact ((ProverAsm.Model.Execute.Mem.Clean.ensure (fun _ _ ↦ rfl) _).put (ok_of_mapError e1)).put
    (ok_of_mapError hm)

/-- **A run with segments from the fresh state** is `execute_once`'s. -/
theorem Fresh.rel_loops (h : Fresh (planOf program) x program y)
    {r : Except ProverAsm.Model.Execute.ExecError (Option (WalkState GPow))}
    (hr : Loops (execDriver (planOf program)) (segMachine (planOf program)) T y r) :
    OnceRel T x program true (r.map (Option.map toExecution)) := by
  have hy : y = (y.1, run0 (planOf program), #[]) := Prod.ext rfl h.run
  unfold OnceRel
  simp only [↓reduceIte]
  unfold ProverAsm.Model.Segments.ExecuteOnceSeg
  rw [ite_eq_right h.small, ite_eq_right (by rw [h.once]; decide), h.mem]
  exact ⟨r, by rw [← hy]; exact hr, rfl⟩

/-- **The serial run from the fresh state** is `execute_once`'s. -/
theorem Fresh.rel_walk (h : Fresh (planOf program) x program y) :
    OnceRel T x program false ((walk (planOf program) .never y.2.2 y.1 y.2.1).map
      fun q ↦ some (toExecution q.2)) := by
  have hm := h.mem
  have h1 : y.2.1 = run0 (planOf program) := by rw [h.run]
  have h2 : y.2.2 = #[] := by rw [h.run]
  rw [h1, h2]
  unfold OnceRel
  simp only [Bool.false_eq_true, ↓reduceIte]
  unfold startMem ProverAsm.Model.Segments.initMem at hm
  unfold ProverAsm.Model.Execute.executeOnce
  simp only [bind, Except.bind] at hm
  split at hm
  · cases hm
  rename_i m1 e1
  simp only [h.small, h.once, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure, e1, hm]
  unfold run0
  cases walk (planOf program) .never #[] y.1 ⟨0, 0, (planOf program).mainFrame, 0,
    (planOf program).streams, fun _ ↦ 0⟩ <;> rfl

end

/-! ## `execute_once` -/

section
variable [Host] {K : MemWalkKit} {rt : Runtime} {S0 Ss Sw off kseg kd ks kr ko ka kg : Nat}
  {tbk cell : BitVec 64}

/-- **`execute_once` from its parts**, one call, any stop allowed. -/
theorem once_run {T : Nat} {x : Input} {program : ProverAsm.Model.Shim.Program} {Fr : Ctx → Prop}
    {FrW : WCall → Prop} {seg : Bool} {m0 : MachineData} {Q : MachineData → Prop}
    (hP : OnceParts K rt Ss Sw kseg T x program Fr FrW seg m0 Q)
    (hp : Placed ProverX64V3Clmul.Execute.SegmentsRun.code kseg)
    (hpd : Placed ProverX64V3Clmul.Execute.ExecuteRunVec2.code kd)
    (hps : Placed ProverX64V3Clmul.Execute.SegmentsSegmentSegment.code ks)
    (hpr : Placed ProverX64V3Clmul.DropGlue.RowSet.rsCode kr)
    (hpo : Placed ProverX64V3Clmul.Execute.PredictionOwn.code ko)
    (hpa : Placed ProverX64V3Clmul.Isa.RustcRustAlloc.code ka)
    (hpg : Placed ProverX64V3Clmul.Execute.HintsGPowGPow.code kg) (hdk : DfKept)
    (hc : Contracts rt S0 tbk cell off) (hS : S0 ≤ Ss)
    (hN : GPowNewAllocSpec rt (Ss + ProverX64V3Clmul.Execute.WalkMem.walkFrame - gpowNewFrame))
    (hwalk : WalkMemSpec K rt Sw) :
    Upto (Returned m0 Q) ⟨m0, Kraken.label! executeOnceLabel⟩ := by
  cases seg with
  | true =>
    refine (hP.toSeg rfl).bind fun st h ↦ ?_
    rcases h with h | ⟨c, hC⟩
    · exact .of h
    obtain ⟨hrt, hSs, hk⟩ := hC.site
    have hrun := segRun_of_parts (c := c) (by rw [hk]; exact hp) (hP.segRun c st hC) hpd hps hpr hpo hpa hpg
      hdk (by rw [hrt]; exact hc) (by rw [hSs]; exact hS) (by rw [hrt, hSs]; exact hN) hC.pre hC.counts
      hC.fresh.clean
      hC.planTable
    have hst : (⟨c.m0, Host.addrOf c.k⟩ : MachineState) = st := by
      have hl : Kraken.label! segRunLabel = Host.addrOf kseg := hp.label (j := 0) rfl
      rw [hC.data, hk, ← hl, ← hC.pc]
    rw [hst] at hrun
    refine Eventually.bind hrun fun st' h ↦ ?_
    rcases h with h | h
    · refine hP.fromSeg c st st' hC h fun r hr ↦ ?_
      obtain ⟨h1, h2, -⟩ := hC.plan
      have hf := hC.fresh
      rw [h1] at hf hr
      rw [h2] at hr
      exact hf.rel_loops hr
    · exact .done _ (.inl h)
  | false =>
    refine (hP.toWalk rfl).bind fun st h ↦ ?_
    rcases h with h | ⟨w, hC⟩
    · exact .of h
    have hrun := hwalk w.σ (planOf program) w.prog w.y [] .never w.bl w.tb w.m hC.pre
    have hst : (⟨w.m, Kraken.label! ProverX64V3Clmul.Execute.ExecuteMem.entryLabel⟩ : MachineState) =
        st := by
      rw [hC.data, ← hC.pc]
    rw [hst] at hrun
    refine Eventually.bind hrun fun st' h ↦ ?_
    rcases h with h | h
    · exact hP.fromWalk w st st' hC h hC.fresh.rel_walk
    · exact .done _ (.inl h)

variable {Trace Block : Type} {PR : ProgramRepr} {XR : ExecRepr Trace Block} {S soff : Nat}
  {tcell tb : BitVec 64} {x : Input} {PW : Plan → Prop}

/-- **`execute_once` meets its contract**, from its parts.

- `hwalk`: `walk::<Mem>`'s contract. Owner: WalkMemPost (`walk_mem_spec'`), from `WalkMemCallees`
  (LinkCallee, GrowCallees, RehashLinks).
- `hN`: `GPow::new`'s, by `gpow_new_alloc_spec` from `malloc`, `Index::new`, `Index::insert`
  and `memcpy`.
- `noPanic`: the run stops at an allocation failure only. Every part above allows any stop entry, and
  `ExecuteOnceSpec` does not: the parts' panics have to be refuted at their sites (decision 14(c)'s
  conversion, which lane A does for its own contracts). Owner: TopoP1. -/
theorem executeOnce_of_parts
    (hparts : ∀ σ (E : PoolEnv) dt program bl seg m0, E.On tcell tb soff →
      ExecuteOncePre PR rt S σ E dt x PW program bl seg m0 →
      ∃ T Fr FrW, OnceParts K rt Ss Sw kseg T x program Fr FrW seg m0
        (ExecuteOncePostM XR rt S σ E dt x program seg m0))
    (hp : Placed ProverX64V3Clmul.Execute.SegmentsRun.code kseg)
    (hpd : Placed ProverX64V3Clmul.Execute.ExecuteRunVec2.code kd)
    (hps : Placed ProverX64V3Clmul.Execute.SegmentsSegmentSegment.code ks)
    (hpr : Placed ProverX64V3Clmul.DropGlue.RowSet.rsCode kr)
    (hpo : Placed ProverX64V3Clmul.Execute.PredictionOwn.code ko)
    (hpa : Placed ProverX64V3Clmul.Isa.RustcRustAlloc.code ka)
    (hpg : Placed ProverX64V3Clmul.Execute.HintsGPowGPow.code kg) (hdk : DfKept)
    (hc : Contracts rt S0 tbk cell off) (hS : S0 ≤ Ss)
    (hN : GPowNewAllocSpec rt (Ss + ProverX64V3Clmul.Execute.WalkMem.walkFrame - gpowNewFrame))
    (hwalk : WalkMemSpec K rt Sw)
    (noPanic : ∀ σ (E : PoolEnv) dt program bl seg, E.On tcell tb soff →
      SpecOrStop (Kraken.label! executeOnceLabel)
        (ExecuteOncePre PR rt S σ E dt x PW program bl seg)
        (ExecuteOncePostM XR rt S σ E dt x program seg) →
      SpecOrAlloc (Kraken.label! executeOnceLabel)
        (ExecuteOncePre PR rt S σ E dt x PW program bl seg)
        (ExecuteOncePostM XR rt S σ E dt x program seg)) :
    ExecuteOnceSpec PR XR rt S tcell tb soff x PW := by
  intro σ E dt program bl seg hon
  refine noPanic σ E dt program bl seg hon fun m0 hpre ↦ ?_
  obtain ⟨T, Fr, FrW, hP⟩ := hparts σ E dt program bl seg m0 hon hpre
  exact (once_run hP hp hpd hps hpr hpo hpa hpg hdk hc hS hN hwalk).mono fun _ h ↦ h.symm

/-- **`execute_with` meets its contract**, from `execute_once`'s parts: `execute_with_spec` on
`executeOnce_of_parts`' conclusion. -/
theorem execute_with_of_parts {kw Se : Nat} {I : PoolEnv → Nat → MachineData → Prop}
    (hpw : Placed ProverX64V3Clmul.Execute.ExecuteExecuteWith.code kw)
    (hone : ExecuteOnceSpec PR XR rt S tcell tb soff x PW) (hSe : S + 672 ≤ Se) :
    Form.ExecuteWithSpec (Form.poolVocab I) PR XR rt Se tcell tb soff x PW :=
  ProverX64V3Clmul.Shim.ExecuteWith.execute_with_spec hpw hone hSe

end

end

#guard_axioms executeOnce_of_parts
#guard_axioms execute_with_of_parts

end ProverX64V3Clmul.Execute.ExecOnce
