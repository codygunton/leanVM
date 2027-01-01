module

public import ProverX64V3Clmul.Runtime.OnEach
public import ProverX64V3Clmul.Execute.SegRun.Top.FinCalls
public import ProverX64V3Clmul.Execute.SegRun.Top.SegFinish
import ProverX64V3Clmul.Execute.SegRun.Top.RanNext
import ProverX64V3Clmul.Execute.SegRun.Top.RanEnds
import ProverX64V3Clmul.Execute.SegRun.Top.SegRunShared
import ProverAsm.Heavy

/-!
# `segments::run` through all its passes, on one path (x86-64)

`segRun_finish` names the states of the first dispatch only. Here each pass of the loop is on the path, in the order of the model's passes.

- `PassStep`: one pass from the loop's head (44) for the model's state `s`: with `ws`, its calls of `walk::<Mem>` in their order (`WalksOn`): to the first mark, then to iterations 1 to 5, each from the state
  where the model's walk before it stops. Then the pass's launch (`LaunchOn`): the launch (2006), the workers' join (2131), `finish`'s entry (3625), the next head. In the place of each call after
  the first, and of the launch, the pass may be over (`OverOn`): the next head with no dispatch, or the epilogue (4843), where the model's pass ends before a dispatch (`PassEnds`);
- `PassesOn k`: at most `k` passes, one after the other, and `End` from the epilogue on; `HeadsOn`: the first head, then `PassesOn` for some `k`;
- `F` in these says what a next state is (`LegRead`): `namedLeg`, or by **`HeadsOnOf.first`** `firstLeg`: each leg up to its first stop. `ws`: with all calls of `walk::<Mem>` of each pass, or only with the
  first. `HeadsOn` is for `namedLeg` and without `ws`;
- `join_to_drops`: from the join to `finish`'s entry, from it to 4690, after its append and the drop of the outputs (`AtDrops`), and to the next head; `join_to_head`: the same without 4690; `passes_onPath`: all passes; **`segRun_way`**: from `segments::run`'s entry through all passes to its return
  (`SegWay`).

The count `k` exists by the measure of `Serial.passes`: each pass that goes on takes a step, and a run has fewer than `maxSteps`.

**Not stated**: that no other state at the pc of a named one came before it, or that no other call of `walk::<Mem>` is between two named ones; the return of each walk. Where the path goes to the epilogue with no
launch, the model's pass has no dispatch, so no state is at a launch of that pass (`no_launch`).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region)
open ProverAsm.Contract.Prove
open ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Model.Execute (WalkState interpMark maxSteps)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Prediction Arg SegOut Walk prep body execDriver execInterp segMachine pass_steps)
open ProverX64V3Clmul.DispKit
open ProverX64V3Clmul.Hints (TableMem)
open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverX64V3Clmul.Execute.ExecOnce (SegRunPostShared topoEnv)
open ProverX64V3Clmul.Execute.SegRun.Top.Serial
open ProverX64V3Clmul.Execute.SegRun.Top.Merge (AtRan)
open ProverX64V3Clmul.Execute.SegRun.Top.Leave (dispatchCounts_of_entry)
open ProverX64V3Clmul.Execute.WalkMem (walkFrame)
open ProverX64V3Clmul.DispKit (CanIn ChainKind)
open scoped List

@[expose] public section

/-- **The pass from `s` is over with no dispatch, at `q`**, after the states `D`: at the epilogue, where the model's pass has no dispatch and does not go on (`PassEnds`), and then `End`; or at the next
head, where the model's pass goes on, and then `Rec`; or in a stop. -/
def OverOn [Host] (Stop : MachineState → Prop) (End : List MachineState → Prop) (Rec : Ctx → WalkState GPow → List MachineState → Prop) (c : Ctx) (s : WalkState GPow) (D : List MachineState)
    (q : MachineState) : Prop :=
  Stop q ∨ (PassEnds c s ∧ AtRet c q ∧ End (D ++ [q])) ∨
    ∃ y w, Walk (execInterp c.plan) .first s (.ok (true, y)) ∧ prep (execDriver (T := GPow) c.plan) c.threads y (.exit (.cont w)) ∧ Face44 c w q ∧ Rec c w (D ++ [q])

/-- **The launch `q` of the pass from `s`**, after the states `D`, with the model's dispatch of `p`; then the join `j`; then `finish`'s entry `f` and the next head `h`, and `Rec`; or, where the
segments or their merge fail, the epilogue `f` and `End`. A stop (`Stop`) may be in the place of `j`, `f` or `h`. -/
def LaunchOn [Host] (F : LegRead) (Stop : MachineState → Prop) (off : Nat) (End : List MachineState → Prop) (L : List MachineState) (Rec : Ctx → WalkState GPow → List MachineState → Prop)
    (c : Ctx) (s : WalkState GPow) (D : List MachineState) (q : MachineState) : Prop :=
  ∃ t yp p n, AtLaunch c s t yp p n q ∧ ∃ j, F L Stop (D ++ [q]) j ∧ (Stop j ∨ ∃ c', GoesOn c off c' ∧ JoinedCut c' s t yp p n j ∧
    ∃ f, F L Stop (D ++ [q] ++ [j]) f ∧ (Stop f ∨ (Failed c' p n yp ∧ LastPass c' s ∧ AtRet c' f ∧ End (D ++ [q] ++ [j] ++ [f])) ∨
      (∃ es ob gs, AtFinish c' s t yp p n es ob gs (topParts c') f) ∧
        ∃ h, F L Stop (D ++ [q] ++ [j] ++ [f]) h ∧ (Stop h ∨ ∃ w, Walk (execInterp c'.plan) .first s (.ok (true, t)) ∧
          body (execDriver c'.plan) (segMachine c'.plan) c'.threads t (.cont w) ∧ Face44 c' w h ∧ Rec c' w (D ++ [q] ++ [j] ++ [f] ++ [h]))))

/-- **After the call of the walk to iteration `k`, from the model's state `x`, the last of `D`**: `r` more calls (`AtWalk`), to the mark `mk` at `pc`, each from the state `x'` where the model's walk
before it stops; then `Fin`. `At D q`: `q` is the next state after `D`. In the place of each of them `Over`. -/
def WalksOn [Host] (At : List MachineState → MachineState → Prop) (c : Ctx) (pc mk : Nat) (Over Fin : List MachineState → MachineState → Prop) : Nat → Nat → WalkState GPow → List MachineState → Prop
  | 0 => fun _ _ D ↦ ∃ q, At D q ∧ (Over D q ∨ Fin D q)
  | r + 1 => fun k x D ↦ ∃ q, At D q ∧ (Over D q ∨ ∃ x', Walk (execInterp c.plan) (.at pc mk k) x (.ok (true, x')) ∧
      AtWalk c (A2.walkRet (k + 1)) x' (.at pc mk (k + 1)) q ∧ WalksOn At c pc mk Over Fin r (k + 1) x' (D ++ [q]))

/-- **After the head for the pass from `s`, the last of `D`**: the pass's first call of `walk::<Mem>`, to the first mark, with its precondition at `s`. -/
def FirstWalkOn [Host] (L : List MachineState) (c : Ctx) (s : WalkState GPow) (D : List MachineState) : Prop :=
  ∃ v, D ++ [v] <+ L ∧ v.pc = Kraken.label! ExecuteMem.entryLabel ∧ retOf v.data = Host.addrOf (c.k + 56) ∧
    ∃ σ es bl tb, WalkMem.WalkMemPre c.K c.rt c.S σ c.plan c.prog s es .first bl tb v.data

/-- **One pass, from the loop's head for the model's state `s`, the last of `D`**, in the call `c`, each next state as `F` reads it. `Rec c' w D'`: what holds from the next head, for the state `w` in
the call `c'` that goes on.

- With `ws`: its first call `v` of `walk::<Mem>` (to the first mark), the call to iteration 1, the calls to iterations 2 to 5, and the launch (`LaunchOn`), in this order; or, in the place of each after
  `v`, the pass is over with no dispatch, or in a stop (`OverOn`).
- Without: the first call of `walk::<Mem>` (`FirstWalkOn`); and a stop, the epilogue, the next head or the launch. The place of the walk against these is not said. -/
def PassStep [Host] (F : LegRead) (ws : Bool) (Stop : MachineState → Prop) (off : Nat) (End : List MachineState → Prop) (L : List MachineState) (Rec : Ctx → WalkState GPow → List MachineState → Prop)
    (c : Ctx) (s : WalkState GPow) (D : List MachineState) : Prop :=
  match ws with
  | false => FirstWalkOn L c s D ∧ ∃ q, F L Stop D q ∧ (Stop q ∨ (PassEnds c s ∧ AtRet c q ∧ End (D ++ [q])) ∨
      (∃ y w, Walk (execInterp c.plan) .first s (.ok (true, y)) ∧ prep (execDriver (T := GPow) c.plan) c.threads y (.exit (.cont w)) ∧ Face44 c w q ∧ Rec c w (D ++ [q])) ∨
      LaunchOn F Stop off End L Rec c s D q)
  | true => ∃ v, F L (fun _ ↦ False) D v ∧ AtWalk c 56 s .first v ∧ ∃ q, F L Stop (D ++ [v]) q ∧ (OverOn Stop End Rec c s (D ++ [v]) q ∨
      ∃ y mk, Walk (execInterp c.plan) .first s (.ok (true, y)) ∧ interpMark c.plan y.2.1.pc = some mk ∧ AtWalk c 98 y (.at y.2.1.pc mk 1) q ∧
        WalksOn (F L Stop) c y.2.1.pc mk (OverOn Stop End Rec c s) (LaunchOn F Stop off End L Rec c s) 4 1 y (D ++ [v] ++ [q]))

/-- **At most `k` passes**, each from its head, up to the epilogue and `End`, or to a stop. -/
def PassesOn [Host] (F : LegRead) (ws : Bool) (Stop : MachineState → Prop) (off : Nat) (End : List MachineState → Prop) (L : List MachineState) : Nat → Ctx → WalkState GPow → List MachineState → Prop
  | 0 => fun _ _ _ ↦ False
  | k + 1 => PassStep F ws Stop off End L (PassesOn F ws Stop off End L k)

/-- **From `segments::run`'s entry in the call `c`, the last of `D`**: the first head of its loop, and all passes from it. -/
def HeadsOnOf [Host] (F : LegRead) (ws : Bool) (Stop : MachineState → Prop) (off : Nat) (End : List MachineState → Prop) (L : List MachineState) (c : Ctx) (D : List MachineState) : Prop :=
  ∃ h, D ++ [h] <+ L ∧ Face44 c c.x0 h ∧ ∃ k, PassesOn F ws Stop off End L k c c.x0 (D ++ [h])

/-- **`HeadsOnOf` where each state is only named on the path**, and of the walks of a pass only the first. -/
def HeadsOn [Host] (Stop : MachineState → Prop) (off : Nat) (End : List MachineState → Prop) (L : List MachineState) (c : Ctx) (D : List MachineState) : Prop :=
  HeadsOnOf namedLeg false Stop off End L c D

/-- **From the state `st`, the call `c` of `segments::run`, each path from `b` goes on through all passes** (`HeadsOnOf`, with the stops `Stop'`), and from the epilogue on it has each `End` that
follows from a run to a state with `Q`, or to a stop in `Stop`. -/
def SegWayOf [Host] (ws : Bool) (b : MachineState) (Stop Stop' : MachineState → Prop) (off : Nat) (c : Ctx) (Q : MachineState → Prop) (st : MachineState) : Prop :=
  ∀ (End : List MachineState → List MachineState → Prop) (C : List MachineState),
    (∀ C q, Eventually (step1 Host.exe) (fun r ↦ Q r ∨ Stop r) q → Can b C q (fun L ↦ End L (C ++ [q]))) → Can b C st (fun L ↦ HeadsOnOf namedLeg ws Stop' off (End L) L c (C ++ [st]))

/-- **`SegWayOf` for a chain of the kind `μ`.** **From the state `st`, the call `c` of `segments::run`, each path from `b` goes on through all passes** (`HeadsOnOf`, with the stops `Stop'`), and from the epilogue on it has each `End` that
follows from a run to a state with `Q`, or to a stop in `Stop`. -/
def SegWayIn [Host] (μ : ChainKind) (ws : Bool) (b : MachineState) (Stop Stop' : MachineState → Prop) (off : Nat) (c : Ctx) (Q : MachineState → Prop) (st : MachineState) : Prop :=
  ∀ (End : List MachineState → List MachineState → Prop) (C : List MachineState),
    (∀ C q, Eventually (step1 Host.exe) (fun r ↦ Q r ∨ Stop r) q → CanIn μ b C q (fun L ↦ End L (C ++ [q]))) → CanIn μ b C st (fun L ↦ HeadsOnOf namedLeg ws Stop' off (End L) L c (C ++ [st]))

/-- **`SegWayOf` with only the first walk of each pass.** -/
abbrev SegWay [Host] (b : MachineState) (Stop Stop' : MachineState → Prop) (off : Nat) (c : Ctx) (Q : MachineState → Prop) (st : MachineState) : Prop :=
  SegWayOf false b Stop Stop' off c Q st

/-- **The stops of the call `c` are in `Stop`**: `J` has those of its claims; the others are a failed allocation, a stop of a pass's serial part, and one of the merge, which overflows a capacity only
where the dispatch fails and `BareMerge` does not hold. -/
structure PassStops [Host] (J Stop : MachineState → Prop) (c : Ctx) (S : Nat) : Prop where
  claims : Prep.ClaimRuns J c S
  alloc : ∀ {st}, AllocAbort st → Stop st
  serial : ∀ {s : WalkState GPow} {st}, Cont c s → PassStop c s st → Stop st
  merge : ∀ {p : Prediction Arg} {n : Nat} {yp : WalkState GPow} {st}, ProverX64V3Clmul.Runtime.FailStop (Failed c p n yp ∧ ¬ Merge.BareMerge c) st → Stop st

/-- **The outputs are dropped** at `d` (4690), after `finish` with its append, from `finish`'s entry `f` (3625): the objects hold the dispatch's result (`DropsDone`), with the pool there; and the facts of
`finish`'s passes, of the append and of the drops, for the values that `finish` read at `f` (`FinishWords`). -/
def AtDrops [Host] (c : Ctx) (s t yp : WalkState GPow) (p : Prediction Arg) (n : Nat) (f d : MachineState) : Prop :=
  (∃ (es : List ProverAsm.Model.Trace.Emit) (bl own : List Region) (σ : RtState) (tb : Option ProverX64V3Clmul.Hints.GPowHdr), Leave.DropsDone c s t yp p n es bl own σ tb d ∧ SiteIn c σ tb (bl ++ own) d.data.dmem ∧
    ExecOnce.LinksStatic d.data.dmem c.ma) ∧
  ∃ (es : List ProverAsm.Model.Trace.Emit) (bl own : List Region) (σ : RtState) (tb : Option ProverX64V3Clmul.Hints.GPowHdr) (P : PoolPlace) (l : Nat → BitVec 64 × Nat) (obl : Nat → List Region)
    (fx : Nat → List (BitVec 64 × Nat)) (z : StackParts), AtFin c s t yp p n es bl own σ tb f ∧ AtSite c P σ l tb (bl ++ own) f.data.dmem ∧ z.Fit (c.S + walkFrame) P.Sd ∧
      FinishWords c P σ l obl fx z f.data.dmem d

end

public section

section
variable [Host] {F F' : LegRead} {Stop Stop' : MachineState → Prop} {off : Nat} {End End' : List MachineState → Prop} {L : List MachineState}

/-- The same walks for another reading of the legs. `leg`: a leg of the first reading is one of the second. -/
theorem WalksOn.mono {At At' : List MachineState → MachineState → Prop} {c : Ctx} {pc mk r k : Nat} {x : WalkState GPow} {D : List MachineState} {Over Over' Fin Fin' : List MachineState → MachineState → Prop}
    (h : WalksOn At c pc mk Over Fin r k x D)
    (leg : ∀ {D} {X Y : MachineState → Prop}, (∃ q, At D q ∧ (Over D q ∨ X q)) → (∀ q, X q → Y q) → ∃ q, At' D q ∧ (Over' D q ∨ Y q)) (hF : ∀ D q, Fin D q → Fin' D q) :
    WalksOn At' c pc mk Over' Fin' r k x D := by
  induction r generalizing k x D with
  | zero => exact leg h (hF D)
  | succ r ih => exact leg h fun _ ⟨x', b1, b2, b3⟩ ↦ ⟨x', b1, b2, ih b3⟩

/-- **The end of the walks**: the pass is over there, or it is the launch. -/
theorem WalksOn.exit {At : List MachineState → MachineState → Prop} {c : Ctx} {pc mk r k : Nat} {x : WalkState GPow} {D : List MachineState} {Over Fin : List MachineState → MachineState → Prop}
    (h : WalksOn At c pc mk Over Fin r k x D) : ∃ D' q, At D' q ∧ (Over D' q ∨ Fin D' q) := by
  induction r generalizing k x D with
  | zero => exact ⟨D, h⟩
  | succ r ih =>
    obtain ⟨q, hq, h | ⟨x', -, -, h⟩⟩ := h
    · exact ⟨D, q, hq, .inl h⟩
    · exact ih h

/-- **A pass ends on the path**: it is over with no dispatch, or it is at its launch. -/
theorem PassStep.exit {ws : Bool} {Rec : Ctx → WalkState GPow → List MachineState → Prop} {c : Ctx} {s : WalkState GPow} {D : List MachineState} (h : PassStep namedLeg ws Stop off End L Rec c s D) :
    ∃ D' q, D' ++ [q] <+ L ∧ (OverOn Stop End Rec c s D' q ∨ LaunchOn namedLeg Stop off End L Rec c s D' q) := by
  cases ws with
  | false =>
    obtain ⟨-, q, hq, h⟩ := h
    exact ⟨D, q, hq, by simpa only [OverOn, or_assoc] using h⟩
  | true =>
    obtain ⟨v, -, -, q, hq, h | ⟨y, mk, -, -, -, h⟩⟩ := h
    · exact ⟨_, q, hq, .inl h⟩
    · exact h.exit

/-- All passes for another reading of the legs. `leg`: a leg of the first reading is one of the second; `h0`: so is a leg with no stop. -/
theorem PassesOn.read {ws : Bool} (h0 : ∀ D q, F L (fun _ ↦ False) D q → F' L (fun _ ↦ False) D q)
    (leg : ∀ {D} {X Y : MachineState → Prop}, (∃ q, F L Stop D q ∧ (Stop q ∨ X q)) → (∀ q, X q → Y q) → ∃ q, F' L Stop' D q ∧ (Stop' q ∨ Y q)) (h2 : ∀ D, End D → End' D) :
    ∀ {k : Nat} {c : Ctx} {s : WalkState GPow} {D : List MachineState}, PassesOn F ws Stop off End L k c s D → PassesOn F' ws Stop' off End' L k c s D := by
  intro k
  induction k with
  | zero => exact fun h ↦ h
  | succ k ih =>
    intro c s D h
    have launch : ∀ D q, LaunchOn F Stop off End L (PassesOn F ws Stop off End L k) c s D q → LaunchOn F' Stop' off End' L (PassesOn F' ws Stop' off End' L k) c s D q := fun D q ⟨t, yp, p, n, a1, h⟩ ↦ by
      refine ⟨t, yp, p, n, a1, leg h fun j ⟨c', a2, a3, h⟩ ↦ ⟨c', a2, a3, leg h fun f h ↦ h.imp (fun ⟨b1, b2, b3, b4⟩ ↦ ⟨b1, b2, b3, h2 _ b4⟩) fun ⟨b1, h⟩ ↦ ⟨b1, leg h ?_⟩⟩⟩
      exact fun h ⟨w, d1, d2, d3, d4⟩ ↦ ⟨w, d1, d2, d3, ih d4⟩
    -- a leg where the pass may be over
    have over : ∀ {D} {X Y : MachineState → Prop}, (∃ q, F L Stop D q ∧ (OverOn Stop End (PassesOn F ws Stop off End L k) c s D q ∨ X q)) → (∀ q, X q → Y q) →
        ∃ q, F' L Stop' D q ∧ (OverOn Stop' End' (PassesOn F' ws Stop' off End' L k) c s D q ∨ Y q) := fun h hX ↦ by
      simp only [OverOn, or_assoc] at h ⊢
      exact leg h fun q ↦ Or.imp (fun ⟨a1, a2, a3⟩ ↦ ⟨a1, a2, h2 _ a3⟩) (Or.imp (fun ⟨y, w, a1, a2, a3, a4⟩ ↦ ⟨y, w, a1, a2, a3, ih a4⟩) (hX q))
    cases ws with
    | false =>
      obtain ⟨hv, h⟩ := h
      refine ⟨hv, ?_⟩
      have h' := over (D := D) (X := LaunchOn F Stop off End L (PassesOn F false Stop off End L k) c s D) (by simpa only [OverOn, or_assoc] using h) (launch D)
      simpa only [OverOn, or_assoc] using h'
    | true =>
      obtain ⟨v, hv, a, h⟩ := h
      exact ⟨v, h0 _ _ hv, a, over h fun q ⟨y, mk, b1, b2, b3, b4⟩ ↦ ⟨y, mk, b1, b2, b3, b4.mono over launch⟩⟩

/-- Other stops and another end; `h1`: only at the states of the path. -/
theorem PassesOn.map {ws : Bool} (h1 : ∀ q ∈ L, Stop q → Stop' q) (h2 : ∀ D, End D → End' D) {k : Nat} {c : Ctx} {s : WalkState GPow} {D : List MachineState} (h : PassesOn namedLeg ws Stop off End L k c s D) :
    PassesOn namedLeg ws Stop' off End' L k c s D :=
  h.read (fun _ _ h ↦ h) (fun ⟨q, hq, h⟩ hX ↦ ⟨q, hq, h.imp (h1 q (hq.subset (List.mem_append_right _ (List.mem_singleton_self _)))) (hX q)⟩) h2

theorem HeadsOnOf.map {ws : Bool} {c : Ctx} {D : List MachineState} (h1 : ∀ q ∈ L, Stop q → Stop' q) (h2 : ∀ D, End D → End' D) (h : HeadsOnOf namedLeg ws Stop off End L c D) :
    HeadsOnOf namedLeg ws Stop' off End' L c D := by
  obtain ⟨st, a1, a2, k, a3⟩ := h
  exact ⟨st, a1, a2, k, a3.map h1 h2⟩

theorem HeadsOn.map {c : Ctx} {D : List MachineState} (h1 : ∀ q ∈ L, Stop q → Stop' q) (h2 : ∀ D, End D → End' D) (h : HeadsOn Stop off End L c D) : HeadsOn Stop' off End' L c D := HeadsOnOf.map h1 h2 h

/-- **All passes with each leg up to its first stop.** -/
theorem HeadsOnOf.first {ws : Bool} {c : Ctx} {D : List MachineState} (h2 : ∀ D, End D → End' D) (h : HeadsOnOf namedLeg ws Stop off End L c D) : HeadsOnOf firstLeg ws Stop off End' L c D := by
  obtain ⟨st, a1, a2, k, a3⟩ := h
  exact ⟨st, a1, a2, k, a3.read (fun _ _ h ↦ (first_or h).elim (fun ⟨_, _, h⟩ ↦ h.elim) id) leg_first h2⟩

end

variable [Host] {G : Ctx → Prop} {b : MachineState} {Stop Stop' : MachineState → Prop} {c e : Ctx} {s t yp : WalkState GPow} {p : Prediction Arg} {n off S Sd : Nat}
  {tls cell : BitVec 64} {st : MachineState}

/-- **Where the model's pass from `s` has no dispatch, no state is at a launch of this pass.** -/
theorem no_launch (h : NoReady c s) : ¬ AtLaunch c s t yp p n st := by
  rintro ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hL, -⟩
  obtain ⟨_, hp, -⟩ := hL.pass
  exact h _ _ _ _ hp.walk hp.prep

/-- The same way to a later state. -/
theorem SegWayIn.bind {μ : ChainKind} {ws : Bool} {Q Q' : MachineState → Prop} (h : SegWayIn μ ws b Stop Stop' off c Q st) (hq : ∀ r, Q r → Eventually (step1 Host.exe) (fun r ↦ Q' r ∨ Stop r) r) :
    SegWayIn μ ws b Stop Stop' off c Q' st := fun End C hend ↦
  h End C fun C q h ↦ hend C q (h.bind fun r h ↦ h.elim (hq r) fun h ↦ .done _ (.inr h))

/-- `bind` for some path (`Can`). -/
theorem SegWayOf.bind {ws : Bool} {Q Q' : MachineState → Prop} (h : SegWayOf ws b Stop Stop' off c Q st) (hq : ∀ r, Q r → Eventually (step1 Host.exe) (fun r ↦ Q' r ∨ Stop r) r) :
    SegWayOf ws b Stop Stop' off c Q' st :=
  SegWayIn.bind (μ := .path) h hq

/-- The same way to a later state. -/
theorem SegWay.bind {Q Q' : MachineState → Prop} (h : SegWay b Stop Stop' off c Q st) (hq : ∀ r, Q r → Eventually (step1 Host.exe) (fun r ↦ Q' r ∨ Stop r) r) :
    SegWay b Stop Stop' off c Q' st := SegWayOf.bind h hq

/-- **`join_to_head` with 4690**, for the two stops of this part: a failed allocation (`ha`), and the merge's (`hm`): from the workers' join to `finish`'s entry, from it to 4690 or to a stop, and from there to the next head. After 4690 there is no stop. -/
theorem join_to_drops (L0 : CallLib c tls cell off Sd) (ha : ∀ {st}, AllocAbort st → Stop st)
    (hm : ∀ {p : Prediction Arg} {n : Nat} {yp : WalkState GPow} {st}, ProverX64V3Clmul.Runtime.FailStop (Failed c p n yp ∧ ¬ Merge.BareMerge c) st → Stop st) (hs : LoopBy s) {es : List ProverAsm.Model.Trace.Emit} {bl own : List Region}
    {σ : RtState} {tb : Option ProverX64V3Clmul.Hints.GPowHdr} {ob : BitVec 64} (h : AtRan c s t yp p n es bl own σ tb st) (hsi : SiteIn c σ tb (bl ++ own) st.data.dmem)
    (hls : ExecOnce.LinksStatic st.data.dmem c.ma) (hob : WordAt st.data.dmem (c.R + 536#64) 8 ob.toNat) :
    Eventually (step1 Host.exe) (fun f ↦ Stop f ∨ (Failed c p n yp ∧ LastPass c s ∧ AtRet c f) ∨ (∃ es ob gs, AtFinish c s t yp p n es ob gs (topParts c) f) ∧
      Eventually (step1 Host.exe) (fun d ↦ Stop d ∨ AtDrops c s t yp p n f d ∧ Eventually (step1 Host.exe) (fun h ↦ ∃ w, Walk (execInterp c.plan) .first s (.ok (true, t)) ∧
        body (execDriver c.plan) (segMachine c.plan) c.threads t (.cont w) ∧ Face44 c w h) d) f) st := by
  have hT : ∀ {σ tb lv d}, SiteIn c σ tb lv d → 0 < c.threads := fun ⟨_, _, hS, _⟩ ↦ by
    obtain ⟨_, _, -, -, -, -, h1⟩ := hS.ready.1.1
    exact h1
  have W := L0.join.lib
  have F := L0.finish
  have hp := W.placed
  let _ : ObPin := ⟨(· = ob), True⟩
  refine (ran_ends L0.merge hp W.facts W.pre L0.drop (dispatchCounts_of_entry W.pre) h hs.sizes.links (fun ob' h' ↦ BitVec.eq_of_toNat_eq (h'.2.symm.trans hob.2)) hsi hls).mono fun f h1 ↦ ?_
  rcases h1 with ⟨bl', own', σ1, tb1, -, hA, ⟨P, l, S, hh⟩, -, hls1⟩ | ⟨hf, h1⟩ | h1
  swap
  · obtain ⟨v, hv, rfl⟩ := id h.ran.pass
    exact .inr (.inl ⟨hf, .of_body (o := .abort) hv.walk (body_of_ready hv.prep (Leave.failed_dispatch hf)) nofun, h1⟩)
  swap
  · exact .inl (hm h1)
  refine .inr (.inr ⟨?_, ?_⟩)
  · -- `finish`'s entry, as `finish_frame` has it
    have hz : (topParts c).Fit (c.S + walkFrame) P.Sd := by
      have h1 : P.Sd + drainFrame + 232 ≤ c.S + walkFrame := S.ctx.stack.sd
      exact ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, by show c.S + walkFrame - 232 + 232 ≤ _; omega, Nat.le_refl _, by show _ ≤ c.S + walkFrame - 232; omega⟩
    obtain ⟨obl, fx, sb, f1, f2, f3, f4, f5, f6, f7, f8⟩ := hA.finIn W.facts.held S hz
    obtain ⟨_, gs, _, ob2, _, -, -, hpos, -, -, -, -, -, h24, -, h16, -⟩ := hA.model
    have hL : wordOf f.data.dmem (c.R + 16#64) 8 = gs.length := h16.2
    obtain ⟨it, hsl⟩ := hA.slots
    refine ⟨es, ob2, gs, bl', own', σ1, tb1, P, l, obl, fx, sb, hA.base.at', hA, S, hh, hz, ?_, hL, ?_, ?_, hA.ins, f1, f6, f8, f5, f2, f3, f4, f7⟩
    · show BitVec.ofNat 64 (wordOf f.data.dmem (c.R + 24#64) 8) = ob2
      rw [h24.2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    · show 0 < wordOf f.data.dmem (c.R + 16#64) 8
      rw [hL]
      exact hpos
    · exact hsl.mask
  -- `finish` and the drops after it
  have hh1 : PoolHeld c P σ1 l f.data.dmem := hh F.reads
  have ho : BitVec.ofNat 64 off = BitVec.ofNat 64 P.off := F.scr.trans hh1.fit.symm
  replace S : AtSite c { P with Sd := Sd, off := off } σ1 l tb1 (bl' ++ own') f.data.dmem := ⟨S.toPoolSite.withPlace F.calls.fit ho, S.inTask, S.clear⟩
  replace hh1 := hh1.withPlace (Sd := Sd) ho
  refine (hA.finish_calls_words W.pre W.layout S hh1 (hA.finInput S hh1 F.ro W.kit (F.reads _) hls1) hls1 hp F.calls rfl rfl F.tls).mono fun st2 h2 ↦ ?_
  rcases h2 with h2 | ⟨⟨es2, bl2, own2, σ2, tb2, D, hS, hls2⟩, obl, fx, z, hz, hw⟩
  · have hks : yp.2.2.size ≤ yp.2.1.steps := by
      obtain ⟨v, hv, rfl⟩ := id hA.pass
      exact ((hs.reaches hv.walk.reaches).sizes.reaches (ProverAsm.Model.Segments.prep_serial hv.prep)).ks
    exact .inl (ha (h2.abort fun h ↦ h hks))
  refine .inr ⟨⟨⟨es2, bl2, own2, σ2, tb2, D, hS, hls2⟩, _, bl', own', σ1, tb1, _, l, obl, fx, z, hA, S, hz, hw⟩, ?_⟩
  obtain ⟨_, _, hD, -⟩ := D.model
  have L : PassLib c := .of_join L0.join L0.merge.memcpy L0.drop
  obtain ⟨v, hpass, rfl⟩ := D.pass
  exact (drops_head L.placed L.pre L.layout L.free L.cpy L.drop L.counts D (hS.poolAt hD.base.sofar (hT hS) hls2)).mono fun _ ⟨w, hdw, h2⟩ ↦
    ⟨w, hpass.walk, ⟨_, hpass.prep, _, hdw, rfl⟩, h2⟩

/-- **From the workers' join of a dispatch**: to `finish`'s entry, and from it to the next head, at the state that the model's pass gives; or, where the segments or their merge fail, to the
epilogue of the model's last pass; or to a stop. The steps are those of `join_through_finish`, up to the next head. -/
theorem join_to_head {J : MachineState → Prop} (L0 : CallLib c tls cell off Sd) (hP : PassStops J Stop c S) (hs : LoopBy s) {es : List ProverAsm.Model.Trace.Emit} {bl own : List Region}
    {σ : RtState} {tb : Option ProverX64V3Clmul.Hints.GPowHdr} {ob : BitVec 64} (h : AtRan c s t yp p n es bl own σ tb st) (hsi : SiteIn c σ tb (bl ++ own) st.data.dmem)
    (hls : ExecOnce.LinksStatic st.data.dmem c.ma) (hob : WordAt st.data.dmem (c.R + 536#64) 8 ob.toNat) :
    Eventually (step1 Host.exe) (fun f ↦ Stop f ∨ (Failed c p n yp ∧ LastPass c s ∧ AtRet c f) ∨ (∃ es ob gs, AtFinish c s t yp p n es ob gs (topParts c) f) ∧
      Eventually (step1 Host.exe) (fun h ↦ Stop h ∨ ∃ w, Walk (execInterp c.plan) .first s (.ok (true, t)) ∧ body (execDriver c.plan) (segMachine c.plan) c.threads t (.cont w) ∧ Face44 c w h) f) st :=
  (join_to_drops L0 hP.alloc hP.merge hs h hsi hls hob).mono fun _ ↦ Or.imp_right <| Or.imp_right <| And.imp_right fun h ↦
    h.bind fun _ h ↦ h.elim (fun h ↦ .done _ (.inl h)) fun h ↦ h.2.mono fun _ ↦ .inr

/-- **The calls of `walk::<Mem>` on the path**, from the call `w` for iteration `k`. `hO`, `hF`: from where the pass is over, and from the launch, what `Over` and `Fin` say. -/
theorem walks_onPath_in {μ : ChainKind} {κ : Type} {Out Fn : MachineState → Prop} {Over Fin : κ → List MachineState → List MachineState → MachineState → Prop} {pc mk : Nat}
    (hO : ∀ C q, Out q → Runs Host.exe b q → CanIn μ b C q (fun L ↦ ∃ i, Over i L C q)) (hF : ∀ C q, Fn q → Runs Host.exe b q → CanIn μ b C q (fun L ↦ ∃ i, Fin i L C q)) {r k : Nat} {x : WalkState GPow}
    {w : MachineState} {C : List MachineState} (h : A2.LaterWalks c pc mk Out Fn r k x w) : CanIn μ b C w (fun L ↦ ∃ i, WalksOn (fun D q ↦ D ++ [q] <+ L) c pc mk (Over i L) (Fin i L) r k x (C ++ [w])) := by
  induction r generalizing k x w C with
  | zero =>
    refine .next h fun q hq r0 r1 ↦ ?_
    rcases hq with hq | hq
    · exact (hO _ q hq (r0.trans r1)).mono fun _ hL ⟨i, h⟩ ↦ ⟨i, q, hL, .inl h⟩
    · exact (hF _ q hq (r0.trans r1)).mono fun _ hL ⟨i, h⟩ ↦ ⟨i, q, hL, .inr h⟩
  | succ r ih =>
    refine .next h fun q hq r0 r1 ↦ ?_
    rcases hq with hq | ⟨x', a1, a2, a3⟩
    · exact (hO _ q hq (r0.trans r1)).mono fun _ hL ⟨i, h⟩ ↦ ⟨i, q, hL, .inl h⟩
    · exact (ih a3).mono fun _ hL ⟨i, h⟩ ↦ ⟨i, q, hL, .inr ⟨x', a1, a2, h⟩⟩

/-- `walks_onPath_in` for some path (`Can`). -/
theorem walks_onPath {κ : Type} {Out Fn : MachineState → Prop} {Over Fin : κ → List MachineState → List MachineState → MachineState → Prop} {pc mk : Nat}
    (hO : ∀ C q, Out q → Runs Host.exe b q → Can b C q (fun L ↦ ∃ i, Over i L C q)) (hF : ∀ C q, Fn q → Runs Host.exe b q → Can b C q (fun L ↦ ∃ i, Fin i L C q)) {r k : Nat} {x : WalkState GPow}
    {w : MachineState} {C : List MachineState} (h : A2.LaterWalks c pc mk Out Fn r k x w) : Can b C w (fun L ↦ ∃ i, WalksOn (fun D q ↦ D ++ [q] <+ L) c pc mk (Over i L) (Fin i L) r k x (C ++ [w])) :=
  walks_onPath_in (μ := .path) hO hF h

/-- **From the loop's head all passes are on the path**, in the order of the model's, and `End` from the epilogue on. `G`: the calls that can go on, which have the context after each setup of the
pool (`hcold`). `J`, `hP`, `h2`: the stops of their claims, their other ones and those of the pool's setup. `hT`: a stop of `Stop` that the run from `b` reaches is one of `Stop'`; `hret`: `End` from each epilogue. -/
theorem passes_onPath_in {μ : ChainKind} {ws : Bool} {End : List MachineState → List MachineState → Prop} (hG : ∀ {c}, G c → CallLib c tls cell off Sd) (hF : ∀ {c}, G c → LaunchLib c off S)
    (hcold : ∀ {c c'}, G c → GoesOn c off c' → G c') {J : MachineState → Prop} (hJ : StopsOk J) (hP : ∀ {c}, G c → PassStops J Stop c S) (h1 : ∀ st, J st → Stop st)
    (h2 : ∀ {c}, G c → c.E.writes c.m0 (addrOf poolLabel) → ProverX64V3Clmul.DispKit.PoolEnds Stop c.rt tls off) (hT : ∀ q, Stop q → Runs Host.exe b q → Stop' q)
    (hret : ∀ c q C, G c → AtRet c q → CanIn μ b C q (fun L ↦ End L (C ++ [q]))) (c : Ctx) (s : WalkState GPow) (st : MachineState) (C : List MachineState) (hc : G c)
    (hs : LoopBy s ∧ ShortBy s) (h : Face44 c s st) : CanIn μ b C st (fun L ↦ ∃ k, PassesOn namedLeg ws Stop' off (End L) L k c s (C ++ [st])) := by
  have L0 := hG hc
  have hcont : Cont c s := h.elim fun _ ⟨_, _, _, h⟩ ↦ h.cont
  have hcl : ∀ c', GoesOn c off c' → Prep.ClaimRuns J c' S := fun _ h ↦ (hP (hcold hc h)).claims
  -- the pass is over with no dispatch
  have over : ∀ C q, PassOver c s q → Runs Host.exe b q → CanIn μ b C q (fun L ↦ ∃ k, OverOn Stop' (End L) (PassesOn namedLeg ws Stop' off (End L) L k) c s C q) := fun C q hq r0 ↦ by
    rcases hq with ⟨h' | ⟨y, w, es', bl, σ, tb, a1, a2, h'⟩, hr⟩ | hq | hq
    · exact (hret c q C hc h'.1).mono fun _ _ h ↦ ⟨0, .inr (.inl ⟨⟨hr, h'.2⟩, h'.1, h⟩)⟩
    · have hf : Face44 c w q := ⟨es', bl, σ, tb, h'⟩
      have hlt := pass_steps a1 (⟨_, a2, rfl⟩ : body (execDriver c.plan) (segMachine c.plan) c.threads y (.cont w))
      exact (passes_onPath_in hG hF hcold hJ hP h1 h2 hT hret c w q C hc (bounds_keep a1 ⟨_, a2, rfl⟩ hs) hf).mono fun _ _ ⟨k, h⟩ ↦ ⟨k, .inr (.inr ⟨y, w, a1, a2, hf, h⟩)⟩
    · exact .pure fun _ _ ↦ ⟨0, .inl (hT q ((hP hc).serial hcont hq) r0)⟩
    · exact .pure fun _ _ ↦ ⟨0, .inl (hT q ((hP hc).alloc hq) r0)⟩
  -- the launch and what comes after it
  have launch : ∀ C q, (∃ t yp p n, DispatchCuts Stop off c s t yp p n q) → Runs Host.exe b q →
      CanIn μ b C q (fun L ↦ ∃ k, LaunchOn namedLeg Stop' off (End L) L (PassesOn namedLeg ws Stop' off (End L) L k) c s C q) := fun C q ⟨t, yp, p, n, a1, a2⟩ r1 ↦ by
    refine CanIn.mono (P := fun L ↦ ∃ k, ∃ j, C ++ [q] ++ [j] <+ L ∧ (Stop' j ∨ ∃ c', GoesOn c off c' ∧ JoinedCut c' s t yp p n j ∧
      ∃ f, C ++ [q] ++ [j] ++ [f] <+ L ∧ (Stop' f ∨ (Failed c' p n yp ∧ LastPass c' s ∧ AtRet c' f ∧ End L (C ++ [q] ++ [j] ++ [f])) ∨
        (∃ es ob gs, AtFinish c' s t yp p n es ob gs (topParts c') f) ∧
          ∃ h, C ++ [q] ++ [j] ++ [f] ++ [h] <+ L ∧ (Stop' h ∨ ∃ w, Walk (execInterp c'.plan) .first s (.ok (true, t)) ∧
            body (execDriver c'.plan) (segMachine c'.plan) c'.threads t (.cont w) ∧ Face44 c' w h ∧ PassesOn namedLeg ws Stop' off (End L) L k c' w (C ++ [q] ++ [j] ++ [f] ++ [h]))))) ?_
      fun _ _ ⟨k, h⟩ ↦ ⟨k, t, yp, p, n, a1, h⟩
    refine .next a2 fun j hj _ r3 ↦ ?_
    replace r3 := r1.trans r3
    rcases hj with hj | ⟨c', hc', hj⟩
    · exact .pure fun _ hL ↦ ⟨0, j, hL, .inl (hT j hj r3)⟩
    have hG' := hcold hc hc'
    obtain ⟨es, bl, own, σ, tb, ob, k1, k2, k3, k4, -⟩ := id hj
    refine .next (join_to_head (hG hG') (hP hG') hs.1 k1 k2 k3 k4) fun f hf _ r5 ↦ ?_
    replace r5 := r3.trans r5
    rcases hf with hf | ⟨b1, b2, b3⟩ | ⟨b1, b2⟩
    · exact .pure fun _ hL ↦ ⟨0, j, (List.sublist_append_left _ _).trans hL, .inr ⟨c', hc', hj, f, hL, .inl (hT f hf r5)⟩⟩
    · exact (hret c' f _ hG' b3).mono fun _ hL h ↦ ⟨0, j, (List.sublist_append_left _ _).trans hL, .inr ⟨c', hc', hj, f, hL, .inr (.inl ⟨b1, b2, b3, h⟩)⟩⟩
    refine .next b2 fun h hh _ r7 ↦ ?_
    rcases hh with hh | ⟨w, d1, d2, d3⟩
    · exact .pure fun _ hL ↦ ⟨0, j, ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _)).trans hL,
        .inr ⟨c', hc', hj, f, (List.sublist_append_left _ _).trans hL, .inr (.inr ⟨b1, h, hL, .inl (hT h hh (r5.trans r7))⟩)⟩⟩
    have hlt := pass_steps d1 d2
    exact (passes_onPath_in hG hF hcold hJ hP h1 h2 hT hret c' w h _ hG' (bounds_keep d1 d2 hs) d3).mono fun _ hL ⟨k, hk⟩ ↦
      ⟨k, j, ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _)).trans hL,
        .inr ⟨c', hc', hj, f, (List.sublist_append_left _ _).trans hL, .inr (.inr ⟨b1, h, hL, .inr ⟨w, d1, d2, d3, hk⟩⟩)⟩⟩
  cases ws with
  | false =>
    -- the first walk, and the end of the walks
    have walk : CanIn μ b C st (fun L ↦ FirstWalkOn L c s (C ++ [st])) :=
      .next (pass_walks L0.join L0.walk hs.1.sizes (ShortBy.short hs.2) h) fun v ⟨a, _⟩ _ _ ↦ .pure fun _ hL ↦ ⟨v, hL, a⟩
    have rest : CanIn μ b C st (fun L ↦ ∃ k, ∃ q, C ++ [st] ++ [q] <+ L ∧ (OverOn Stop' (End L) (PassesOn namedLeg false Stop' off (End L) L k) c s (C ++ [st]) q ∨
        LaunchOn namedLeg Stop' off (End L) L (PassesOn namedLeg false Stop' off (End L) L k) c s (C ++ [st]) q)) := by
      have ends : Eventually (step1 Host.exe) (fun q ↦ PassOver c s q ∨ ∃ t yp p n, DispatchCuts Stop off c s t yp p n q) st :=
        (pass_any L0.join L0.walk hs.1.sizes (ShortBy.short hs.2) h).bind fun q hq ↦ hq.elim
          (fun hq ↦ (cuts_of_ready_at hJ hcl h1 (h2 hc) L0 (hF hc) hs.1 hq).mono fun _ h ↦ h.imp (fun h ↦ .inr (.inr h)) id) fun hq ↦ .done _ (.inl (hq.imp_right .inl))
      refine .next ends fun q hq r0 r1 ↦ ?_
      rcases hq with hq | hq
      · exact (over _ q hq (r0.trans r1)).mono fun _ hL ⟨k, h⟩ ↦ ⟨k, q, hL, .inl h⟩
      · exact (launch _ q hq (r0.trans r1)).mono fun _ hL ⟨k, h⟩ ↦ ⟨k, q, hL, .inr h⟩
    exact (walk.and rest).mono fun _ _ ⟨h0, k, q, hL, h⟩ ↦ ⟨k + 1, h0, q, hL, by simpa only [OverOn, or_assoc] using h⟩
  | true =>
  -- the pass's walks
  refine CanIn.mono (P := fun L ↦ ∃ k, PassStep namedLeg true Stop' off (End L) L (PassesOn namedLeg true Stop' off (End L) L k) c s (C ++ [st])) ?_ fun _ _ ⟨k, h⟩ ↦ ⟨k + 1, h⟩
  refine .next (pass_walks L0.join L0.walk hs.1.sizes (ShortBy.short hs.2) h) fun v ⟨a, hv⟩ r0 r1 ↦ ?_
  refine .next hv fun q hq _ r2 ↦ ?_
  replace r2 := (r0.trans r1).trans r2
  rcases hq with hq | ⟨y, mk, b1, b2, b3, b4⟩
  · exact (over _ q hq r2).mono fun _ hL ⟨k, h⟩ ↦ ⟨k, v, (List.sublist_append_left _ _).trans hL, a, q, hL, .inl h⟩
  have b5 := b4.fin (Fin' := fun q ↦ ∃ t yp p n, DispatchCuts Stop off c s t yp p n q) fun q hq ↦
    (cuts_of_ready_at hJ hcl h1 (h2 hc) L0 (hF hc) hs.1 hq).mono fun _ h ↦ h.imp (fun h ↦ .inr (.inr h)) id
  exact (walks_onPath_in (Over := fun k L ↦ OverOn Stop' (End L) (PassesOn namedLeg true Stop' off (End L) L k) c s) (Fin := fun k L ↦ LaunchOn namedLeg Stop' off (End L) L (PassesOn namedLeg true Stop' off (End L) L k) c s)
    over launch b5).mono fun _ hL ⟨k, h⟩ ↦ ⟨k, v, (List.sublist_append_left _ _).trans hL, a, q, hL, .inr ⟨y, mk, b1, b2, b3, h⟩⟩
termination_by maxSteps - s.2.1.steps
decreasing_by all_goals omega

/-- `passes_onPath_in` for some path (`Can`). -/
theorem passes_onPath {ws : Bool} {End : List MachineState → List MachineState → Prop} (hG : ∀ {c}, G c → CallLib c tls cell off Sd) (hF : ∀ {c}, G c → LaunchLib c off S)
    (hcold : ∀ {c c'}, G c → GoesOn c off c' → G c') {J : MachineState → Prop} (hJ : StopsOk J) (hP : ∀ {c}, G c → PassStops J Stop c S) (h1 : ∀ st, J st → Stop st)
    (h2 : ∀ {c}, G c → c.E.writes c.m0 (addrOf poolLabel) → ProverX64V3Clmul.DispKit.PoolEnds Stop c.rt tls off) (hT : ∀ q, Stop q → Runs Host.exe b q → Stop' q)
    (hret : ∀ c q C, G c → AtRet c q → Can b C q (fun L ↦ End L (C ++ [q]))) (c : Ctx) (s : WalkState GPow) (st : MachineState) (C : List MachineState) (hc : G c)
    (hs : LoopBy s ∧ ShortBy s) (h : Face44 c s st) : Can b C st (fun L ↦ ∃ k, PassesOn namedLeg ws Stop' off (End L) L k c s (C ++ [st])) :=
  passes_onPath_in (μ := .path) hG hF hcold hJ hP h1 h2 hT hret c s st C hc hs h

/-- **`segments::run` from its entry through all its passes to its return** with `SegRunPostShared`. The premises are those of `segRun_finish` but its last, which this does not need; `hT`: the
stops in the run from `b`; and in the place of the stops of a dispatch any set `J` of the claims' stops, with the other stops of the calls (`hP`). -/
theorem segRun_way_in {μ : ChainKind} {ws : Bool} {S0 : Nat} {σs : RtState} {ms : MachineData} {H : BitVec 64 → Prop} {w : DataMem} (hT : ∀ q, Stop q → Runs Host.exe b q → Stop' q) {J : MachineState → Prop} (hJ : StopsOk J)
    (hP : ∀ c, c.rt = e.rt → c.K = e.K → c.plan = e.plan → c.x0 = e.x0 → LaunchLib c off S → PassStops J Stop c S) (h1 : ∀ st, J st → Stop st) (h2 : PoolUninit ms.dmem → ProverX64V3Clmul.DispKit.PoolEnds Stop e.rt (e.σ0.tls 0) off)
    (L : CallLib e (e.σ0.tls 0) cell off Sd) (F : LaunchLib e off S) (hp : Placed SegmentsRun.code e.k) (hc : Contracts e.rt S0 (e.σ0.tls 0) cell off) (hS : S0 ≤ e.S)
    (hE : OnceEntry (fun s ↦ LoopBy s ∧ ShortBy s) cell off σs ms H e) (hTb : ∀ q, TableMem e.tb0 q → HeldMem e.σ0 H q) (hk : TablesKept w e.σ0 e.m0.dmem H) :
    SegWayIn μ ws b Stop Stop' off e (fun r ↦ r.pc = retOf e.m0 ∧ rspOf r.data = rspOf e.m0 + 8#64 ∧
      SegRunPostShared e.K ((readyVocab (e.σ0.tls 0) cell off σs ms).tabled w).whole e.rt e.S e.σ0 H e.plan e.prog e.threads e.x0 e.es0 e.bl0 e.m0 r.data) ⟨e.m0, Host.addrOf e.k⟩ := by
  intro End C hend
  let G (c : Ctx) : Prop := (∃ M, ReadyCtx cell off σs ms e c H M) ∧ CallLib c (e.σ0.tls 0) cell off Sd ∧ LaunchLib c off S
  have hrt : ∀ {c}, G c → c.rt = e.rt := fun h ↦ h.1.elim fun _ hr ↦ hr.from.rt
  have hG0 : G e := ⟨hE.ready, L, F⟩
  have cold : ∀ {c c' : Ctx}, G c → GoesOn c off c' → G c' := fun h hc ↦ by
    rcases hc with rfl | ⟨I, P, σ, σ1, line, lv, tb, d, d1, K, rfl⟩
    · exact h
    · exact ⟨h.1.elim fun _ hr ↦ ⟨_, hr.setup hE.pre.rt.2.2.1 (fun b hb ↦ (hE.pre.live b hb).1) hE.writes K⟩, h.2.1.cold K, h.2.2.cold K⟩
  -- the epilogue's own steps
  have ret : ∀ c q C, G c → AtRet c q → CanIn μ b C q (fun L ↦ End L (C ++ [q])) := fun c q C hc hq ↦ hend C q
    (segRun_shared (.done _ (.inl ⟨c, hc, hq⟩)) (fun c (h : G c) ↦ ⟨h.1, h.2.1.join.lib.pre, h.2.1.join.lib.placed, h.2.1.join.lib.layout, h.2.1.finish.reads⟩) hE.layout hE.pre.rt.2.2.1
      (fun b hb ↦ (hE.pre.live b hb).1) hE.writes hTb hk)
  refine .next (segRun_head hp hE.pre hE.layout hc hS L.finish.tls.symm hE.pool) fun h ⟨σ, hh, _⟩ _ _ ↦ ?_
  have hf : Face44 e e.x0 h := ⟨[], e.bl0, σ, e.tb0, hh⟩
  exact (passes_onPath_in (End := End) (fun h ↦ h.2.1) (fun h ↦ h.2.2) cold hJ (fun h ↦ h.1.elim fun _ hr ↦ hP _ hr.from.rt hr.from.kit hr.from.plan hr.from.start h.2.2) h1 (fun h hw ↦ by rw [hrt h]; exact h2 (h.1.elim fun _ hr ↦ hr.pool_cold hw)) hT ret e e.x0 h _ hG0 hE.loop hf).mono fun _ hL hk ↦ ⟨h, hL, hf, hk⟩

/-- `segRun_way_in` for some path (`Can`). -/
theorem segRun_way {ws : Bool} {S0 : Nat} {σs : RtState} {ms : MachineData} {H : BitVec 64 → Prop} {w : DataMem} (hT : ∀ q, Stop q → Runs Host.exe b q → Stop' q) {J : MachineState → Prop} (hJ : StopsOk J)
    (hP : ∀ c, c.rt = e.rt → c.K = e.K → c.plan = e.plan → c.x0 = e.x0 → LaunchLib c off S → PassStops J Stop c S) (h1 : ∀ st, J st → Stop st) (h2 : PoolUninit ms.dmem → ProverX64V3Clmul.DispKit.PoolEnds Stop e.rt (e.σ0.tls 0) off)
    (L : CallLib e (e.σ0.tls 0) cell off Sd) (F : LaunchLib e off S) (hp : Placed SegmentsRun.code e.k) (hc : Contracts e.rt S0 (e.σ0.tls 0) cell off) (hS : S0 ≤ e.S)
    (hE : OnceEntry (fun s ↦ LoopBy s ∧ ShortBy s) cell off σs ms H e) (hTb : ∀ q, TableMem e.tb0 q → HeldMem e.σ0 H q) (hk : TablesKept w e.σ0 e.m0.dmem H) :
    SegWayOf ws b Stop Stop' off e (fun r ↦ r.pc = retOf e.m0 ∧ rspOf r.data = rspOf e.m0 + 8#64 ∧
      SegRunPostShared e.K ((readyVocab (e.σ0.tls 0) cell off σs ms).tabled w).whole e.rt e.S e.σ0 H e.plan e.prog e.threads e.x0 e.es0 e.bl0 e.m0 r.data) ⟨e.m0, Host.addrOf e.k⟩ :=
  segRun_way_in (μ := .path) hT hJ hP h1 h2 L F hp hc hS hE hTb hk

end

end ProverX64V3Clmul.Execute.SegRun.Top

#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.no_launch
#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.passes_onPath
#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.passes_onPath_in
#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.segRun_way
#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.segRun_way_in
#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.HeadsOnOf.first
