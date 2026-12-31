module

public import ProverX64V3Clmul.Execute.SegRun.Top.PassesOnPath
public import ProverX64V3Clmul.Execute.SegRun.Top.JoinEvents
public import ProverX64V3Clmul.Execute.SegRun.Top.SeedWords
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.PassBack
public import ProverX64V3Clmul.Execute.WalkMem.LanesForm
public import ProverX64V3Clmul.Runtime.SetupsFrom
public import ProverX64V3Clmul.Runtime.PoolSetTied
public import ProverX64V3Clmul.Execute.SegRun.Top.CtxPool
import ProverX64V3Clmul.Execute.SegRun.Launch.Names
import ProverX64V3Clmul.Execute.SegRun.Top.RanHead
import ProverX64V3Clmul.Execute.SegRun.Top.RanNext
import ProverX64V3Clmul.Execute.SegRun.Top.SegRunShared
import ProverAsm.Heavy

/-!
# `segments::run` through all its passes, with the walks' returns, 2028 and 4690 (x86-64)

`HeadsOnOf` names of a pass its calls of `walk::<Mem>`, its launch (2006), its join (2131), `finish`'s entry (3625) and the next head. Here each pass has more states, in one chain and in their order:

- the return of each of its six calls of `walk::<Mem>`, before the next call (`WalkBack`, `WalksFull`);
- where the launch finds no pool: the end of the pool's setup (2028), before the join (`LaunchFull`). Where it finds one there is no such state, and the record says so;
- at the join: output `i` holds the model's segment `i` where the model's segments succeed, for the launch's own steps and array (`EventsJoined`);
- the state after `finish`'s call of the append and the drop of the outputs (4690), before the next head (`AtDrops`), with `FinishWords`: the fixups, the counts, the appended rows and the lanes.

`PassFull`: one pass; `PassesFull k`: at most `k` passes; `HeadsFullOf`: the first head and all passes. **`passes_full_in`**: all passes are on the path, or in the execution itself; **`segRun_full_in`**: from `segments::run`'s entry to its return
(`SegWayFullIn`); `segRun_full_lanes_in`: the same, after an error with the steps' `Vec` whole; `segRun_full_lanes_if_in`: and with no capacity overflow in a walk that fails. `HeadsFullOf.first`: each leg up to its first stop. `PassesFull.toOn`: with no stop, the record `PassesOn`, so `HeadsFullOf.joins`.

**A stop.** A failed allocation is one of the stops of a pass (`PassStopsIf.alloc`). It can stand in the place of a walk's return, the next call, the setup's end, the join, `finish`'s entry or 4690. There the list ends: nothing is said of what comes after,
`End` included. `Stop'` is a parameter, so the record alone does not say which stop it was.

A launch has two threads or more, so its dispatch has no inline arm (2019, 2023): `LaunchedAt.two`.

**Not said**: that no other state at the pc of a named one came before it; that a stop in the place of a state came before the call's return.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region)
open ProverAsm.Contract.Prove
open ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Model.Execute (WalkState interpMark maxSteps)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Trace (Emit)
open ProverAsm.Model.Segments (Prediction Arg Walk prep body reach execDriver execInterp segMachine pass_steps)
open ProverX64V3Clmul.DispKit
open ProverX64V3Clmul.Hints (TableMem)
open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverX64V3Clmul.Execute.ExecOnce (SegRunPostShared)
open ProverX64V3Clmul.Execute.SegRun.Top.Serial
open ProverX64V3Clmul.Execute.SegRun.Top.Merge (AtRan)
open ProverX64V3Clmul.DispKit (CanIn ChainKind)
open scoped List

open ProverX64V3Clmul.Execute.WalkMem (LanesPin LanesOnErr WalkMemSpecLanes WalkMemSpecLanesIf)

@[expose] public section

/-- **From a state after the launch of the pass from `s`, the last of `D`, in the call `c` that goes on**: the join `j`, where the outputs hold the model's segments (`EventsJoined`); then `finish`'s entry `f`,
then 4690 at `d`, then the next head `h`, and `Rec`; or, where the segments or their merge fail, the epilogue `f` and `End`. A stop may be in the place of `j`, `f` or `d`. -/
def JoinFull [Host] (F : LegRead) (Stop : MachineState → Prop) (End : List MachineState → Prop) (L : List MachineState) (Rec : Ctx → WalkState GPow → List MachineState → Prop) (c : Ctx) (s t yp : WalkState GPow) (p : Prediction Arg) (n : Nat)
    (es : List Emit) (ob : BitVec 64) (D : List MachineState) : Prop :=
  ∃ j, F L Stop D j ∧ (Stop j ∨ EventsJoined c s t yp p n es ob j ∧ JoinedCut c s t yp p n j ∧
    ∃ f, F L Stop (D ++ [j]) f ∧ (Stop f ∨ (Failed c p n yp ∧ LastPass c s ∧ AtRet c f ∧ End (D ++ [j] ++ [f])) ∨
      (∃ es ob gs, AtFinish c s t yp p n es ob gs (topParts c) f) ∧
        ∃ d, F L Stop (D ++ [j] ++ [f]) d ∧ (Stop d ∨ AtDrops c s t yp p n f d ∧
          ∃ h, D ++ [j] ++ [f] ++ [d] ++ [h] <+ L ∧ ∃ w, Walk (execInterp c.plan) .first s (.ok (true, t)) ∧
            body (execDriver c.plan) (segMachine c.plan) c.threads t (.cont w) ∧ Face44 c w h ∧ Rec c w (D ++ [j] ++ [f] ++ [d] ++ [h]))))

/-- **The launch `q` of the pass from `s`** (2006), after the states `D`, with the model's dispatch of `p`, what the workers read (`LaunchSeed`), and two threads or more. If the pool is set up: `JoinFull` from `q` in the same call. If there is none: first the setup, to its
end `w` (2028) or to a stop, and `JoinFull` from `w` in the call that starts there (`coldCtx`). -/
def LaunchFull [Host] (F : LegRead) (Stop : MachineState → Prop) (off : Nat) (End : List MachineState → Prop) (L : List MachineState) (Rec : Ctx → WalkState GPow → List MachineState → Prop)
    (c : Ctx) (s : WalkState GPow) (D : List MachineState) (q : MachineState) : Prop :=
  ∃ (t yp : WalkState GPow) (p : Prediction Arg) (n : Nat) (es : List Emit) (ob : BitVec 64) (bl own : List Region) (σ : RtState) (tb : Option ProverX64V3Clmul.Hints.GPowHdr), LaunchedAt c s t yp p n es bl own σ tb ob q ∧
    LaunchSeed c s t yp p n es bl own σ tb ob q ∧ 2 ≤ c.threads ∧ ((¬ PoolUninit q.data.dmem ∧ JoinFull F Stop End L Rec c s t yp p n es ob (D ++ [q])) ∨
      ∃ (I : Image) (line : BitVec 64 × Nat), ColdSite I c σ (c.σ0.tls 0) off line q.data.dmem ∧ ∃ w, F L Stop (D ++ [q]) w ∧ (Stop w ∨ ∃ (P : PoolPlace) (σ1 : RtState), c.At 2028 w ∧
        ColdStart I c P σ σ1 off line (bl ++ own) tb q.data.dmem w.data.dmem ∧
        JoinFull F Stop End L Rec (coldCtx c P σ1 (coldLines line) (bl ++ own) tb w.data.dmem) s t yp p n es ob (D ++ [q] ++ [w])))

/-- **From the call `w` of the walk to iteration `k`, from the model's state `x`, the last of `D`**: its return `v`; then `r` more calls to the mark `mk` at `pc`, each with its return and from the state where the
model's walk before it stops; then `Fin`. A stop may be in the place of a return, and `Over` in that of a call or of `Fin`. `At D q`: `q` is the next state after `D`. -/
def WalksFull [Host] (At : List MachineState → MachineState → Prop) (Stop : MachineState → Prop) (c : Ctx) (pc mk : Nat) (Over Fin : List MachineState → MachineState → Prop) :
    Nat → Nat → WalkState GPow → MachineState → List MachineState → Prop
  | 0 => fun k x w D ↦ ∃ v, At D v ∧ (Stop v ∨ WalkBack c x (.at pc mk k) w v ∧ ∃ q, At (D ++ [v]) q ∧ (Over (D ++ [v]) q ∨ Fin (D ++ [v]) q))
  | r + 1 => fun k x w D ↦ ∃ v, At D v ∧ (Stop v ∨ WalkBack c x (.at pc mk k) w v ∧ ∃ q, At (D ++ [v]) q ∧ (Over (D ++ [v]) q ∨ ∃ x', Walk (execInterp c.plan) (.at pc mk k) x (.ok (true, x')) ∧
      AtWalk c (A2.walkRet (k + 1)) x' (.at pc mk (k + 1)) q ∧ WalksFull At Stop c pc mk Over Fin r (k + 1) x' q (D ++ [v] ++ [q])))

/-- **One pass, from the loop's head for the model's state `s`, the last of `D`**, in the call `c`: its first call `v` of `walk::<Mem>` and its return `u`, then the call to iteration 1 and all later ones
(`WalksFull`), then the launch (`LaunchFull`). In the place of a call after the first, or of the launch, the pass may be over with no dispatch (`OverOn`). -/
def PassFull [Host] (F : LegRead) (Stop : MachineState → Prop) (off : Nat) (End : List MachineState → Prop) (L : List MachineState) (Rec : Ctx → WalkState GPow → List MachineState → Prop)
    (c : Ctx) (s : WalkState GPow) (D : List MachineState) : Prop :=
  ∃ v, F L (fun _ ↦ False) D v ∧ AtWalk c 56 s .first v ∧ ∃ u, F L Stop (D ++ [v]) u ∧ (Stop u ∨ WalkBack c s .first v u ∧ ∃ q, F L Stop (D ++ [v] ++ [u]) q ∧
    (OverOn Stop End Rec c s (D ++ [v] ++ [u]) q ∨ ∃ y mk, Walk (execInterp c.plan) .first s (.ok (true, y)) ∧ interpMark c.plan y.2.1.pc = some mk ∧ AtWalk c 98 y (.at y.2.1.pc mk 1) q ∧
      WalksFull (F L Stop) Stop c y.2.1.pc mk (OverOn Stop End Rec c s) (LaunchFull F Stop off End L Rec c s) 4 1 y q (D ++ [v] ++ [u] ++ [q])))

/-- **At most `k` passes**, each from its head, up to the epilogue and `End`, or to a stop. -/
def PassesFull [Host] (F : LegRead) (Stop : MachineState → Prop) (off : Nat) (End : List MachineState → Prop) (L : List MachineState) : Nat → Ctx → WalkState GPow → List MachineState → Prop
  | 0 => fun _ _ _ ↦ False
  | k + 1 => PassFull F Stop off End L (PassesFull F Stop off End L k)

/-- **`PassStops`, where the capacity overflow of a serial walk that fails is a stop only if `N` holds** (`PassStopIf`). `PassStops` is the case `True`. -/
structure PassStopsIf [Host] (N : Prop) (J Stop : MachineState → Prop) (c : Ctx) (S : Nat) : Prop where
  claims : Prep.ClaimRuns J c S
  alloc : ∀ {st}, AllocAbort st → Stop st
  serial : ∀ {s : WalkState GPow} {st}, Cont c s → PassStopIf N c s st → Stop st
  merge : ∀ {p : Prediction Arg} {n : Nat} {yp : WalkState GPow} {st}, ProverX64V3Clmul.Runtime.FailStop (Failed c p n yp ∧ ¬ Merge.BareMerge c) st → Stop st

/-- **From `segments::run`'s entry in the call `c`, the last of `D`**: the first head of its loop, and all passes from it. -/
def HeadsFullOf [Host] (F : LegRead) (Stop : MachineState → Prop) (off : Nat) (End : List MachineState → Prop) (L : List MachineState) (c : Ctx) (D : List MachineState) : Prop :=
  ∃ h, D ++ [h] <+ L ∧ Face44 c c.x0 h ∧ ∃ k, PassesFull F Stop off End L k c c.x0 (D ++ [h])

/-- **`SegWayIn` with `HeadsFullOf`**: from the state `st`, the call `c` of `segments::run`, each chain of the kind `μ` from `b` goes on through all passes, and from the epilogue on it has each `End` that follows
from a run to a state with `Q`, or to a stop in `Stop`. -/
def SegWayFullIn [Host] (μ : ChainKind) (b : MachineState) (Stop Stop' : MachineState → Prop) (off : Nat) (c : Ctx) (Q : MachineState → Prop) (st : MachineState) : Prop :=
  ∀ (End : List MachineState → List MachineState → Prop) (C : List MachineState),
    (∀ C q, Eventually (step1 Host.exe) (fun r ↦ Q r ∨ Stop r) q → CanIn μ b C q (fun L ↦ End L (C ++ [q]))) → CanIn μ b C st (fun L ↦ HeadsFullOf namedLeg Stop' off (End L) L c (C ++ [st]))

end

public section

section
variable [Host] {F F' : LegRead} {Stop Stop' : MachineState → Prop} {off : Nat} {End End' : List MachineState → Prop} {L : List MachineState}

/-- The same walks for another reading of the legs. `leg`, `over`: a leg of the first reading is one of the second, where a stop, or the end of the pass, may be in the place of the state. -/
theorem WalksFull.mono {At At' : List MachineState → MachineState → Prop} {c : Ctx} {pc mk r k : Nat} {x : WalkState GPow} {w : MachineState} {D : List MachineState}
    {Over Over' Fin Fin' : List MachineState → MachineState → Prop} (h : WalksFull At Stop c pc mk Over Fin r k x w D)
    (leg : ∀ {D} {X Y : MachineState → Prop}, (∃ q, At D q ∧ (Stop q ∨ X q)) → (∀ q, X q → Y q) → ∃ q, At' D q ∧ (Stop' q ∨ Y q))
    (over : ∀ {D} {X Y : MachineState → Prop}, (∃ q, At D q ∧ (Over D q ∨ X q)) → (∀ q, X q → Y q) → ∃ q, At' D q ∧ (Over' D q ∨ Y q)) (hF : ∀ D q, Fin D q → Fin' D q) :
    WalksFull At' Stop' c pc mk Over' Fin' r k x w D := by
  induction r generalizing k x w D with
  | zero => exact leg h fun _ ⟨a, h⟩ ↦ ⟨a, over h (hF _)⟩
  | succ r ih => exact leg h fun _ ⟨a, h⟩ ↦ ⟨a, over h fun _ ⟨x', b1, b2, b3⟩ ↦ ⟨x', b1, b2, ih b3⟩⟩

/-- All passes for another reading of the legs. `leg`: a leg of the first reading is one of the second; `h0`: so is a leg with no stop. -/
theorem PassesFull.read (h0 : ∀ D q, F L (fun _ ↦ False) D q → F' L (fun _ ↦ False) D q)
    (leg : ∀ {D} {X Y : MachineState → Prop}, (∃ q, F L Stop D q ∧ (Stop q ∨ X q)) → (∀ q, X q → Y q) → ∃ q, F' L Stop' D q ∧ (Stop' q ∨ Y q)) (h2 : ∀ D, End D → End' D) :
    ∀ {k : Nat} {c : Ctx} {s : WalkState GPow} {D : List MachineState}, PassesFull F Stop off End L k c s D → PassesFull F' Stop' off End' L k c s D := by
  intro k
  induction k with
  | zero => exact fun h ↦ h
  | succ k ih =>
    intro c s D h
    have join : ∀ {c' : Ctx} {t yp : WalkState GPow} {p : Prediction Arg} {n : Nat} {es : List Emit} {ob : BitVec 64} {D : List MachineState},
        JoinFull F Stop End L (PassesFull F Stop off End L k) c' s t yp p n es ob D → JoinFull F' Stop' End' L (PassesFull F' Stop' off End' L k) c' s t yp p n es ob D := fun h ↦ by
      refine leg h fun j ⟨a1, a2, h⟩ ↦ ⟨a1, a2, leg h fun f h ↦ h.imp (fun ⟨b1, b2, b3, b4⟩ ↦ ⟨b1, b2, b3, h2 _ b4⟩) fun ⟨b1, h⟩ ↦ ⟨b1, leg h ?_⟩⟩
      exact fun d ⟨d0, h, hh, w, d1, d2, d3, d4⟩ ↦ ⟨d0, h, hh, w, d1, d2, d3, ih d4⟩
    have launch : ∀ D q, LaunchFull F Stop off End L (PassesFull F Stop off End L k) c s D q → LaunchFull F' Stop' off End' L (PassesFull F' Stop' off End' L k) c s D q :=
      fun D q ⟨t, yp, p, n, es, ob, bl, own, σ, tb, a0, hS, h2, h⟩ ↦ ⟨t, yp, p, n, es, ob, bl, own, σ, tb, a0, hS, h2, h.imp (fun ⟨a, h⟩ ↦ ⟨a, join h⟩) fun ⟨I, line, a1, h⟩ ↦
        ⟨I, line, a1, leg h fun w ⟨P, σ1, b1, b2, h⟩ ↦ ⟨P, σ1, b1, b2, join h⟩⟩⟩
    -- a leg where the pass may be over
    have over : ∀ {D} {X Y : MachineState → Prop}, (∃ q, F L Stop D q ∧ (OverOn Stop End (PassesFull F Stop off End L k) c s D q ∨ X q)) → (∀ q, X q → Y q) →
        ∃ q, F' L Stop' D q ∧ (OverOn Stop' End' (PassesFull F' Stop' off End' L k) c s D q ∨ Y q) := fun h hX ↦ by
      simp only [OverOn, or_assoc] at h ⊢
      exact leg h fun q ↦ Or.imp (fun ⟨a1, a2, a3⟩ ↦ ⟨a1, a2, h2 _ a3⟩) (Or.imp (fun ⟨y, w, a1, a2, a3, a4⟩ ↦ ⟨y, w, a1, a2, a3, ih a4⟩) (hX q))
    obtain ⟨v, hv, a, h⟩ := h
    exact ⟨v, h0 _ _ hv, a, leg h fun u ⟨a, h⟩ ↦ ⟨a, over h fun q ⟨y, mk, b1, b2, b3, b4⟩ ↦ ⟨y, mk, b1, b2, b3, b4.mono leg over launch⟩⟩⟩

/-- Other stops and another end; `h1`: only at the states of the path. -/
theorem HeadsFullOf.map {c : Ctx} {D : List MachineState} (h1 : ∀ q ∈ L, Stop q → Stop' q) (h2 : ∀ D, End D → End' D) (h : HeadsFullOf namedLeg Stop off End L c D) :
    HeadsFullOf namedLeg Stop' off End' L c D := by
  obtain ⟨st, a1, a2, k, a3⟩ := h
  exact ⟨st, a1, a2, k, a3.read (fun _ _ h ↦ h) (fun ⟨q, hq, h⟩ hX ↦ ⟨q, hq, h.imp (h1 q (hq.subset (List.mem_append_right _ (List.mem_singleton_self _)))) (hX q)⟩) h2⟩

/-- **All passes with each leg up to its first stop.** -/
theorem HeadsFullOf.first {c : Ctx} {D : List MachineState} (h2 : ∀ D, End D → End' D) (h : HeadsFullOf namedLeg Stop off End L c D) : HeadsFullOf firstLeg Stop off End' L c D := by
  obtain ⟨st, a1, a2, k, a3⟩ := h
  exact ⟨st, a1, a2, k, a3.read (fun _ _ h ↦ (first_or h).elim (fun ⟨_, _, h⟩ ↦ h.elim) id) leg_first h2⟩

/-- `LaunchedAt` is `AtLaunch` with its names. -/
theorem LaunchedAt.launch {c : Ctx} {s t yp : WalkState GPow} {p : Prediction Arg} {n : Nat} {es : List Emit} {bl own : List Region} {σ : RtState} {tb : Option ProverX64V3Clmul.Hints.GPowHdr} {ob : BitVec 64} {st : MachineState}
    (h : LaunchedAt c s t yp p n es bl own σ tb ob st) : AtLaunch c s t yp p n st := by
  obtain ⟨σ0, d0, lv0, bl0, it, bp, hm, pg, h⟩ := h
  exact ⟨es, bl, own, σ, tb, σ0, d0, lv0, bl0, it, bp, ob, hm, pg, h⟩

/-- A launch has two threads or more. So the dispatch never calls the segments' worker itself: no state of it is at 2019 or 2023. -/
theorem LaunchedAt.two {c : Ctx} {s t yp : WalkState GPow} {p : Prediction Arg} {n : Nat} {es : List Emit} {bl own : List Region} {σ : RtState} {tb : Option ProverX64V3Clmul.Hints.GPowHdr} {ob : BitVec 64} {st : MachineState}
    (h : LaunchedAt c s t yp p n es bl own σ tb ob st) : 2 ≤ c.threads := by
  obtain ⟨_, _, _, _, _, _, _, _, hLa, -⟩ := h
  exact SegRun.Launch.threads_two_of_launch hLa.pass.choose_spec.1

omit [Host] in
private theorem snoc {D D₀ : List MachineState} {q : MachineState} (h : D₀ <+ D) : D₀ ++ [q] <+ D ++ [q] := h.append (List.Sublist.refl _)

omit [Host] in
private theorem skip {D D₀ : List MachineState} {q : MachineState} (h : D₀ <+ D) : D₀ <+ D ++ [q] := h.trans (List.sublist_append_left _ _)

/-- With no stop, the calls of the walks without their returns. -/
theorem WalksFull.toOn {c : Ctx} {pc mk r k : Nat} {x : WalkState GPow} {w : MachineState} {D D₀ : List MachineState} {Over Over' Fin Fin' : List MachineState → MachineState → Prop}
    (h : WalksFull (fun D q ↦ D ++ [q] <+ L) (fun _ ↦ False) c pc mk Over Fin r k x w D) (h0 : D₀ <+ D) (hO : ∀ D D₀ q, D₀ <+ D → Over D q → Over' D₀ q) (hF : ∀ D D₀ q, D₀ <+ D → Fin D q → Fin' D₀ q) :
    WalksOn (fun D q ↦ D ++ [q] <+ L) c pc mk Over' Fin' r k x D₀ := by
  induction r generalizing k x w D D₀ with
  | zero =>
    obtain ⟨_, -, h | ⟨-, q, hq, h⟩⟩ := h
    · exact h.elim
    · exact ⟨q, (snoc (skip h0)).trans hq, h.imp (hO _ _ q (skip h0)) (hF _ _ q (skip h0))⟩
  | succ r ih =>
    obtain ⟨_, -, h | ⟨-, q, hq, h | ⟨x', b1, b2, h⟩⟩⟩ := h
    · exact h.elim
    · exact ⟨q, (snoc (skip h0)).trans hq, .inl (hO _ _ q (skip h0) h)⟩
    · exact ⟨q, (snoc (skip h0)).trans hq, .inr ⟨x', b1, b2, ih h (snoc (skip h0))⟩⟩

/-- **With no stop the passes are those of `PassesOn`**, with fewer states named. -/
theorem PassesFull.toOn : ∀ {k : Nat} {c : Ctx} {s : WalkState GPow} {D D₀ : List MachineState}, PassesFull namedLeg (fun _ ↦ False) off End L k c s D → D₀ <+ D →
    PassesOn namedLeg true (fun _ ↦ False) off (fun _ ↦ True) L k c s D₀ := by
  intro k
  induction k with
  | zero => exact fun h _ ↦ h
  | succ k ih =>
    intro c s D D₀ h h0
    have over : ∀ D D₀ q, D₀ <+ D → OverOn (fun _ ↦ False) End (PassesFull namedLeg (fun _ ↦ False) off End L k) c s D q →
        OverOn (fun _ ↦ False) (fun _ ↦ True) (PassesOn namedLeg true (fun _ ↦ False) off (fun _ ↦ True) L k) c s D₀ q := fun D D₀ q h0 h ↦ by
      rcases h with h | ⟨a1, a2, -⟩ | ⟨y, w, a1, a2, a3, a4⟩
      · exact h.elim
      · exact .inr (.inl ⟨a1, a2, trivial⟩)
      · exact .inr (.inr ⟨y, w, a1, a2, a3, ih a4 (snoc h0)⟩)
    -- the join and what comes after it, for a list `D₀` with fewer states
    have join : ∀ {c' : Ctx} {t yp : WalkState GPow} {p : Prediction Arg} {n : Nat} {es : List Emit} {ob : BitVec 64} {D D₀ : List MachineState}, D₀ <+ D → GoesOn c off c' →
        JoinFull namedLeg (fun _ ↦ False) End L (PassesFull namedLeg (fun _ ↦ False) off End L k) c' s t yp p n es ob D →
        ∃ j, D₀ ++ [j] <+ L ∧ (False ∨ ∃ c', GoesOn c off c' ∧ JoinedCut c' s t yp p n j ∧ ∃ f, D₀ ++ [j] ++ [f] <+ L ∧ (False ∨ (Failed c' p n yp ∧ LastPass c' s ∧ AtRet c' f ∧ True) ∨
          (∃ es ob gs, AtFinish c' s t yp p n es ob gs (topParts c') f) ∧ ∃ h, D₀ ++ [j] ++ [f] ++ [h] <+ L ∧ (False ∨ ∃ w, Walk (execInterp c'.plan) .first s (.ok (true, t)) ∧
            body (execDriver c'.plan) (segMachine c'.plan) c'.threads t (.cont w) ∧ Face44 c' w h ∧
            PassesOn namedLeg true (fun _ ↦ False) off (fun _ ↦ True) L k c' w (D₀ ++ [j] ++ [f] ++ [h])))) := fun {c' _ _ _ _ _ _ _ _} h0 hg h ↦ by
      obtain ⟨j, hj, h | ⟨-, a2, f, hf, h⟩⟩ := h
      · exact h.elim
      refine ⟨j, (snoc h0).trans hj, .inr ⟨c', hg, a2, f, (snoc (snoc h0)).trans hf, ?_⟩⟩
      rcases h with h | ⟨b1, b2, b3, -⟩ | ⟨b1, d, -, h | ⟨-, h, hh, w, d1, d2, d3, d4⟩⟩
      · exact h.elim
      · exact .inr (.inl ⟨b1, b2, b3, trivial⟩)
      · exact h.elim
      · have h1 := snoc (q := h) (skip (q := d) (snoc (q := f) (snoc (q := j) h0)))
        exact .inr (.inr ⟨b1, h, h1.trans hh, .inr ⟨w, d1, d2, d3, ih d4 h1⟩⟩)
    have launch : ∀ D D₀ q, D₀ <+ D → LaunchFull namedLeg (fun _ ↦ False) off End L (PassesFull namedLeg (fun _ ↦ False) off End L k) c s D q →
        LaunchOn namedLeg (fun _ ↦ False) off (fun _ ↦ True) L (PassesOn namedLeg true (fun _ ↦ False) off (fun _ ↦ True) L k) c s D₀ q := fun D D₀ q h0 h ↦ by
      obtain ⟨t, yp, p, n, _, _, _, _, _, _, a0, -, -, ⟨-, h⟩ | ⟨_, _, -, _, -, h | ⟨_, _, -, K, h⟩⟩⟩ := h
      · exact ⟨t, yp, p, n, a0.launch, join (snoc h0) (.inl rfl) h⟩
      · exact h.elim
      · exact ⟨t, yp, p, n, a0.launch, join (skip (snoc h0)) (.inr ⟨_, _, _, _, _, _, _, _, _, K, rfl⟩) h⟩
    obtain ⟨v, hv, a, u, -, h | ⟨-, q, hq, h⟩⟩ := h
    · exact h.elim
    have h1 := skip (q := u) (snoc (q := v) h0)
    refine ⟨v, (snoc h0).trans hv, a, q, (snoc h1).trans hq, ?_⟩
    rcases h with h | ⟨y, mk, b1, b2, b3, h⟩
    · exact .inl (over _ _ q h1 h)
    · exact .inr ⟨y, mk, b1, b2, b3, h.toOn (snoc h1) over launch⟩

/-- **Each dispatch of the model's run is on the path, and at its join each output holds the model's segment**, where the list of passes has no stop. -/
theorem HeadsFullOf.joins {c : Ctx} {D : List MachineState} (h : HeadsFullOf namedLeg (fun _ ↦ False) off End L c D) : JoinsOn off L c := by
  obtain ⟨st, a1, a2, k, a3⟩ := h
  exact HeadsOnOf.joins (ws := true) (End := fun _ ↦ True) (D := D) ⟨st, a1, a2, k, a3.toOn (List.Sublist.refl _)⟩

/-- The end of the walks, with no stop. -/
private theorem WalksFull.exit {c : Ctx} {pc mk r k : Nat} {x : WalkState GPow} {w : MachineState} {D : List MachineState} {Over Fin : List MachineState → MachineState → Prop}
    (h : WalksFull (fun D q ↦ D ++ [q] <+ L) (fun _ ↦ False) c pc mk Over Fin r k x w D) : ∃ D' q, Over D' q ∨ Fin D' q := by
  induction r generalizing k x w D with
  | zero =>
    obtain ⟨_, -, h | ⟨-, q, -, h⟩⟩ := h
    · exact h.elim
    · exact ⟨_, q, h⟩
  | succ r ih =>
    obtain ⟨_, -, h | ⟨-, q, -, h | ⟨_, -, -, h⟩⟩⟩ := h
    · exact h.elim
    · exact ⟨_, q, .inl h⟩
    · exact ih h

/-- **With no stop the passes come to the epilogue**, where `End` holds. -/
theorem PassesFull.last : ∀ {k : Nat} {c : Ctx} {s : WalkState GPow} {D : List MachineState}, PassesFull namedLeg (fun _ ↦ False) off End L k c s D → ∃ D', End D' := by
  intro k
  induction k with
  | zero => exact fun h ↦ h.elim
  | succ k ih =>
    intro c s D h
    have over : ∀ {D q}, OverOn (fun _ ↦ False) End (PassesFull namedLeg (fun _ ↦ False) off End L k) c s D q → ∃ D', End D' := fun h ↦ by
      rcases h with h | ⟨-, -, h⟩ | ⟨_, _, -, -, -, h⟩
      · exact h.elim
      · exact ⟨_, h⟩
      · exact ih h
    have join : ∀ {c' t yp p n es ob D}, JoinFull namedLeg (fun _ ↦ False) End L (PassesFull namedLeg (fun _ ↦ False) off End L k) c' s t yp p n es ob D → ∃ D', End D' := fun h ↦ by
      obtain ⟨_, -, h | ⟨-, -, _, -, h | ⟨-, -, -, h⟩ | ⟨-, _, -, h | ⟨-, _, -, _, -, -, -, h⟩⟩⟩⟩ := h
      · exact h.elim
      · exact h.elim
      · exact ⟨_, h⟩
      · exact h.elim
      · exact ih h
    have launch : ∀ {D q}, LaunchFull namedLeg (fun _ ↦ False) off End L (PassesFull namedLeg (fun _ ↦ False) off End L k) c s D q → ∃ D', End D' := fun h ↦ by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, -, -, -, ⟨-, h⟩ | ⟨_, _, -, _, -, h | ⟨_, _, -, -, h⟩⟩⟩ := h
      · exact join h
      · exact h.elim
      · exact join h
    obtain ⟨_, -, -, _, -, h | ⟨-, _, -, h | ⟨_, _, -, -, -, h⟩⟩⟩ := h
    · exact h.elim
    · exact over h
    · obtain ⟨_, _, h | h⟩ := h.exit
      · exact over h
      · exact launch h

end

variable [Host] {G : Ctx → Prop} {b : MachineState} {Stop Stop' : MachineState → Prop} {c e : Ctx} {s t yp : WalkState GPow} {p : Prediction Arg} {n off S Sd : Nat}
  {tls cell : BitVec 64} {st : MachineState}

/-- The same way to a later state. -/
theorem SegWayFullIn.bind {μ : ChainKind} {Q Q' : MachineState → Prop} (h : SegWayFullIn μ b Stop Stop' off c Q st) (hq : ∀ r, Q r → Eventually (step1 Host.exe) (fun r ↦ Q' r ∨ Stop r) r) :
    SegWayFullIn μ b Stop Stop' off c Q' st := fun End C hend ↦
  h End C fun C q h ↦ hend C q (h.bind fun r h ↦ h.elim (hq r) fun h ↦ .done _ (.inr h))

/-- All stops of the passes are more than those for `N`. -/
theorem PassStops.toIf {N : Prop} {J : MachineState → Prop} (h : PassStops J Stop c S) : PassStopsIf N J Stop c S :=
  ⟨h.claims, h.alloc, fun hc hs ↦ h.serial hc (ProverX64V3Clmul.Runtime.FailStop.imp hs And.left), h.merge⟩

/-- **The calls of `walk::<Mem>` and their returns on the path**, from the call `w` for iteration `k`. `hS`: a stop in a walk; `hO`, `hF`: from where the pass is over, and from the launch, what `Over` and `Fin` say. -/
theorem walks_full_in {μ : ChainKind} {St Out Fn : MachineState → Prop} {Over Fin : Nat → List MachineState → List MachineState → MachineState → Prop} {pc mk : Nat} (hS : ∀ q, St q → Runs Host.exe b q → Stop' q)
    (hO : ∀ C q, Out q → Runs Host.exe b q → CanIn μ b C q (fun L ↦ ∃ i, Over i L C q)) (hF : ∀ C q, Fn q → Runs Host.exe b q → CanIn μ b C q (fun L ↦ ∃ i, Fin i L C q)) {r k : Nat} {x : WalkState GPow}
    {w : MachineState} {C : List MachineState} (h : A2.LaterBack c pc mk St Out Fn r k x w) :
    CanIn μ b C w (fun L ↦ ∃ i, WalksFull (fun D q ↦ D ++ [q] <+ L) Stop' c pc mk (Over i L) (Fin i L) r k x w (C ++ [w])) := by
  induction r generalizing k x w C with
  | zero =>
    refine .next h fun v hv r0 r1 ↦ ?_
    rcases hv with hv | ⟨a, hv⟩
    · exact .pure fun _ hL ↦ ⟨0, v, hL, .inl (hS v hv (r0.trans r1))⟩
    refine .next hv fun q hq _ r2 ↦ ?_
    rcases hq with hq | hq
    · exact (hO _ q hq ((r0.trans r1).trans r2)).mono fun _ hL ⟨i, h⟩ ↦ ⟨i, v, (List.sublist_append_left _ _).trans hL, .inr ⟨a, q, hL, .inl h⟩⟩
    · exact (hF _ q hq ((r0.trans r1).trans r2)).mono fun _ hL ⟨i, h⟩ ↦ ⟨i, v, (List.sublist_append_left _ _).trans hL, .inr ⟨a, q, hL, .inr h⟩⟩
  | succ r ih =>
    refine .next h fun v hv r0 r1 ↦ ?_
    rcases hv with hv | ⟨a, hv⟩
    · exact .pure fun _ hL ↦ ⟨0, v, hL, .inl (hS v hv (r0.trans r1))⟩
    refine .next hv fun q hq _ r2 ↦ ?_
    rcases hq with hq | ⟨x', a1, a2, a3⟩
    · exact (hO _ q hq ((r0.trans r1).trans r2)).mono fun _ hL ⟨i, h⟩ ↦ ⟨i, v, (List.sublist_append_left _ _).trans hL, .inr ⟨a, q, hL, .inl h⟩⟩
    · exact (ih a3).mono fun _ hL ⟨i, h⟩ ↦ ⟨i, v, (List.sublist_append_left _ _).trans hL, .inr ⟨a, q, hL, .inr ⟨x', a1, a2, h⟩⟩⟩

/-- **`passes_full_in` with the pool named** (`PoolOf Wp`): if the pool at the start of `c`, if there is one, is in `Wp`, and the setup gives an address in `Wp`, so it is at the start of the call that comes to the epilogue. **From the loop's head all passes are on the path**, with the returns of their walks, 2028 where the pool is set up, and 4690. `hW`: the walks, with `LanesPin.on` also with
the steps' `Vec` whole after an error (`AtRetPin`). The other premises are those of `passes_onPath_in`. -/
theorem passes_full_pool_in {μ : ChainKind} {Wp : BitVec 64 → Prop} [LanesPin] {N : Prop} {End : List MachineState → List MachineState → Prop} (hG : ∀ {c}, G c → CallLib c tls cell off Sd) (hW : ∀ {c}, G c → WalkFailsPin N c) (hF : ∀ {c}, G c → LaunchLib c off S)
    (hcold : ∀ {c c'}, G c → GoesOn c off c' → G c') {J : MachineState → Prop} (hJ : StopsOk J) (hP : ∀ {c}, G c → PassStopsIf N J Stop c S) (h1 : ∀ st, J st → Stop st)
    (h2 : ∀ {c}, G c → c.E.writes c.m0 (addrOf poolLabel) → PoolEndsOf Wp Stop c.rt tls off) (hT : ∀ q, Stop q → Runs Host.exe b q → Stop' q)
    (hret : ∀ c q C, G c → PoolOf Wp c.m0.dmem → AtRetPin c q → CanIn μ b C q (fun L ↦ End L (C ++ [q]))) (c : Ctx) (s : WalkState GPow) (st : MachineState) (C : List MachineState) (hc : G c) (hcW : PoolOf Wp c.m0.dmem)
    (hs : LoopBy s ∧ ShortBy s) (h : Face44 c s st) : CanIn μ b C st (fun L ↦ ∃ k, PassesFull namedLeg Stop' off (End L) L k c s (C ++ [st])) := by
  have L0 := hG hc
  have hcont : Cont c s := h.elim fun _ ⟨_, _, _, h⟩ ↦ h.cont
  have hcl : ∀ c', GoesOn c off c' → Prep.ClaimRuns J c' S := fun _ h ↦ (hP (hcold hc h)).claims
  have up : ∀ {D L : List MachineState} {q : MachineState}, D ++ [q] <+ L → D <+ L := (List.sublist_append_left _ _).trans
  -- the pass is over with no dispatch
  have over : ∀ C q, PassOverPin N c s q → Runs Host.exe b q → CanIn μ b C q (fun L ↦ ∃ k, OverOn Stop' (End L) (PassesFull namedLeg Stop' off (End L) L k) c s C q) := fun C q hq r0 ↦ by
    rcases hq with ⟨h' | ⟨y, w, es', bl, σ, tb, a1, a2, h'⟩, hr⟩ | hq | hq
    · exact (hret c q C hc hcW h'.1).mono fun _ _ h ↦ ⟨0, .inr (.inl ⟨⟨hr, h'.2⟩, h'.1.1, h⟩)⟩
    · have hf : Face44 c w q := ⟨es', bl, σ, tb, h'⟩
      have hlt := pass_steps a1 (⟨_, a2, rfl⟩ : body (execDriver c.plan) (segMachine c.plan) c.threads y (.cont w))
      exact (passes_full_pool_in hG hW hF hcold hJ hP h1 h2 hT hret c w q C hc hcW (bounds_keep a1 ⟨_, a2, rfl⟩ hs) hf).mono fun _ _ ⟨k, h⟩ ↦ ⟨k, .inr (.inr ⟨y, w, a1, a2, hf, h⟩)⟩
    · exact .pure fun _ _ ↦ ⟨0, .inl (hT q ((hP hc).serial hcont hq) r0)⟩
    · exact .pure fun _ _ ↦ ⟨0, .inl (hT q ((hP hc).alloc hq) r0)⟩
  -- the join and what comes after it, in the call `c'` that goes on
  have join : ∀ {c' : Ctx} {t yp : WalkState GPow} {p : Prediction Arg} {n : Nat} {es : List Emit} {ob : BitVec 64} (C : List MachineState) (a : MachineState), G c' → PoolOf Wp c'.m0.dmem → Runs Host.exe b a →
      (∃ v, Pass c' s t p n v ∧ yp = (execDriver c'.plan).prepare v (reach p n)) → Eventually (step1 Host.exe) (fun j ↦ J j ∨ EventsJoined c' s t yp p n es ob j) a →
      CanIn μ b C a (fun L ↦ ∃ k, JoinFull namedLeg Stop' (End L) L (PassesFull namedLeg Stop' off (End L) L k) c' s t yp p n es ob (C ++ [a])) := fun {c' _ _ _ _ _ _} C a hG' hW' r1 hp ha ↦ by
    refine .next ha fun j hj _ r3 ↦ ?_
    replace r3 := r1.trans r3
    rcases hj with hj | hj
    · exact .pure fun _ hL ↦ ⟨0, j, hL, .inl (hT j (h1 j hj) r3)⟩
    have hcut := joinedCut_of (hG hG') hs.1 hp hj.joined
    obtain ⟨bl, own, σ, tb, k1, k2, k3, k4, -⟩ := id hj
    refine .next (join_to_drops (hG hG') (hP hG').alloc (hP hG').merge hs.1 k1 k2 k3 k4) fun f hf _ r5 ↦ ?_
    replace r5 := r3.trans r5
    rcases hf with hf | ⟨b1, b2, b3⟩ | ⟨b1, b2⟩
    · exact .pure fun _ hL ↦ ⟨0, j, up hL, .inr ⟨hj, hcut, f, hL, .inl (hT f hf r5)⟩⟩
    · exact (hret c' f _ hG' hW' ⟨b3, fun _ ↦ .of_ok (b3.okFalse (b1.loops k1.ran.pass)).1⟩).mono fun _ hL h ↦ ⟨0, j, up hL, .inr ⟨hj, hcut, f, hL, .inr (.inl ⟨b1, b2, b3, h⟩)⟩⟩
    refine .next b2 fun d hd _ r7 ↦ ?_
    rcases hd with hd | ⟨d0, hd⟩
    · exact .pure fun _ hL ↦ ⟨0, j, up (up hL), .inr ⟨hj, hcut, f, up hL, .inr (.inr ⟨b1, d, hL, .inl (hT d hd (r5.trans r7))⟩)⟩⟩
    refine .next hd fun h ⟨w, d1, d2, d3⟩ _ _ ↦ ?_
    have hlt := pass_steps d1 d2
    exact (passes_full_pool_in hG hW hF hcold hJ hP h1 h2 hT hret c' w h _ hG' hW' (bounds_keep d1 d2 hs) d3).mono fun _ hL ⟨k, hk⟩ ↦
      ⟨k, j, up (up (up hL)), .inr ⟨hj, hcut, f, up (up hL), .inr (.inr ⟨b1, d, up hL, .inr ⟨d0, h, hL, w, d1, d2, d3, hk⟩⟩)⟩⟩
  -- the launch: with the pool set up, or with none and then 2028
  have launch : ∀ C q, (∃ t yp p n, AtLaunch c s t yp p n q) → Runs Host.exe b q →
      CanIn μ b C q (fun L ↦ ∃ k, LaunchFull namedLeg Stop' off (End L) L (PassesFull namedLeg Stop' off (End L) L k) c s C q) := fun C q ⟨t, yp, p, n, a1⟩ r1 ↦ by
    have hset : c.E.writes c.m0 (addrOf poolLabel) → ∀ Si, c.rt.budget ≤ Si → PoolInitSpec c.rt Si (c.σ0.tls 0) off → PoolInitIn AtStop c.rt Si (c.σ0.tls 0) off → PoolInitOf Wp Stop c.rt Si (c.σ0.tls 0) off := fun hw Si hbS hinit hdf ↦ by
      rw [L0.finish.tls] at hinit hdf ⊢
      exact (h2 hc hw).run hbS hinit hdf
    rcases (joins_of_launch_at_call hJ (hcl c (.inl rfl)) (fun K ↦ hcl _ (.inr ⟨_, _, _, _, _, _, _, _, _, K, rfl⟩)) L0 (hF hc) hs.1 hset a1).imp_right ColdJoinCall.after with
      ⟨es, bl, own, σ, tb, ob, g1, -, -, g4, h⟩ | ⟨es, bl, own, σ, tb, ob, g1, I, line, g3, h⟩
    · have two := g1.two
      obtain ⟨_, _, _, _, _, _, _, _, hLa, -⟩ := id g1
      exact (join C q hc hcW r1 hLa.pass h).mono fun _ _ ⟨k, h⟩ ↦ ⟨k, t, yp, p, n, es, ob, bl, own, σ, tb, g1, g1.seed L0.join.lib.layout hs.1.counts, two, .inl ⟨g4 two, h⟩⟩
    have two := g1.two
    refine .next h fun w hw _ r2 ↦ ?_
    rcases hw with hw | ⟨P, σ1, kW, k1, K, h⟩
    · exact .pure fun _ hL ↦ ⟨0, t, yp, p, n, es, ob, bl, own, σ, tb, g1, g1.seed L0.join.lib.layout hs.1.counts, two, .inr ⟨I, line, g3, w, hL, .inl (hT w hw (r1.trans r2))⟩⟩
    have hp : ∃ v, Pass (coldCtx c P σ1 (coldLines line) (bl ++ own) tb w.data.dmem) s t p n v ∧ yp = (execDriver c.plan).prepare v (reach p n) := by
      obtain ⟨_, _, _, _, _, _, _, _, hLa, -⟩ := g1
      obtain ⟨v, hv, e⟩ := hLa.pass
      exact ⟨v, ⟨hv.walk, hv.prep, hv.cont⟩, e⟩
    exact (join _ w (hcold hc (.inr ⟨_, _, _, _, _, _, _, _, _, K, rfl⟩)) (K.poolOf kW) (r1.trans r2) hp h).mono fun _ hL ⟨k, h⟩ ↦
      ⟨k, t, yp, p, n, es, ob, bl, own, σ, tb, g1, g1.seed L0.join.lib.layout hs.1.counts, two, .inr ⟨I, line, g3, w, hL, .inr ⟨P, σ1, k1, K, h⟩⟩⟩
  -- the pass's walks and their returns
  refine CanIn.mono (P := fun L ↦ ∃ k, PassFull namedLeg Stop' off (End L) L (PassesFull namedLeg Stop' off (End L) L k) c s (C ++ [st])) ?_ fun _ _ ⟨k, h⟩ ↦ ⟨k + 1, h⟩
  refine .next (pass_walks_back_pin L0.join (hW hc) hs.1.sizes (ShortBy.short hs.2) h) fun v ⟨a, hv⟩ r0 r1 ↦ ?_
  refine .next hv fun u hu _ r2 ↦ ?_
  replace r2 := (r0.trans r1).trans r2
  rcases hu with hu | ⟨a', hu⟩
  · exact .pure fun _ hL ↦ ⟨0, v, up hL, a, u, hL, .inl (hT u ((hP hc).serial hcont hu) r2)⟩
  refine .next hu fun q hq _ r3 ↦ ?_
  replace r3 := r2.trans r3
  rcases hq with hq | ⟨y, mk, b1, b2, b3, b4⟩
  · exact (over _ q hq r3).mono fun _ hL ⟨k, h⟩ ↦ ⟨k, v, up (up hL), a, u, up hL, .inr ⟨a', q, hL, .inl h⟩⟩
  have b5 := b4.fin (Out' := PassOverPin N c s) (Fin' := fun q ↦ ∃ t yp p n, AtLaunch c s t yp p n q) (fun _ h ↦ h.imp_right .inr) fun q hq ↦
    (cuts_of_ready_at hJ hcl h1 (fun hw ↦ (h2 hc hw).ends) L0 (hF hc) hs.1 hq).mono fun _ h ↦ h.imp (fun h ↦ .inr (.inr h)) fun ⟨t, yp, p, n, h⟩ ↦ ⟨t, yp, p, n, h.1⟩
  exact (walks_full_in (Stop' := Stop') (Over := fun k L ↦ OverOn Stop' (End L) (PassesFull namedLeg Stop' off (End L) L k) c s)
    (Fin := fun k L ↦ LaunchFull namedLeg Stop' off (End L) L (PassesFull namedLeg Stop' off (End L) L k) c s) (fun q hq r ↦ hT q ((hP hc).serial hcont hq) r) over launch b5).mono fun _ hL ⟨k, h⟩ ↦
      ⟨k, v, up (up hL), a, u, up hL, .inr ⟨a', q, hL, .inr ⟨y, mk, b1, b2, b3, h⟩⟩⟩
termination_by maxSteps - s.2.1.steps
decreasing_by all_goals omega

/-- **From the loop's head all passes are on the path**, with the returns of their walks, 2028 where the pool is set up, and 4690. `hW`: the walks, with `LanesPin.on` also with
the steps' `Vec` whole after an error (`AtRetPin`). The other premises are those of `passes_onPath_in`. -/
theorem passes_full_in {μ : ChainKind} [LanesPin] {N : Prop} {End : List MachineState → List MachineState → Prop} (hG : ∀ {c}, G c → CallLib c tls cell off Sd) (hW : ∀ {c}, G c → WalkFailsPin N c) (hF : ∀ {c}, G c → LaunchLib c off S)
    (hcold : ∀ {c c'}, G c → GoesOn c off c' → G c') {J : MachineState → Prop} (hJ : StopsOk J) (hP : ∀ {c}, G c → PassStopsIf N J Stop c S) (h1 : ∀ st, J st → Stop st)
    (h2 : ∀ {c}, G c → c.E.writes c.m0 (addrOf poolLabel) → PoolEnds Stop c.rt tls off) (hT : ∀ q, Stop q → Runs Host.exe b q → Stop' q)
    (hret : ∀ c q C, G c → AtRetPin c q → CanIn μ b C q (fun L ↦ End L (C ++ [q]))) (c : Ctx) (s : WalkState GPow) (st : MachineState) (C : List MachineState) (hc : G c)
    (hs : LoopBy s ∧ ShortBy s) (h : Face44 c s st) : CanIn μ b C st (fun L ↦ ∃ k, PassesFull namedLeg Stop' off (End L) L k c s (C ++ [st])) :=
  passes_full_pool_in (Wp := fun _ ↦ True) hG hW hF hcold hJ hP h1 (fun hc hw ↦ (h2 hc hw).of_true) hT (fun c q C hc _ ↦ hret c q C hc) c s st C hc (fun _ _ _ ↦ trivial) hs h

/-- **`segments::run` from its entry through all its passes to its return**, with the walks `hW`: with `LanesPin.on` also with the steps' `Vec` whole after an error. The pool at the return, if there is one, is in `Wp`, if so is the one at the entry (`hm0`). The other premises are those of `segRun_way_in`. -/
theorem segRun_full_pin_pool_in {μ : ChainKind} {Wp : BitVec 64 → Prop} [LanesPin] {N : Prop} {S0 : Nat} {σs : RtState} {ms : MachineData} {H : BitVec 64 → Prop} {w : DataMem} (hT : ∀ q, Stop q → Runs Host.exe b q → Stop' q) {J : MachineState → Prop} (hJ : StopsOk J)
    (hP : ∀ c, c.rt = e.rt → c.K = e.K → c.plan = e.plan → c.x0 = e.x0 → LaunchLib c off S → PassStopsIf N J Stop c S) (h1 : ∀ st, J st → Stop st) (h2 : PoolUninit ms.dmem → PoolEndsOf Wp Stop e.rt (e.σ0.tls 0) off) (hm0 : PoolOf Wp e.m0.dmem)
    (L : CallLib e (e.σ0.tls 0) cell off Sd) (F : LaunchLib e off S)
    (hW : ∀ c : Ctx, c.rt = e.rt → c.S = e.S → c.K = e.K → CallLib c (e.σ0.tls 0) cell off Sd → WalkFailsPin N c) (hp : Placed SegmentsRun.code e.k) (hc : Contracts e.rt S0 (e.σ0.tls 0) cell off) (hS : S0 ≤ e.S)
    (hE : OnceEntry (fun s ↦ LoopBy s ∧ ShortBy s) cell off σs ms H e) (hTb : ∀ q, TableMem e.tb0 q → HeldMem e.σ0 H q) (hk : TablesKept w e.σ0 e.m0.dmem H) :
    SegWayFullIn μ b Stop Stop' off e (fun r ↦ r.pc = retOf e.m0 ∧ rspOf r.data = rspOf e.m0 + 8#64 ∧
      SegRunPostShared e.K ((readyVocab (e.σ0.tls 0) cell off σs ms).tabled w).whole e.rt e.S e.σ0 H e.plan e.prog e.threads e.x0 e.es0 e.bl0 e.m0 r.data ∧ (LanesPin.on → LanesOnErr r.data.dmem (reg e.m0 .rdi) (reg e.m0 .r8)) ∧ PoolOf Wp r.data.dmem) ⟨e.m0, Host.addrOf e.k⟩ := by
  intro End C hend
  let G (c : Ctx) : Prop := (∃ M, ReadyCtx cell off σs ms e c H M) ∧ CallLib c (e.σ0.tls 0) cell off Sd ∧ LaunchLib c off S
  have hrt : ∀ {c}, G c → c.rt = e.rt := fun h ↦ h.1.elim fun _ hr ↦ hr.from.rt
  have hG0 : G e := ⟨hE.ready, L, F⟩
  have cold : ∀ {c c' : Ctx}, G c → GoesOn c off c' → G c' := fun h hc ↦ by
    rcases hc with rfl | ⟨I, P, σ, σ1, line, lv, tb, d, d1, K, rfl⟩
    · exact h
    · exact ⟨h.1.elim fun _ hr ↦ ⟨_, hr.setup hE.pre.rt.2.2.1 (fun b hb ↦ (hE.pre.live b hb).1) hE.writes K⟩, h.2.1.cold K, h.2.2.cold K⟩
  -- the epilogue's own steps
  have ret : ∀ c q C, G c → PoolOf Wp c.m0.dmem → AtRetPin c q → CanIn μ b C q (fun L ↦ End L (C ++ [q])) := fun c q C hc hcW hq ↦ hend C q
    (segRun_shared_and (Y := fun d a b ↦ (LanesPin.on → LanesOnErr d a b) ∧ PoolOf Wp d) (.done _ (.inl ⟨c, hc, hq.1, hq.2, hc.1.elim fun _ K ↦ hq.1.poolOf K hc.2.1.finish.reads hcW⟩)) (fun c (h : G c) ↦ ⟨h.1, h.2.1.join.lib.pre, h.2.1.join.lib.placed, h.2.1.join.lib.layout, h.2.1.finish.reads⟩) hE.layout hE.pre.rt.2.2.1
      (fun b hb ↦ (hE.pre.live b hb).1) hE.writes hTb hk)
  refine .next (segRun_head hp hE.pre hE.layout hc hS L.finish.tls.symm hE.pool) fun h ⟨σ, hh, _⟩ _ _ ↦ ?_
  have hf : Face44 e e.x0 h := ⟨[], e.bl0, σ, e.tb0, hh⟩
  exact (passes_full_pool_in (End := End) (fun h ↦ h.2.1) (fun h ↦ h.1.elim fun _ hr ↦ hW _ hr.from.rt hr.from.stack hr.from.kit h.2.1) (fun h ↦ h.2.2) cold hJ (fun h ↦ h.1.elim fun _ hr ↦ hP _ hr.from.rt hr.from.kit hr.from.plan hr.from.start h.2.2) h1 (fun h hw ↦ by rw [hrt h]; exact h2 (h.1.elim fun _ hr ↦ hr.pool_cold hw)) hT ret e e.x0 h _ hG0 hm0 hE.loop hf).mono fun _ hL hk ↦ ⟨h, hL, hf, hk⟩

/-- **`segments::run` from its entry through all its passes to its return**, with the walks `hW`: with `LanesPin.on` also with the steps' `Vec` whole after an error. The other premises are those of `segRun_way_in`. -/
theorem segRun_full_pin_in {μ : ChainKind} [LanesPin] {N : Prop} {S0 : Nat} {σs : RtState} {ms : MachineData} {H : BitVec 64 → Prop} {w : DataMem} (hT : ∀ q, Stop q → Runs Host.exe b q → Stop' q) {J : MachineState → Prop} (hJ : StopsOk J)
    (hP : ∀ c, c.rt = e.rt → c.K = e.K → c.plan = e.plan → c.x0 = e.x0 → LaunchLib c off S → PassStopsIf N J Stop c S) (h1 : ∀ st, J st → Stop st) (h2 : PoolUninit ms.dmem → PoolEnds Stop e.rt (e.σ0.tls 0) off)
    (L : CallLib e (e.σ0.tls 0) cell off Sd) (F : LaunchLib e off S)
    (hW : ∀ c : Ctx, c.rt = e.rt → c.S = e.S → c.K = e.K → CallLib c (e.σ0.tls 0) cell off Sd → WalkFailsPin N c) (hp : Placed SegmentsRun.code e.k) (hc : Contracts e.rt S0 (e.σ0.tls 0) cell off) (hS : S0 ≤ e.S)
    (hE : OnceEntry (fun s ↦ LoopBy s ∧ ShortBy s) cell off σs ms H e) (hTb : ∀ q, TableMem e.tb0 q → HeldMem e.σ0 H q) (hk : TablesKept w e.σ0 e.m0.dmem H) :
    SegWayFullIn μ b Stop Stop' off e (fun r ↦ r.pc = retOf e.m0 ∧ rspOf r.data = rspOf e.m0 + 8#64 ∧
      SegRunPostShared e.K ((readyVocab (e.σ0.tls 0) cell off σs ms).tabled w).whole e.rt e.S e.σ0 H e.plan e.prog e.threads e.x0 e.es0 e.bl0 e.m0 r.data ∧ (LanesPin.on → LanesOnErr r.data.dmem (reg e.m0 .rdi) (reg e.m0 .r8))) ⟨e.m0, Host.addrOf e.k⟩ :=
  (segRun_full_pin_pool_in hT hJ hP h1 (fun hu ↦ (h2 hu).of_true) (fun _ _ _ ↦ trivial) L F hW hp hc hS hE hTb hk).bind fun _ h ↦ .done _ (.inl ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩)

/-- **`segRun_full_in` with the pool named**: at the return the pool, if there is one, is in `Wp`, if so is the one at the entry (`hm0`) and the setup's. The premises are the same. No premise says that the model's run halts. -/
theorem segRun_full_pool_in {μ : ChainKind} {Wp : BitVec 64 → Prop} {S0 : Nat} {σs : RtState} {ms : MachineData} {H : BitVec 64 → Prop} {w : DataMem} (hT : ∀ q, Stop q → Runs Host.exe b q → Stop' q) {J : MachineState → Prop} (hJ : StopsOk J)
    (hP : ∀ c, c.rt = e.rt → c.K = e.K → c.plan = e.plan → c.x0 = e.x0 → LaunchLib c off S → PassStops J Stop c S) (h1 : ∀ st, J st → Stop st) (h2 : PoolUninit ms.dmem → PoolEndsOf Wp Stop e.rt (e.σ0.tls 0) off) (hm0 : PoolOf Wp e.m0.dmem)
    (L : CallLib e (e.σ0.tls 0) cell off Sd) (F : LaunchLib e off S) (hp : Placed SegmentsRun.code e.k) (hc : Contracts e.rt S0 (e.σ0.tls 0) cell off) (hS : S0 ≤ e.S)
    (hE : OnceEntry (fun s ↦ LoopBy s ∧ ShortBy s) cell off σs ms H e) (hTb : ∀ q, TableMem e.tb0 q → HeldMem e.σ0 H q) (hk : TablesKept w e.σ0 e.m0.dmem H) :
    SegWayFullIn μ b Stop Stop' off e (fun r ↦ r.pc = retOf e.m0 ∧ rspOf r.data = rspOf e.m0 + 8#64 ∧
      SegRunPostShared e.K ((readyVocab (e.σ0.tls 0) cell off σs ms).tabled w).whole e.rt e.S e.σ0 H e.plan e.prog e.threads e.x0 e.es0 e.bl0 e.m0 r.data ∧ PoolOf Wp r.data.dmem) ⟨e.m0, Host.addrOf e.k⟩ := by
  let _ : LanesPin := ⟨False⟩
  exact (segRun_full_pin_pool_in hT hJ (fun c k0 k1 k2 k3 F ↦ (hP c k0 k1 k2 k3 F).toIf) h1 h2 hm0 L F (fun _ _ _ _ L ↦ L.walk.pin id) hp hc hS hE hTb hk).bind fun _ h ↦ .done _ (.inl ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2⟩)

/-- **`segments::run` from its entry through all its passes to its return**: `segRun_way_in` for `HeadsFullOf`. The premises are the same. No premise says that the model's run halts. -/
theorem segRun_full_in {μ : ChainKind} {S0 : Nat} {σs : RtState} {ms : MachineData} {H : BitVec 64 → Prop} {w : DataMem} (hT : ∀ q, Stop q → Runs Host.exe b q → Stop' q) {J : MachineState → Prop} (hJ : StopsOk J)
    (hP : ∀ c, c.rt = e.rt → c.K = e.K → c.plan = e.plan → c.x0 = e.x0 → LaunchLib c off S → PassStops J Stop c S) (h1 : ∀ st, J st → Stop st) (h2 : PoolUninit ms.dmem → PoolEnds Stop e.rt (e.σ0.tls 0) off)
    (L : CallLib e (e.σ0.tls 0) cell off Sd) (F : LaunchLib e off S) (hp : Placed SegmentsRun.code e.k) (hc : Contracts e.rt S0 (e.σ0.tls 0) cell off) (hS : S0 ≤ e.S)
    (hE : OnceEntry (fun s ↦ LoopBy s ∧ ShortBy s) cell off σs ms H e) (hTb : ∀ q, TableMem e.tb0 q → HeldMem e.σ0 H q) (hk : TablesKept w e.σ0 e.m0.dmem H) :
    SegWayFullIn μ b Stop Stop' off e (fun r ↦ r.pc = retOf e.m0 ∧ rspOf r.data = rspOf e.m0 + 8#64 ∧
      SegRunPostShared e.K ((readyVocab (e.σ0.tls 0) cell off σs ms).tabled w).whole e.rt e.S e.σ0 H e.plan e.prog e.threads e.x0 e.es0 e.bl0 e.m0 r.data) ⟨e.m0, Host.addrOf e.k⟩ := by
  let _ : LanesPin := ⟨False⟩
  exact (segRun_full_pin_in hT hJ (fun c k0 k1 k2 k3 F ↦ (hP c k0 k1 k2 k3 F).toIf) h1 h2 L F (fun _ _ _ _ L ↦ L.walk.pin id) hp hc hS hE hTb hk).bind fun _ h ↦ .done _ (.inl ⟨h.1, h.2.1, h.2.2.1⟩)

/-- **`segRun_full_lanes_in`, where a capacity overflow is a stop only if `N` holds**, in a walk that fails too (`WalkMemSpecLanesIf`). For `N = False` each stop of a walk is a failed allocation. -/
theorem segRun_full_lanes_if_in {μ : ChainKind} {N : Prop} {S0 : Nat} {σs : RtState} {ms : MachineData} {H : BitVec 64 → Prop} {w : DataMem} (hT : ∀ q, Stop q → Runs Host.exe b q → Stop' q) {J : MachineState → Prop} (hJ : StopsOk J)
    (hP : ∀ c, c.rt = e.rt → c.K = e.K → c.plan = e.plan → c.x0 = e.x0 → LaunchLib c off S → PassStopsIf N J Stop c S) (h1 : ∀ st, J st → Stop st) (h2 : PoolUninit ms.dmem → PoolEnds Stop e.rt (e.σ0.tls 0) off)
    (L : CallLib e (e.σ0.tls 0) cell off Sd) (F : LaunchLib e off S)
    (hW : ∀ c : Ctx, c.rt = e.rt → c.S = e.S → c.K = e.K → WalkMemSpecLanesIf N c.K c.rt c.S) (hp : Placed SegmentsRun.code e.k) (hc : Contracts e.rt S0 (e.σ0.tls 0) cell off) (hS : S0 ≤ e.S)
    (hE : OnceEntry (fun s ↦ LoopBy s ∧ ShortBy s) cell off σs ms H e) (hTb : ∀ q, TableMem e.tb0 q → HeldMem e.σ0 H q) (hk : TablesKept w e.σ0 e.m0.dmem H) :
    SegWayFullIn μ b Stop Stop' off e (fun r ↦ r.pc = retOf e.m0 ∧ rspOf r.data = rspOf e.m0 + 8#64 ∧
      SegRunPostShared e.K ((readyVocab (e.σ0.tls 0) cell off σs ms).tabled w).whole e.rt e.S e.σ0 H e.plan e.prog e.threads e.x0 e.es0 e.bl0 e.m0 r.data ∧ LanesOnErr r.data.dmem (reg e.m0 .rdi) (reg e.m0 .r8)) ⟨e.m0, Host.addrOf e.k⟩ := by
  let _ : LanesPin := ⟨True⟩
  exact (segRun_full_pin_in hT hJ hP h1 h2 L F (fun c k0 k1 k2 _ x stop hin σ es bl tb m hm ↦ (hW c k0 k1 k2 σ _ _ x es stop bl tb hin m hm).mono fun _ h ↦ h.imp_left fun h ↦ ⟨h.1, h.2.1, h.2.2.1, fun _ ↦ h.2.2.2⟩) hp hc hS hE hTb hk).bind fun _ h ↦ .done _ (.inl ⟨h.1, h.2.1, h.2.2.1, h.2.2.2 trivial⟩)

/-- **`segRun_full_in`, after an error with the steps' `Vec` whole** at the return. `hW`: `walk::<Mem>`'s contract with this clause. -/
theorem segRun_full_lanes_in {μ : ChainKind} {S0 : Nat} {σs : RtState} {ms : MachineData} {H : BitVec 64 → Prop} {w : DataMem} (hT : ∀ q, Stop q → Runs Host.exe b q → Stop' q) {J : MachineState → Prop} (hJ : StopsOk J)
    (hP : ∀ c, c.rt = e.rt → c.K = e.K → c.plan = e.plan → c.x0 = e.x0 → LaunchLib c off S → PassStops J Stop c S) (h1 : ∀ st, J st → Stop st) (h2 : PoolUninit ms.dmem → PoolEnds Stop e.rt (e.σ0.tls 0) off)
    (L : CallLib e (e.σ0.tls 0) cell off Sd) (F : LaunchLib e off S)
    (hW : ∀ c : Ctx, c.rt = e.rt → c.S = e.S → WalkMemSpecLanes c.K c.rt c.S) (hp : Placed SegmentsRun.code e.k) (hc : Contracts e.rt S0 (e.σ0.tls 0) cell off) (hS : S0 ≤ e.S)
    (hE : OnceEntry (fun s ↦ LoopBy s ∧ ShortBy s) cell off σs ms H e) (hTb : ∀ q, TableMem e.tb0 q → HeldMem e.σ0 H q) (hk : TablesKept w e.σ0 e.m0.dmem H) :
    SegWayFullIn μ b Stop Stop' off e (fun r ↦ r.pc = retOf e.m0 ∧ rspOf r.data = rspOf e.m0 + 8#64 ∧
      SegRunPostShared e.K ((readyVocab (e.σ0.tls 0) cell off σs ms).tabled w).whole e.rt e.S e.σ0 H e.plan e.prog e.threads e.x0 e.es0 e.bl0 e.m0 r.data ∧ LanesOnErr r.data.dmem (reg e.m0 .rdi) (reg e.m0 .r8)) ⟨e.m0, Host.addrOf e.k⟩ :=
  segRun_full_lanes_if_in (N := True) hT hJ (fun c k0 k1 k2 k3 F ↦ (hP c k0 k1 k2 k3 F).toIf) h1 h2 L F
    (fun c k0 k1 _ σ plan prog x es stop bl tb hin m hm ↦ (hW c k0 k1 σ plan prog x es stop bl tb hin m hm).mono fun _ h ↦ h.imp_right (·.imp fun h ↦ ⟨h, trivial⟩)) hp hc hS hE hTb hk

end

end ProverX64V3Clmul.Execute.SegRun.Top

#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.passes_full_in
#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.segRun_full_in
#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.segRun_full_pool_in
#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.segRun_full_lanes_in
#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.segRun_full_lanes_if_in
#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.HeadsFullOf.first
#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.HeadsFullOf.joins
#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.HeadsFullOf.map
#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.PassesFull.last
