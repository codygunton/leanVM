module

public import ProverX64V3Clmul.Runtime.OnEach
public import ProverX64V3Clmul.Execute.SegRun.Top.SegJoin
public import ProverX64V3Clmul.Runtime.OnPath
import ProverAsm.Contract.Prove.EntryRest
import ProverAsm.Heavy

/-!
# The first dispatch of `segments::run` from its launch (2006) through the join (2131) to `finish`'s entry (3625), on one path (x86-64)

`joins_of_launch` gives the join from the launch, and `joinedCut_of` gives `finish`'s entry from a join. Here both are on one path: `finish` comes after that join, for its segments' array.

- `FinishOn`: after the join; `EventsOn`: the join, then `FinishOn`; `JoinOn`: after the launch: `EventsOn`, with no pool after the setup's end (2028);
- **`dispatch_onPath`**: each launch has `JoinOn`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region)
open ProverAsm.Contract.Prove
open ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Prediction Arg SegOut RunSegs segMachine mergeAll)
open ProverAsm.Model.Trace (Emit)
open ProverX64V3Clmul.DispKit
open ProverX64V3Clmul.Hints (GPowHdr)
open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverX64V3Clmul.Execute.SegRun (workerFrame)
open ProverX64V3Clmul.Execute.SegRun.Top.Merge (AtRan)
open ProverX64V3Clmul.Execute.SegRun.Top.Serial
open ProverX64V3Clmul.Execute.WalkMem (walkFrame)
open ProverX64V3Clmul.DispKit (CanIn ChainKind)
open scoped List

@[expose] public section

/-- The stacks that `finish`'s callees can have in the call `c`: all of it below the frame, and all but `RowSet::append`'s 232 bytes for its claims and its wake. -/
def topParts [Kraken.Labels] (c : Ctx) : StackParts :=
  ⟨c.S + walkFrame, c.S + walkFrame, c.S + walkFrame, c.S + walkFrame - 232, c.S + walkFrame - 232⟩

/-- **After the join on the path `L`, after the states `D`**, for the outputs' array at `ob`: where the model's segments all run, to `gs`, and their merge succeeds, `finish`'s entry `fin`
for these segments, or a failed allocation. -/
def FinishOn [Host] (c : Ctx) (s t yp : WalkState GPow) (p : Prediction Arg) (n : Nat) (es : List Emit) (ob : BitVec 64) (L D : List MachineState) : Prop :=
  ∀ (s' w : WalkState GPow) (gs : List SegOut), RunSegs (segMachine c.plan) p (Pass.bs n c.threads) 0 yp (some (s', gs)) →
    mergeAll (segMachine c.plan) p (Pass.bs n c.threads) ((Pass.bs n c.threads).length - 1) 0 s' gs = some w →
      ∃ fin, D ++ [fin] <+ L ∧ (AllocAbort fin ∨ AtFinish c s t yp p n es ob gs (topParts c) fin)

/-- **The join `j` on the path `L`, after the states `D`**, where each output slot holds the model's segment with its events (`EventsJoined`), then `FinishOn`; or a stop of a claim. -/
def EventsOn [Host] (Claim : MachineState → Prop) (c : Ctx) (s t yp : WalkState GPow) (p : Prediction Arg) (n : Nat) (es : List Emit) (ob : BitVec 64) (L D : List MachineState) : Prop :=
  ∃ j, D ++ [j] <+ L ∧ (Claim j ∨ EventsJoined c s t yp p n es ob j ∧ FinishOn c s t yp p n es ob L (D ++ [j]))

/-- **After the launch `u`, the last of `D`, on the path `L`.** With the pool set up at `u` (the clauses of `WarmJoin`), `S` bytes of stack for a claim: the join. With no pool (those of
`ColdJoin`): the setup's end `w` (2028), or a stop of the setup (`Setup`); then the join of the call that goes on from there (`coldCtx`). -/
def JoinOn [Host] (Claim Setup : MachineState → Prop) (off S : Nat) (c : Ctx) (s t yp : WalkState GPow) (p : Prediction Arg) (n : Nat) (u : MachineState) (L D : List MachineState) : Prop :=
  ∃ (es : List Emit) (bl own : List Region) (σ : RtState) (tb : Option GPowHdr) (ob : BitVec 64), LaunchedAt c s t yp p n es bl own σ tb ob u ∧
    WordAt u.data.dmem (itOf c) 1 0 ∧
    (((∃ P l, PoolSite c P σ l tb (bl ++ own) u.data.dmem ∧ PoolHeld c P σ l u.data.dmem ∧ P.tbs 0 = c.σ0.tls 0 ∧ P.cell = c.σ0.tls 0 + addrOf workerIdDtpoffLabel ∧
        P.off = off ∧ P.Sd = S + workerFrame) ∧ (2 ≤ c.threads → ¬ PoolUninit u.data.dmem) ∧ EventsOn Claim c s t yp p n es ob L D) ∨
      ∃ (I : Image) (line : BitVec 64 × Nat), ColdSite I c σ (c.σ0.tls 0) off line u.data.dmem ∧ ColdOff I c (c.σ0.tls 0) line tb (bl ++ own) ∧
        (∀ q, ColdWr (c.σ0.tls 0) c.threads off line q → c.E.writes c.m0 q) ∧
        ∃ w, D ++ [w] <+ L ∧ (Setup w ∨ ∃ (P : PoolPlace) (σ1 : RtState), c.At 2028 w ∧ ColdStart I c P σ σ1 off line (bl ++ own) tb u.data.dmem w.data.dmem ∧
          EventsOn Claim (coldCtx c P σ1 (coldLines line) (bl ++ own) tb w.data.dmem) s t yp p n es ob L (D ++ [w])))

end

public section

variable [Host] {b : MachineState} {C : List MachineState} {Claim Setup Setup' : MachineState → Prop} {c : Ctx} {s t yp : WalkState GPow} {p : Prediction Arg} {n off S Sd : Nat}
  {es : List Emit} {ob tls cell : BitVec 64} {st : MachineState}

/-- **From the join to `finish`'s entry.** -/
theorem finish_onPath_in {μ : ChainKind} (L0 : CallLib c tls cell off Sd) (hs : LoopBy s) (h : EventsJoined c s t yp p n es ob st) :
    CanIn μ b C st (fun L ↦ FinishOn c s t yp p n es ob L (C ++ [st])) := by
  obtain ⟨bl, own, σ, tb, hA, hsi, -, hob, -⟩ := h
  by_cases hc : ∃ (s' w : WalkState GPow) (gs : List SegOut), RunSegs (segMachine c.plan) p (Pass.bs n c.threads) 0 yp (some (s', gs)) ∧
      mergeAll (segMachine c.plan) p (Pass.bs n c.threads) ((Pass.bs n c.threads).length - 1) 0 s' gs = some w
  swap
  · exact .pure fun _ _ s' w gs hr hm ↦ absurd ⟨s', w, gs, hr, hm⟩ hc
  obtain ⟨s', w, gs, hr, hm⟩ := hc
  have hz : ∀ P l, AtSite c P σ l tb (bl ++ own) st.data.dmem → (topParts c).Fit (c.S + walkFrame) P.Sd := fun P l hS ↦ by
    have h1 : P.Sd + drainFrame + 232 ≤ c.S + walkFrame := hS.ctx.stack.sd
    exact ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, by show c.S + walkFrame - 232 + 232 ≤ _; omega, Nat.le_refl _, by show _ ≤ c.S + walkFrame - 232; omega⟩
  refine .next (finish_frame L0.merge L0.join.lib.placed L0.join.lib.facts hA hs.sizes.links hob hr hm hsi hz) fun fin hf _ _ ↦ .pure fun _ hL s2 w2 gs2 hr2 _ ↦ ?_
  -- the model has one result
  cases ProverAsm.Model.Segments.RunSegs.det hr hr2
  exact ⟨fin, hL, hf⟩

/-- `finish_onPath_in` for some path (`Can`). -/
theorem finish_onPath (L0 : CallLib c tls cell off Sd) (hs : LoopBy s) (h : EventsJoined c s t yp p n es ob st) :
    Can b C st (fun L ↦ FinishOn c s t yp p n es ob L (C ++ [st])) :=
  finish_onPath_in (μ := .path) L0 hs h

/-- **From the launch through the join to `finish`'s entry, on one path.** `hset`: the setup's contract with its stops in `Setup`, tied to the path's start by `ht`. -/
theorem dispatch_onPath_in {μ : ChainKind} (L0 : CallLib c tls cell off Sd) (F : LaunchLib c off S) (hs : LoopBy s)
    (hset : c.E.writes c.m0 (addrOf poolLabel) → ∀ Si, c.rt.budget ≤ Si → PoolInitSpec c.rt Si (c.σ0.tls 0) off → PoolInitIn Setup c.rt Si (c.σ0.tls 0) off) (hc : ∀ st, Prep.JoinStop st → Claim st)
    (ht : ∀ st, Runs Host.exe b st → Setup st → Setup' st) (h : AtLaunch c s t yp p n st) :
    CanIn μ b C st (fun L ↦ JoinOn Claim Setup' off S c s t yp p n st L (C ++ [st])) := by
  rcases joins_of_launch L0 F hs hset h with ⟨es, bl, own, σ, tb, ob, h1, h2, h3, h4, hj⟩ | ⟨es, bl, own, σ, tb, ob, h1, h2, I, line, h3, h4, h5, hw⟩
  · refine .next hj fun j hj _ _ ↦ ?_
    rcases hj with hj | hj
    · exact .pure fun _ hL ↦ ⟨es, bl, own, σ, tb, ob, h1, h2, .inl ⟨h3, h4, j, hL, .inl (hc _ hj)⟩⟩
    · exact (finish_onPath_in L0 hs hj).mono fun _ hL h ↦ ⟨es, bl, own, σ, tb, ob, h1, h2, .inl ⟨h3, h4, j, hL, .inr ⟨hj, h⟩⟩⟩
  · refine .next hw fun w hw r0 r1 ↦ ?_
    rcases hw with hw | ⟨P, σ1, h6, K, hj⟩
    · exact .pure fun _ hL ↦ ⟨es, bl, own, σ, tb, ob, h1, h2, .inr ⟨I, line, h3, h4, h5, w, hL, .inl (ht _ (r0.trans r1) hw)⟩⟩
    refine .next hj fun j hj _ _ ↦ ?_
    rcases hj with hj | hj
    · exact .pure fun _ hL ↦ ⟨es, bl, own, σ, tb, ob, h1, h2, .inr ⟨I, line, h3, h4, h5, w, (List.sublist_append_left _ _).trans hL, .inr ⟨P, σ1, h6, K, j, hL, .inl (hc _ hj)⟩⟩⟩
    · exact (finish_onPath_in (L0.cold K) hs hj).mono fun _ hL h ↦
        ⟨es, bl, own, σ, tb, ob, h1, h2, .inr ⟨I, line, h3, h4, h5, w, (List.sublist_append_left _ _).trans hL, .inr ⟨P, σ1, h6, K, j, hL, .inr ⟨hj, h⟩⟩⟩⟩

/-- `dispatch_onPath_in` for some path (`Can`). -/
theorem dispatch_onPath (L0 : CallLib c tls cell off Sd) (F : LaunchLib c off S) (hs : LoopBy s)
    (hset : c.E.writes c.m0 (addrOf poolLabel) → ∀ Si, c.rt.budget ≤ Si → PoolInitSpec c.rt Si (c.σ0.tls 0) off → PoolInitIn Setup c.rt Si (c.σ0.tls 0) off) (hc : ∀ st, Prep.JoinStop st → Claim st)
    (ht : ∀ st, Runs Host.exe b st → Setup st → Setup' st) (h : AtLaunch c s t yp p n st) :
    Can b C st (fun L ↦ JoinOn Claim Setup' off S c s t yp p n st L (C ++ [st])) :=
  dispatch_onPath_in (μ := .path) L0 F hs hset hc ht h

end

#guard_axioms finish_onPath
#guard_axioms finish_onPath_in
#guard_axioms dispatch_onPath
#guard_axioms dispatch_onPath_in

end ProverX64V3Clmul.Execute.SegRun.Top
