module

public import ProverX64V3Clmul.Execute.SegRun.Top.SegFinish
import ProverX64V3Clmul.Execute.ExecOnce.FirstWalk
import ProverX64V3Clmul.Execute.SegRun.Top.RanNext
import ProverX64V3Clmul.Execute.SegRun.Top.RanEnds
import ProverX64V3Clmul.Execute.SegRun.Top.FinCalls
import ProverX64V3Clmul.Execute.SegRun.Top.SegRunShared
import ProverAsm.Heavy

/-!
# `segments::run` through all its passes, on one path (x86-64)

`segRun_finish` names the states of the first dispatch only. Here each pass of the loop is on the path, in the order of the model's passes.

- `PassStep`: one pass from the loop's head (44) for the model's state `s`. The model's walk to the first mark and its `body` say which way it goes: with no dispatch, to the next head; with a
  dispatch, through its launch (2006), the workers' join (2131) and `finish`'s entry (3625) to the next head; or to the epilogue (4843), where the model's pass
  ends before a dispatch (`PassEnds`), or where the segments of its dispatch or their merge fail;
- `PassesOn k`: at most `k` passes, one after the other, and `End` from the epilogue on; `HeadsOn`: the first head, then `PassesOn` for some `k`;
- `join_to_head`: from the join to `finish`'s entry, and from it to the next head; `passes_onPath`: all passes; **`segRun_way`**: from `segments::run`'s entry through all passes to its return
  (`SegWay`).

The count `k` exists by the measure of `Serial.passes`: each pass that goes on takes a step, and a run has fewer than `maxSteps`.

**Not stated**: where the first call of `walk::<Mem>` of a pass is against the pass's launch (`FirstWalkOn` says only that it is after the head); the later walks of a pass; that no such state came
before the named one. Where the path goes to the epilogue from a head, the model's pass has no dispatch (`PassEnds`), so no state is at a launch of that pass (`no_launch`).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region)
open ProverAsm.Contract.Prove
open ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Model.Execute (WalkState maxSteps)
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
open scoped List

@[expose] public section

/-- **After the head for the pass from `s`, the last of `D`**: the pass's first call of `walk::<Mem>`, to the first mark, with its precondition at `s`. -/
def FirstWalkOn [Host] (L : List MachineState) (c : Ctx) (s : WalkState GPow) (D : List MachineState) : Prop :=
  ∃ v, D ++ [v] <+ L ∧ v.pc = Kraken.label! ExecuteMem.entryLabel ∧ retOf v.data = Host.addrOf (c.k + 56) ∧
    ∃ σ es bl tb, WalkMem.WalkMemPre c.K c.rt c.S σ c.plan c.prog s es .first bl tb v.data

/-- **One pass, from the loop's head for the model's state `s`, the last of `D`, on the path `L`**, in the call `c`. `Rec c' w D'`: what holds from the next head, for the state `w` in the call `c'`
that goes on. The next state `q` is:

- the epilogue, where the model's pass has no dispatch and does not go on (`PassEnds`); then `End`;
- the next head, where the model's pass goes on with no dispatch;
- the launch of the model's dispatch of `p`; then the join `j`; then `finish`'s entry `f` and the next head `h`; or, where the segments or their merge fail, the epilogue `f` and `End`.

A stop (`Stop`) may be in the place of each of them. -/
def PassStep [Host] (Stop : MachineState → Prop) (off : Nat) (End : List MachineState → Prop) (L : List MachineState) (Rec : Ctx → WalkState GPow → List MachineState → Prop)
    (c : Ctx) (s : WalkState GPow) (D : List MachineState) : Prop :=
  FirstWalkOn L c s D ∧ ∃ q, D ++ [q] <+ L ∧ (Stop q ∨ (PassEnds c s ∧ AtRet c q ∧ End (D ++ [q])) ∨
    (∃ y w, Walk (execInterp c.plan) .first s (.ok (true, y)) ∧ prep (execDriver (T := GPow) c.plan) c.threads y (.exit (.cont w)) ∧ Face44 c w q ∧ Rec c w (D ++ [q])) ∨
    ∃ t yp p n, AtLaunch c s t yp p n q ∧ ∃ j, D ++ [q] ++ [j] <+ L ∧ (Stop j ∨ ∃ c', GoesOn c off c' ∧ JoinedCut c' s t yp p n j ∧
      ∃ f, D ++ [q] ++ [j] ++ [f] <+ L ∧ (Stop f ∨ (Failed c' p n yp ∧ LastPass c' s ∧ AtRet c' f ∧ End (D ++ [q] ++ [j] ++ [f])) ∨
        (∃ es ob gs, AtFinish c' s t yp p n es ob gs (topParts c') f) ∧
          ∃ h, D ++ [q] ++ [j] ++ [f] ++ [h] <+ L ∧ (Stop h ∨ ∃ w, Walk (execInterp c'.plan) .first s (.ok (true, t)) ∧
            body (execDriver c'.plan) (segMachine c'.plan) c'.threads t (.cont w) ∧ Face44 c' w h ∧ Rec c' w (D ++ [q] ++ [j] ++ [f] ++ [h])))))

/-- **At most `k` passes**, each from its head, up to the epilogue and `End`, or to a stop. -/
def PassesOn [Host] (Stop : MachineState → Prop) (off : Nat) (End : List MachineState → Prop) (L : List MachineState) : Nat → Ctx → WalkState GPow → List MachineState → Prop
  | 0 => fun _ _ _ ↦ False
  | k + 1 => PassStep Stop off End L (PassesOn Stop off End L k)

/-- **From `segments::run`'s entry in the call `c`, the last of `D`**: the first head of its loop, and all passes from it. -/
def HeadsOn [Host] (Stop : MachineState → Prop) (off : Nat) (End : List MachineState → Prop) (L : List MachineState) (c : Ctx) (D : List MachineState) : Prop :=
  ∃ h, D ++ [h] <+ L ∧ Face44 c c.x0 h ∧ ∃ k, PassesOn Stop off End L k c c.x0 (D ++ [h])

/-- **From the state `st`, the call `c` of `segments::run`, each path from `b` goes on through all passes** (`HeadsOn`, with the stops `Stop'`), and from the epilogue on it has each `End` that
follows from a run to a state with `Q`, or to a stop in `Stop`. -/
def SegWay [Host] (b : MachineState) (Stop Stop' : MachineState → Prop) (off : Nat) (c : Ctx) (Q : MachineState → Prop) (st : MachineState) : Prop :=
  ∀ (End : List MachineState → List MachineState → Prop) (C : List MachineState),
    (∀ C q, Eventually (step1 Host.exe) (fun r ↦ Q r ∨ Stop r) q → Can b C q (fun L ↦ End L (C ++ [q]))) → Can b C st (fun L ↦ HeadsOn Stop' off (End L) L c (C ++ [st]))

end

public section

section
variable [Host] {Stop Stop' : MachineState → Prop} {off : Nat} {End End' : List MachineState → Prop} {L : List MachineState}

/-- Other stops and another end; `h1`: only at the states of the path. -/
theorem PassesOn.map (h1 : ∀ q ∈ L, Stop q → Stop' q) (h2 : ∀ D, End D → End' D) :
    ∀ {k : Nat} {c : Ctx} {s : WalkState GPow} {D : List MachineState}, PassesOn Stop off End L k c s D → PassesOn Stop' off End' L k c s D := by
  have mem : ∀ {D : List MachineState} {q : MachineState}, D ++ [q] <+ L → q ∈ L := fun h ↦ h.subset (List.mem_append_right _ (List.mem_singleton_self _))
  intro k
  induction k with
  | zero => exact fun h ↦ h
  | succ k ih =>
    rintro c s D ⟨h0, q, hq, h⟩
    refine ⟨h0, q, hq, h.imp (h1 q (mem hq)) (.imp (fun ⟨a1, a2, a3⟩ ↦ ⟨a1, a2, h2 _ a3⟩) (.imp (fun ⟨y, w, a1, a2, a3, a4⟩ ↦ ⟨y, w, a1, a2, a3, ih a4⟩) ?_))⟩
    rintro ⟨t, yp, p, n, a1, j, hj, h⟩
    refine ⟨t, yp, p, n, a1, j, hj, h.imp (h1 j (mem hj)) ?_⟩
    rintro ⟨c', a2, a3, f, hf, h⟩
    refine ⟨c', a2, a3, f, hf, h.imp (h1 f (mem hf)) (.imp (fun ⟨b1, b2, b3, b4⟩ ↦ ⟨b1, b2, b3, h2 _ b4⟩) ?_)⟩
    rintro ⟨b1, h, hh, b2⟩
    exact ⟨b1, h, hh, b2.imp (h1 h (mem hh)) fun ⟨w, d1, d2, d3, d4⟩ ↦ ⟨w, d1, d2, d3, ih d4⟩⟩

theorem HeadsOn.map {c : Ctx} {D : List MachineState} (h1 : ∀ q ∈ L, Stop q → Stop' q) (h2 : ∀ D, End D → End' D) (h : HeadsOn Stop off End L c D) : HeadsOn Stop' off End' L c D := by
  obtain ⟨st, a1, a2, k, a3⟩ := h
  exact ⟨st, a1, a2, k, a3.map h1 h2⟩

end

variable [Host] {G : Ctx → Prop} {b : MachineState} {Stop Stop' : MachineState → Prop} {c e : Ctx} {s t yp : WalkState GPow} {p : Prediction Arg} {n off S Sd : Nat}
  {tls cell : BitVec 64} {st : MachineState}

/-- **Where the model's pass from `s` has no dispatch, no state is at a launch of this pass.** -/
theorem no_launch (h : NoReady c s) : ¬ AtLaunch c s t yp p n st := by
  rintro ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hL, -⟩
  obtain ⟨_, hp, -⟩ := hL.pass
  exact h _ _ _ _ hp.walk hp.prep

/-- The same way to a later state. -/
theorem SegWay.bind {Q Q' : MachineState → Prop} (h : SegWay b Stop Stop' off c Q st) (hq : ∀ r, Q r → Eventually (step1 Host.exe) (fun r ↦ Q' r ∨ Stop r) r) :
    SegWay b Stop Stop' off c Q' st := fun End C hend ↦
  h End C fun C q h ↦ hend C q (h.bind fun r h ↦ h.elim (hq r) fun h ↦ .done _ (.inr h))

/-- **From the workers' join of a dispatch**: to `finish`'s entry, and from it to the next head, at the state that the model's pass gives; or, where the segments or their merge fail, to the
epilogue of the model's last pass; or to a stop. The steps are those of `join_through_finish`, up to the next head. -/
theorem join_to_head (L0 : CallLib c tls cell off Sd) (hst : ∀ st, ProverAsm.Statement.AtAllocFailure st → Stop st) (hs : LoopBy s) {es : List ProverAsm.Model.Trace.Emit} {bl own : List Region}
    {σ : RtState} {tb : Option ProverX64V3Clmul.Hints.GPowHdr} {ob : BitVec 64} (h : AtRan c s t yp p n es bl own σ tb st) (hsi : SiteIn c σ tb (bl ++ own) st.data.dmem)
    (hls : ExecOnce.LinksStatic st.data.dmem c.ma) (hob : WordAt st.data.dmem (c.R + 536#64) 8 ob.toNat) :
    Eventually (step1 Host.exe) (fun f ↦ Stop f ∨ (Failed c p n yp ∧ LastPass c s ∧ AtRet c f) ∨ (∃ es ob gs, AtFinish c s t yp p n es ob gs (topParts c) f) ∧
      Eventually (step1 Host.exe) (fun h ↦ Stop h ∨ ∃ w, Walk (execInterp c.plan) .first s (.ok (true, t)) ∧ body (execDriver c.plan) (segMachine c.plan) c.threads t (.cont w) ∧ Face44 c w h) f) st := by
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
  · exact .inl (hst _ h1.atAlloc)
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
  refine (hA.finish_calls W.pre W.layout S hh1 (hA.finInput S hh1 F.ro W.kit (F.reads _) hls1) hls1 hp F.calls rfl rfl F.tls).bind fun st2 h2 ↦ ?_
  rcases h2 with h2 | ⟨es2, bl2, own2, σ2, tb2, D, hS, hls2⟩
  · exact .done _ (.inl (hst _ h2.atAlloc))
  obtain ⟨_, _, hD, -⟩ := D.model
  have L : PassLib c := .of_join L0.join L0.merge.memcpy L0.drop
  obtain ⟨v, hpass, rfl⟩ := D.pass
  exact (drops_head L.placed L.pre L.layout L.free L.cpy L.drop L.counts D (hS.poolAt hD.base.sofar (hT hS) hls2)).mono fun _ ⟨w, hdw, h2⟩ ↦
    .inr ⟨w, hpass.walk, ⟨_, hpass.prep, _, hdw, rfl⟩, h2⟩

/-- **From the loop's head all passes are on the path**, in the order of the model's, and `End` from the epilogue on. `G`: the calls that can go on, which have the context after each setup of the
pool (`hcold`). `hT`: a stop of `Stop` that the run from `b` reaches is one of `Stop'`; `hret`: `End` from each epilogue. -/
theorem passes_onPath {End : List MachineState → List MachineState → Prop} (hG : ∀ {c}, G c → CallLib c tls cell off Sd) (hF : ∀ {c}, G c → LaunchLib c off S)
    (hcold : ∀ {c c'}, G c → GoesOn c off c' → G c') (h1 : ∀ st, Prep.JoinStop st → Stop st) (h2 : ∀ {c}, G c → SetupStops Stop c.rt tls off) (hT : ∀ q, Stop q → Runs Host.exe b q → Stop' q)
    (hret : ∀ c q C, G c → AtRet c q → Can b C q (fun L ↦ End L (C ++ [q]))) (c : Ctx) (s : WalkState GPow) (st : MachineState) (C : List MachineState) (hc : G c)
    (hs : LoopBy s ∧ ShortBy s) (h : Face44 c s st) : Can b C st (fun L ↦ ∃ k, PassesOn Stop' off (End L) L k c s (C ++ [st])) := by
  have L0 := hG hc
  have hst : ∀ st, ProverAsm.Statement.AtAllocFailure st → Stop st := fun st h ↦ h1 st (.inl h)
  have walk : Can b C st (fun L ↦ FirstWalkOn L c s (C ++ [st])) := by
    obtain ⟨es, bl, σ, tb, h⟩ := id h
    exact .next (head_walk L0.join.lib.placed L0.join.lib.pre L0.join.lib.layout h) fun v ⟨a1, a2, a3⟩ _ _ ↦ .pure fun _ hL ↦ ⟨v, hL, a1, a2, _, _, _, _, a3⟩
  -- the pass up to its launch, to the next head, or to the epilogue
  have step : Eventually (step1 Host.exe) (fun q ↦ Stop q ∨ (PassEnds c s ∧ AtRet c q) ∨
      (∃ y w, Walk (execInterp c.plan) .first s (.ok (true, y)) ∧ prep (execDriver (T := GPow) c.plan) c.threads y (.exit (.cont w)) ∧ Face44 c w q) ∨
      ∃ t yp p n, DispatchCuts Stop off c s t yp p n q) st := by
    refine (pass_any L0.join L0.walk hs.1.sizes (ShortBy.short hs.2) h).bind fun st1 h1' ↦ ?_
    rcases h1' with h1' | ⟨h1' | ⟨y, w, es', bl, σ, tb, hw, hq, h1'⟩, hr⟩ | h1'
    · exact (cuts_of_ready h1 (h2 hc) L0 (hF hc) hs.1 h1').mono fun _ h ↦ h.imp (fun h ↦ hst _ h.1) fun h ↦ .inr (.inr h)
    · exact .done _ (.inr (.inl ⟨⟨hr, h1'.2⟩, h1'.1⟩))
    · exact .done _ (.inr (.inr (.inl ⟨y, w, hw, hq, es', bl, σ, tb, h1'⟩)))
    · exact .done _ (.inl (hst _ (h1'.elim (·.1) (·.2))))
  have rest : Can b C st (fun L ↦ ∃ k, FirstWalkOn L c s (C ++ [st]) → PassesOn Stop' off (End L) L k c s (C ++ [st])) := by
    refine .next step fun q hq r0 r1 ↦ ?_
    rcases hq with hq | ⟨a1, a2⟩ | ⟨y, w, a1, a2, a3⟩ | ⟨t, yp, p, n, a1, a2⟩
    · exact .pure fun _ hL ↦ ⟨1, fun h0 ↦ ⟨h0, q, hL, .inl (hT q hq (r0.trans r1))⟩⟩
    · exact (hret c q _ hc a2).mono fun _ hL h ↦ ⟨1, fun h0 ↦ ⟨h0, q, hL, .inr (.inl ⟨a1, a2, h⟩)⟩⟩
    · have hlt := pass_steps a1 (⟨_, a2, rfl⟩ : body (execDriver c.plan) (segMachine c.plan) c.threads y (.cont w))
      exact (passes_onPath hG hF hcold h1 h2 hT hret c w q _ hc (bounds_keep a1 ⟨_, a2, rfl⟩ hs) a3).mono fun _ hL ⟨k, h⟩ ↦
        ⟨k + 1, fun h0 ↦ ⟨h0, q, hL, .inr (.inr (.inl ⟨y, w, a1, a2, a3, h⟩))⟩⟩
    refine Can.mono (P := fun L ↦ ∃ k, ∃ j, C ++ [st] ++ [q] ++ [j] <+ L ∧ (Stop' j ∨ ∃ c', GoesOn c off c' ∧ JoinedCut c' s t yp p n j ∧
      ∃ f, C ++ [st] ++ [q] ++ [j] ++ [f] <+ L ∧ (Stop' f ∨ (Failed c' p n yp ∧ LastPass c' s ∧ AtRet c' f ∧ End L (C ++ [st] ++ [q] ++ [j] ++ [f])) ∨
        (∃ es ob gs, AtFinish c' s t yp p n es ob gs (topParts c') f) ∧
          ∃ h, C ++ [st] ++ [q] ++ [j] ++ [f] ++ [h] <+ L ∧ (Stop' h ∨ ∃ w, Walk (execInterp c'.plan) .first s (.ok (true, t)) ∧
            body (execDriver c'.plan) (segMachine c'.plan) c'.threads t (.cont w) ∧ Face44 c' w h ∧ PassesOn Stop' off (End L) L k c' w (C ++ [st] ++ [q] ++ [j] ++ [f] ++ [h]))))) ?_
      fun _ hL ⟨k, h⟩ ↦ ⟨k + 1, fun h0 ↦ ⟨h0, q, hL, .inr (.inr (.inr ⟨t, yp, p, n, a1, h⟩))⟩⟩
    refine .next a2 fun j hj r2 r3 ↦ ?_
    rcases hj with hj | ⟨c', hc', hj⟩
    · exact .pure fun _ hL ↦ ⟨0, j, hL, .inl (hT j hj (r2.trans r3))⟩
    have hG' := hcold hc hc'
    obtain ⟨es, bl, own, σ, tb, ob, k1, k2, k3, k4, -⟩ := id hj
    refine .next (join_to_head (hG hG') hst hs.1 k1 k2 k3 k4) fun f hf r4 r5 ↦ ?_
    rcases hf with hf | ⟨b1, b2, b3⟩ | ⟨b1, b2⟩
    · exact .pure fun _ hL ↦ ⟨0, j, (List.sublist_append_left _ _).trans hL, .inr ⟨c', hc', hj, f, hL, .inl (hT f hf (r4.trans r5))⟩⟩
    · exact (hret c' f _ hG' b3).mono fun _ hL h ↦ ⟨0, j, (List.sublist_append_left _ _).trans hL, .inr ⟨c', hc', hj, f, hL, .inr (.inl ⟨b1, b2, b3, h⟩)⟩⟩
    refine .next b2 fun h hh r6 r7 ↦ ?_
    rcases hh with hh | ⟨w, d1, d2, d3⟩
    · exact .pure fun _ hL ↦ ⟨0, j, ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _)).trans hL,
        .inr ⟨c', hc', hj, f, (List.sublist_append_left _ _).trans hL, .inr (.inr ⟨b1, h, hL, .inl (hT h hh (r6.trans r7))⟩)⟩⟩
    have hlt := pass_steps d1 d2
    exact (passes_onPath hG hF hcold h1 h2 hT hret c' w h _ hG' (bounds_keep d1 d2 hs) d3).mono fun _ hL ⟨k, hk⟩ ↦
      ⟨k, j, ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _)).trans hL,
        .inr ⟨c', hc', hj, f, (List.sublist_append_left _ _).trans hL, .inr (.inr ⟨b1, h, hL, .inr ⟨w, d1, d2, d3, hk⟩⟩)⟩⟩
  exact (walk.and rest).mono fun _ _ ⟨h0, k, h⟩ ↦ ⟨k, h h0⟩
termination_by maxSteps - s.2.1.steps
decreasing_by all_goals omega

/-- **`segments::run` from its entry through all its passes to its return** with `SegRunPostShared`. The premises are those of `segRun_finish` but its last, which this does not need, and `hT`: the
stops in the run from `b`. -/
theorem segRun_way {S0 : Nat} {σs : RtState} {ms : MachineData} {H : BitVec 64 → Prop} {w : DataMem} (hT : ∀ q, Stop q → Runs Host.exe b q → Stop' q) (h1 : ∀ st, Prep.JoinStop st → Stop st)
    (h2 : SetupStops Stop e.rt (e.σ0.tls 0) off)
    (L : CallLib e (e.σ0.tls 0) cell off Sd) (F : LaunchLib e off S) (hp : Placed SegmentsRun.code e.k) (hc : Contracts e.rt S0 (e.σ0.tls 0) cell off) (hS : S0 ≤ e.S)
    (hE : OnceEntry (fun s ↦ LoopBy s ∧ ShortBy s) cell off σs ms H e) (hTb : ∀ q, TableMem e.tb0 q → HeldMem e.σ0 H q) (hk : TablesKept w e.σ0 e.m0.dmem H) :
    SegWay b Stop Stop' off e (fun r ↦ r.pc = retOf e.m0 ∧ rspOf r.data = rspOf e.m0 + 8#64 ∧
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
  have ret : ∀ c q C, G c → AtRet c q → Can b C q (fun L ↦ End L (C ++ [q])) := fun c q C hc hq ↦ hend C q
    (segRun_shared (.done _ (.inl ⟨c, hc, hq⟩)) (fun c (h : G c) ↦ ⟨h.1, h.2.1.join.lib.pre, h.2.1.join.lib.placed, h.2.1.join.lib.layout, h.2.1.finish.reads⟩) hE.layout hE.pre.rt.2.2.1
      (fun b hb ↦ (hE.pre.live b hb).1) hE.writes hTb hk)
  refine .next (segRun_head hp hE.pre hE.layout hc hS L.finish.tls.symm hE.pool) fun h ⟨σ, hh, _⟩ _ _ ↦ ?_
  have hf : Face44 e e.x0 h := ⟨[], e.bl0, σ, e.tb0, hh⟩
  exact (passes_onPath (End := End) (fun h ↦ h.2.1) (fun h ↦ h.2.2) cold h1 (fun h ↦ by rw [hrt h]; exact h2) hT ret e e.x0 h _ hG0 hE.loop hf).mono fun _ hL hk ↦ ⟨h, hL, hf, hk⟩

end

end ProverX64V3Clmul.Execute.SegRun.Top

#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.no_launch
#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.passes_onPath
#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.segRun_way
