module

public import ProverX64V3Clmul.Execute.SegRun.Top.SegJoinEntry
public import ProverX64V3Clmul.Execute.SegRun.Top.SegPasses
public import ProverX64V3Clmul.Execute.SegRun.Top.SegRunAtOnce
public import ProverX64V3Clmul.Execute.SegRun.Top.RunFits
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.MergePlaced
public import ProverX64V3Clmul.Runtime.OnRun
public import ProverX64V3Clmul.Runtime.Trace
import ProverX64V3Clmul.Execute.SegRun.Top.NarrowStops
import ProverX64V3Clmul.Execute.SegRun.Top.JoinEvents
import ProverX64V3Clmul.Execute.SegRun.Top.LimitStops
import ProverX64V3Clmul.Execute.SegRun.Top.Prep.ClaimNarrow
import ProverX64V3Clmul.Execute.SegRun.Top.Prep.JoinStopLeast
import ProverAsm.Heavy

/-!
# Each pass of `segments::run` in one given execution: its walks to their returns, its launch to the join (x86-64)

`r` is one execution, at `i` at the entry of a call `e` of `segments::run` whose run fits (`RunFits`). **`segRun_each`**: for each pass of the model's run, the first or a later one, `r` comes to the pass's head at the model's state, or to a stop. From this head on (`PassOnTrace`):

- each call of `walk::<Mem>` of the pass, in order, each with its precondition. Where the model's walk ends without an error, `r` comes from the call to its return with its postcondition, or an allocation fails (`WalkOnTrace`);
- after them the launch, and from there the join of the workers, where output `i` holds the model's segment `i` if the model's segments succeed (`LaunchJoin`: `WarmJoin` or `ColdJoinEntry`).

In the place of each call after the first, and of the launch, the pass may be over with no dispatch (`A2.Leaves`: then the model's pass has none), or an allocation fails.

**`PassOnTrace.launch`**: where the model's pass has a dispatch, `r` comes to this launch, or an allocation fails.

**The stops.** A failed allocation may be later than the states that a part names, and one of them satisfies the clause for each pass.
`c`: the call that runs then. It is `e`, or `e` from the end of a setup of the pool on (`Later`).
**Not said.** That a named state is the first one at its address; that a walk's return comes before the next named call; that the walk has no other call; that a pass comes after the pass before it.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Contract.Prove
open ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Model.Execute (WalkState interpMark)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Prediction Arg SizesBy Walk body body_det execDriver execInterp segMachine)
open ProverX64V3Clmul.DispKit
open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverX64V3Clmul.Execute.SegRun.Top.Serial
open ProverX64V3Clmul.Execute.WalkMem (WalkMemPost WalkMemPre)

@[expose] public section

/-- **At its place `v` the execution `r` calls `walk::<Mem>` from `x` to `stop`**, in the call `c`, with its precondition; `i`: the directive after the call. Where the model's walk ends without an error, `r` comes from there to the call's return with its postcondition, or to a failed allocation. -/
def WalkOnTrace [Host] (r : Nat → MachineState) (c : Ctx) (i : Nat) (x : WalkState GPow) (stop : ProverAsm.Model.Execute.Stop) (v : Nat) : Prop :=
  (r v).pc = Kraken.label! ExecuteMem.entryLabel ∧ retOf (r v).data = Host.addrOf (c.k + i) ∧ ∃ σ es bl tb, WalkMemPre c.K c.rt c.S σ c.plan c.prog x es stop bl tb (r v).data ∧
    ∀ a, ProverAsm.Model.Execute.walk c.plan stop x.2.2 x.1 x.2.1 = .ok a → ∃ j, v ≤ j ∧ (AllocAbort (r j) ∨
      (r j).pc = retOf (r v).data ∧ rspOf (r j).data = rspOf (r v).data + 8#64 ∧ WalkMemPost c.K c.rt c.S σ c.plan c.prog x es stop bl (r v).data (r j).data)

/-- **`A2.LaterWalks` in `r`**: after the call for iteration `k` at the place `w`, from the model's state `x`, `m` more calls, and then `Fin`; in the place of each of them `Out`. -/
def LaterOnTrace [Host] (r : Nat → MachineState) (c : Ctx) (pc mk : Nat) (Out Fin : MachineState → Prop) : Nat → Nat → WalkState GPow → Nat → Prop
  | 0 => fun _ _ w ↦ ∃ q, w ≤ q ∧ (Out (r q) ∨ Fin (r q))
  | m + 1 => fun k x w ↦ ∃ q, w ≤ q ∧ (Out (r q) ∨ ∃ x', Walk (execInterp c.plan) (.at pc mk k) x (.ok (true, x')) ∧ WalkOnTrace r c (A2.walkRet (k + 1)) x' (.at pc mk (k + 1)) q ∧
      LaterOnTrace r c pc mk Out Fin m (k + 1) x' q)

/-- **The launch of the pass from `s`, and from it the join in the call's own terms**, with a pool (`WarmJoin`) or with none (`ColdJoinEntry`). `Setup`: the stops of the pool's setup. -/
def LaunchJoin [Host] (Setup : MachineState → Prop) (off : Nat) (c : Ctx) (s : WalkState GPow) (st : MachineState) : Prop :=
  ∃ (t yp : WalkState GPow) (p : Prediction Arg) (n Sc : Nat), c.rt.budget + 6128 ≤ Sc ∧
    (WarmJoin AllocAbort off Sc c s t yp p n st ∨ ColdJoinEntry AllocAbort Setup off c s t yp p n st)

/-- The pass from `s` is over with no dispatch, or an allocation failed. -/
def PassLeft [Host] (c : Ctx) (s : WalkState GPow) (st : MachineState) : Prop := A2.Leaves c s st ∨ AllocAbort st

/-- **At its place `j` the execution `r` is at the loop's head for the pass from `s`**, and from there it makes the pass's walks and its launch, in order. -/
structure PassOnTrace [Host] (Setup : MachineState → Prop) (off : Nat) (r : Nat → MachineState) (c : Ctx) (s : WalkState GPow) (j : Nat) : Prop where
  bounds : LoopBy s
  head : Face44 c s (r j)
  walks : ∃ v, j ≤ v ∧ WalkOnTrace r c 56 s .first v ∧ ∃ q, v ≤ q ∧ (PassLeft c s (r q) ∨ ∃ y mk, Walk (execInterp c.plan) .first s (.ok (true, y)) ∧ interpMark c.plan y.2.1.pc = some mk ∧
    WalkOnTrace r c 98 y (.at y.2.1.pc mk 1) q ∧ LaterOnTrace r c y.2.1.pc mk (PassLeft c s) (LaunchJoin Setup off c s) 4 1 y q)

end

public section

variable [Host] {r : Nat → MachineState} {Stop Setup : MachineState → Prop} {c e : Ctx} {s x : WalkState GPow} {off S Sd i : Nat} {tls cell : BitVec 64} {st : MachineState}

/-- Another reading of what comes after the walks, at the places of `r`. -/
theorem LaterOnTrace.map {Out Fin Fin' : MachineState → Prop} (hF : ∀ q, Fin (r q) → Fin' (r q)) {pc mk m k w : Nat} (h : LaterOnTrace r c pc mk Out Fin m k x w) : LaterOnTrace r c pc mk Out Fin' m k x w := by
  induction m generalizing k x w with
  | zero => exact h.imp fun q ⟨h1, h⟩ ↦ ⟨h1, h.imp_right (hF q)⟩
  | succ m ih => exact h.imp fun q ⟨h1, h⟩ ↦ ⟨h1, h.imp_right fun ⟨x', a1, a2, h⟩ ↦ ⟨x', a1, a2, ih h⟩⟩

/-- Other stops of the setup, at the launches in `r`. -/
theorem PassOnTrace.map {Setup' : MachineState → Prop} {j : Nat} (hF : ∀ q, LaunchJoin Setup off c s (r q) → LaunchJoin Setup' off c s (r q)) (h : PassOnTrace Setup off r c s j) : PassOnTrace Setup' off r c s j :=
  ⟨h.bounds, h.head, h.walks.imp fun _ ⟨a, b, h⟩ ↦ ⟨a, b, h.imp fun _ ⟨a, h⟩ ↦ ⟨a, h.imp_right fun ⟨y, m, a1, a2, a3, h⟩ ↦ ⟨y, m, a1, a2, a3, h.map hF⟩⟩⟩⟩

/-- A call of the walk comes to its return. -/
theorem Serial.AtWalk.onTrace (hr : Trace r) (hbase : (r 0).data.fsBase = Host.tp) (W : WalkFails c) {i v : Nat} {stop : ProverAsm.Model.Execute.Stop} (hin : WalkMem.WalkIn stop x) (h : AtWalk c i x stop (r v)) : WalkOnTrace r c i x stop v := by
  obtain ⟨h1, h2, σ, es, bl, tb, hm⟩ := h
  refine ⟨h1, h2, σ, es, bl, tb, hm, fun a ha ↦ ?_⟩
  obtain ⟨j, hj, h | h⟩ := (W x stop hin σ es bl tb _ hm).along_trace hr hbase (i := v) (by rw [← h1])
  · exact ⟨j, hj, .inr h⟩
  · exact ⟨j, hj, .inl (h.abort fun ⟨_, he⟩ ↦ nomatch ha.symm.trans he)⟩

/-- The bounds at a call to a mark. -/
theorem Serial.AtWalk.walkIn {i pc pc' mk k : Nat} {y : WalkState GPow} (h : AtWalk c i y (.at pc' mk k) st) (hm : interpMark c.plan pc = some mk) (hz : SizesBy y) : WalkMem.WalkIn (.at pc' mk k) y := by
  obtain ⟨-, -, _, _, _, _, h⟩ := h
  exact .at_mark h.planWF h.streamsLen hm hz

/-- The later calls of the walk. -/
theorem Serial.A2.LaterWalks.onTrace (hr : Trace r) (hbase : (r 0).data.fsBase = Host.tp) (W : WalkFails c) {Out Out' Fin : MachineState → Prop} (hO : ∀ q, Out q → Out' q) {pc mk m k w : Nat} (hm : interpMark c.plan pc = some mk) (hz : SizesBy x) (h : A2.LaterWalks c pc mk Out Fin m k x (r w)) :
    LaterOnTrace r c pc mk Out' Fin m k x w := by
  induction m generalizing k x w with
  | zero =>
    obtain ⟨q, hq, h⟩ := Eventually.along_trace h hr hbase rfl
    exact ⟨q, hq, h.imp_left (hO _)⟩
  | succ m ih =>
    obtain ⟨q, hq, h | ⟨x', h1, h2, h3⟩⟩ := Eventually.along_trace h hr hbase rfl
    · exact ⟨q, hq, .inl (hO _ h)⟩
    · have hz' := hz.reaches h1.reaches
      exact ⟨q, hq, .inr ⟨x', h1, h2.onTrace hr hbase W (h2.walkIn hm hz'), ih hz' h3⟩⟩

/-- **From the loop's head through the walks and the launch of one pass.** `hs`: only a failed allocation stops its serial part. `hcl`, `hcl'`: the claims' stops. `hset`: the setup's contract with its stops in `Setup`. -/
theorem pass_onTrace (hr : Trace r) (hbase : (r 0).data.fsBase = Host.tp) (L : CallLib c tls cell off Sd) (F : LaunchLib c off S) (hs : ∀ st, PassStop c s st → AllocAbort st) (hcl : Prep.ClaimRuns AllocAbort c S)
    (hcl' : ∀ (P : PoolPlace) (σ1 : RtState) (l : Nat → BitVec 64 × Nat) (lv : List ProverAsm.Statement.TranscriptTier.Region) (tb : Option ProverX64V3Clmul.Hints.GPowHdr) (d1 : DataMem), LaunchLib (coldCtx c P σ1 l lv tb d1) off S → Prep.ClaimRuns AllocAbort (coldCtx c P σ1 l lv tb d1) S)
    (hcb : ∀ (σ1 : RtState) (pn : List ProverAsm.Statement.TranscriptTier.Region), Prep.ClaimRuns AllocAbort (c.rebase σ1 pn) S)
    (hset : c.E.writes c.m0 (addrOf poolLabel) → ∀ Si, c.rt.budget ≤ Si → PoolInitSpec c.rt Si (c.σ0.tls 0) off → PoolInitIn Setup c.rt Si (c.σ0.tls 0) off)
    (hb : LoopBy s) (hsh : ShortBy s) {j : Nat} (h : Face44 c s (r j)) : PassOnTrace Setup off r c s j := by
  refine ⟨hb, h, ?_⟩
  have out : ∀ q, PassOver c s q → PassLeft c s q := fun q h ↦ h.imp_right fun h ↦ h.elim (hs q) id
  obtain ⟨v, hv, a, hq⟩ := (pass_walks L.join L.walk hb.sizes (ShortBy.short hsh) h).along_trace hr hbase rfl
  refine ⟨v, hv, a.onTrace hr hbase L.walk (.first hb.sizes), ?_⟩
  obtain ⟨q, hq, h | ⟨y, mk, h1, h2, h3, h4⟩⟩ := hq.along_trace hr hbase rfl
  · exact ⟨q, hq, .inl (out _ h)⟩
  have hz := hb.sizes.reaches h1.reaches
  refine ⟨q, hq, .inr ⟨y, mk, h1, h2, h3.onTrace hr hbase L.walk (h3.walkIn h2 hz), ?_⟩⟩
  refine Serial.A2.LaterWalks.onTrace hr hbase L.walk out h2 hz (h4.fin fun st ⟨t, yp, p, n, es, bl, own, σ, tb, hR, hP⟩ ↦ ?_)
  refine (Prep.ready_toLaunch L.join.lib.placed L.join.lib.layout F.own L.merge.alloc L.merge.memcpy F.gpow hR hP).mono fun st1 h ↦ ?_
  rcases h with h | ⟨bl, own, σ, it, bp, ob, hm, pg, hLa, hP1, hr1, hF, hK, hbx, h112⟩
  · exact .inl (.inr (.inr h))
  have hN : AtLaunch c s t yp p n st1 := ⟨es, bl, own, σ, tb, _, _, _, _, it, bp, ob, hm, pg, hLa, hP1, hr1, hF, hK, hbx, h112⟩
  exact .inr ⟨t, yp, p, n, S, F.claimRoom, (joins_of_launch_at Prep.allocAbort_ok hcl (fun K ↦ hcl' _ _ _ _ _ _ (F.cold K)) L F hb hset hN).imp_right fun h ↦ h.entry Prep.allocAbort_ok hcb L F hb hset⟩

/-- **From `segments::run`'s entry, each pass of the model's run in the execution `r`**, or a stop, which may also be later than the pass's head. `U`: the pool was not set up; only then a setup's stops are asked for. -/
theorem segRun_each [WalkMem.SitesLaw] {U : Prop} {S0 k : Nat} (hr : Trace r) (hbase : (r 0).data.fsBase = Host.tp) (hi : r i = ⟨e.m0, Host.addrOf e.k⟩) (hp : Merge.MergePlaced) (hR : LibSpecs e.rt e.rt.budget) (hf : RunFits e.plan e.x0) (hk : FewKit e.K)
    (L : CallLib e (e.σ0.tls 0) cell off Sd) (F : LaunchLib e off S) (hpre : Leave.StartPre e) (hc : Contracts e.rt S0 (e.σ0.tls 0) cell off) (hS : S0 ≤ e.S) (hpool : PoolRest e e.σ0 e.tb0 e.bl0 e.m0.dmem) (hx : LoopBy e.x0) (hx' : ShortBy e.x0)
    (hU : e.E.writes e.m0 (addrOf poolLabel) → U) (h1 : ∀ st, AllocAbort st → Stop st) (h2 : U → PoolEnds Stop e.rt (e.σ0.tls 0) off)
    (hset : U → ∀ Si, e.rt.budget ≤ Si → PoolInitSpec e.rt Si (e.σ0.tls 0) off → PoolInitIn Setup e.rt Si (e.σ0.tls 0) off) (hn : PassHead e.plan e.threads e.x0 k s) :
    ∃ j, i ≤ j ∧ (Stop (r j) ∨ ∃ c, Later e c ∧ Layout c ∧ PassOnTrace Setup off r c s j) := by
  have so := Leave.Sofar.entry hpre
  let G (c : Ctx) : Prop := Calls e (e.σ0.tls 0) cell off Sd S c ∧ (c.E.writes c.m0 (addrOf poolLabel) → U)
  have cold : ∀ {c I P σ σ1 line lv tb d d1}, G c → ColdStart I c P σ σ1 off line lv tb d d1 → G (coldCtx c P σ1 (coldLines line) lv tb d1) := fun h K ↦
    ⟨⟨K.later h.1.1 so.apart fun _ hb ↦ so.live_of_lv hb, h.1.2.1.cold K, h.1.2.2.cold K⟩, fun _ ↦ h.2 (K.writes _ (.inl (.inl (.inl (inRange_self (by decide))))))⟩
  have stops : ∀ {c}, G c → Prep.ClaimRuns AllocAbort c S ∧ RunStops Stop c := fun h ↦
    KitStops.narrow (off := off) (Sc := S) hp hR hf h1 _ _ _ _ (h.1.1.kit ▸ hk) h.1.1.rt h.1.1.plan h.1.1.start h.1.2.1 h.1.2.2
  have hL : ∀ {c}, G c → CallLib c (e.σ0.tls 0) cell off Sd := fun h ↦ h.1.2.1
  have hF : ∀ {c}, G c → LaunchLib c off S := fun h ↦ h.1.2.2
  have hset2 : ∀ {c}, G c → c.E.writes c.m0 (addrOf poolLabel) → PoolEnds Stop c.rt (e.σ0.tls 0) off := fun h hw ↦ by rw [h.1.1.rt]; exact h2 (h.2 hw)
  have J : Joins G (fun s ↦ LoopBy s ∧ ShortBy s) Stop := joins_of_at Prep.allocAbort_ok (fun _ h ↦ h) (fun h ↦ (stops h).1) hL hF (fun _ (h : LoopBy _ ∧ ShortBy _) ↦ h.1) cold h1 hset2
  have R : Turns G (fun s ↦ LoopBy s ∧ ShortBy s) Stop := turns_of_joins_at hL J (fun _ h ↦ h) fun h ↦ (stops h).2
  have hG : ∀ {c}, G c → PassLib c := fun h ↦ .of_join h.1.2.1.join h.1.2.1.merge.memcpy h.1.2.1.drop
  -- the head at the model's state
  have head : Eventually (step1 Host.exe) (fun st ↦ Stop st ∨ ∃ c, G c ∧ (LoopBy s ∧ ShortBy s) ∧ Face44 c s st) ⟨e.m0, Host.addrOf e.k⟩ := by
    induction hn with
    | first =>
      exact (segRun_head L.join.lib.placed hpre L.join.lib.layout hc hS L.finish.tls.symm hpool).mono fun st ⟨σ, h, _⟩ ↦
        .inr ⟨e, ⟨⟨.refl hpre.table.1, L, F⟩, hU⟩, ⟨hx, hx'⟩, [], e.bl0, σ, e.tb0, h⟩
    | next before walk pass ih =>
      refine ih.bind fun st1 h ↦ ?_
      rcases h with h | ⟨c, hc, hs, h⟩
      · exact .done _ (.inl h)
      refine (pass_model hG R (fun _ ↦ bounds_keep) hc hs h).mono fun st2 h ↦ ?_
      rcases h with h | ⟨c', hc', -, hl⟩ | ⟨c', y', w', hc', hw', hb', hs', h⟩
      · exact .inl h
      · rw [LastPass, hc'.1.1.plan, hc'.1.1.num] at hl
        exact absurd pass (hl _ _ walk)
      · rw [hc'.1.1.plan] at hw' hb'
        rw [hc'.1.1.num] at hb'
        cases Walk.det walk hw'
        cases body_det pass hb'
        exact .inr ⟨c', hc', hs', h⟩
  obtain ⟨j, hj, h | ⟨c, hc, hs, h⟩⟩ := head.along_trace hr hbase hi
  · exact ⟨j, hj, .inl h⟩
  obtain ⟨⟨hla, L1, F1⟩, hw⟩ := hc
  have hf1 : RunFits c.plan c.x0 := by rw [hla.plan, hla.start]; exact hf
  have hk1 : FewKit c.K := hla.kit ▸ hk
  have hN := KitStops.narrow (Stp := AllocAbort) (off := off) (Sc := S) hp (by rw [hla.rt]; exact hR : LibSpecs c.rt c.rt.budget) hf1 fun _ h ↦ h
  have hcont : Cont c s := h.elim fun _ ⟨_, _, _, h⟩ ↦ h.cont
  obtain ⟨_, hps⟩ := F1.closure
  refine ⟨j, hj, .inr ⟨c, hla, L1.join.lib.layout, pass_onTrace hr hbase L1 F1 (fun _ h ↦ (hN c _ _ _ hk1 rfl rfl rfl L1 F1).2.serial hcont h) (hN c _ _ _ hk1 rfl rfl rfl L1 F1).1
    (fun P σ1 l lv tb d1 F' ↦ Prep.claimRuns_narrow (c := coldCtx c P σ1 l lv tb d1) hps F'.code F1.claimRoom F1.table (WalkMem.BareKit.short hk1.1) hk1.2 hf1.room) (fun σ1 pn ↦ Prep.claimRuns_narrow (c := c.rebase σ1 pn) hps F1.code F1.claimRoom F1.table (WalkMem.BareKit.short hk1.1) hk1.2 hf1.room) ?_ hs.1 hs.2 h⟩⟩
  intro h' Si hSi hsp
  rw [hla.rt] at hSi
  rw [hla.rt, hla.main] at hsp ⊢
  exact hset (hw h') Si hSi hsp

/-- The end of the later calls. -/
theorem LaterOnTrace.exit {Out Fin : MachineState → Prop} {pc mk m k w : Nat} (h : LaterOnTrace r c pc mk Out Fin m k x w) : ∃ q, w ≤ q ∧ (Out (r q) ∨ Fin (r q)) := by
  induction m generalizing k x w with
  | zero => exact h
  | succ m ih =>
    obtain ⟨q, hq, h | ⟨_, -, -, h⟩⟩ := h
    · exact ⟨q, hq, .inl h⟩
    · obtain ⟨q', hq', h⟩ := ih h
      exact ⟨q', hq.trans hq', h⟩

/-- **Each dispatch of the model's run**: where the model's pass from `s` has the dispatch of `p` with `n` entries from `v`, `r` comes from the pass's head to this launch, with its join after it, or an allocation fails. This failure may be later than the launch. -/
theorem PassOnTrace.launch {j n : Nat} {t v : WalkState GPow} {p : Prediction Arg} (h : PassOnTrace Setup off r c s j) (hw : Walk (execInterp c.plan) .first s (.ok (true, t)))
    (hp : ProverAsm.Model.Segments.prep (execDriver (T := GPow) c.plan) c.threads t (.ready p n v)) :
    ∃ q, j ≤ q ∧ (AllocAbort (r q) ∨ ∃ Sc, c.rt.budget + 6128 ≤ Sc ∧ (WarmJoin AllocAbort off Sc c s t ((execDriver c.plan).prepare v (ProverAsm.Model.Segments.reach p n)) p n (r q) ∨
      ColdJoinEntry AllocAbort Setup off c s t ((execDriver c.plan).prepare v (ProverAsm.Model.Segments.reach p n)) p n (r q))) := by
  have left : ∀ {st}, PassLeft c s st → AllocAbort st := fun h ↦ h.elim (fun h ↦ absurd hp (h.2 _ _ _ _ hw)) id
  obtain ⟨a, ha, -, q, hq, h | ⟨y, mk, -, -, -, h⟩⟩ := h.walks
  · exact ⟨q, ha.trans hq, .inl (left h)⟩
  obtain ⟨q', hq', h | ⟨t', yp, p', n', Sc, h1, h⟩⟩ := h.exit
  · exact ⟨q', (ha.trans hq).trans hq', .inl (left h)⟩
  have hN : AtLaunch c s t' yp p' n' (r q') := by
    rcases h with ⟨es, bl, own, σ, tb, ob, ⟨σ0, d0, lv0, bl0, it, bp, hm, pg, h⟩, -⟩ | ⟨es, bl, own, σ, tb, ob, ⟨σ0, d0, lv0, bl0, it, bp, hm, pg, h⟩, -⟩
    · exact ⟨es, bl, own, σ, tb, σ0, d0, lv0, bl0, it, bp, ob, hm, pg, h⟩
    · exact ⟨es, bl, own, σ, tb, σ0, d0, lv0, bl0, it, bp, ob, hm, pg, h⟩
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hN.model hw hp
  exact ⟨q', (ha.trans hq).trans hq', .inr ⟨Sc, h1, h⟩⟩

end

end ProverX64V3Clmul.Execute.SegRun.Top

#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.pass_onTrace
#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.segRun_each
#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.PassOnTrace.launch
