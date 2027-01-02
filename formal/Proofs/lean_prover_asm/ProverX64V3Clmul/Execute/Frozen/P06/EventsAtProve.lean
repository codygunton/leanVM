module

public import ProverX64V3Clmul.Execute.Frozen.P06.EachPassLib
public import ProverX64V3Clmul.Execute.Frozen.P06.EventsFixed
public import ProverX64V3Clmul.Execute.Frozen.P06.PassSerial
public import ProverX64V3Clmul.Execute.Frozen.P06.Pinned
public import ProverX64V3Clmul.Execute.ExecOnce.OnceStages
import ProverX64V3Clmul.Execute.ExecOnce.ExecPlacedOf
import ProverX64V3Clmul.Execute.ExecOnce.OnceClosed
import ProverX64V3Clmul.Execute.ExecOnce.OnceTotal
import ProverX64V3Clmul.Execute.ExecOnce.TightShare
import ProverX64V3Clmul.Execute.SegRun.Top.NarrowStops
import ProverX64V3Clmul.Execute.SegRun.Top.PoolShare
import ProverX64V3Clmul.Execute.SegRun.Top.Prep.JoinStopLeast
import ProverAsm.Contract.Prove.SegSerial
import ProverX64V3Clmul.Runtime.BodyOff
import ProverAsm.Heavy

/-!
# `P06EventsFixed` at the prover's own calls (x86-64)

`r` is one execution of the prover from its C entry `b`. At its place `n` it is at the call of `execute_once` with segments (`OwnOnce`).

**`events_at_own`**: from there on each clause of `P06EventsFixed` applies.

- `outer`: the premises of the text itself, for the ingested functions of the pinned prover (`pinnedFns`);
- `entry`: `r` comes to the call `e` of `segments::run`, where the second clause has its premises for the pass from the entry;
- `passes`: for **each pass** of the model's run, the first or a later one, `r` comes to the loop's head with the premises of the second clause (`HeadMeets`). From there each call of `walk::<Mem>` has those of the first clause (`WalkMeets`: the precondition, the bounds
  `WalkIn`, and that the model's walk gives no error), and the launch those of the third (`JoinMeets`), with a pool or with none.

In the place of each: a failed allocation, or, with no pool at Prove's entry, a stop inside a setup, at an end with a name (`NamedStop`).

**`WalkMeets.goes`, `HeadMeets.goes`, `JoinMeets.goes`**: with these premises the clause gives its conclusion at this state. So no premise is left out.

**Two premises stay conditions on the model**, as in the frozen text: that the pass has a dispatch (`Walk` and `prep`), and that the segments of the dispatch all run (`RunSegs`). They say of which pass the clause speaks.

**The premises of the theorem**: those of the theorems on the prover's run. `hf` (`eventsFit`) and `hge` (`DBG_PROF` is not set) are approved limits. The other ones are the placed code, the linked file, the library's contracts, the stacks, a valid input, a statement whose
executor halts; and, only for a process with no pool, `SetupConditions` at Prove's entry.
-/

namespace Frozen.P06

open NativeRustcX64 ProverAsm.Runtime
open LeanVM LeanVM.Semantics LeanVM.Prover
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced)
open ProverAsm.Model.End (HeapBlock)
open ProverAsm.Model.Execute (WalkState interpMark)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Prediction Arg SegOut RunSegs segMachine execDriver execInterp reach prep Walk Reaches eventsFit)
open ProverAsm.Statement (Input ValidInput)
open ProverAsm.Statement.TranscriptTier (Region)
open ProverAsm.Model.Trace (Emit)
open ProverX64V3Clmul
open ProverAsm.Runtime.Spawn (StartRefused)
open ProverX64V3Clmul.DispKit (NamedSetupStop PoolSetupEnd SetupConditions SetupSystem OrOff Runs SetupsEnd Trace setupStops_ends LibraryAnswers RuntimeCode runtimeCode_iff FirstAt InBody cutHost PoolCodeAt siteOk off_site offOk_mk instr_noLib label_noLib)
open ProverX64V3Clmul.Execute
open ProverX64V3Clmul.Execute.ExecOnce
open ProverX64V3Clmul.Execute.SegRun.Top
open ProverX64V3Clmul.Execute.SegRun.Top.Prep (JoinStop allocAbort_ok)
open ProverX64V3Clmul.Execute.SegRun.Top.Serial (LoopBy CallLib LaunchLib ShortBy Face44)
open ProverX64V3Clmul.Hints (GPowHdr)
open ProverX64V3Clmul.Runtime (AllocAbort)

@[expose] public section

/-- **A stop of the execution from Prove's entry `b`**: a failed allocation; or, only for a process with no pool, a stop inside a setup of the pool, at an end with a name. -/
abbrev NamedStop [Host] (b : ProverX64V3Clmul.Shim.Ctx) (tb : BitVec 64) (off kl : Nat) (st : MachineState) : Prop :=
  ColdOrAbort (TopologyInitEnd TopoEnd) (PoolSetupEnd kl StartRefused ⟨b.m0, Host.addrOf b.k⟩) b tb off st

/-! ## The premises of each clause at a state -/

/-- **The premises of the first clause at the state `st`**, for the call `c` of `segments::run` and the walk from `x` to `stop`. `L`: the library's stack. -/
structure WalkMeets [H : Host] (rt : Runtime) (L : Nat) (c : SegRun.Top.Ctx) (x : WalkState GPow) (stop : ProverAsm.Model.Execute.Stop) (st : MachineState) : Prop where
  rt : c.rt = rt
  room : L + 3344 ≤ c.S
  place : ∃ k, Placed ExecuteMem.code k ∧ st.pc = Host.addrOf k
  /-- The model's walk gives no error. -/
  model : ∃ b m r ks, ProverAsm.Model.Execute.walk c.plan stop x.2.2 x.1 x.2.1 = .ok (b, m, r, ks)
  bounds : WalkMem.WalkIn stop x
  base : st.data.fsBase = Host.tp
  /-- The return address is in none of the functions that the walk runs, and no entry of the library. -/
  back : (∀ F ∈ Isa.OnceCall.code :: WalkMem.walkMemCode, ∀ j, Placed F j → ¬ InBody j F.length (retOf st.data)) ∧ ¬ Host.library.entry (retOf st.data)
  pre : ∃ σ es bl tb, WalkMem.WalkMemPre c.K c.rt c.S σ c.plan c.prog x es stop bl tb st.data

/-- **The premises of the second clause at the state `st`**, for the pass from `s`, but those on the model's pass. -/
structure HeadMeets [H : Host] (rt : Runtime) (L : Nat) (tls : BitVec 64) (c : SegRun.Top.Ctx) (s : WalkState GPow) (st : MachineState) : Prop where
  rt : c.rt = rt
  thread : c.σ0.tls 0 = tls
  room : L + 3344 ≤ c.S
  code : Placed SegmentsRun.code c.k
  call : CallFacts c
  base : st.data.fsBase = Host.tp
  /-- The linkage table's entry of `__tls_get_addr` does not pass the launch. -/
  stub : @PltJmp (cutHost H (c.k + 2006)) "__tls_get_addr"
  bounds : LoopBy s
  start : Leave.StartPre c ∧ PoolRest c c.σ0 c.tb0 c.bl0 c.m0.dmem ∧ s = c.x0 ∧ st.data = c.m0 ∧ st.pc = Host.addrOf c.k ∨ ∃ es bl σ tb, Head c s es bl σ tb st

/-- **The premises of the third clause at the state `st`**, for the dispatch of `p` in the pass from `s`, but that the segments all run. -/
structure JoinMeets [Host] (rt : Runtime) (L Sw : Nat) (tls cell : BitVec 64) (off kl : Nat) (c : SegRun.Top.Ctx) (s t yp : WalkState GPow) (p : Prediction Arg) (n : Nat) (st : MachineState) : Prop where
  base : st.data.fsBase = Host.tp
  runtime : c.rt = rt
  thread : c.σ0.tls 0 = tls
  code : Placed SegmentsRun.code c.k
  closure : ∃ kw, Placed ExecuteRunClosure0.code kw
  call : CallFacts c
  env : ∃ W, c.E = topoEnv W
  short : ShortTexts c
  events : EventsRoom c.plan
  launch : ∃ (es : List Emit) (bl own : List Region) (σ : RtState) (tb : Option GPowHdr) (ob : BitVec 64), LaunchSeed c s t yp p n es bl own σ tb ob st ∧
    ((∃ P l, WarmLaunch c P σ l tb (bl ++ own) st.data.dmem L Sw tls cell off) ∨ (∃ I line Sd, ColdLaunch c I line Sd σ tb (bl ++ own) st.data.dmem L Sw tls off) ∧ SetupConditions rt tls off kl StartRefused st ∧ PoolCodeAt (c.k + 2131) rt tls off kl)

/-- **After the walk to the mark's iteration `k`, `m` more calls of the walk, each with the premises of the first clause**, and then `Fin`; in the place of each of them `Out`. The places are those of `r`. -/
def LaterMeets [Host] (rt : Runtime) (L : Nat) (r : Nat → MachineState) (c : SegRun.Top.Ctx) (pc mk : Nat) (Out Fin : MachineState → Prop) : Nat → Nat → Nat → Prop
  | 0 => fun _ w ↦ ∃ q, w ≤ q ∧ (Out (r q) ∨ Fin (r q))
  | m + 1 => fun k w ↦ ∃ q, w ≤ q ∧ (Out (r q) ∨ ∃ x', WalkMeets rt L c x' (.at pc mk (k + 1)) (r q) ∧ LaterMeets rt L r c pc mk Out Fin m (k + 1) q)

/-- **The pass from `s` at the place `j` of `r`**: the loop's head, each call of the walk, and the launch, each with the premises of its clause. In the place of each after the first walk the pass may be over with no dispatch, or an allocation fails (`PassLeft`). -/
structure PassMeets [Host] (rt : Runtime) (L Sw : Nat) (tls cell : BitVec 64) (off kl : Nat) (r : Nat → MachineState) (c : SegRun.Top.Ctx) (s : WalkState GPow) (j : Nat) : Prop where
  head : HeadMeets rt L tls c s (r j)
  walks : ∃ v, j ≤ v ∧ WalkMeets rt L c s .first (r v) ∧ ∃ q, v ≤ q ∧ (PassLeft c s (r q) ∨ ∃ y mk, WalkMeets rt L c y (.at y.2.1.pc mk 1) (r q) ∧
    LaterMeets rt L r c y.2.1.pc mk (PassLeft c s) (fun st ↦ ∃ t yp p n, JoinMeets rt L Sw tls cell off kl c s t yp p n st) 4 1 q)

/-- **Each clause of `P06EventsFixed` applies in the execution `r` from its place `n` on.** `Stp`: the stops. -/
structure EventsAtRun [Host] (Stp : MachineState → Prop) (rt : Runtime) (L Sw : Nat) (tls cell : BitVec 64) (off kl : Nat) (r : Nat → MachineState) (n : Nat) : Prop where
  outer : LibraryAnswers rt L tls ∧ RuntimeCode rt L Sw tls cell off ∧ EventsLinked pinnedFns off ∧ WakeAnswers rt
  passes : ∃ i, n ≤ i ∧ (Stp (r i) ∨ ∃ e, HeadMeets rt L tls e e.x0 (r i) ∧ r i = ⟨e.m0, Host.addrOf e.k⟩ ∧ ∀ (k : Nat) (s : WalkState GPow), PassHead e.plan e.threads e.x0 k s →
    ∃ j, i ≤ j ∧ (Stp (r j) ∨ ∃ c, Later e c ∧ PassMeets rt L Sw tls cell off kl r c s j))

end

public section

variable [H : Host] {fns : List (Kraken.Label × List Directive)} {rt : Runtime} {L Sw off kl : Nat} {tls cell : BitVec 64} {c : SegRun.Top.Ctx} {st : MachineState} {s t v yp x : WalkState GPow} {p : Prediction Arg} {n : Nat}

/-! ## The premises are all -/

/-- **The first clause gives its conclusion at this state.** -/
theorem WalkMeets.goes {stop : ProverAsm.Model.Execute.Stop} (h : WalkMeets rt L c x stop st) (hL : LibraryAnswers rt L tls) (hP : RuntimeCode rt L Sw tls cell off) (hF : EventsLinked fns off) :
    ∃ σ es bl, FirstAt (· = retOf st.data) (fun st' ↦ AllocationAbort st' ∨ st'.pc = retOf st.data ∧ rspOf st'.data = rspOf st.data + 8#64 ∧ WalkMem.WalkMemPost c.K rt c.S σ c.plan c.prog x es stop bl st.data st'.data) st := by
  obtain ⟨rfl, h1, ⟨k, hk, hpc⟩, ⟨b, m, r, ks, hw⟩, hin, hb, ⟨hc, hl⟩, σ, es, bl, tb, hpre⟩ := h
  obtain ⟨d, pc⟩ := st
  obtain rfl : pc = Host.addrOf k := hpc
  exact ⟨σ, es, bl, (p06_eventsFixed hL hP hF).1 c.K c.S k h1 hk σ c.plan c.prog x es stop bl tb b m r ks hw hin d hb hc hl hpre⟩

/-- **The second clause gives its conclusion at this state**, where the model's pass has a dispatch. -/
theorem HeadMeets.goes (h : HeadMeets rt L tls c s st) (hL : LibraryAnswers rt L tls) (hP : RuntimeCode rt L Sw tls cell off) (hF : EventsLinked fns off)
    (hw : Walk (execDriver c.plan).toInterp .first s (.ok (true, t))) (hp : prep (execDriver c.plan) c.threads t (.ready p n v)) :
    FirstAt (· = Host.addrOf (c.k + 2006)) (fun st ↦ AllocationAbort st ∨
      ∃ es bl own σ tb ob, LaunchSeed c s t ((execDriver c.plan).prepare v (reach p n)) p n es bl own σ tb ob st ∧ PoolAt c σ tb (bl ++ own) st.data.dmem) st :=
  (p06_eventsFixed hL hP hF).2.1 c s t v p n st h.stub h.base h.rt h.thread h.room h.code h.call h.bounds h.start hw hp

/-- **The third clause gives its conclusion on each execution `r` from this state**, where the segments all run. -/
theorem JoinMeets.goes {s' : WalkState GPow} {gs : List SegOut} {r : Nat → MachineState} (h : JoinMeets rt L Sw tls cell off kl c s t yp p n st) (hL : LibraryAnswers rt L tls) (hP : RuntimeCode rt L Sw tls cell off) (hF : EventsLinked fns off) (hw : WakeAnswers rt)
    (hr : Trace r) (h0 : r 0 = st) (hrun : RunSegs (segMachine c.plan) p (Pass.bs n c.threads) 0 yp (some (s', gs))) :
    ∃ (es : List Emit) (ob : BitVec 64) (σ : RtState), JoinsFirst L Sw cell off s t yp p n es ob gs c r 0 ∨
      ∃ i, (NamedSetupStop rt tls off kl StartRefused st (r i) ∨ ∃ σ1 pn, ColdSetupAt c σ σ1 pn st (r i) ∧ JoinsFirst L Sw cell off s t yp p n es ob gs (c.rebase σ1 pn) r i) ∧ ∀ l < i, (r l).pc ≠ Host.addrOf (c.k + 2131) := by
  obtain ⟨hb, h1, h2, h3, ⟨kw, h4⟩, h5, h6, h7, h8, es, bl, own, σ, tb, ob, h9, h10⟩ := h
  have g := (p06_eventsFixed hL hP hF).2.2 c kw s t yp p n es bl own σ tb st ob s' gs r hw hr h0 hb h1 h2 h3 h4 h5 h6 h7 h8 h9 hrun
  rcases h10 with ⟨P, l, W⟩ | ⟨⟨I, line, Sd, W⟩, hC, hcode⟩
  · exact ⟨es, ob, σ, .inl (g.1 P l W)⟩
  · exact ⟨es, ob, σ, .inr (g.2 I line Sd kl W hC hcode)⟩

/-! ## The premises hold -/

omit [Host] in
/-- **`EventsLinked` for the pinned prover**, from the placed code and the image in memory. -/
theorem eventsLinked_of [Host] {Z : BitVec 64 → Prop} {σ : RtState} {m : MachineData} {tb : BitVec 64} (hl : ListPlaced) (hm : MorePlaced) (A : ExecLoaded Z σ m tb off) : EventsLinked pinnedFns off := by
  refine ⟨⟨List.append_subset.2 ⟨workerCode_sub, extraCode_sub⟩, fun f hf ↦ (List.mem_append.1 hf).elim (hl f) (hm f)⟩, A.align (by decide +kernel), A.tableAt, fun q hq ↦ ?_, A.loader.scratch⟩
  simp only [runRoData, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> exact A.align (by decide +kernel)

/-- After the directive `i` of `f` the code goes on with an instruction, or with a label before one. -/
private def goesOn (f : List Directive) (i : Nat) : Bool :=
  match f[i]? with
  | some (Kraken.Directive.instr _) => true
  | some (Kraken.Directive.label _) => match f[i + 1]? with | some (Kraken.Directive.instr _) => true | _ => false
  | _ => false

/-- The functions that the walk runs are other ones than `f`, in which its return address is. -/
private theorem back_of {f : List Directive} {k i : Nat} {m : MachineData} (hp : Placed f k) (hg : (goesOn f i && siteOk f i) = true) (ha : ((Isa.OnceCall.code :: WalkMem.walkMemCode).all fun F ↦ apart F f) = true) (hr : retOf m = Host.addrOf (k + i)) :
    (∀ F ∈ Isa.OnceCall.code :: WalkMem.walkMemCode, ∀ j, Placed F j → ¬ InBody j F.length (retOf m)) ∧ ¬ Host.library.entry (retOf m) := by
  obtain ⟨hg, hs⟩ := Bool.and_eq_true_iff.1 hg
  rw [hr]
  refine ⟨fun F hF j hj ↦ off_site (offOk_mk (List.all_eq_true.1 ha F hF) hs (Nat.le_refl _)) hj hp, ?_⟩
  unfold goesOn at hg
  split at hg
  · next _ h => exact instr_noLib hp h
  · next _ h =>
    split at hg
    · next _ h1 => exact label_noLib hp h h1
    · cases hg
  · cases hg

omit [Host] in
private theorem seg_backs : ([56, 98, 373, 1134].all fun i ↦ goesOn SegmentsRun.code i && siteOk SegmentsRun.code i) = true ∧ ((Isa.OnceCall.code :: WalkMem.walkMemCode).all fun F ↦ apart F SegmentsRun.code) = true := by
  constructor <;> heavy_decide

omit [Host] in
private theorem once_back : (goesOn ExecuteExecuteOnce.code 1250 && siteOk ExecuteExecuteOnce.code 1250) = true ∧ ((Isa.OnceCall.code :: WalkMem.walkMemCode).all fun F ↦ apart F ExecuteExecuteOnce.code) = true := by
  constructor <;> heavy_decide

omit [Host] in
private theorem walkRet_mem (k : Nat) : ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2.walkRet k ∈ [56, 98, 373, 1134] := by
  unfold ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2.walkRet
  split
  · simp
  · split <;> simp

/-- A call of the walk in the execution has the premises of the first clause. -/
private theorem walkMeets_of {r : Nat → MachineState} {i v ke : Nat} {stop : ProverAsm.Model.Execute.Stop} (h : WalkOnTrace r c i x stop v) (hi : i ∈ [56, 98, 373, 1134]) (hks : Placed SegmentsRun.code c.k) (hb : ∀ q, (r q).data.fsBase = Host.tp) (hrt : c.rt = rt) (hS : L + 3344 ≤ c.S) (hke : Placed ExecuteMem.code ke)
    (hw : ∃ b m r ks, ProverAsm.Model.Execute.walk c.plan stop x.2.2 x.1 x.2.1 = .ok (b, m, r, ks))
    (hin : ∀ {σ es bl tb}, WalkMem.WalkMemPre c.K c.rt c.S σ c.plan c.prog x es stop bl tb (r v).data → WalkMem.WalkIn stop x) : WalkMeets rt L c x stop (r v) :=
  let ⟨h1, h3, σ, es, bl, tb, h2, _⟩ := h
  ⟨hrt, hS, ⟨ke, hke, h1.trans (hke.label (j := 0) ExecuteMem.entry_at)⟩, hw, hin h2, hb v, back_of hks (List.all_eq_true.1 seg_backs.1 i hi) seg_backs.2 h3, σ, es, bl, tb, h2⟩

/-- The later calls of the walk have them. -/
private theorem laterMeets_of {r : Nat → MachineState} {pc mk ke : Nat} {Out Fin Fin' : MachineState → Prop} (hks : Placed SegmentsRun.code c.k) (hb : ∀ q, (r q).data.fsBase = Host.tp) (hrt : c.rt = rt) (hS : L + 3344 ≤ c.S) (hke : Placed ExecuteMem.code ke) (hs : LoopBy s)
    (hok : ∀ z, Reaches (execInterp c.plan) s z → ∀ stop, ∃ b m r ks, ProverAsm.Model.Execute.walk c.plan stop z.2.2 z.1 z.2.1 = .ok (b, m, r, ks)) (hm : interpMark c.plan pc = some mk) (hF : ∀ q, Fin (r q) → Fin' (r q)) :
    ∀ {m k w : Nat} {x : WalkState GPow}, Reaches (execInterp c.plan) s x → LaterOnTrace r c pc mk Out Fin m k x w → LaterMeets rt L r c pc mk Out Fin' m k w
  | 0, _, _, _, _, h => h.imp fun q ⟨h1, h⟩ ↦ ⟨h1, h.imp_right (hF q)⟩
  | _ + 1, _, _, _, hr, h => h.imp fun _ ⟨h1, h⟩ ↦ ⟨h1, h.imp_right fun ⟨x', a1, a2, h⟩ ↦
      have hr' := hr.trans a1.reaches
      ⟨x', walkMeets_of a2 (walkRet_mem _) hks hb hrt hS hke (hok x' hr' _) fun hp ↦ .at_mark hp.planWF hp.streamsLen hm (hs.sizes.reaches hr'), laterMeets_of hks hb hrt hS hke hs hok hm hF hr' h⟩⟩

/-- **A pass in the execution has the premises of each clause.** -/
private theorem passMeets_of {Setup : MachineState → Prop} {r : Nat → MachineState} {S Sd j ke : Nat} (h : PassOnTrace Setup off r c s j) (hb : ∀ q, (r q).data.fsBase = Host.tp) (hplt : @PltJmp (cutHost H (c.k + 2006)) "__tls_get_addr") (C : CallLib c tls cell off Sd) (F : LaunchLib c off S) (hrt : c.rt = rt)
    (htls : c.σ0.tls 0 = tls) (hcell : cell = tls + addrOf workerIdDtpoffLabel) (hS : rt.budget + 3344 ≤ c.S) (hSw : S + SegRun.workerFrame ≤ Sw) (hke : Placed ExecuteMem.code ke) (hk : ShortTexts c) (he : EventsRoom c.plan)
    (hU : c.E.writes c.m0 (addrOf poolLabel) → (∀ q, SetupConditions rt tls off kl StartRefused (r q)) ∧ PoolCodeAt (c.k + 2131) rt tls off kl)
    (hok : ∀ z, Reaches (execInterp c.plan) s z → ∀ stop, ∃ b m r ks, ProverAsm.Model.Execute.walk c.plan stop z.2.2 z.1 z.2.1 = .ok (b, m, r, ks)) : PassMeets rt rt.budget Sw tls cell off kl r c s j := by
  subst hrt htls hcell
  obtain ⟨hlb, hh, v, hv, hw, q, hq, hr⟩ := h
  have hC : CallFacts c := ⟨C.join.lib.pre, C.join.lib.layout, C.join.lib.kit⟩
  refine ⟨⟨rfl, rfl, hS, C.code, hC, hb j, hplt, hlb, .inr hh⟩, v, hv, walkMeets_of hw (by simp) C.code hb rfl hS hke (hok s (.refl _) _) fun _ ↦ .first hlb.sizes, q, hq, hr.imp_right fun ⟨y, mk, a1, a2, a3, a4⟩ ↦ ?_⟩
  have hr' := a1.reaches
  refine ⟨y, mk, walkMeets_of a3 (by simp) C.code hb rfl hS hke (hok y hr' _) fun hp ↦ .at_mark hp.planWF hp.streamsLen a2 (hlb.sizes.reaches hr'), laterMeets_of (Fin' := fun st ↦ ∃ t yp p n, JoinMeets c.rt c.rt.budget Sw (c.σ0.tls 0) (c.σ0.tls 0 + addrOf workerIdDtpoffLabel) off kl c s t yp p n st) C.code hb rfl hS hke hlb hok a2 (fun q ⟨t, yp, p, n, Sc, _, h⟩ ↦ ?_) hr' a4⟩
  have hN : AtLaunch c s t yp p n (r q) := by
    rcases h with ⟨es, bl, own, σ, tb, ob, ⟨σ0, d0, lv0, bl0, it, bp, hm, pg, h⟩, -⟩ | ⟨es, bl, own, σ, tb, ob, ⟨σ0, d0, lv0, bl0, it, bp, hm, pg, h⟩, -⟩
    · exact ⟨es, bl, own, σ, tb, σ0, d0, lv0, bl0, it, bp, ob, hm, pg, h⟩
    · exact ⟨es, bl, own, σ, tb, σ0, d0, lv0, bl0, it, bp, ob, hm, pg, h⟩
  obtain ⟨-, es, bl, own, σ, tb, ob, g1, g2⟩ := launch_facts C F hlb hN hSw
  exact ⟨t, yp, p, n, hb q, rfl, rfl, C.code, F.closure, hC, F.env, hk, he, es, bl, own, σ, tb, ob, g1, g2.imp_right fun ⟨I, line, h⟩ ↦ have g := hU (h.writes _ (.inl (.inl (.inl (inRange_self (by decide))))))
    ⟨⟨I, line, _, h⟩, g.1 q, g.2⟩⟩

variable {b : ProverX64V3Clmul.Shim.Ctx} {x : Input} {tb : BitVec 64} {S Sc k ks ke : Nat} {Hm : DataMem → BitVec 64 → Prop} {ex : Execution x.prog} {r : Nat → MachineState}

/-- **The conditions of the two setups hold from each later state of the run.** -/
theorem setupConditions_later {W : MachineState → Prop} {s0 s1 : MachineState} (h : SetupConditions rt tls off kl W s0) (hr : Runs Host.exe s0 s1) : SetupConditions rt tls off kl W s1 := ⟨h.system.later hr, h.parts⟩

/-- **The ends of the two setups on the execution `r`**, with their names. -/
private theorem namedEnds (hC : SetupConditions b.rt tb off kl StartRefused ⟨b.m0, Host.addrOf b.k⟩) (hu : PoolUninit b.m0.dmem) (hr : Trace r) (h0 : r 0 = ⟨b.m0, Host.addrOf b.k⟩) :
    SetupsEnd (OrOff (ColdEnd b (TopologyInitEnd TopoEnd)) r) (OrOff (ColdEnd b (PoolSetupEnd kl StartRefused ⟨b.m0, Host.addrOf b.k⟩)) r) b.rt tb off := by
  have key : ∀ {E : MachineState → Prop} {st}, ProverX64V3Clmul.DispKit.OrUnmet E ⟨b.m0, Host.addrOf b.k⟩ st → OrOff (ColdEnd b E) r st := fun {E st} h ↦ by
    by_cases hs : ∃ i, r i = st
    · obtain ⟨i, rfl⟩ := hs
      exact .inl ⟨hu, h.resolve_right fun hn ↦ hn (h0 ▸ hr.runs (Nat.zero_le i))⟩
    · exact .inr fun i hi ↦ hs ⟨i, hi⟩
  have hN := hC.ends
  exact { topo := fun h1 h2 h3 h4 σ m hm ↦ (hN.topo h1 h2 h3 h4 σ m hm).mono fun _ h ↦ h.imp_right key
          pool := fun h1 h2 h3 σ T m hm ↦ (hN.pool h1 h2 h3 σ T m hm).mono fun _ h ↦ h.imp_right key }

/-- **From a call of `execute_once` with segments in one execution of the prover, each clause of `P06EventsFixed` applies**, at the call of `segments::run` and at each of its passes. -/
theorem events_at_own
    -- An approved limit: each segment has room for its events.
    (hf : eventsFit x.adv = true)
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke) (L : BuildRunLink)
    -- The library and the stacks. `hge`: `DBG_PROF` is not set, an approved limit.
    (B : ProveLibraryDf b.rt b.S Sw (S + segRunFrame + frameSize) tb (tb + addrOf workerIdDtpoffLabel) off) (hA : LibraryAnswers b.rt b.rt.budget tb) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    -- A valid input, on which the statement's executor halts.
    (hv : ValidInput x) (hex : Exec.execute x.prog x.input x.adv = .ok ex)
    -- Only for a process with no pool: the conditions of the two setups.
    (hC : PoolUninit b.m0.dmem → SetupConditions b.rt tb off kl StartRefused ⟨b.m0, Host.addrOf b.k⟩)
    -- The linkage table's entry of `__tls_get_addr` does not pass the launch, and the setup of `POOL`, with no pool, not the join.
    (hplt : @PltJmp (cutHost H (ks + 2006)) "__tls_get_addr") (hcode : PoolUninit b.m0.dmem → PoolCodeAt (ks + 2131) b.rt tb off kl)
    {program : ProverAsm.Model.Shim.Program} {bl0 bl : List HeapBlock} {σ0 : RtState} {m0 m : MachineData}
    -- The call of `execute_once` in the execution `r` from Prove's entry.
    (A : OwnOnce b tb off (S + segRunFrame + frameSize) Hm x program bl0 σ0 m0 bl true m) (hr : Trace r) (hbase : (r 0).data.fsBase = Host.tp) (h0 : r 0 = ⟨b.m0, Host.addrOf b.k⟩) (hn : r n = ⟨m, Kraken.label! executeOnceLabel⟩) :
    EventsAtRun (NamedStop b tb off kl) b.rt b.rt.budget Sw tb (tb + addrOf workerIdDtpoffLabel) off kl r n := by
  refine ⟨⟨hA, (runtimeCode_iff hA).2 ⟨B.contracts, B.df⟩, eventsLinked_of hl hm A.loaded, hA.wake⟩, ?_⟩
  have hb : ∀ q, (r q).data.fsBase = Host.tp := fun q ↦ (hr.base q).trans hbase
  have hN := fun hu ↦ namedEnds (hC hu) hu hr h0
  obtain ⟨c1, c2, c3⟩ := execCode_of_listPlaced hl
  obtain ⟨-, -, -, ⟨_, hvar⟩, ⟨_, hget⟩⟩ := execFns_of_listPlaced hl hm
  have e1 : SegRun.workerFrame = 2096 := rfl
  have e2 : WalkMem.walkFrame = 2688 := rfl
  have e3 : segRunFrame = 5136 := rfl
  have e4 : drainFrame = 128 := rfl
  have hlib0 := contracts_up B.contracts.1 (Nat.le_refl _)
  have hlock : (envLockLabel, 12) ∈ proveImageAll.statics := by decide +kernel
  have hnw : NoWrap (addrOf envLockLabel) 12 := (A.shared.image.imageLink L.path).link.noWrap _ (List.mem_append_right _ (List.mem_map.2 ⟨_, hlock, rfl⟩))
  have henv : EnvLookupSite b.rt (S + segRunFrame) off := .of_getenv hvar hget hge hlib0.1 (by omega) hnw
  have hk : Kraken.label! executeOnceLabel = Host.addrOf k := hpl.label (j := 0) rfl
  obtain ⟨m1, y, es, hser, -⟩ := serialRun_of_execute hv A.made hex
  have hs : PublishStart (b.rt.withBudget b.rt.budget) tb off b.S x program bl0 x.rho σ0 (Hm m0.dmem) m0 := A.start
  have runs (i : Nat) : Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ (r i) := h0 ▸ hr.runs (Nat.zero_le i)
  have cold : PoolUninit m0.dmem → PoolUninit b.m0.dmem := fun hu ↦ Classical.byContradiction fun hn ↦ A.warm hn hu
  let Et' := OrOff (ColdEnd b (TopologyInitEnd TopoEnd)) r
  let Ep' := OrOff (ColdEnd b (PoolSetupEnd kl StartRefused ⟨b.m0, Host.addrOf b.k⟩)) r
  let G (st : MachineState) : Prop := AllocAbort st ∨ PoolUninit b.m0.dmem ∧ ProverX64V3Clmul.DispKit.SetupStopOf Et' Ep' b.rt tb off ⟨b.m0, Host.addrOf b.k⟩ st
  have stop_on : ∀ i, G (r i) → NamedStop b tb off kl (r i) := fun i h ↦ h.imp_right fun ⟨_, h⟩ ↦ setupStop_on h
  obtain ⟨Gw, hGw, wb, hw, seed⟩ := seed_heap (rt := b.rt) (Sl := b.rt.budget) (S := S) (Cs := AllocAbort)
    (Stp := fun st ↦ G st ∨ ¬ Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ st) hpl hks hke c1 hs A.loaded A.built A.made hv
    hser.frame B.contracts B.df henv h1 h2 h3 (fun _ h ↦ .inl (.inl h)) (fun _ h ↦ h) allocAbort_ok
    ⟨fun _ h ↦ .inl (.inl h), fun hu ↦ setupStops_ends (hN (cold hu)) (fun _ h _ ↦ .inl h) fun _ h ↦ .inr ⟨cold hu, h⟩⟩ A.pre
  rw [← hk] at seed
  obtain ⟨j, hj, h | ⟨T, r1, t', h⟩⟩ := seed.along_trace hr hbase hn
  · exact ⟨j, hj, .inl (stop_on j (h.resolve_right fun hn ↦ hn (runs j)))⟩
  obtain ⟨c, hc, hcj, hcold, hpool⟩ := call_tight (rt := b.rt) (Sl := b.rt.budget) hks c2 c3 A.loaded B.contracts B.df h1 h2 h3 hGw (hn ▸ hr.runs hj) h
  replace hc : RunCallTight b.rt tb off S ks x program m c := hc
  have C := hc.1
  obtain ⟨Sc', L1, F0⟩ := C.libs
  obtain ⟨R', hK, hnl⟩ := hc.2
  have hfit := runFits_start hv A.made hser hf
  -- the claims' stack is the one of the premises
  have F : LaunchLib c off Sc := { F0 with
    drain := by rw [C.rt, C.tls]; exact B.contracts.2.1 (Sc + SegRun.workerFrame) (by omega) h2
    claimRoom := by rw [C.rt]; exact h1
    room := by rw [C.stack]; exact h3 }
  have hCF : CallFacts c := ⟨L1.join.lib.pre, L1.join.lib.layout, L1.join.lib.kit⟩
  have hroom : b.rt.budget + 3344 ≤ c.S := by rw [C.stack]; omega
  refine ⟨j, hj, .inr ⟨c, ⟨C.rt, C.tls, hroom, L1.code, hCF, hb j, by rw [C.k]; exact hplt, C.seed ▸ loopBy_seed, .inl ⟨C.pre, hpool, rfl, by rw [hcj], by rw [hcj]⟩⟩, hcj, fun k s hp ↦ ?_⟩⟩
  have hfit' := hfit
  rw [← C.plan, ← C.seed] at hfit'
  rw [← C.tls] at L1
  obtain ⟨j', hj', h | ⟨c', a1, L2, F2, hw2, h⟩⟩ := segRun_each_lib (U := PoolUninit b.m0.dmem) (Stop := fun st ↦ G st ∨ ¬ Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ st)
    (Setup := fun st ↦ PoolStopOf Ep' b.rt tb off ⟨b.m0, Host.addrOf b.k⟩ st ∨ ¬ Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ st) hr hbase hcj c2.merge (by rw [C.rt]; exact .of_contracts B.contracts) hfit' (hK ▸ ⟨tightKit_bare R', hnl⟩) L1 F C.pre
    (by rw [C.rt, C.tls]; exact B.contracts.1) (by rw [C.stack]; omega) hpool (C.seed ▸ loopBy_seed) (C.seed ▸ ShortBy.start hv A.made) (fun hw ↦ cold (hcold hw)) (fun _ h ↦ .inl (.inl h))
    (fun hu ↦ by rw [C.rt, C.tls]; exact (setupStops_ends (hN hu) (fun _ h _ ↦ .inl h) fun _ h ↦ .inr ⟨hu, h⟩).poolEnds)
    (fun hu Si hS h ↦ by
      rw [C.rt] at hS
      rw [C.rt, C.tls] at h ⊢
      exact poolInit_tied (hN hu) B.df hS h) hp
  · exact ⟨j', hj', .inl (stop_on j' (h.resolve_right fun hn ↦ hn (runs j')))⟩
  have hK' : FewKit c'.K := a1.kit ▸ hK ▸ ⟨tightKit_bare R', hnl⟩
  rw [C.tls] at L2
  refine ⟨j', hj', .inr ⟨c', a1, passMeets_of h hb (by rw [a1.code, C.k]; exact hplt) L2 F2 (a1.rt.trans C.rt) (a1.main.trans C.tls) rfl (by rw [a1.stack]; exact hroom) h2 hke (shortTexts_of_few hK')
    (by rw [a1.plan]; exact hfit'.room) (fun h ↦ ⟨fun q ↦ setupConditions_later (hC (hw2 h)) (runs q), by rw [a1.code, C.k]; exact hcode (hw2 h)⟩) fun z hz stop ↦ ?_⟩⟩
  rw [a1.plan, C.plan] at hz ⊢
  rw [C.plan, C.seed] at hp
  exact walk_ok_pass hv A.made hser hp hz stop

/-- **From a call of `execute_once` without segments in one execution of the prover, the first clause applies** at the call's one walk, or a stop stands in its place. The premises are those of `events_at_own`, without `eventsFit`. -/
theorem serial_at_own (hl : ListPlaced) (hm : MorePlaced) (hpl : Placed ExecuteExecuteOnce.code k) (hks : Placed SegmentsRun.code ks) (hke : Placed ExecuteMem.code ke) (L : BuildRunLink)
    (B : ProveLibraryDf b.rt b.S Sw (S + segRunFrame + frameSize) tb (tb + addrOf workerIdDtpoffLabel) off) (hge : GetenvDbgProfSpec b.rt b.rt.budget)
    (h1 : b.rt.budget + 6128 ≤ Sc) (h2 : Sc + SegRun.workerFrame ≤ Sw) (h3 : Sc + SegRun.workerFrame + drainFrame + 232 ≤ S + WalkMem.walkFrame)
    (hv : ValidInput x) (hex : Exec.execute x.prog x.input x.adv = .ok ex)
    -- Only for a process with no pool: the conditions of the two setups.
    (hC : PoolUninit b.m0.dmem → SetupConditions b.rt tb off kl StartRefused ⟨b.m0, Host.addrOf b.k⟩)
    {program : ProverAsm.Model.Shim.Program} {bl0 bl : List HeapBlock} {σ0 : RtState} {m0 m : MachineData}
    (A : OwnOnce b tb off (S + segRunFrame + frameSize) Hm x program bl0 σ0 m0 bl false m) (hr : Trace r) (hbase : (r 0).data.fsBase = Host.tp) (h0 : r 0 = ⟨b.m0, Host.addrOf b.k⟩) (hn : r n = ⟨m, Kraken.label! executeOnceLabel⟩) :
    ∃ j, n ≤ j ∧ (NamedStop b tb off kl (r j) ∨ ∃ c, WalkMeets b.rt b.rt.budget c (firstState x program) .never (r j)) := by
  have hN := fun hu ↦ namedEnds (hC hu) hu hr h0
  obtain ⟨c1, -, -⟩ := execCode_of_listPlaced hl
  obtain ⟨-, -, -, ⟨_, hvar⟩, ⟨_, hget⟩⟩ := execFns_of_listPlaced hl hm
  have e1 : SegRun.workerFrame = 2096 := rfl
  have e2 : WalkMem.walkFrame = 2688 := rfl
  have e3 : segRunFrame = 5136 := rfl
  have e4 : drainFrame = 128 := rfl
  have hlib0 := contracts_up B.contracts.1 (Nat.le_refl _)
  have hlock : (envLockLabel, 12) ∈ proveImageAll.statics := by decide +kernel
  have hnw : NoWrap (addrOf envLockLabel) 12 := (A.shared.image.imageLink L.path).link.noWrap _ (List.mem_append_right _ (List.mem_map.2 ⟨_, hlock, rfl⟩))
  have henv : EnvLookupSite b.rt (S + segRunFrame) off := .of_getenv hvar hget hge hlib0.1 (by omega) hnw
  have hk : Kraken.label! executeOnceLabel = Host.addrOf k := hpl.label (j := 0) rfl
  obtain ⟨m1, y, es, hser, -⟩ := serialRun_of_execute hv A.made hex
  have hs : PublishStart (b.rt.withBudget b.rt.budget) tb off b.S x program bl0 x.rho σ0 (Hm m0.dmem) m0 := A.start
  have runs (i : Nat) : Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ (r i) := h0 ▸ hr.runs (Nat.zero_le i)
  have cold : PoolUninit m0.dmem → PoolUninit b.m0.dmem := fun hu ↦ Classical.byContradiction fun hn ↦ A.warm hn hu
  let Et' := OrOff (ColdEnd b (TopologyInitEnd TopoEnd)) r
  let Ep' := OrOff (ColdEnd b (PoolSetupEnd kl StartRefused ⟨b.m0, Host.addrOf b.k⟩)) r
  let G (st : MachineState) : Prop := AllocAbort st ∨ PoolUninit b.m0.dmem ∧ ProverX64V3Clmul.DispKit.SetupStopOf Et' Ep' b.rt tb off ⟨b.m0, Host.addrOf b.k⟩ st
  have stop_on : ∀ i, G (r i) → NamedStop b tb off kl (r i) := fun i h ↦ h.imp_right fun ⟨_, h⟩ ↦ setupStop_on h
  obtain ⟨_, -, wb, -, seed⟩ := seed_heap (rt := b.rt) (Sl := b.rt.budget) (S := S) (Cs := AllocAbort)
    (Stp := fun st ↦ G st ∨ ¬ Runs Host.exe ⟨b.m0, Host.addrOf b.k⟩ st) hpl hks hke c1 hs A.loaded A.built A.made hv
    hser.frame B.contracts B.df henv h1 h2 h3 (fun _ h ↦ .inl (.inl h)) (fun _ h ↦ h) allocAbort_ok
    ⟨fun _ h ↦ .inl (.inl h), fun hu ↦ setupStops_ends (hN (cold hu)) (fun _ h _ ↦ .inl h) fun _ h ↦ .inr ⟨cold hu, h⟩⟩ A.pre
  rw [← hk] at seed
  obtain ⟨j, hj, h | ⟨T, r1, t', h⟩⟩ := seed.along_trace hr hbase hn
  · exact ⟨j, hj, .inl (stop_on j (h.resolve_right fun hn ↦ hn (runs j)))⟩
  obtain ⟨-, -, pb, bl', -, hpc, hret, -, hpre⟩ := h
  let c : SegRun.Top.Ctx :=
    { K := WalkMem.fixedKit (eoReadsOf (callOf (b.rt.withBudget b.rt.budget) (S + segRunFrame) σ0 program m) wb pb) WalkMem.rowsHeld, KSreads := fun _ ↦ False, KSentries := fun _ _ _ ↦ True,
      E := topoEnv fun _ ↦ False, rt := b.rt, S := S + 2448, σ0 := r1, plan := onePlan program, prog := x.prog, threads := T, x0 := firstState x program, es0 := [], bl0 := bl', tb0 := t', m0 := (r j).data, k := ks }
  refine ⟨j, hj, .inr ⟨c, rfl, by show _ ≤ S + 2448; omega, ⟨ke, hke, hpc⟩, ?_, walkIn_seed, (hr.base j).trans hbase, back_of hpl once_back.1 once_back.2 hret, r1, [], bl', t', hpre⟩⟩
  obtain ⟨⟨b', m', r', ks'⟩, h⟩ := walk_ok_reached hser (.refl _) .never
  exact ⟨b', m', r', ks', h⟩

end

end Frozen.P06

#guard_axioms Frozen.P06.WalkMeets.goes
#guard_axioms Frozen.P06.HeadMeets.goes
#guard_axioms Frozen.P06.JoinMeets.goes
#guard_axioms Frozen.P06.eventsLinked_of
#guard_axioms Frozen.P06.events_at_own
#guard_axioms Frozen.P06.serial_at_own
#guard_axioms Frozen.P06.setupConditions_later
