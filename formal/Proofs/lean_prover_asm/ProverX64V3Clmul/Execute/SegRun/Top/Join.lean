module

public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.OfContracts
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.HeadNext
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.CountsOff
public import ProverX64V3Clmul.Execute.SegRun.Top.OfContracts
public import ProverX64V3Clmul.Execute.SegRun.Top.Prep.Keep
public import ProverX64V3Clmul.Execute.SegRun.Top.Progress
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.WalkStep
public import ProverX64V3Clmul.Execute.SegRun.Own.Spec
public import ProverX64V3Clmul.Execute.SegRun.Top.Leave.Ret
public import ProverX64V3Clmul.Execute.SegRun.Top.Leave.Tail
public import ProverX64V3Clmul.Execute.SegRun.Top.Leave.ToTail

/-!
# `segments::run` from its parts (x86-64): the join

**SKELETON.** `segRun_of_parts` closes `segments::run`'s loop from its cuts (`Top/Cuts.lean`): from
the entry to the return `SegRunPost` asks, or a stop. The parts proved in this directory are applied
(part (b) `Prep.ready_launch` with `launch_keep`, part (d) `Merge.ran_merge_of_contracts`, the step
between merges `Merge.outDone_next`, the merge's words, the ways to the tail
`Leave.fail_to_tail` and `Leave.fin_to_tail`, the tail `Leave.tail_of_contracts`, the return
`Leave.ret_run`, the loop's measure `Progress`). The parts not
proved are the fields of `SegRunParts`, one named hypothesis each; a proof of the function is a
proof of each field and `segRun_of_parts`.

`SegRunPre` does not give two facts of the loop's head, so the join takes them at the entry: the
counts' bound `CountsBy` (`SegRunPre.counts` is weaker) and `Serial.TableOff` (what the pool reads and the
plan's first word are not `TABLE`'s). `execute_once`'s call gives both for a fresh run. `TableOff` then
holds at every cut (`tableOff_of_entry`, from `Sofar`), so no part has to show it again.

The conclusion allows any stop entry (`AtStop`), as the open parts do; parts (b) and (d) stop only on an
allocation failure. `execute_once`'s contract allows only that (`ExecOnce/Join.lean`, `noPanic`).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (WalkState maxSteps)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Prediction Arg Walk Reaches Dispatch prep reach segmentCount execDriver
  execInterp segMachine)
open ProverX64V3Clmul.Hints (GPowHdr TableMem GPowNewAllocSpec gpowNewFrame)
open ProverX64V3Clmul.Execute.SegmentsRun (code)
open ProverX64V3Clmul.Execute.SegRun (outBytes)
open ProverX64V3Clmul.Execute.WalkMem (MemHdrs)
open ProverX64V3Clmul.Execute.ExecOnce (SegRunPre SegRunPost)
open ProverX64V3Clmul.Execute.SegRun.Top.Prep (CountsBy FxOk fxOf LaunchFacts)
open ProverX64V3Clmul.Execute.SegRun.Top.Merge
open ProverX64V3Clmul.Execute.SegRun.Top.Serial (TableOff)
open ProverX64V3Clmul.Execute.SegRun.Top.Leave (TailAt AgainAt EntryPre FinDone planHead_static
  tail_of_contracts ret_run fail_to_tail fin_to_tail)

@[expose] public section

/-- **The machine reaches `Q` or stops.** -/
def Upto [Host] (Q : MachineState → Prop) (st : MachineState) : Prop :=
  Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨ Q st') st

/-- **The loop's head.** -/
def AtHead [Host] (c : Ctx) (s : WalkState GPow) (st : MachineState) : Prop :=
  ∃ es' bl σ tb, Head c s es' bl σ tb st

/-- `continue 'loops` at `s`. -/
def AtAgain [Host] (c : Ctx) (s : WalkState GPow) (st : MachineState) : Prop :=
  ∃ i es' bl buf σ tb, AgainAt c i s es' bl buf σ tb st

/-- The epilogue. -/
def AtRet [Host] (c : Ctx) (st : MachineState) : Prop := ∃ σ bl eb tb, Ret c σ bl eb tb st

/-- The tail of the pass from `s` that dispatched `p` from `yp`. -/
def AtTail [Host] (c : Ctx) (s t yp : WalkState GPow) (p : Prediction Arg) (n : Nat)
    (st : MachineState) : Prop :=
  ∃ es' bl own buf σ tb, TailAt c s t yp p n es' bl own buf σ tb st

/-- `Fail` of that pass. -/
def AtFail [Host] (c : Ctx) (s t yp : WalkState GPow) (p : Prediction Arg) (n : Nat)
    (st : MachineState) : Prop :=
  ∃ es' bl own σ tb, Fail c s t yp p n es' bl own σ tb st

/-- **The parts of `segments::run` with no proof yet**, for the call `c`. Each field's owner is the
agent the lane's handoffs name. -/
structure SegRunParts [Host] (c : Ctx) : Prop where
  /-- The entry's address facts, from `SegRunPre`. `Layout.runOff_of_pre` gives one field. Owner:
  PartB3 (part (a), the entry). -/
  layout : SegRunPre c.K c.E c.rt c.S c.σ0 c.plan c.prog c.threads c.x0 c.es0 c.bl0 c.tb0 c.m0 → Layout c
  /-- **The entry** to the loop's head. Owner: PartB3 (part (a)). -/
  entry : SegRunPre c.K c.E c.rt c.S c.σ0 c.plan c.prog c.threads c.x0 c.es0 c.bl0 c.tb0 c.m0 →
    TableOff c c.tb0 c.m0.dmem → Upto (AtHead c c.x0) ⟨c.m0, Host.addrOf c.k⟩
  /-- **Part (a)**, `Head` to a dispatch, to `continue`, or to the return (the walk ended or failed).
  Owner: PartB3. -/
  head : ∀ s es' bl σ tb st, CountsBy s → Head c s es' bl σ tb st → TableOff c tb st.data.dmem →
    Upto (fun st' ↦
    (∃ t yp p n es' bl own σ tb, Ready c s t yp p n es' bl own σ tb st') ∨
    (∃ t u, Walk (execDriver c.plan).toInterp .first s (.ok (true, t)) ∧
      prep (execDriver c.plan) c.threads t (.exit (.cont u)) ∧ AtAgain c u st') ∨ AtRet c st') st
  /-- `continue 'loops` to the loop's head (`frame1`'s buffer freed). Owner: PartB3 (part (a)). -/
  again : ∀ s st, AtAgain c s st → Upto (AtHead c s) st
  /-- **The function's blocks by name at `Launch`** (`OwnHeld`), from `Ready.blocks` and part (b)'s
  allocations. Owner: PartB3. -/
  ownHeld : ∀ s t yp p n es' bl own σ tb st0 it bp ob hm pg bl' own' σ' st,
    Ready c s t yp p n es' bl own σ tb st0 →
    FxOk c (fxOf σ st0.data.dmem (bl ++ own) tb it bp hm yp p n c.threads) yp (c.es0 ++ es') bl →
    Launch c s t yp p n es' bl' own' σ' tb st →
    LaunchFacts c (fxOf σ st0.data.dmem (bl ++ own) tb it bp hm yp p n c.threads) yp
      (c.es0 ++ es') ob pg bl' own' σ' st.data →
    ∃ h buf, OwnHeld c yp own' (fun _ ↦ False) h buf st.data.dmem ∧ h.ob = ob ∧
      h.cap = segmentCount n c.threads
  /-- **Part (c)**, the dispatch. `Launch.launch_serial` (fewer than two threads) and
  `Launch.launch_pool` prove it from the worker's contract, the pool's and the kit's facts. Owner:
  PartB3 (`WorkerPre` at the two entries), with lane A's pool contract version 3 for the pool. The outputs'
  counts' lengths (`RanCounts`, `R + 536` the outputs' base) are HdpFused's, from the worker's `SegRan`. -/
  launch : ∀ s t yp p n es' bl own σ tb st0 it bp ob hm pg bl' own' σ' st, CountsBy s →
    Ready c s t yp p n es' bl own σ tb st0 → TableOff c tb st0.data.dmem →
    FxOk c (fxOf σ st0.data.dmem (bl ++ own) tb it bp hm yp p n c.threads) yp (c.es0 ++ es') bl →
    Launch c s t yp p n es' bl' own' σ' tb st →
    LaunchFacts c (fxOf σ st0.data.dmem (bl ++ own) tb it bp hm yp p n c.threads) yp
      (c.es0 ++ es') ob pg bl' own' σ' st.data →
    LaunchKeep c yp p n ob pg (c.es0 ++ es') bl' own' σ' tb st.data.dmem →
    reg st.data .rbx = BitVec.ofNat 64 (outBytes * segmentCount n c.threads) →
    Upto (fun st' ↦ ∃ own'' σ'' tb'', RanKept c s t yp p n es' bl' own'' σ'' tb'' st' ∧
      ∀ ob', WordAt st'.data.dmem (c.R + 536#64) 8 ob'.toNat →
        RanCounts c ob' (segmentCount n c.threads) st'.data.dmem) st
  /-- **Part (e)**, the merge of output `j` (2241 to 3620), or a failed check. Owner: MergeDE3
  (`FailA.next_of_contracts` and `FailB.next_of_contracts` end the failed checks). -/
  merge : ∀ s t yp p n j es' bl own σ tb st, CountsBy s → MergeHead c s t yp p n j es' bl own σ tb st →
    Upto (fun st' ↦ (∃ es'' bl' own' σ' tb', OutDone c s t yp p n j es'' bl' own' σ' tb' st') ∨
      AtFail c s t yp p n st') st
  /-- `finish`'s head's site. Producer: the pool's environment (`PoolSite` at 3625). Owner: HdpFused. -/
  finSite : ∀ lv σ tb it d, HeadSlots c it d → Sofar c σ lv tb d → FinSite c it d
  /-- The kit's read-only data is not the last address. To be removed with `FixOuts.low`'s weaker form: only an
  empty overlay reads that data, and its segment has no fixup. Owner: TopoCores. -/
  roLow : ∀ q, InRegions c.KS.ro q → q.toNat + 1 < 2 ^ 64
  /-- **Part (f)**, `finish` (3625 to 4679). `AtFin.finish_of_contracts` gives `finish`'s return
  (`FinishPost`); its site facts and the model's result from it are open. Owner: HdpFused. -/
  finish : ∀ s t yp p n es' bl own σ tb st, AtFin c s t yp p n es' bl own σ tb st →
    Upto (fun st' ↦ ∃ bl' own' σ' tb', FinDone c s t yp p n es' bl' own' σ' tb' st') st

end

public section

variable [Host] {c : Ctx} {P Q : MachineState → Prop} {st : MachineState}

theorem Upto.bind (h : Upto P st) (f : ∀ st', P st' → Upto Q st') : Upto Q st :=
  Eventually.bind h fun _ h ↦ h.elim (fun h ↦ .done _ (.inl h)) (f _)

/-- A run that stops only on an allocation failure. -/
theorem Upto.ofAlloc (h : Eventually (step1 Host.exe) (fun st' ↦ ProverAsm.Statement.AtAllocFailure st' ∨ Q st')
    st) : Upto Q st := h.mono fun _ h ↦ h.imp_left ProverX64V3Clmul.Shim.atStop_of_atAllocFailure

theorem Upto.of (h : Q st) : Upto Q st := .done _ (.inr h)

/-- **`TABLE`'s memory is off what the pool reads and the plan's first word at every cut**, if it is at the entry:
the first by `Sofar.tabReads`; a `TABLE` built since the entry is in bytes free then (`Sofar.tabSrc`), and the
plan's first word is in none (`SegRunPre.planHead`). -/
theorem tableOff_of_entry
    (hpre : SegRunPre c.K c.E c.rt c.S c.σ0 c.plan c.prog c.threads c.x0 c.es0 c.bl0 c.tb0 c.m0)
    (h0 : TableOff c c.tb0 c.m0.dmem) {σ : RtState} {lv : List Region} {tb : Option GPowHdr} {d : DataMem}
    (h : Sofar c σ lv tb d) : TableOff c tb d := by
  refine ⟨h.tabReads, fun q hq ht ↦ ?_⟩
  rcases ht with ht | ⟨g, e, x, hx, hin⟩
  · exact h0.2 q hq (.inl ht)
  obtain ⟨-, hstep, -⟩ := h.table c.tb0 hpre.table.1
  by_cases hs : c.tb0.isSome
  · exact h0.2 q hq (.inr ⟨g, (hstep hs).symm.trans e, x, hx, hin⟩)
  · obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hin
    obtain ⟨h1, h2, h3, -⟩ := hpre.planHead _ hq
    rcases h.tabSrc x (by rw [Option.not_isSome_iff_eq_none.mp hs, e]; exact hx) i hi with h' | h' | h'
    · exact h1 h'
    · rw [Option.isNone_iff_eq_none.mp h'] at h3
      cases h3
    · exact h2 h'

/-- The failed dispatch, to the tail. -/
theorem fail_tail (hp : Placed code c.k) {s t yp : WalkState GPow} {p : Prediction Arg} {n : Nat}
    (h : AtFail c s t yp p n st) : Upto (AtTail c s t yp p n) st := by
  obtain ⟨es', bl, own, σ, tb, hF⟩ := h
  exact (fail_to_tail hp hF).mono fun _ ⟨buf, hT⟩ ↦ .inr ⟨es', bl, own, buf, σ, tb, hT⟩

/-- **The merges**: from output `j`'s to the tail, output after output. -/
theorem merges_tail (hp : Placed code c.k) (hL : Layout c) (hP : SegRunParts c)
    (hdrop : SegRun.OutDropSpec c.KS c.rt (c.S + WalkMem.walkFrame))
    {s t yp : WalkState GPow} {p : Prediction Arg} {n : Nat} (hs : CountsBy s) :
    ∀ (m j : Nat), segmentCount n c.threads - j ≤ m → ∀ {es' bl own σ tb st},
      MergeHead c s t yp p n j es' bl own σ tb st → Upto (AtTail c s t yp p n) st := by
  intro m
  induction m with
  | zero =>
    intro j hj es' bl own σ tb st hM
    obtain ⟨s', gs, w, ob, obl, hr, hlen, hlt, -⟩ := hM.model
    omega
  | succ m ih =>
    intro j hj es' bl own σ tb st hM
    refine (hP.merge s t yp p n j es' bl own σ tb st hs hM).bind fun st1 h1 ↦ ?_
    rcases h1 with ⟨es'', bl', own', σ', tb', hO⟩ | hF
    · refine Eventually.bind (outDone_next hp hL hO (fun it d hh hs ↦ hP.finSite _ _ _ it d hh hs)
        (countsSpec c) (.of_sofar hO.at'.base.sofar (fun _ h ↦ List.mem_append_right _ h) hP.roLow)) fun st2 h2 ↦ ?_
      rcases h2 with ⟨hlt, -, hM'⟩ | ⟨-, hA⟩
      · exact ih (j + 1) (by omega) hM'
      · refine (hP.finish _ _ _ _ _ _ _ _ _ _ _ hA).bind fun st3 ⟨bl', own', σ', tb', hD⟩ ↦ ?_
        exact Upto.ofAlloc ((fin_to_tail hp hL hdrop hD).mono fun _ h ↦ h.imp_right
          fun ⟨own2, buf, σ2, hT⟩ ↦ ⟨_, _, own2, buf, σ2, _, hT⟩)
    · exact fail_tail hp hF

/-- **`segments::run` from its parts**: from its entry, the return with `SegRunPost`, or a stop. The
runtime's contracts are at `S0 ≤ c.S`; `GPow::new`'s is `gpow_new_alloc_spec`'s. -/
theorem segRun_of_parts (hp : Placed code c.k) (hP : SegRunParts c) {S0 off kd ks kr ko ka kg : Nat}
    {tbk cell : BitVec 64} (hpd : Placed ProverX64V3Clmul.Execute.ExecuteRunVec2.code kd)
    (hps : Placed ProverX64V3Clmul.Execute.SegmentsSegmentSegment.code ks)
    (hpr : Placed ProverX64V3Clmul.DropGlue.RowSet.rsCode kr)
    (hpo : Placed ProverX64V3Clmul.Execute.PredictionOwn.code ko)
    (hpa : Placed ProverX64V3Clmul.Isa.RustcRustAlloc.code ka)
    (hpg : Placed ProverX64V3Clmul.Execute.HintsGPowGPow.code kg) (hdk : DfKept)
    (hc : Contracts c.rt S0 tbk cell off) (hS : S0 ≤ c.S)
    (hN : GPowNewAllocSpec c.rt (c.S + WalkMem.walkFrame - gpowNewFrame))
    (hpre : SegRunPre c.K c.E c.rt c.S c.σ0 c.plan c.prog c.threads c.x0 c.es0 c.bl0 c.tb0 c.m0)
    (hcnt : CountsBy c.x0) (hoff : TableOff c c.tb0 c.m0.dmem) :
    Eventually (step1 Host.exe) (fun st' ↦ (st'.pc = retOf c.m0 ∧
      rspOf st'.data = rspOf c.m0 + 8#64 ∧ SegRunPost c.K c.E c.rt c.S c.σ0 c.plan c.prog c.threads
        c.x0 c.es0 c.bl0 c.m0 st'.data) ∨ AtStop st') ⟨c.m0, Host.addrOf c.k⟩ := by
  have hL := hP.layout hpre
  have hE : EntryPre c := { hpre with
    tabReads := hoff.1
    planOff := fun q hq ↦ ⟨hoff.2 q hq, planHead_static hL hpre hq⟩ }
  have hw : WalkMem.walkFrame = 2688 := rfl
  have hown : OwnSpec (A := Arg) c.rt (c.S + WalkMem.walkFrame - ownFrame) := by
    obtain ⟨h1, -, h3, -⟩ := Worker.Site.alloc_fields hc
      (S := c.S + WalkMem.walkFrame - ownFrame) (by unfold ownFrame; omega)
    exact Own.own_spec hpo h1 h3
  obtain ⟨-, -, -, hcpy⟩ := Worker.Site.alloc_fields hc (S := c.S + WalkMem.walkFrame) (by omega)
  -- a pass that dispatches, to the tail
  have pass : ∀ {s t yp p n es' bl own σ tb st}, CountsBy s →
      Ready c s t yp p n es' bl own σ tb st → Upto (AtTail c s t yp p n) st := by
    intro s t yp p n es' bl own σ tb st hs hR
    refine Upto.bind (.ofAlloc (Prep.ready_launch hp hL hown (rustAlloc_run hpa hc hS) hcpy hN hR))
      fun st1 ⟨bl', own', σ', it, bp, ob, hm, pg, hr, hLa, hF, hsub⟩ ↦ ?_
    obtain ⟨hK, hbx⟩ := Prep.launch_keep hL hR hr hLa hF hsub
      (hP.ownHeld _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hR hr hLa hF)
    have hT := tableOff_of_entry hpre hoff hR.base.sofar
    refine (hP.launch _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hs hR hT hr hLa hF hK hbx).bind
      fun st2 ⟨own'', σ'', tb'', ⟨hRan, ob', pg', obl, hbx', hRS, hRK⟩, hC⟩ ↦ ?_
    refine Upto.bind (.ofAlloc (ran_merge_of_contracts hp hL hpd hps hpr hdk hc hS hs hRan hbx' hRS hRK
      (hC _ hRK.keep.outVec.2)))
      fun st3 h3 ↦ ?_
    rcases h3 with ⟨-, hM⟩ | ⟨own3, σ3, -, hF3⟩
    · exact merges_tail hp hL hP (outDrop_run hpd hps hpr hdk hc hS) hs _ 0 (Nat.le_refl _) hM
    · exact fail_tail hp ⟨_, _, _, _, _, hF3⟩
  -- the loop
  have loop : ∀ (m : Nat) {s st}, maxSteps - s.2.1.steps < m → CountsBy s → AtHead c s st →
      Upto (AtRet c) st := by
    intro m
    induction m with
    | zero => exact fun h ↦ absurd h (Nat.not_lt_zero _)
    | succ m ih =>
      intro s st hm hs hH
      -- the next pass, from a state with more steps
      have next : ∀ {u st}, s.2.1.steps < u.2.1.steps → CountsBy u → AtAgain c u st →
          Upto (AtRet c) st := fun hlt hu hA ↦ (hP.again _ _ hA).bind fun st' hH' ↦
        ih (by have := hu.2; omega) hu hH'
      obtain ⟨es', bl, σ, tb, hH⟩ := hH
      refine (hP.head s es' bl σ tb st hs hH (tableOff_of_entry hpre hoff hH.base.sofar)).bind fun st1 h1 ↦ ?_
      rcases h1 with ⟨t, yp, p, n, es', bl, own, σ, tb, hR⟩ | ⟨t, u, hwk, hq, hA⟩ | hret
      · refine (pass hs hR).bind fun st2 h2 ↦ ?_
        obtain ⟨es2, bl2, own2, buf, σ2, tb2, hT⟩ := h2
        refine Eventually.bind (tail_of_contracts hp hL hE hc hS hpg hdk hT) fun st3 h3 ↦ ?_
        rcases h3 with ⟨w, hd, hA⟩ | hret
        · obtain ⟨v, hv, hy⟩ := hR.pass
          have ht : CountsBy t := CountsBy.reaches (plan := c.plan) hv.walk.reaches hs
          refine next ?_ (countsBy_dispatch ht hv.prep hy hd) hA
          have h4 := prep_steps hv.walk hv.prep (.inr ⟨p, n, rfl⟩)
          have h5 := dispatch_steps hd
          rw [hy] at h5
          exact Nat.lt_of_lt_of_le h4 h5
        · exact Upto.of hret
      · have hr : Reaches (execInterp c.plan) t u := ProverAsm.Model.Segments.prep_serial hq
        exact next (prep_steps hwk hq (.inl rfl))
          (CountsBy.reaches hr (CountsBy.reaches (plan := c.plan) hwk.reaches hs)) hA
      · exact .of hret
  refine Eventually.bind ((hP.entry hpre hoff).bind fun st h ↦
    loop (maxSteps + 1) (by omega) hcnt h) fun st h ↦ ?_
  rcases h with h | h
  · exact .done _ (.inr h)
  · obtain ⟨σ, bl, eb, tb, hR⟩ := h
    exact (ret_run hp hL hpre hR).mono fun _ h ↦ .inl h

end

#guard_axioms segRun_of_parts

end ProverX64V3Clmul.Execute.SegRun.Top
