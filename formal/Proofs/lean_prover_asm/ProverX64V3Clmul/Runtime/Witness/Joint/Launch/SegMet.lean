import ProverX64V3Clmul.Runtime.Witness.Joint.Launch.SegCall
import ProverX64V3Clmul.Runtime.Witness.Joint.Launch.KeccakSerial
import ProverX64V3Clmul.Execute.SegWalk.Loop.Run
import ProverX64V3Clmul.Execute.SegWalk.Loop.Entry.Piece
import ProverX64V3Clmul.Execute.SegWalk.Loop.Pieces.Head
import ProverX64V3Clmul.Execute.SegWalk.Loop.Pieces.Top
import ProverX64V3Clmul.Execute.SegWalk.Loop.Pieces.Disp
import ProverAsm.Heavy

/-!
# C6.12 and C6.16: `walk::<Segment>` at a hint's handler and at the KECCAK handler

A claim of the loop's dispatch runs `walk::<Segment>` for its first segment (`SegCall.lean`). From the call to the handler the code calls no library function, so the machine's own steps on the claim's memory are
the run (`stepRun`), and the handler's state is one of its states.

- `stepRun`, `stepRun_ok`: these steps as a run, whose runtime asks for more stack than there is, so that no library contract is needed;
- `reaches_same`: a walk that has made no step is at its start;
- `seg_pass`: the run from the call to the first pass of the loop;
- **`seg_hint_met`**: all premises of the segment half of `HintHandlers`, the tag 6, hold together at a state of the run;
- **`seg_keccak_met`**: all premises of the segment half of `OpHandlers`, the tag 5, for the second plan.
-/

namespace ProverX64V3Clmul.Runtime.Witness.Joint.Launch

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region)
open ProverAsm.Model.Execute (Plan WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (SegOut segInterp Reaches)
open ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute
open ProverX64V3Clmul.Execute.SegRun (SegWalkPre WalkIn)
open ProverX64V3Clmul.Execute.SegRun.Worker (SegJob)
open ProverX64V3Clmul.Execute.SegWalk.Loop
open ProverX64V3Clmul.Execute.WalkMem (hintTag opTag)

/-- **A walk of a segment that has made no step is at its start.** -/
theorem reaches_same {plan : Plan} {x t : WalkState GPow × SegOut} (h : Reaches (segInterp plan) x t) (hs : t.2.1.steps ≤ x.2.1.steps) : t = x := by
  have le : ∀ {x t : WalkState GPow × SegOut}, Reaches (segInterp plan) x t → x.2.1.steps ≤ t.2.1.steps := fun h ↦ by
    induction h with
    | refl => exact Nat.le_refl _
    | step _ h2 _ ih =>
      have := ProverAsm.Model.Segments.segInterp_steps _ _ h2
      omega
  cases h with
  | refl => rfl
  | step _ h2 h3 =>
    have := ProverAsm.Model.Segments.segInterp_steps _ _ h2
    have := le h3
    omega

section
variable [Host]

/-- **The machine's own steps on a claim's memory**, as a run with the claim's bytes and stops. Its runtime's library functions ask for `2 ^ 64` bytes of stack: no call of one meets its precondition. -/
noncomputable def stepRun (rt : Runtime) (j : SegJob GPow) (e : DataMem) (m : MachineData) (tb : BitVec 64) : RunCfg :=
  { gRun rt j e m tb with tr := step1 Host.exe, rt := { gRt rt j e m tb with budget := 2 ^ 64 } }

theorem stepRun_ok {rt : Runtime} {j : SegJob GPow} {e : DataMem} {m : MachineData} {tb : BitVec 64} (h : (gRun rt j e m tb).Ok) : (stepRun rt j e m tb).Ok := by
  have no : ∀ {S : Nat} {m' : MachineData}, 2 ^ 64 ≤ S → ¬ StackOk m' S := fun hS h ↦ absurd (Nat.lt_of_le_of_lt (hS.trans h.1) (rspOf _).isLt) (Nat.lt_irrefl _)
  exact {
    stop := h.stop
    run := fun _ _ h ↦ h.step1
    own := h.own
    ownW := h.ownW
    stk := h.stk
    live := h.live
    got := h.got
    malloc := fun _ hS _ _ hm ↦ absurd hm.1.1.1 (no hS)
    calloc := fun _ hS _ _ hm ↦ absurd hm.1.1.1 (no hS)
    realloc := fun _ hS _ _ _ hm ↦ absurd hm.1.1.1 (no hS)
    free := fun _ hS _ _ _ hm ↦ absurd hm.1.1.1 (no hS)
    memcpy := fun _ hS _ hm ↦ absurd hm.1.1.2.1 (no hS)
    memmove := fun _ hS _ hm ↦ absurd hm.1.1.1.1 (no hS)
    memset := fun _ hS _ hm ↦ absurd hm.1.1.2.1 (no hS) }

/-- The loop's context with the runtime `G`. -/
abbrev reRt (G : Runtime) (c : SegWalk.Loop.Ctx) : SegWalk.Loop.Ctx := { c with rt := G }

section
variable {c : SegWalk.Loop.Ctx} {s : LS} {m : MachineData} {G : Runtime}

/-- **A loop's state speaks of its runtime only by what the runtime holds**, not by its stack budget. -/
theorem On.reRt (hG : G.Inv = c.rt.Inv) (h : On c s m) : On (reRt G c) s m :=
  { h with
    on := { h.on with rt := (by unfold RtPre at *; rw [hG]; exact h.on.rt) }
    held := { h.held with } }

theorem HintPre.reRt (hG : G.Inv = c.rt.Inv) {i n : Nat} {hp sp : BitVec 64} {x : ProverAsm.Model.Execute.RHint} {sid : Nat} (h : HintPre c s i n hp sp x sid m) : HintPre (reRt G c) s i n hp sp x sid m :=
  { h with on := On.reRt hG h.on }

theorem OpPre.reRt (hG : G.Inv = c.rt.Inv) {op : ProverAsm.Model.Execute.Op} (h : OpPre c s op m) : OpPre (reRt G c) s op m :=
  { h with
    on := On.reRt hG h.on
    regs := { h.regs with } }

theorem LoopIn.reRt {rt : Runtime} {j : SegJob GPow} {e : DataMem} {m' : MachineData} {tb : BitVec 64} (h : LoopIn (stepRun rt j e m' tb) c s m) :
    LoopIn (gRun rt j e m' tb) (reRt (gRt rt j e m' tb) c) s m :=
  { h with hin := { h.hin with rt := rfl } }

end

end

section
variable [Host] {rt : Runtime} {j : SegJob GPow} {e : DataMem} {J : BitVec 64 → Prop} {m : MachineData} {tb : BitVec 64}

omit [Host] in
theorem x5_streams : x5.2.1.streams = #[⟨some ents, 5⟩] := by
  show Array.zipWith (fun st n ↦ { st with next := n }) (#[⟨some ents, 5⟩] : Array ProverAsm.Model.Execute.Stream) (pred.start 5).cursors.toArray = _
  rw [show (pred.start 5).cursors = [5] from rfl]
  simp

/-- **The walk begins its first pass**, and comes to no stop before it. -/
theorem seg_pass (A : AtClaim rt j e J m) {plan : Plan} {σ' : RtState} {pg : Nat → BitVec 64} {pgt : BitVec 64} {n : Nat} {bl : List Region} {m' : MachineData} (W : WalkAt rt j e m tb plan σ' pg pgt n bl m') {k : Nat}
    (hp : NativeRustcX64.Placed SegmentsSegment.code k) (h1 : plan.prog.size = 1) :
    Eventually (stepRun rt j e m tb).tr (fun st ↦ ∃ (c : SegWalk.Loop.Ctx) (a : Start) (s0 : LS), c.Is j.K SegWalk.Kit.loopKit (stepRun rt j e m tb).rt j.S ∧ c.plan = plan ∧ CallIn (stepRun rt j e m tb) c a ∧ xOf a s0 = x5 ∧
      (TopSt k c a s0 0 st ∨ (plan.hintsAt s0.r.pc = [] ∧ DispSt k c a s0 st))) ⟨m', Host.addrOf k⟩ := by
  obtain ⟨g, σ, G⟩ := ghost_at A tb
  have hρ := G.on A
  obtain ⟨reads, Ent, hK, -⟩ := A.kit
  have HL : HeapLaws j.K SegWalk.Kit.loopKit := hK ▸ SegWalk.Kit.heapLaws reads Ent
  have SL : SharedLaws j.K SegWalk.Kit.loopKit := hK ▸ SegWalk.Kit.sharedLaws_workerKit reads Ent
  have hS : walkFrame + 8 ≤ j.S := by
    rw [A.stack]
    exact Nat.le_trans (by decide) (Nat.le_add_left 6128 _)
  have ok := stepRun_ok hρ.ok
  have full : (stepRun rt j e m tb).Full := ⟨hρ.full.kept⟩
  have pre : SegWalkPre j.K (stepRun rt j e m tb).rt j.S σ' plan x5 (pred.stop 13) pg pgt j.E.ga n bl m' := { W.pre with }
  have bytes : WalkIn (stepRun rt j e m tb) j.K (stepRun rt j e m tb).rt j.S x5 pg pgt j.E.ga n m' := { W.bytes with rt := rfl }
  refine (entry_goes ok HL SL hp hS pre bytes W.model (.inr W.room)).bindR fun st1 h ↦ ?_
  obtain ⟨c, tb', hc, -, hpl, hst, -, -, -, -, hCI, h⟩ := h
  have start : ∀ s : LS, Rel c ⟨σ', x5, bl, tb'⟩ s → s.r.steps = x5.2.1.steps → xOf ⟨σ', x5, bl, tb'⟩ s = x5 := fun s hr hs ↦ reaches_same hr.1 (Nat.le_of_eq hs)
  have no : ¬ HeadFails c ⟨σ', x5, bl, tb'⟩ x5.2.1.steps := fun ⟨s, hr, hs, h⟩ ↦ by
    have e := start s hr hs
    have e1 : s.r = x5.2.1 := congrArg (·.2.1) e
    have e2 : s.mem.seg = x5.2.2.1 := congrArg (·.2.2.1) e
    rw [e1, e2, hpl, h1] at h
    rcases h with h | h | h
    · exact absurd h (Nat.not_lt_zero _)
    · exact absurd h (by show ¬ ProverAsm.Model.Execute.maxSteps ≤ 0; decide)
    · cases h
  refine (head_step ok full hCI hp (fun h ↦ absurd h no) h).monoR fun st2 h ↦ ?_
  rcases h with ⟨⟨s, hr, hs, h⟩, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨s0, hs, h⟩
  · have e := start s hr hs
    have e1 : s.r = x5.2.1 := congrArg (·.2.1) e
    rcases h with h | h
    · rw [e1, hpl] at h
      unfold ProverAsm.Model.Execute.walkHead at h
      dsimp only at h
      rw [h1] at h
      cases h
    · rw [e, hpl, hst] at h
      have h : ((_ && _) && ((x5.2.1.streams.map (·.next)).toList[0]? == some 13)) = true := h
      rw [x5_streams, Bool.and_eq_true] at h
      exact absurd h.2 (by simp)
  · exact absurd h no
  · exact absurd h no
  · refine ⟨c, _, s0, hc, hpl, hCI, ?_, hpl ▸ h⟩
    rcases h with ⟨-, -, -, -, p, -⟩ | ⟨-, -, -, p, -⟩
    · exact start s0 p.rel hs
    · exact start s0 p.rel hs

end

/-- The premises of `OnClaims` at a claim: the run's, the table's, the code's and the stack's. -/
structure OnClaim [Host] (rt : Runtime) (T : Nat) (F : List Region) (S0 : Nat) (R W Z : BitVec 64 → Prop) (m0 : MachineData) (d0 : DataMem) : Prop where
  table : ClaimTable F S0 R W Z m0 d0
  walk : ∃ k, NativeRustcX64.Placed SegmentsSegment.code k
  rowSet : ∃ k, NativeRustcX64.Placed TraceRowSetRowSet.code k
  callees : SegWalk.CalleeCode
  dlog : DlogPlaced
  stack : rt.budget + 6128 ≤ T

open Deployment.C6.Target (claimRun)

/-- **The two states**, at the calls of one claim, for any code place `k` of the walk. -/
theorem seg_states : ∃ (_ : Host) (rt : Runtime) (j : SegJob GPow) (e : DataMem) (J : BitVec 64 → Prop) (m : MachineData), AtClaim rt j e J m ∧ SegRun.Top.Prep.WorkerPlaced ∧ ∀ a, ¬ Host.library.entry a := by
  obtain ⟨_, c, tls, off, Sw, P, l, R, -, S0⟩ := real_exists
  obtain ⟨σ0, xb, d0, E, S1, -⟩ := entry_of R (warm_carried R.layout) S0
  obtain ⟨σ, d, H, S, -, hh, -⟩ := launch_of R E (warm_carried (E.lib R).2.layout) (E.warm S1) false nofun
  obtain ⟨j, J, m, A⟩ := claim_of R E H S (hh rfl)
  exact ⟨_, c.rt, j, d, J, m, A, R.launch.code, R.noLib⟩

/-- **All premises of the segment half of `HintHandlers` hold together** for the witness hint of the loop (the tag 6): the machine, from the call of `walk::<Segment>` in the memory of a claim that `OnClaims` admits,
comes to the hint's handler in such a state. -/
theorem seg_hint_met : ∃ (_ : Host) (rt : Runtime) (T : Nat) (reads : BitVec 64 → Prop) (Ent : DataMem → BitVec 64 × Nat → Option (Array (List LeanVM.Parameters.E)) → Prop) (F : List Region) (S0 : Nat) (tb : BitVec 64)
    (R W Z : BitVec 64 → Prop) (m0 : MachineData) (d0 : DataMem) (k : Nat) (m : MachineData) (t : Nat → MachineState) (i : Nat) (c : SegWalk.Loop.Ctx) (s : LS) (hp sp : BitVec 64), OnClaim rt T F S0 R W Z m0 d0 ∧
    NativeRustcX64.Placed SegmentsSegment.code k ∧ ProverX64V3Clmul.DispKit.Trace t ∧ t 0 = ⟨m, Host.addrOf k⟩ ∧ (t i).pc = Host.addrOf (k + hintEntry 6) ∧ hintTag theHint = 6 ∧
      c.Is (SegWalk.Kit.workerKit reads Ent) SegWalk.Kit.loopKit (claimRun F rt S0 tb R W Z m0).rt T ∧ s.r.streams = #[⟨some ents, 5⟩] ∧ HintPre c s 0 1 hp sp theHint 0 (t i).data ∧
        LoopIn (claimRun F rt S0 tb R W Z m0) c s (t i).data ∧ SegWalk.Room (claimRun F rt S0 tb R W Z m0) s.mem (theHint.reads + 6) 64 := by
  obtain ⟨_, rt, j, e, J, m, A, W, hL⟩ := seg_states
  obtain ⟨σ', pg, pgt, n, bl, m', V⟩ := walk_at A 0
  obtain ⟨k, hk⟩ := W.walk
  obtain ⟨g, σ, G⟩ := ghost_at A 0
  obtain ⟨reads, Ent, hK, -⟩ := A.kit
  have run : Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (k + hintEntry 6) ∧ ∃ (c : SegWalk.Loop.Ctx) (s : LS) (hp sp : BitVec 64), c.Is j.K SegWalk.Kit.loopKit (gRt rt j e m 0) j.S ∧ s.r.streams = #[⟨some ents, 5⟩] ∧
      HintPre c s 0 1 hp sp theHint 0 st.data ∧ LoopIn (gRun rt j e m 0) c s st.data ∧ SegWalk.Room (gRun rt j e m 0) s.mem (theHint.reads + 6) 64) ⟨m', Host.addrOf k⟩ := by
    refine Eventually.bindR (seg_pass A V hk rfl) fun st1 h ↦ ?_
    obtain ⟨c, a, s0, hc, hpl, hCI, hx, h⟩ := h
    have hr : s0.r = x5.2.1 := congrArg (·.2.1) hx
    have hpc : s0.r.pc = 0 := by rw [hr]; rfl
    rcases h with h | ⟨h, -⟩
    · refine Eventually.monoR (top_piece (stepRun_ok (G.on A).ok) hCI hk h) fun st2 h ↦ ?_
      obtain ⟨s, l, h, sid, hi, pass, hl, hh, hup, -, -, pre, acc, hpc2⟩ := h
      obtain ⟨M, hroom⟩ := hint_model hCI hi pass hl hup
      obtain ⟨-, rfl⟩ := plan_lists (show thePlan.lists s0.r.pc = some l from hpl ▸ hl)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hh
      have hu : (s0.r, s0.mem) = (s.r, s.mem) := Except.ok.inj ((show Except.ok (s0.r, s0.mem) = _ from rfl).trans hup)
      have hG : (gRt rt j e m 0).Inv = c.rt.Inv := by rw [hc.2.2.1]; rfl
      refine ⟨hpc2, reRt (gRt rt j e m 0) c, s, _, _, ⟨hc.1, hc.2.1, rfl, hc.2.2.2⟩, ?_, HintPre.reRt hG pre, LoopIn.reRt (hCI.loopIn pre.on acc.toAcc M), hroom⟩
      rw [← (Prod.mk.inj hu).1, hr]
      exact x5_streams
    · rw [hpc] at h
      cases h
  obtain ⟨t, ht, h0⟩ := ProverX64V3Clmul.DispKit.trace_exists (fun _ h ↦ absurd h (hL _)) ⟨m', Host.addrOf k⟩
  obtain ⟨i, -, hpc, c, s, hp, sp, hc, h1, h2, h3, h4⟩ := run.along_trace ht (by rw [h0]; exact V.base) h0
  exact ⟨_, rt, j.S, reads, Ent, j.F e, j.Sd, 0, j.Rd0 e, j.W bothC, j.Pages, m, m.dmem, k, m', t, i, c, s, hp, sp,
    ⟨SegRun.Worker.claimTable A.ok A.entry, W.walk, W.rowSet, W.callees, W.dlog, Nat.le_of_eq A.stack.symm⟩, hk, ht, h0, hpc, rfl, hK ▸ hc, h1, h2, h3, h4⟩

/-- **All premises of the segment half of `OpHandlers` hold together** for a `KECCAK` (the tag 5): the machine, from the call of `walk::<Segment>` in the memory of a claim that `OnClaims` admits, comes to the
handler in such a state. -/
theorem seg_keccak_met : ∃ (_ : Host) (rt : Runtime) (T : Nat) (reads : BitVec 64 → Prop) (Ent : DataMem → BitVec 64 × Nat → Option (Array (List LeanVM.Parameters.E)) → Prop) (F : List Region) (S0 : Nat) (tb : BitVec 64)
    (R W Z : BitVec 64 → Prop) (m0 : MachineData) (d0 : DataMem) (k : Nat) (m : MachineData) (t : Nat → MachineState) (i : Nat) (c : SegWalk.Loop.Ctx) (s : LS), OnClaim rt T F S0 R W Z m0 d0 ∧
    NativeRustcX64.Placed SegmentsSegment.code k ∧ ProverX64V3Clmul.DispKit.Trace t ∧ t 0 = ⟨m, Host.addrOf k⟩ ∧ (t i).pc = Host.addrOf (k + opEntry 5) ∧ opTag kOp = 5 ∧
      c.Is (SegWalk.Kit.workerKit reads Ent) SegWalk.Kit.loopKit (claimRun F rt S0 tb R W Z m0).rt T ∧ OpPre c s kOp (t i).data ∧ OpModel s ∧
        LoopIn (claimRun F rt S0 tb R W Z m0) c s (t i).data ∧ SegWalk.Room (claimRun F rt S0 tb R W Z m0) s.mem 6 64 ∧
        (SegWalk.AnyStop (claimRun F rt S0 tb R W Z m0) ∨ s.ks.size ≤ ProverAsm.Model.Execute.maxSteps) := by
  obtain ⟨_, rt, j, e, J, m, A, W, hL⟩ := seg_states
  obtain ⟨σ', pg, pgt, n, bl, m', V⟩ := walk_at A 0
  obtain ⟨k, hk⟩ := W.walk
  obtain ⟨g, σ, G⟩ := ghost_at A 0
  obtain ⟨reads, Ent, hK, -⟩ := A.kit
  have run : Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (k + opEntry 5) ∧ ∃ (c : SegWalk.Loop.Ctx) (s : LS), c.Is j.K SegWalk.Kit.loopKit (gRt rt j e m 0) j.S ∧ OpPre c s kOp st.data ∧ OpModel s ∧
      LoopIn (gRun rt j e m 0) c s st.data ∧ SegWalk.Room (gRun rt j e m 0) s.mem 6 64 ∧ (SegWalk.AnyStop (gRun rt j e m 0) ∨ s.ks.size ≤ ProverAsm.Model.Execute.maxSteps))
      ⟨{ m' with regs := { m'.regs with rsi := ⟨kpl⟩ } }, Host.addrOf k⟩ := by
    refine Eventually.bindR (seg_pass A (walk_at_k A V) hk rfl) fun st1 h ↦ ?_
    obtain ⟨c, a, s0, hc, hpl, hCI, hx, h⟩ := h
    have hr : s0.r = x5.2.1 := congrArg (·.2.1) hx
    have hpc : s0.r.pc = 0 := by rw [hr]; rfl
    rcases h with ⟨-, -, l, -, -, hl, -⟩ | ⟨-, h⟩
    · rw [hpl] at hl
      cases hl
    · refine Eventually.monoR (disp_piece (stepRun_ok (G.on A).ok) hCI hk h) fun st2 h ↦ ?_
      obtain ⟨s, m1, r1, op, pass, hf, hr1, hp1, hn1, hop, hfrom, hks, pre, acc, hpc2⟩ := h
      have hu := hf
      rw [hpl] at hu
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj (show Except.ok (s0.r, s0.mem) = .ok (r1, m1) from hu))
      rw [hpl, hpc] at hop
      obtain rfl : kOp = op := hop
      have hpc3 : s.r.pc = 0 := by
        rw [show s.r = _ from congrArg Prod.snd hfrom]
        exact hpc
      obtain ⟨M, -, hmodel, hroom, hlanes, -⟩ := op_model hCI pass hf hr1 hp1 hn1 hfrom hks (by rw [hpc3]; decide)
      have hG : (gRt rt j e m 0).Inv = c.rt.Inv := by rw [hc.2.2.1]; rfl
      exact ⟨hpc2, reRt (gRt rt j e m 0) c, s, ⟨hc.1, hc.2.1, rfl, hc.2.2.2⟩, OpPre.reRt hG pre, hmodel, LoopIn.reRt (hCI.loopIn pre.on acc.toAcc M), hroom, hlanes⟩
  obtain ⟨t, ht, h0⟩ := ProverX64V3Clmul.DispKit.trace_exists (fun _ h ↦ absurd h (hL _)) ⟨{ m' with regs := { m'.regs with rsi := ⟨kpl⟩ } }, Host.addrOf k⟩
  obtain ⟨i, -, hpc, c, s, hc, h1, h2, h3, h4, h5⟩ := run.along_trace ht (by rw [h0]; exact V.base) h0
  exact ⟨_, rt, j.S, reads, Ent, j.F e, j.Sd, 0, j.Rd0 e, j.W bothC, j.Pages, m, m.dmem, k, _, t, i, c, s,
    ⟨SegRun.Worker.claimTable A.ok A.entry, W.walk, W.rowSet, W.callees, W.dlog, Nat.le_of_eq A.stack.symm⟩, hk, ht, h0, hpc, rfl, hK ▸ hc, h1, h2, h3, h4, h5⟩

#guard_axioms seg_hint_met
#guard_axioms seg_keccak_met

end ProverX64V3Clmul.Runtime.Witness.Joint.Launch
