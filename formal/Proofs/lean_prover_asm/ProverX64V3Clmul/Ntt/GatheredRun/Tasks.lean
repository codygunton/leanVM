module

public import ProverX64V3Clmul.Ntt.GatheredRun.Seg1
public import ProverX64V3Clmul.Ntt.GatheredRun.BlockTurn
public import ProverAsm.Runtime.LocalPost
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Heavy

/-!
# `GatheredPass::run`'s job as a `LocalJob`, from its tasks

A claim runs in 5 segments. Segments 0 to 3 are proved: the entry, the borrow of `SCRATCH`, and the growth of its
lines. In segment 4 the resize of the lines (`resize_run`), the way to the loop (`head_run`), the loops over the
groups of eight lanes, the tasks and the blocks (`loop_run`) and the way from them to the return (`tail_run`) are
proved. `LoopCalls` states what is left of the closure's code: its calls of `Stage::fill` and `run_layers`, and the
layers of the window's first block. These call only `memcpy` and the numeric functions, so they end no segment.

- `task_run`: from directive 87 to the return, given `LoopCalls`.
- `LastRun`: the claim's run from directive 87 to its return, for each source. `task_run` gives it for a lane-major
  message.
- `seg4`: the last segment, from `ready_run`, `resize_run` and `LastRun`.
- `localJob_of_last`, `dispatch_last`: the job is a `LocalJob`, and its dispatch, given `LastRun`.
- `dispatch_tasks`: the dispatch for a lane-major message, given `LoopCalls`.

**`LoopCalls k N`** asks for `N` bytes of stack above the runtime's budget. `GrowOk` asks for 640. So a proof of
`LoopCalls` names the stack of the numeric functions, and the dispatch takes the larger of the two.
-/

namespace ProverX64V3Clmul.Ntt.GatheredRun

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverX64V3Clmul.Runtime ProverX64V3Clmul.Runtime.SegQuiet ProverX64V3Clmul.Runtime.SegAlloc

set_option Elab.async false

@[expose] public section

/-- **All the boundaries**: `Bd`'s first three, `Rest3`, `Rest4`, and the return. -/
def Bounds [Host] (k ka kf : Nat) (D : Disp) {κ : SrcKind} (y : GJob κ) :
    Claim → MachineData → Nat → List (BitVec 64 × Nat) → MachineState → Prop :=
  Bd k D y (fun c m0 i tk st => match i with
    | 0 => Rest3 k ka kf D y c m0 tk st
    | 1 => Rest4 k ka kf D y c m0 tk st
    | _ => st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧
      (∀ g, calleeSaved g = true → reg st.data g = reg m0 g) ∧ st.data.df = false ∧
      ∃ line, ScratchAt st.data.dmem (cellOf D c) line ∧ tk = lineTok line)

/-- **What is left of a claim after the resize of its lines**: a run from directive 87 to the return, within the claim's
footprint. -/
def LastRun [Host] (k : Nat) (D : Disp) {κ : SrcKind} (y : GJob κ) : Prop :=
  ∀ (c : Claim) (m0 : MachineData) (γ : Ghost) (line : BitVec 64 × Nat) (len : Nat) (st : MachineState),
    ClaimOf D.T D.job.tasks c → Still D y c m0 st.data.dmem → Sized k y m0 (cellOf D c) line len st →
    γ.tok c.worker = lineTok line → GhostOk D.rt D.T γ st.data.dmem → Solid D γ st.data.dmem →
    (∀ q, InWords (γ.tok c.worker) q → RtMem D.σ D.T D.lines D.mem q) →
    Eventually (RunStepIn Host.exe D.rt.loose (jRd D True (fun _ => y.R) y.W c m0 γ) (jWr D True y.W c m0 γ))
      (fun s => D.stop s ∨ TaskEnd D y c m0 γ line st.data.dmem s) st

end

public section

/-- **The pass's claims run locally** where the window is data memory. -/
theorem GJob.runsLocal {κ : SrcKind} {y : GJob κ} (hgp : y.gp.Ok) (hn : y.winLen ≤ 2 ^ 64) {d : DataMem}
    (hm : Mapped d y.w y.winLen) (T n : Nat) : RunsLocal y.eff y.W T n d :=
  fun cs _ hp => GJob.runClaims_eff hgp hn cs hp d hm

section
variable [Host] {k ka kf kr N : Nat} {D : Disp}

/-- **`LocalJob.stable`** for all the boundaries. -/
theorem Bounds.stable {κ : SrcKind} {y : GJob κ} (h : Site D y) (hG : GrowOk D y) {c : Claim} {m0 : MachineData}
    {i : Nat} {tk : List (BitVec 64 × Nat)} {st : MachineState} {M : DataMem} (hco : ClaimOf D.T D.job.tasks c)
    (hb : Bounds k ka kf D y c m0 i tk st) (hm : ∀ b ∈ tk, Mapped M b.1 b.2)
    (hk : KeptOff (RtMem D.σ D.T D.lines D.mem) D.mem M)
    (hag : ∀ q, D.Local q ∨ y.R q ∨ y.W c q ∨ Scr D.tbs D.off c.worker tk q → M.get? q = st.data.dmem.get? q) :
    Bounds k ka kf D y c m0 i tk ⟨{ st.data with dmem := M }, st.pc⟩ := by
  have hN : 640 ≤ D.S := Nat.le_trans (Nat.le_add_left _ _) hG.room
  refine Bd.stable h (fun c m0 i tk st M hco hb hm _ hag => ?_) hco hb hm hk hag
  match i, hb with
  | 0, hb => exact Rest3.stable hN hco hb hm hag
  | 1, hb => exact Rest4.stable hN hco hb hm hag
  | _ + 2, ⟨h1, h2, h3, h4, line, h5, h6⟩ =>
    exact ⟨h1, h2, h3, h4, line, LocalJob.scratchAt_congr h5 (fun q hq => hag q (.inr (.inr (.inr (.inl hq)))))
      (lines_mapped fun b hb => hm b (by rwa [h6])), h6⟩

/-- **From directive 87 to the return**, given the loop. -/
theorem task_run {y : GJob} (hk : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunClosure0.code k) (hT : LoopCalls k N)
    (h : Site D y) (hG : GrowOk D y) (hL : LaneOk y) (htk : D.job.tasks = y.gp.step / 8) (hN : D.rt.budget + N ≤ D.S)
    {c : Claim} {m0 : MachineData} {γ : Ghost} {line : BitVec 64 × Nat}
    {len : Nat} {st : MachineState} (hco : ClaimOf D.T D.job.tasks c) (S : Still D y c m0 st.data.dmem)
    (A : Sized k y m0 (cellOf D c) line len st) (ht : γ.tok c.worker = lineTok line)
    (hg : GhostOk D.rt D.T γ st.data.dmem) (hpl : Solid D γ st.data.dmem)
    (hh : ∀ q, InWords (γ.tok c.worker) q → RtMem D.σ D.T D.lines D.mem q) :
    Eventually (RunStepIn Host.exe D.rt.loose (jRd D True (fun _ => y.R) y.W c m0 γ) (jWr D True y.W c m0 γ))
      (fun s => D.stop s ∨ TaskEnd D y c m0 γ line st.data.dmem s) st := by
  have hroom := hG.room
  have hS : 512 ≤ D.S := by omega
  have h0 : StackOk m0 D.S := S.pre.2.2.2.1
  have hff : ∀ q, jWr D True y.W c m0 γ q → ¬ D.Id q ∧ (st.data.dmem.get? q).isSome ∧ ¬ γ.rt.own q ∧
    GotApart q 1 := fun q hq => foot_facts h.ok (h.footOk hG hh) hco S.stk hg hpl hq
  have hloc : ∀ q, scratchRet m0 D.S q → D.Local q := fun q hq => LocalJob.scratch_local S.stk hco hq
  have hst : ∀ q, scratchRet m0 D.S q → (st.data.dmem.get? q).isSome := fun q hq => (hff q (.inr (.inl hq))).2.1
  have hap : ∀ q, InRange (cellOf D c) scratchCellBytes q → ¬ scratchRet m0 D.S q := fun q hq hq' =>
    h.ok.cell_loc hco.2.2 hq (hloc q hq')
  -- the pass's bytes are among those that every claim reads
  have hpR : ∀ q, InRange y.pass 193 q → y.R q := fun q hq => .inl ⟨(y.pass, 193), y.pass_reads, hq⟩
  have solid : ∀ q, y.R q ∨ InRange y.w y.winLen q → (st.data.dmem.get? q).isSome := fun q hq =>
    (hpl q (h.bytes q hq).2.1 (h.bytes q hq).2.2.1).1
  have hI : y.Inv st.data.dmem := h.inv.agree (fun q hq => S.mem q (.inl (.inl hq))) fun i hi =>
    solid _ (.inr (ProverAsm.Runtime.inRange_ofLt hi))
  refine (toRun (head_run hk hL hG.small h0 hS hst hap hI
    (fun i hi => solid _ (.inl (hpR _ (ProverAsm.Runtime.inRange_ofLt hi)))) h.passNw
    (fun q hq => ⟨fun h' => (h.use (c := c) (.inl (hpR q hq))).1 (hloc q h'),
      (h.use (c := c) (.inl (hpR q hq))).2.2.2.2 _ hco.2.2⟩) (by rw [S.pre.2.1, S.pre.2.2.1]; exact hco.1) A
    (Rd := jRd D True (fun _ => y.R) y.W c m0 γ) (Wr := jWr D True y.W c m0 γ)
    (fun q hq => hq.elim (fun hq => .inr (.inr (.inr (.inl hq)))) fun hq => hq.elim
      (fun hq => .inr (.inr (.inr (.inr (.inl ⟨trivial, hq⟩))))) fun hq => .inl (hpR q hq))
    fun q hq => .inr (.inl hq))).bindR ?_
  rintro s ⟨K, V, O⟩
  have hV : SameOutside st.data.dmem s.data.dmem (jWr D True y.W c m0 γ) := V.mono fun q hq => .inr (.inl hq)
  have hgs : GhostOk D.rt D.T γ s.data.dmem :=
    LocalJob.ghostOk_congr hg (fun q hq => hV q fun h' => (hff q h').2.2.1 hq) K
      fun l hl i hi => hV _ fun h' => (hff _ h').2.2.2 l hl i hi (BarFix.self _)
  have hSs : Still D y c m0 s.data.dmem :=
    ⟨S.pre, S.stk, fun q hq => (V q fun h' => (h.use hq).1 (hloc q h')).trans (S.mem q hq), O.loop.frame⟩
  refine (loop_run hk hT h hG hL htk hN hco hSs A.enough O ht hgs
    (fun q h1 h2 => ⟨K q (hpl q h1 h2).1, (hpl q h1 h2).2⟩) hh).bindR fun e he => ?_
  rcases he with he | E
  · exact .done _ (.inl he)
  · refine (toRun (tail_run (Rd := jRd D True (fun _ => y.R) y.W c m0 γ) (Wr := jWr D True y.W c m0 γ) hk h0 hS
      (fun q hq => E.kept q (K q (hst q hq))) hap (fun q hq => (h.use (.inr hq)).2.2.2.2 _ hco.2.2) E
      (fun q hq => hq.elim (fun hq => .inr (.inr (.inr (.inl hq)))) fun hq =>
        .inr (.inr (.inr (.inr (.inl ⟨trivial, hq⟩)))))
      fun q hq => .inr (.inr (.inl ⟨trivial, hq⟩)))).monoR fun f F => .inr ?_
    exact ⟨F.pc, F.rsp, F.regs, F.df, F.scr, fun q hq => F.kept q (K q hq),
      fun q hq => (F.same q hq).trans (hV q hq), F.rows⟩

/-- **Segment 4**: `LocalJob.walk` from the return of `free` to the claim's return. -/
theorem seg4 {κ : SrcKind} {y : GJob κ} (hk : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunClosure0.code k)
    (hka : NativeRustcX64.Placed ProverX64V3Clmul.Std.AllocGlobal2.code ka)
    (hkf : NativeRustcX64.Placed ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code kf) (hT : LastRun k D y)
    (h : Site D y) (hG : GrowOk D y) {c : Claim} {m0 : MachineData} {γ : Ghost} {st : MachineState}
    (hco : ClaimOf D.T D.job.tasks c) (r : Rest4 k ka kf D y c m0 (γ.tok c.worker) st)
    (hg : GhostOk D.rt D.T γ st.data.dmem) (hpl : Solid D γ st.data.dmem)
    (hh : ∀ q, InWords (γ.tok c.worker) q → RtMem D.σ D.T D.lines D.mem q) :
    Eventually (RunStepIn Host.exe D.rt.loose (jRd D True (fun _ => y.R) y.W c m0 γ) (jWr D True y.W c m0 γ))
      (fun s => D.stop s ∨ SegPost D True False y.W (y.Q D.m.dmem) (fun _ => 5) (Bounds k ka kf D y) c m0 4 γ st
        (fun _ => False) s) st := by
  have hF := h.footOk hG hh
  have hstk : rspOf m0 = D.stk c.worker := r.1.stk
  have hff : ∀ q, jWr D True y.W c m0 γ q → ¬ D.Id q ∧ (st.data.dmem.get? q).isSome ∧ ¬ γ.rt.own q ∧
    GotApart q 1 := fun q hq => foot_facts h.ok hF hco hstk hg hpl hq
  -- the ghost state and the shared bytes, after writes in the footprint
  have move : ∀ d : DataMem, Kept st.data.dmem d → SameOutside st.data.dmem d (jWr D True y.W c m0 γ) →
      GhostOk D.rt D.T γ d := fun d hk hs =>
    LocalJob.ghostOk_congr hg (fun q hq => hs q fun h' => (hff q h').2.2.1 hq) hk
      fun l hl i hi => hs _ fun h' => (hff _ h').2.2.2 l hl i hi (BarFix.self _)
  refine (ready_run hka hkf h hG hco r hg hpl hh).bindR fun s1 ⟨W, S, line, len, ht, R⟩ => ?_
  have hW1 : SameOutside st.data.dmem s1.data.dmem (jWr D True y.W c m0 γ) := W.same.mono fun q hq =>
    hq.elim (fun hq => .inr (.inl hq)) fun hq => .inr (.inr (.inl ⟨trivial, hq⟩))
  refine (resize_run hk h hG hco S R ht (move _ W.kept hW1)
    (fun q h1 h2 => ⟨W.kept q (hpl q h1 h2).1, (hpl q h1 h2).2⟩) hh).bindR fun s ⟨K, V, S, len, R⟩ => ?_
  have hK : Kept st.data.dmem s.data.dmem := fun q hq => K q (W.kept q hq)
  have hW : SameOutside st.data.dmem s.data.dmem (jWr D True y.W c m0 γ) := fun q hq =>
    (V q hq).trans (hW1 q hq)
  refine Eventually.monoR (hT c m0 γ line len s hco S R ht (move _ hK hW)
    (fun q h1 h2 => ⟨hK q (hpl q h1 h2).1, (hpl q h1 h2).2⟩) hh) fun e he => he.imp_right fun E => ?_
  have hkept : Kept st.data.dmem e.data.dmem := fun q hq => E.kept q (hK q hq)
  have hsame : SameOutside st.data.dmem e.data.dmem (jWr D True y.W c m0 γ) := fun q hq =>
    (E.same q hq).trans (hW q hq)
  refine ⟨γ, [], ⟨E.pc, E.rsp, E.regs, E.df, line, E.scr, ht⟩, move _ hkept hsame, ?_, fun _ h' => h'.elim,
    fun h' => absurd trivial h', fun h' => h'.elim, fun _ h' => .inl h', fun b hb h' => .inr ?_,
    fun b hb => absurd hb List.not_mem_nil, fun p _ hn => ?_,
    fun q hq => hsame q fun h' => hq (.inl ⟨h', (hff q h').1⟩), ?_⟩
  · exact ⟨fun q _ hq => hkept q hq, fun _ _ => rfl, fun _ hb => .inl hb, fun _ hq => .inl hq,
      fun _ hb hn => absurd hb hn, fun _ hb => .inl hb, fun _ hq => .inl hq, rfl, rfl⟩
  · exact h'.resolve_left fun h' => h' hb
  · rw [hsame p fun h' => not_isSome hn (hff p h').2.1]
    exact hn
  · show if 4 + 1 = 5 then _ else _
    rw [ite_eq_left (show 4 + 1 = 5 from rfl)]
    exact ⟨rfl, E.rows⟩

/-- **The gathered pass's job is a `LocalJob`**, given its last run. -/
theorem localJob_of_last {κ : SrcKind} {y : GJob κ}
    (hk : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunClosure0.code k)
    (hkr : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.Register.code kr)
    (hka : NativeRustcX64.Placed ProverX64V3Clmul.Std.AllocGlobal2.code ka)
    (hkf : NativeRustcX64.Placed ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code kf) (hT : LastRun k D y)
    (h : Site D y) (hG : GrowOk D y) (hstop : ∀ st, ClaimStop (ProverX64V3Clmul.Runtime.ReservePcsSeg.growCalls kf) st → D.stop st) :
    LocalJob D True False (fun _ => y.R) y.W (y.Q D.m.dmem) (fun _ => 5) (Bounds k ka kf D y) where
  pos _ := Nat.succ_pos 4
  apart _ _ _ _ hap _ hq := GJob.claim_apart h.winNw (fun q hq => (h.winOff q hq).1) hap hq
  bytes _ _ _ hq := h.use hq
  fixed _ q _ hq := (h.winOff q hq.win).2
  frame _ _ _ _ _ hQ hag := hQ.frame fun q hq => hag q (.inr (.inl hq))
  start _ _ _ _ hp hstk _ hm _ hl := Bd.start hp hstk hm hl
  stable _ _ _ _ _ _ hco hb hm hk' hag := Bounds.stable h hG hco hb hm hk' hag
  walk c m0 i γ st hco hi hb hg hstk hpl htok _ _ _ _ := by
    match i, hi, hb with
    | 0, _, hb =>
      exact (seg0 hk h id (show 1 ≠ 5 by decide) hco hb hg hpl).monoR fun _ h' => .inr (.inr (.inr (.inr h')))
    | 1, _, hb =>
      exact (seg1 hk hkr h (fun _ h hr => hstop _ (.inr ⟨h, hr⟩)) id (show 2 ≠ 5 by decide) hco hb hg hpl).monoR fun _ h' =>
        .inr (h'.imp_right fun h' => .inr (.inr h'))
    | 2, _, ⟨r, a⟩ =>
      exact (seg2 hk hka hkf h hG id (show 3 ≠ 5 by decide) (fun _ _ h' => h') hco r a hg hpl htok).monoR
        fun _ h' => h'.imp_right fun h' => h'.imp_right fun h' => .inr (.inr h')
    | 3, _, hb =>
      exact (seg3 hka hkf h hG (fun _ h => hstop _ (.inl h)) id (show 4 ≠ 5 by decide) (fun _ _ h' => h') hco hb hg hpl htok).monoR
        fun _ h' => h'.imp_right fun h' => h'.imp_right .inl
    | 4, _, hb => exact (seg4 hk hka hkf hT h hG hco hb hg hpl htok).monoR fun _ h' =>
        h'.imp_right .inl
    | i + 5, hi, _ => exact absurd hi (by omega)
  done c m0 tk st hco hb := hb

end

/-! ## The dispatch -/

section
variable [Host] {rt : Runtime} {S T off : Nat} {tbs : Nat → BitVec 64} {job : Job} {cell wp : BitVec 64} {σ : RtState}
  {lines : Nat → BitVec 64 × Nat} {o : MachineState} {m : MachineData} {slot priv : BitVec 64 → Prop} {out : Int64}
  {J₀ I stop : MachineState → Prop} {k ka kf kr N : Nat}

/-- The site's facts name no stop, and no cause of a refused request. -/
theorem Site.because {D : Disp} {κ : SrcKind} {y : GJob κ} (h : Site D y) (short : Prop) (stop : MachineState → Prop) : @Site (Host.because short) { D with stop } κ y := by
  have e := h.ok.toStop stop
  because_of h at short

/-- **A dispatch of the gathered pass's job**, from its opening to the end of the site's wait, given its last run. -/
theorem dispatch_last {κ : SrcKind} {y : GJob κ} (hd : DrainSpecMachine rt S cell off)
    (hA : DispatchAt rt S T tbs off job cell σ lines wp o m slot priv out J₀ I stop)
    (hk : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunClosure0.code k)
    (hkr : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.Register.code kr)
    (hka : NativeRustcX64.Placed ProverX64V3Clmul.Std.AllocGlobal2.code ka)
    (hkf : NativeRustcX64.Placed ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code kf) (hgp : y.gp.Ok) (hg : y.gp.g ≤ 18)
    (hfit : y.need ≤ 2 ^ 58) (hroom : rt.budget + 640 ≤ S)
    (hn : y.winLen ≤ 2 ^ 64) (hm : Mapped m.dmem y.w y.winLen)
    (hstop : ∀ st, ClaimStop (ProverX64V3Clmul.Runtime.ReservePcsSeg.growCalls kf) st → stop st)
    (hS : ∀ stk mem, ProverAsm.Runtime.Placed S T stk σ m mem →
      Site (dispOf rt S T tbs off job cell σ lines 0 m slot priv stop stk mem) y ∧
      ∀ (short : Prop) (own : MachineState → Prop), (∀ st, @ClaimStop (Host.because short) (@ProverX64V3Clmul.Runtime.ReservePcsSeg.growCalls (Host.because short) kf) st → own st) →
        @LastRun (Host.because short) k (dispOf rt S T tbs off job cell σ lines 0 m slot priv own stk mem) κ y) :
    Eventually (step1 Host.exe) (fun st => stop st ∨ st.pc = out ∧ I st ∧
      (∃ j, Waited (reg m .rdi) j st.data.dmem) ∧
      (∃ σ' lines', DrainEnd S T job 0 y.eff (CellsLate σ wp T tbs off) rt σ tbs off lines m
        { m with dmem := st.data.dmem } σ' lines') ∧ Woken T wp σ.thr m.dmem st.data.dmem) o := by
  have hC := (ProverX64V3Clmul.Runtime.ReservePcsSeg.growCause (kf := kf)).mono hstop
  have e := there_wp hA.there
  subst e
  obtain ⟨μ, hopen⟩ := hA.opened
  refine (hd T job 0 σ tbs lines (fun γ d => LocalReal
    (dispOf rt S T tbs off job cell σ lines 0 m slot priv stop (fun _ => 0) m.dmem) True y.W (y.Q m.dmem) γ d) slot out
    priv J₀ I (fun short st => @ClaimStop (Host.because short) (@ProverX64V3Clmul.Runtime.ReservePcsSeg.growCalls (Host.because short) kf) st ∨ stop st) μ _ o m hA.pre hA.cellEq hA.rtAt hA.tls hA.cells hA.loc hA.there hA.room hA.entry0 hA.exited0 hopen
    hA.quiet (hC.ok hA.stops) fun short stk mem P => ⟨hA.slots stk mem, ?_⟩).1.mono fun st h => h.imp hC.drain ?_
  · exact @LocalJob.dispatch (Host.because short) _ _ _ _ _ _ _ _ ((hA.restop (hC.ok hA.stops short)).entry stk mem) P
      (@localJob_of_last (Host.because short) _ _ _ _ _ _ _ hk hkr hka hkf ((hS stk mem P).2 short _ fun _ => .inl) ((hS stk mem P).1.because short _) ⟨hroom, hA.cells, hg, hfit⟩ fun _ => .inl)
  · rintro ⟨hpc, hi, ⟨j, -, hw⟩, γ, hγ⟩
    exact ⟨hpc, hi, ⟨j, hw⟩, ⟨γ.rt, drainEnd_of_runs (m' := { m with dmem := st.data.dmem })
      (D := dispOf rt S T tbs off job cell σ lines 0 m slot priv stop (fun _ => 0) m.dmem)
      (GJob.runsLocal hgp hn hm T job.tasks) hγ (fun _ _ => rfl) hA.pre.2.2.2.2.2.2.2.2 hA.there.array.1⟩, hγ.2.1⟩

/-- **A dispatch of the job of a pass that stages a lane-major message.** -/
theorem dispatch_tasks {y : GJob} (hd : DrainSpecMachine rt S cell off)
    (hA : DispatchAt rt S T tbs off job cell σ lines wp o m slot priv out J₀ I stop)
    (hk : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunClosure0.code k)
    (hkr : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.Register.code kr)
    (hka : NativeRustcX64.Placed ProverX64V3Clmul.Std.AllocGlobal2.code ka)
    (hkf : NativeRustcX64.Placed ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code kf) (hT : ∀ short : Prop, @LoopCalls (Host.because short) k N)
    (hL : LaneOk y) (htk : job.tasks = y.gp.step / 8) (hgp : y.gp.Ok) (hg : y.gp.g ≤ 18)
    (hroom : rt.budget + 640 ≤ S) (hN : rt.budget + N ≤ S)
    (hn : y.winLen ≤ 2 ^ 64) (hm : Mapped m.dmem y.w y.winLen)
    (hstop : ∀ st, ClaimStop (ProverX64V3Clmul.Runtime.ReservePcsSeg.growCalls kf) st → stop st)
    (hS : ∀ stk mem, ProverAsm.Runtime.Placed S T stk σ m mem →
      Site (dispOf rt S T tbs off job cell σ lines 0 m slot priv stop stk mem) y) :
    Eventually (step1 Host.exe) (fun st => stop st ∨ st.pc = out ∧ I st ∧
      (∃ j, Waited (reg m .rdi) j st.data.dmem) ∧
      (∃ σ' lines', DrainEnd S T job 0 y.eff (CellsLate σ wp T tbs off) rt σ tbs off lines m
        { m with dmem := st.data.dmem } σ' lines') ∧ Woken T wp σ.thr m.dmem st.data.dmem) o :=
  dispatch_last hd hA hk hkr hka hkf hgp hg (GJob.need_fits hg) hroom hn hm hstop fun stk mem P =>
    ⟨hS stk mem P, fun short own _ => by
      have t := @task_run (Host.because short)
      intro _ _ _ _ _ _ hco S A ht hg' hpl hh
      exact t hk (hT short) ((hS stk mem P).because short own) ⟨hroom, hA.cells, hg, GJob.need_fits hg⟩ hL htk hN hco S A ht hg' hpl hh⟩

end

end

#guard_axioms localJob_of_last
#guard_axioms dispatch_tasks

end ProverX64V3Clmul.Ntt.GatheredRun
