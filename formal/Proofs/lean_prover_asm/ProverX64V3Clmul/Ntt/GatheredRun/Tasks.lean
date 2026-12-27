module

public import ProverX64V3Clmul.Ntt.GatheredRun.Seg1
public import ProverX64V3Clmul.Ntt.GatheredRun.Resize
public import ProverAsm.Runtime.LocalPost
import ProverAsm.Heavy

/-!
# `GatheredPass::run`'s job as a `LocalJob`, from its tasks

A claim runs in 5 segments. Segments 0 to 3 are proved: the entry, the borrow of `SCRATCH`, and the growth of its
lines. The resize of the lines is proved too (`resize_run`). `TaskSpec` states what is left of the closure's code. From
directive 87, with lines enough (`Sized`), the code runs the claim's tasks, gives the borrow back and returns
(`TaskEnd`). That code calls only `memcpy` and the numeric functions, so it ends no segment before the return.

- `seg4`: the last segment, from `ready_run`, `resize_run` and `TaskSpec`.
- `localJob_of_tasks`: the job is a `LocalJob`, given `TaskSpec`.
- `dispatch_tasks`: a dispatch of the job, from its opening to the end of the site's wait.

**`TaskSpec k N`** asks for `N` bytes of stack above the runtime's budget. `GrowOk` asks for 640. So a proof of
`TaskSpec` names the stack of the numeric functions, and the dispatch takes the larger of the two.
-/

namespace ProverX64V3Clmul.Ntt.GatheredRun

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverX64V3Clmul.Runtime ProverX64V3Clmul.Runtime.SegQuiet ProverX64V3Clmul.Runtime.SegAlloc

set_option Elab.async false

@[expose] public section

/-- **At the return of claim `c`**, whose tasks ran from the memory `d` with the lines `line`: the ABI's registers, the
scratch at rest with the same block, memory changed in the claim's footprint only, and the claim's rows. -/
structure TaskEnd [Kraken.Labels] (D : Disp) (y : GJob) (c : Claim) (m0 : MachineData) (γ : Ghost)
    (line : BitVec 64 × Nat) (d : DataMem) (st : MachineState) : Prop where
  pc : st.pc = retOf m0
  rsp : rspOf st.data = rspOf m0 + 8#64
  regs : ∀ g, calleeSaved g = true → reg st.data g = reg m0 g
  df : st.data.df = false
  scr : ScratchAt st.data.dmem (cellOf D c) line
  kept : Kept d st.data.dmem
  same : SameOutside d st.data.dmem (jWr D True y.W c m0 γ)
  rows : ∀ q, y.W c q → st.data.dmem.get? q = (y.eff c D.m.dmem).get? q

/-- **What is left of the closure's code**, placed at `k`: from directive 87 to the return, for a claim with `N`
bytes of stack above the runtime's budget. -/
def TaskSpec [Host] (k N : Nat) : Prop :=
  ∀ (D : Disp) (y : GJob) (c : Claim) (m0 : MachineData) (γ : Ghost) (line : BitVec 64 × Nat) (len : Nat)
    (st : MachineState), Site D y → GrowOk D y → D.rt.budget + N ≤ D.S → (∀ st, AtStop st → D.stop st) →
    ClaimOf D.T D.job.tasks c → Still D y c m0 st.data.dmem → Sized k y m0 (cellOf D c) line len st →
    γ.tok c.worker = lineTok line → GhostOk D.rt D.T γ st.data.dmem → Solid D γ st.data.dmem →
    (∀ q, InWords (γ.tok c.worker) q → RtMem D.σ D.T D.lines D.mem q) →
    Eventually (RunStepIn Host.exe D.rt (jRd D True (fun _ => y.R) y.W c m0 γ) (jWr D True y.W c m0 γ))
      (fun s => D.stop s ∨ TaskEnd D y c m0 γ line st.data.dmem s) st

/-- **All the boundaries**: `Bd`'s first three, `Rest3`, `Rest4`, and the return. -/
def Bounds [Host] (k ka kf : Nat) (D : Disp) (y : GJob) :
    Claim → MachineData → Nat → List (BitVec 64 × Nat) → MachineState → Prop :=
  Bd k D y (fun c m0 i tk st => match i with
    | 0 => Rest3 k ka kf D y c m0 tk st
    | 1 => Rest4 k ka kf D y c m0 tk st
    | _ => st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧
      (∀ g, calleeSaved g = true → reg st.data g = reg m0 g) ∧ st.data.df = false ∧
      ∃ line, ScratchAt st.data.dmem (cellOf D c) line ∧ tk = lineTok line)

end

public section

/-- **The pass's claims run locally** where the window is data memory. -/
theorem GJob.runsLocal {y : GJob} (hgp : y.gp.Ok) (hn : y.winLen ≤ 2 ^ 64) {d : DataMem} (hm : Mapped d y.w y.winLen)
    (T n : Nat) : RunsLocal y.eff y.W T n d :=
  fun cs _ hp => GJob.runClaims_eff hgp hn cs hp d hm

section
variable [Host] {k ka kf kr N : Nat} {D : Disp} {y : GJob}

/-- **`LocalJob.stable`** for all the boundaries. -/
theorem Bounds.stable (h : Site D y) (hG : GrowOk D y) {c : Claim} {m0 : MachineData} {i : Nat}
    {tk : List (BitVec 64 × Nat)} {st : MachineState} {M : DataMem} (hco : ClaimOf D.T D.job.tasks c)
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

/-- **Segment 4**: `LocalJob.walk` from the return of `free` to the claim's return. -/
theorem seg4 (hk : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunClosure0.code k)
    (hka : NativeRustcX64.Placed ProverX64V3Clmul.Std.AllocGlobal2.code ka)
    (hkf : NativeRustcX64.Placed ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code kf) (hT : TaskSpec k N)
    (h : Site D y) (hG : GrowOk D y) (hN : D.rt.budget + N ≤ D.S) (hstop : ∀ st, AtStop st → D.stop st)
    {c : Claim} {m0 : MachineData} {γ : Ghost} {st : MachineState} (hco : ClaimOf D.T D.job.tasks c)
    (r : Rest4 k ka kf D y c m0 (γ.tok c.worker) st) (hg : GhostOk D.rt D.T γ st.data.dmem)
    (hpl : Solid D γ st.data.dmem) (hh : ∀ q, InWords (γ.tok c.worker) q → RtMem D.σ D.T D.lines D.mem q) :
    Eventually (RunStepIn Host.exe D.rt (jRd D True (fun _ => y.R) y.W c m0 γ) (jWr D True y.W c m0 γ))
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
  refine Eventually.monoR (hT D y c m0 γ line len s h hG hN hstop hco S R ht (move _ hK hW)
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

/-- **The gathered pass's job is a `LocalJob`**, given what is left of its code. -/
theorem localJob_of_tasks (hk : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunClosure0.code k)
    (hkr : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.Register.code kr)
    (hka : NativeRustcX64.Placed ProverX64V3Clmul.Std.AllocGlobal2.code ka)
    (hkf : NativeRustcX64.Placed ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code kf) (hT : TaskSpec k N)
    (h : Site D y) (hG : GrowOk D y) (hN : D.rt.budget + N ≤ D.S) (hstop : ∀ st, AtStop st → D.stop st) :
    LocalJob D True False (fun _ => y.R) y.W (y.Q D.m.dmem) (fun _ => 5) (Bounds k ka kf D y) where
  pos _ := Nat.succ_pos 4
  apart _ _ _ _ hap _ hq := GJob.claim_apart h.winNw (fun q hq => (h.winOff q hq).1) hap hq
  bytes _ _ _ hq := h.use hq
  fixed _ q _ hq := (h.winOff q hq.win).2
  frame _ _ _ _ _ hQ hag := hQ.frame fun q hq => hag q (.inr (.inl hq))
  start _ _ _ _ hp hstk _ hm _ hl := Bd.start hp hstk hm hl
  stable _ _ _ _ _ _ hco hb hm hk' hag := Bounds.stable h hG hco hb hm hk' hag
  walk c m0 i γ st hco hi hb hg hstk hpl htok _ _ _ := by
    match i, hi, hb with
    | 0, _, hb =>
      exact (seg0 hk h id (show 1 ≠ 5 by decide) hco hb hg hpl).monoR fun _ h' => .inr (.inr (.inr (.inr h')))
    | 1, _, hb =>
      exact (seg1 hk hkr h id (show 2 ≠ 5 by decide) hco hb hg hpl).monoR fun _ h' =>
        .inr (h'.imp_right fun h' => .inr (.inr h'))
    | 2, _, ⟨r, a⟩ =>
      exact (seg2 hk hka hkf h hG id (show 3 ≠ 5 by decide) (fun _ _ h' => h') hco r a hg hpl htok).monoR
        fun _ h' => .inr (h'.imp_right fun h' => .inr (.inr h'))
    | 3, _, hb =>
      exact (seg3 hka hkf h hG hstop id (show 4 ≠ 5 by decide) (fun _ _ h' => h') hco hb hg hpl htok).monoR
        fun _ h' => h'.imp_right fun h' => h'.imp_right .inl
    | 4, _, hb => exact (seg4 hk hka hkf hT h hG hN hstop hco hb hg hpl htok).monoR fun _ h' =>
        h'.imp_right .inl
    | i + 5, hi, _ => exact absurd hi (by omega)
  done c m0 tk st hco hb := hb

end

/-! ## The dispatch -/

section
variable [Host] {rt : Runtime} {S T off : Nat} {tbs : Nat → BitVec 64} {job : Job} {cell wp : BitVec 64} {σ : RtState}
  {lines : Nat → BitVec 64 × Nat} {o : MachineState} {m : MachineData} {slot priv : BitVec 64 → Prop} {out : Int64}
  {J₀ I stop : MachineState → Prop} {k ka kf kr N : Nat} {y : GJob}

/-- **A dispatch of the gathered pass's job**, from its opening to the end of the site's wait. -/
theorem dispatch_tasks (hd : DrainSpecMachine rt S cell off)
    (hA : DispatchAt rt S T tbs off job cell σ lines wp o m slot priv out J₀ I stop)
    (hk : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunClosure0.code k)
    (hkr : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.Register.code kr)
    (hka : NativeRustcX64.Placed ProverX64V3Clmul.Std.AllocGlobal2.code ka)
    (hkf : NativeRustcX64.Placed ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code kf) (hT : TaskSpec k N)
    (hgp : y.gp.Ok) (hg : y.gp.g ≤ 18) (hroom : rt.budget + 640 ≤ S) (hN : rt.budget + N ≤ S)
    (hn : y.winLen ≤ 2 ^ 64) (hm : Mapped m.dmem y.w y.winLen) (hstop : ∀ st, AtStop st → stop st)
    (hS : ∀ stk mem, ProverAsm.Runtime.Placed S T stk σ m mem →
      Site (dispOf rt S T tbs off job cell σ lines 0 m slot priv stop stk mem) y) :
    Eventually (step1 Host.exe) (fun st => stop st ∨ st.pc = out ∧ I st ∧
      (∃ j, Waited (reg m .rdi) j st.data.dmem) ∧
      (∃ σ' lines', DrainEnd S T job 0 y.eff (CellsLate σ wp T tbs off) rt σ tbs off lines m
        { m with dmem := st.data.dmem } σ' lines') ∧ Woken T wp σ.thr m.dmem st.data.dmem) o := by
  have e := there_wp hA.there
  subst e
  obtain ⟨μ, hopen⟩ := hA.opened
  refine (hd T job 0 σ tbs lines (fun γ d => LocalReal
    (dispOf rt S T tbs off job cell σ lines 0 m slot priv stop (fun _ => 0) m.dmem) True y.W (y.Q m.dmem) γ d) slot out
    priv J₀ I stop μ _ o m hA.pre hA.cellEq hA.rtAt hA.tls hA.cells hA.loc hA.there hA.room hA.entry0 hA.exited0 hopen
    hA.quiet hA.stops fun stk mem P => ⟨hA.slots stk mem, ?_⟩).mono fun st h => h.imp_right ?_
  · exact LocalJob.dispatch (hA.entry stk mem) P
      (localJob_of_tasks hk hkr hka hkf hT (hS stk mem P) ⟨hroom, hA.cells, hg⟩ hN hstop)
  · rintro ⟨hpc, hi, ⟨j, -, hw⟩, γ, hγ⟩
    exact ⟨hpc, hi, ⟨j, hw⟩, ⟨γ.rt, drainEnd_of_runs (m' := { m with dmem := st.data.dmem })
      (D := dispOf rt S T tbs off job cell σ lines 0 m slot priv stop (fun _ => 0) m.dmem)
      (GJob.runsLocal hgp hn hm T job.tasks) hγ (fun _ _ => rfl) hA.pre.2.2.2.2.2.2.2.2⟩, hγ.2⟩

end

end

#guard_axioms localJob_of_tasks
#guard_axioms dispatch_tasks

end ProverX64V3Clmul.Ntt.GatheredRun
