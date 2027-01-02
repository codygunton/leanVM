module

public import ProverX64V3Clmul.Pool.SegRun.Dispatch
public meta import Lean.Elab.Tactic
public import ProverX64V3Clmul.Pool.SegRun.ColdCode
public import ProverX64V3Clmul.Runtime.FirstRun
public import ProverX64V3Clmul.Execute.SegRun.Top.LaunchFence
public import ProverX64V3Clmul.Runtime.CutHost
public meta import Bridge.ProverX64V3Clmul.Code.Pool.ParallelDrain
import ProverX64V3Clmul.Runtime.BodyOff
import ProverAsm.Heavy
public meta import ProverX64V3Clmul.Pool.SegRun.ColdCode
public meta import ProverAsm.Runtime.X64.PlacedBut
public meta import ProverX64V3Clmul.Runtime.BodyOff

/-!
# The segments' dispatch of `segments::run`, on one execution (x86-64)

- **`JobInstance`**: the premise on the job: each publication of it is an instance of `drain`'s contract with the contract's premises. No run of the dispatch is in it;
- **`seg_first`**: from the dispatch lock to directive 2131. Each place before at 2131 is inside the dispatch;
- **`seg_dispatch_first`**: from 2006, with a pool.
-/

namespace ProverX64V3Clmul.Pool.SegRun

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.DispKit
open ProverX64V3Clmul.Execute.SegmentsRun (code)
open ProverX64V3Clmul.Pool.FinishCall
open ProverAsm.Runtime.Spawn (Answers)

@[expose] public section

/-- **The job is one that the pool can run**, with the stops `stop` of its claims: at each publication of it, the site's dispatch is an instance `x` of `drain`'s contract with the contract's premises (so the claims are safe), and the end that the contract names for `x` gives the job's end `End`, or a claim stopped.
It is a premise on the claims alone: no run of the dispatch is in it. The prover's claims have it at each launch. -/
def JobInstance [Host] (F : SiteG) (rt : Runtime) (j : PassJob) (lo : Nat) (e : DataMem) (End : MachineData → DataMem → RtState → (Nat → BitVec 64 × Nat) → Prop) (stop : MachineState → Prop) : Prop :=
  ∀ {o : MachineState} {m : MachineData} {slot priv : BitVec 64 → Prop} {out : Int64} {J₀ I : MachineState → Prop}, F.Pub j lo e m.dmem → rspOf m = F.R - 8#64 → reg m .rdi = F.p →
    DispatchAt rt F.Sd F.T F.tbs F.off (F.jobOf j) F.cell F.σ F.lines F.wp o m slot priv out J₀ I stop →
    (∀ stk mem, JobOk (dispOf rt F.Sd F.T F.tbs F.off (F.jobOf j) F.cell F.σ F.lines 0 m slot priv stop stk mem) j.J (fun _ ↦ j.Rd) j.W) →
    ∃ x : DrainInstance, x.o = o ∧ x.J = J₀ ∧ DrainPremises rt F.Sd F.cell F.off x ∧
      ∀ st, DrainEnd x st → stop st ∨ st.pc = out ∧ I st ∧ (∃ i, Waited (reg m .rdi) i st.data.dmem) ∧
        (∃ σ' l', F.JobStep rt j m st.data.dmem σ' l' ∧ End m st.data.dmem σ' l') ∧ Woken F.T F.wp F.σ.thr m.dmem st.data.dmem

/-- From here a path comes to 2131, with the cuts of the walks to the pool's setup. -/
def near2131 : List Nat := List.range' 2066 66

end

theorem near2131_cold : fenceOk 2131 code coldJt coldCuts near2131 = true := by heavy_decide
theorem near2131_ret : fenceOk 2131 code coldJt [2028] near2131 = true := by heavy_decide
theorem near2131_warm : fenceOk 2131 code jt cuts [2131] = true := by heavy_decide
theorem near2028_warm : fenceOk 2028 code jt cuts (List.range' 2024 5) = true := by heavy_decide
theorem near2028_cold : fenceOk 2028 code coldJt coldCuts [2028] = true := by heavy_decide
theorem near2028_ret : fenceOk 2028 code coldJt [2028] [2028] = true := by heavy_decide

public section

@[expose, instance_reducible] def fence2131Cold : FenceAt 2131 code coldJt coldCuts := ⟨near2131, near2131_cold, Execute.SegRun.Top.code_noInd⟩
@[expose, instance_reducible] def fence2131Ret : FenceAt 2131 code coldJt [2028] := ⟨near2131, near2131_ret, Execute.SegRun.Top.code_noInd⟩
@[expose, instance_reducible] def fence2131 : FenceAt 2131 code jt cuts := ⟨[2131], near2131_warm, Execute.SegRun.Top.code_noInd⟩
@[expose, instance_reducible] def fence2028 : FenceAt 2028 code jt cuts := ⟨List.range' 2024 5, near2028_warm, Execute.SegRun.Top.code_noInd⟩
@[expose, instance_reducible] def fence2028Cold : FenceAt 2028 code coldJt coldCuts := ⟨[2028], near2028_cold, Execute.SegRun.Top.code_noInd⟩
@[expose, instance_reducible] def fence2028Ret : FenceAt 2028 code coldJt [2028] := ⟨[2028], near2028_ret, Execute.SegRun.Top.code_noInd⟩

end

/-- The checker's run does not read what is at the directive 2131: it is data there. -/
private theorem check_but (n : Nat) : Open.check segWin.cert segWin.fin (code.set 2131 (dataOf n)) (headOf segWin.cert segWin.opn) 60 segWin.opn (Open.openSt .rbp [] segWin.cert) = true := by
  run_tac do
    let g ← Lean.Elab.Tactic.getMainGoal
    let some (t, _, r) := (← g.getType).eq? | Lean.throwError "an equation"
    g.assign (Lean.mkApp2 (.const ``Eq.refl [1]) t r)

theorem code_2131 : ∃ i, code[2131]? = some (.instr i) := by
  have h : (match code[2131]? with | some (.instr _) => true | _ => false) = true := by heavy_decide
  split at h
  · next i hi => exact ⟨i, hi⟩
  · cases h

private theorem code_2130 : ∃ i, code[2130]? = some (.instr i) := by
  have h : (match code[2130]? with | some (.instr _) => true | _ => false) = true := by heavy_decide
  split at h
  · next i hi => exact ⟨i, hi⟩
  · cases h

theorem code_2028 : ∃ i, code[2028]? = some (.instr i) := by
  have h : (match code[2028]? with | some (.instr _) => true | _ => false) = true := by heavy_decide
  split at h
  · next i hi => exact ⟨i, hi⟩
  · cases h

private theorem drain_apart : ([ProverX64V3Clmul.Pool.ParallelDrain.code].all fun G ↦ apart G code) = true := by heavy_decide

private theorem site_2131 : siteOk code 2131 = true := by heavy_decide

private theorem drain_site : siteOk ProverX64V3Clmul.Pool.ParallelDrain.code 0 = true := by heavy_decide

private theorem drain_zero : ProverX64V3Clmul.Pool.ParallelDrain.code[0]? = some (.label drainLabel) := by
  have h : (match ProverX64V3Clmul.Pool.ParallelDrain.code[0]? with | some (Kraken.Directive.label l) => l == drainLabel | _ => false) = true := by heavy_decide
  split at h
  · next l hl => rw [hl, eq_of_beq h]
  · cases h

/-- Two directives with an instruction between them, or at the first, are not at one address. -/
private theorem addr_between [Host] {a b c : Nat} (hz : 0 < Host.layout.size c) (h1 : a ≤ c) (h2 : c < b) : Host.addrOf a ≠ Host.addrOf b := fun e ↦ by
  obtain ⟨d, hc⟩ : ∃ d, Host.prog[c]? = some d := by
    cases hd : Host.prog[c]? with
    | some d => exact ⟨d, rfl⟩
    | none => simp [Kraken.Layout.size, hd] at hz
  have hc : Host.exe.program[c]? = some {directive := d, size := Host.layout.size c} := by rw [Host.exe_getElem?, hc]; rfl
  have g1 := Host.sizeBefore_eq_of_addrOf_eq e
  have g2 := Host.exe.sizeBefore_mono h1
  have g3 := Host.exe.sizeBefore_mono (Nat.le_succ c)
  have g5 := Host.exe.sizeBefore_mono (Nat.succ_le_of_lt h2)
  have h4 : Host.exe.sizeBefore (c + 1) = Host.exe.sizeBefore c := by simp only [Nat.succ_eq_add_one] at g3 g5; omega
  grind

private theorem size_at [Host] {k c : Nat} (hp : Placed code k) {i : Instr} (hi : code[c]? = some (.instr i)) : 0 < Host.layout.size (k + c) := by
  have hc : c < code.length := (List.getElem?_eq_some_iff.1 hi).1
  exact instr_size_pos (((List.isInfixAt_iff_getElem?.1 hp.1 c hc).trans (List.getElem?_eq_getElem hc).symm).trans hi)

public section

variable [H : Host] {k kd : Nat} {F : SiteG} {rt : Runtime}

/-- **The window of the segments' dispatch opens, and none of its states is at 2131.** -/
theorem win_opens (hp : Placed code k) (hd : Placed ProverX64V3Clmul.Pool.ParallelDrain.code kd) (he : Host.library.entry (Kraken.label! "syscall")) (o : MachineState) :
    F.Opens segWin k rt (fun s ↦ s.pc ≠ Host.addrOf (k + 2131)) o := fun slot hK hpc hs hb hal hF hshut ↦ by
  classical
  obtain ⟨i1, h1⟩ := code_2131
  obtain ⟨i0, h0⟩ := code_2130
  have z1 := size_at hp h1
  have z0 := size_at hp h0
  have get : ∀ j d, code[j]? = some d → Host.prog[k + j]? = some d := fun j d h ↦ by
    have hj := (List.getElem?_eq_some_iff.1 h).1
    exact ((List.isInfixAt_iff_getElem?.1 hp.1 j hj).trans (List.getElem?_eq_getElem hj).symm).trans h
  have only : ∀ j, Host.addrOf (k + j) = Host.addrOf (k + 2131) → j = 2131 := fun j e ↦ by
    rcases Nat.lt_trichotomy j 2131 with h | h | h
    · exact absurd e (addr_between (c := k + 2130) z0 (by omega) (by omega))
    · exact h
    · exact absurd e.symm (addr_between (c := k + 2131) z1 (Nat.le_refl _) (by omega))
  let M := AtBad (· = Host.addrOf (k + 2131))
  have hlen : 2131 < code.length := (List.getElem?_eq_some_iff.1 h1).1
  have hfrag : @Quiet.Frag (H.mask M) (code.set 2131 (dataOf (Host.layout.size (k + 2131)))) k := by
    refine @Quiet.Frag.mk (H.mask M) _ _ (fun j d h ↦ ?_) fun j l h ↦ ?_
    · rw [show @Host.prog (H.mask M) = _ from rfl, maskProg_getElem?]
      by_cases hj : j = 2131
      · subst hj
        rw [List.getElem?_set_self hlen] at h
        rw [get _ _ h1, ← h]
        show some (maskAt M _ _ _) = _
        rw [maskAt, if_pos ⟨rfl, z1⟩]
      · rw [List.getElem?_set_ne (Ne.symm hj)] at h
        rw [get _ _ h]
        show some (maskAt M _ _ _) = _
        rw [maskAt, if_neg fun e ↦ hj (only _ e.1)]
    · by_cases hj : j = 2131
      · subst hj
        rw [List.getElem?_set_self hlen] at h
        cases h
      · rw [List.getElem?_set_ne (Ne.symm hj)] at h
        rw [mask_addrOf, mask_inst]
        exact hp.label h
  have hK' : @Open.Ctx.Ok (H.mask M) (F.openCtx segWin.cert o.data) := by rw [mask_inst]; exact hK
  have no : ∀ {o : Nat} {P : Prop}, o ∈ segWin.cert.rd → P := fun ho ↦ by rw [segWin.rd] at ho; exact absurd ho List.not_mem_nil
  have nw : ∀ {o : Nat} {P : Prop}, o ∈ segWin.cert.wr → P := fun ho ↦ by rw [segWin.wr] at ho; exact absurd ho List.not_mem_nil
  have q := @Open.quietOpen_view (H.mask M) _ _ _ _ (F.openCtx segWin.cert o.data) _ hfrag hK' rt F.Sd segWin.opn _ F.σ slot (fun _ ↦ False) o (check_but _) segWin.fixed (by rw [hpc, mask_addrOf]) hs rfl rfl hb hal hF (fun q ⟨_, ho, _⟩ ↦ no ho)
    (fun q ↦ ⟨False.elim, fun ⟨_, ho, _⟩ ↦ nw ho⟩) hshut
  have q := opening_unmask q
  have hvr := Open.viewRegs_get (K := F.openCtx segWin.cert o.data) (fin := segWin.fin) o.data.regs
  have sv := @Open.saved_of (H.mask M) ((F.openCtx segWin.cert o.data).seen segWin.fin (Host.addrOf (k + segWin.cert.call + 1)) o.data) segWin.fin (code.set 2131 (dataOf (Host.layout.size (k + 2131)))) k (headOf segWin.cert segWin.opn) 60
    (by rw [show reg ((F.openCtx segWin.cert o.data).view segWin.fin (Host.addrOf (k + segWin.cert.call + 1)) o.data) .rdi = F.p from hvr.1]; exact hal) hvr.1 hvr.2.1
  rw [mask_inst] at sv
  simp only [mask_addrOf] at q
  refine ⟨_, _, q, ?_, sv⟩
  rintro s ⟨n, hP⟩ hs'
  rcases hP with hA | ⟨hok, -, hpc', -⟩ | ⟨-, -, hA⟩
  · have e : s.pc = Host.addrOf (kd + 0) := by
      rw [show s.pc = _ from hA.pc, mask_inst]
      exact hd.label drain_zero
    have hO := (backOff_cut (bodies := [ProverX64V3Clmul.Pool.ParallelDrain.code]) hp h1 rfl site_2131 drain_apart).code _ (List.mem_cons_self ..) kd hd
    obtain ⟨j, -, -, hj, hz, e'⟩ := site_in drain_site hd
    exact hO ⟨j, hj, hz, by rw [← hs', e]; exact e'⟩
  · rw [mask_addrOf] at hpc'
    obtain rfl := only _ (hpc'.symm.trans hs')
    rename_i n _ _ _
    cases n with
    | zero => exact Bool.false_ne_true hok
    | succ n =>
      unfold Open.ok at hok
      rw [if_neg fun h ↦ absurd h.1 (by decide)] at hok
      unfold Open.step at hok
      rw [List.getElem?_set_self hlen] at hok
      simp [dataOf] at hok
  · have e : s.pc = Kraken.label! "syscall" := by
      rw [show s.pc = _ from hA.pc, mask_inst]
    exact instr_noLib hp h1 (hs' ▸ e ▸ he)

private theorem wake_up {S S' : Nat} (hle : S ≤ S') (h : Answers (Kraken.label! "syscall") (fun m ↦ FutexWakePre S m ∧ CallRule m) fun m m' ↦ NoEffectPost S m m' ∧ m'.df = false) :
    Answers (Kraken.label! "syscall") (fun m ↦ FutexWakePre S' m ∧ CallRule m) fun m m' ↦ NoEffectPost S' m m' ∧ m'.df = false := fun m ⟨⟨a, hm⟩, hc⟩ hb t ht ↦
  have ⟨h1, h2, ⟨so, sv⟩, hd⟩ := h m ⟨⟨StackOk.down a hle, hm⟩, hc⟩ hb t ht
  ⟨h1, h2, ⟨ProverAsm.Runtime.SameOutside.mono so fun _ ↦ scratch_mono' a hle, sv⟩, hd⟩

/-- **The segments' dispatch from the dispatch lock to 2131, on one execution** (`seg_pass`): each place before at 2131 is inside the dispatch. `C`: the lock after a warm head (`segCode`) or after the pool's setup (`segCodeCold`). -/
theorem seg_first {C : PassCode} (hC : C = segCode ∨ C = segCodeCold) {S Sw i : Nat} {tb : BitVec 64} {r : Nat → MachineState} (hr : Trace r) (hb : (r 0).data.fsBase = Host.tp) (L : LibraryAnswers rt rt.budget tb) (hd : Placed ProverX64V3Clmul.Pool.ParallelDrain.code kd)
    (hdr : DrainSpecMachine rt F.Sd F.cell F.off) (hS : S ≤ F.Sd) (hSw : F.Sd ≤ Sw) (hp : Placed code k) (hbud : rt.budget ≤ F.Sd) (h : F.PassCtx rt) (hT : 2 ≤ F.T)
    (hwit : WordAt F.d (F.R + BitVec.ofNat 64 64) 8 F.it.toNat) {n : Nat} {J Rd Wr : BitVec 64 → Prop} {W : Claim → BitVec 64 → Prop}
    (hn : WordAt F.d (F.R + BitVec.ofNat 64 72) 8 n) (hj : F.JobPreWide (segJob n J Rd Wr W))
    {End : MachineData → DataMem → RtState → (Nat → BitVec 64 × Nat) → Prop} {stop : MachineState → Prop} (hst : StopsOk stop)
    (hrun : ∀ e, Kept F.d e → SameOutside F.d e (InRange F.it 1) → JobInstance F rt (segJob n J Rd Wr W) 16 e End stop)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + C.lock.start)) (hrsp : reg st.data .rsp = F.R) (hdf : st.data.df = false)
    (hk1 : Kept F.d st.data.dmem) (hs1 : SameOutside F.d st.data.dmem (InRange F.it 1)) :
    Way rt S Sw F.cell F.off r i (Host.addrOf (k + 2131)) (fun st' ↦ stop st' ∨ (st'.pc = Host.addrOf (k + 2131) ∧ SegOut F rt (segJob n J Rd Wr W) End (reg st.data .rbx) st'.data)) st := by
  obtain ⟨i1, h1⟩ := code_2131
  have ha : ¬ Host.library.entry (Host.addrOf (k + 2131)) := instr_noLib hp h1
  have hbut := placedBut_mask hp h1 rfl
  have he := L.entries (Kraken.label! "syscall") (by simp)
  have walk : ∀ b, b ≠ 2131 → WalkIn (Way rt S Sw F.cell F.off r i (Host.addrOf (k + 2131))) code k jt cuts b := fun b hne ↦
    Way.walk (F := fence2131) hr hb ha hbut fun hin ↦ hne (List.mem_singleton.1 hin)
  have z : ∀ s : MachineState, s.pc = Host.addrOf (k + 2054) → s.pc ≠ Host.addrOf (k + 2131) := fun s e e' ↦ by
    obtain ⟨i0, h0⟩ := code_2130
    exact absurd (e.symm.trans e') (addr_between (c := k + 2130) (size_at hp h0) (by omega) (by omega))
  have go : ∀ e, Kept F.d e → SameOutside F.d e (InRange F.it 1) →
      F.JobRunsBy (Way rt S Sw F.cell F.off r i (Host.addrOf (k + 2131))) (fun s ↦ s.pc ≠ Host.addrOf (k + 2131)) rt (segJob n J Rd Wr W) 16 e End stop := fun e h1 h2 o m slot priv out J₀ I ho hJ P g1 g2 hDA hok ↦ by
    obtain ⟨x, hxo, hxJ, hpre, hend⟩ := hrun e h1 h2 P g1 g2 hDA hok
    intro l₀ hl₀ e₀
    obtain ⟨j, j1, j2, j3⟩ := dispatch_trace hpre hS hSw hdr he (fun _ h ↦ wake_up h L.wake) hr hb (p := l₀) (e₀.trans hxo.symm)
    refine ⟨j, j1, hend _ j2, fun l k1 k2 k3 ↦ ?_⟩
    rcases Nat.eq_or_lt_of_le k1 with rfl | k1
    · exact absurd (e₀ ▸ k3) ho
    · exact (j3 l k1 k2).elim (fun h ↦ absurd k3 (hJ _ (hxJ ▸ h))) (InDispatch.from_le hl₀)
  rcases hC with rfl | rfl
  · exact seg_passBy segCode ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ Way.kit (walk 2024 (by decide)) (walk 2083 (by decide)) (walk 2128 (by decide)) (win_opens hp hd he) z hp hbud h hT hwit hn hj go hpc hrsp hdf hk1 hs1 hst
  · exact seg_passBy segCodeCold ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ Way.kit (walk 2028 (by decide)) (walk 2083 (by decide)) (walk 2128 (by decide)) (win_opens hp hd he) z hp hbud h hT hwit hn hj go hpc hrsp hdf hk1 hs1 hst

/-- **The segments' dispatch with a pool, on one execution** (`seg_dispatch_in` with two threads or more): from 2006 to the first arrival at 2131 outside the dispatch, or a claim's stop. -/
theorem seg_dispatch_first {S Sw i : Nat} {tb : BitVec 64} {r : Nat → MachineState} (hr : Trace r) (hb : (r 0).data.fsBase = Host.tp) (L : LibraryAnswers rt rt.budget tb) (hd : Placed ProverX64V3Clmul.Pool.ParallelDrain.code kd)
    (hdr : DrainSpecMachine rt F.Sd F.cell F.off) (hS : S ≤ F.Sd) (hSw : F.Sd ≤ Sw) (hp : Placed code k) (hbud : rt.budget ≤ F.Sd) (h : F.PassCtx rt) (hT : 2 ≤ F.T) (hit : WordAt F.d F.it 1 0)
    (hwit : WordAt F.d (F.R + BitVec.ofNat 64 64) 8 F.it.toNat) {n : Nat} {J Rd Wr : BitVec 64 → Prop} {W : Claim → BitVec 64 → Prop}
    (hn : WordAt F.d (F.R + BitVec.ofNat 64 72) 8 n) (hj : F.JobPreWide (segJob n J Rd Wr W))
    {End : MachineData → DataMem → RtState → (Nat → BitVec 64 × Nat) → Prop} {stop : MachineState → Prop} (hst : StopsOk stop)
    (hrun : ∀ e, Kept F.d e → SameOutside F.d e (InRange F.it 1) → JobInstance F rt (segJob n J Rd Wr W) 16 e End stop)
    (hpc : (r i).pc = Host.addrOf (k + 2006)) (hrsp : reg (r i).data .rsp = F.R) (hdf : (r i).data.df = false) (hmem : (r i).data.dmem = F.d) :
    FirstBack rt S Sw F.cell F.off r i (Host.addrOf (k + 2131)) fun st' ↦ stop st' ∨ (st'.pc = Host.addrOf (k + 2131) ∧ SegOut F rt (segJob n J Rd Wr W) End (reg (r i).data .rbx) st'.data) := by
  obtain ⟨i1, h1⟩ := code_2131
  refine Way.firstBack (Way.kit.bind (seg_head Way.kit (Way.walk (F := fence2131) hr hb (instr_noLib hp h1) (placedBut_mask hp h1 rfl) (by decide)) (headPlace h) hit hwit hpc hrsp hmem) fun st1 ⟨hpc1, hrsp1, hdf1, hbx1, hk1, hs1⟩ ↦ ?_)
  rcases hpc1 with ⟨hpc1, -⟩ | ⟨-, hT'⟩
  swap
  · exact absurd hT (Nat.not_le.2 hT')
  rw [← hbx1]
  exact seg_first (.inl rfl) hr hb L hd hdr hS hSw hp hbud h hT hwit hn hj hst hrun hpc1 hrsp1 (hdf1.trans hdf) hk1 hs1

end

end ProverX64V3Clmul.Pool.SegRun

#guard_axioms ProverX64V3Clmul.Pool.SegRun.seg_first
#guard_axioms ProverX64V3Clmul.Pool.SegRun.seg_dispatch_first
