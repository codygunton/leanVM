module

public import ProverX64V3Clmul.Ntt.WithMessage.Pool
public import ProverX64V3Clmul.Ntt.DeepMsg.AloneEnd
public import ProverX64V3Clmul.Ntt.Transform.LoRoom
public import ProverX64V3Clmul.Ntt.Transform.DiSite
import all ProverX64V3Clmul.Ntt.WithMessage.Walks
import ProverAsm.Heavy

/-!
# `DeepPass::with_message`: the job on the caller's own thread

From 181 to 188, with one task alone or one thread alone.

- `inline_enter`: from 181 to the closure's entry (`AtLone`). `lone_clear`: from its return (186) to 188.
- `AtLone.run`: what `msg_alone` needs. `AtLone.settled`: what the call leaves. `lone_run`: the whole path.
-/

namespace ProverX64V3Clmul.Ntt.WithMessage

open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters
open ProverAsm.Runtime hiding Buf
open ProverAsm.Contract.Commit ProverAsm.Contract.Commit.TransformJobs
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.DispKit
open ProverX64V3Clmul.Ntt.DeepPassWithMessage (code)
open ProverX64V3Clmul.Ntt.DeepMsg (MsgAt MsgRun MsgFin Alone msg_alone)
open ProverX64V3Clmul.Ntt.Deep (firsts)
open ProverX64V3Clmul.Runtime (wroteAt keepsOff)

set_option Elab.async false

@[expose] public section

/-- The sink's places and blocks. -/
abbrev WCall.part [Kraken.Labels] (c : WCall) : SinkParts Unit :=
  siteParts Unit c.Ss c.a.sink c.j c.J (dispatchRo c.T) c.H 0 c.k c.blk

/-- The claim of all tasks. -/
abbrev WCall.claim (c : WCall) : Claim := ⟨0, c.tasks, 0⟩

/-- **The dispatch of one worker** for the closure, entered at `e` with `S` bytes of stack. -/
abbrev WCall.lone [Kraken.Labels] (c : WCall) (Stp : MachineState → Prop) (S : Nat) (σ' : RtState) (e : MachineData) : Disp :=
  loneDisp c.rt S c.sc.tbs c.sc.off c.job c.cell σ' c.sc.lines e Stp

/-- **At the closure's entry**, called from this thread. -/
structure AtLone [Host] (c : WCall) (k : Nat) (σ' : RtState) (e : MachineData) : Prop where
  ret : retOf e = Host.addrOf (k + 186)
  rsp : rspOf e = c.base + 8#64
  rdi : reg e .rdi = c.fr 128
  rsi : reg e .rsi = 0
  rdx : reg e .rdx = BitVec.ofNat 64 c.tasks
  rbp : reg e .rbp = c.it
  df : e.df = false
  mid : Mid c σ' e.dmem
  body : Body c e.dmem

/-- What the run leaves of the runtime, for the caller's workers. -/
def Back [Host] (c : WCall) (σ' : RtState) (e : MachineData) (σ2 : RtState) (ls2 : Nat → BitVec 64 × Nat) (st : MachineData) :
    Prop :=
  RtStep c.rt c.T c.sc.tbs c.sc.off σ' c.sc.lines σ2 ls2 e st ∧ NewLiveIn σ' σ2 c.T c.sc.lines ls2 (c.H st.dmem) ∧
    HoleKept e st ∧ KeptOff (RtMem σ' c.T c.sc.lines e.dmem) e.dmem st.dmem ∧
      JobHeap σ2 c.T c.sc.tbs c.sc.off ls2 c.H st.dmem

/-- The leaf at the call of the closure. -/
def inlineGood (lf : Leaf) : Bool :=
  decide (lf.stop = .call closureLabel 186) && decide (lf.S.reg .rsp = some (.ptr 0 8)) &&
    decide (lf.S.reg .rdi = some (.ptr 0 128)) && decide (lf.S.reg .rsi = some (.lit 0)) &&
    decide (lf.S.reg .rdx = some (.reg .r15)) && decide (lf.S.reg .rbp = some (.reg .rbp)) &&
    ProverX64V3Clmul.Trace.writesIn [0] lf.S && keepsOff 0 304 [(8, 16)] lf.S.mem

/-- The leaf after `IN_TASK` is cleared. -/
def clearGood (lf : Leaf) : Bool :=
  decide (lf.stop = .at 188) && decide (lf.S.reg .rsp = some (.ptr 0 16)) &&
    ProverX64V3Clmul.Trace.writesIn [1] lf.S && wroteAt 1 0 1 (.lit 0) lf.S.mem

end

public section

section
variable [Kraken.Labels] {c : WCall} {StpS : MachineState → Prop} {Bad : BitVec 64 → Prop} {exe : Executable} {σ' : RtState}
  {d : DataMem} {q : BitVec 64}

theorem Mid.job_eq (h : Mid c σ' d) (p : c.Pre StpS Bad exe) (hC : c.j.Composes c.J c.H)
    (hq : JobByte c.J c.H c.m0.dmem q) : d.get? q = c.m0.dmem.get? q := by
  have S0 := p.sinkStart (P := c.part) rfl rfl rfl
  obtain ⟨o1, o2, -, -⟩ := p.given_off (.inl hq)
  exact h.far o1 (S0.job q hq).1.1 (p.job_some hC hq) o2

omit [Kraken.Labels] in
/-- A mapped byte off the runtime's is none that it may take. -/
theorem not_took (h1 : ¬ c.σ.own q) (h2 : (c.m0.dmem.get? q).isSome) : ¬ c.Took q := fun hx =>
  hx.elim h1 (ProverAsm.Runtime.not_none_of_some h2)

/-- A byte off the runtime's and off the scratches. -/
theorem Mid.offRt (h : Mid c σ' d) (h0 : 0 < c.T) (h1 : ¬ c.Took q) (h2 : GotApart q 1) (h3 : ¬ InRegions (c.sc.regions c.T) q) :
    OffRt σ' 1 c.sc.tbs c.sc.off c.sc.lines q :=
  ⟨fun hx => h1 (h.own q hx), h2, fun i hi hx => by
    have hi : i < c.T := by omega
    exact h3 (hx.elim (cell_region hi) (line_region hi))⟩

end

section
variable [Host] {c : WCall} {StpS Stp : MachineState → Prop} {Bad : BitVec 64 → Prop} {k S : Nat} {σ' : RtState}
  {sh : MachineState} {e : MachineData} {q : BitVec 64}

/-- The frame's environment. -/
theorem frame_wf (p : c.Pre StpS Bad Host.exe) (hS : 296 ≤ c.S) {d : MachineData} {ret : BitVec 64} (M : Mid c σ' d.dmem) :
    (Env.ofMachine d [(c.base, 304)] (fun _ => 0) ret).WFRo := by
  have hb := base_toNat p hS
  obtain ⟨g1, g2, g3⟩ := p.geo
  refine Env.wf_of_ro ⟨⟨fun i hi => ?_, by
    unfold NoWrap
    show c.base.toNat + 304 ≤ 2 ^ 64
    omega⟩, trivial⟩ fun r r' b b' n n' _ hne h1 h2 => ?_
  · have hs := (p.fr_stk hS hi).1
    exact M.kept _ (p.stk_took hs) (p.stk_some hs)
  · have hr1 : r < 1 := (List.getElem?_eq_some_iff.mp h1).1
    have hr2 : r' < 1 := (List.getElem?_eq_some_iff.mp h2).1
    exact absurd (by omega) hne

/-- **From 181 to the closure's entry.** -/
theorem inline_enter (p : c.Pre StpS Bad Host.exe) (hk : NativeRustcX64.Placed code k) (hS : 296 ≤ c.S)
    (h : At56 c k σ' sh) {st : MachineState} (A : AtInl site k c.ctx headRs sh.data st) :
    Eventually (step1 Host.exe) (fun s => s.pc = Kraken.label! closureLabel ∧ AtLone c k σ' s.data) st := by
  have HK := h.headK p hS
  have hb := base_toNat p hS
  obtain ⟨g1, g2, g3⟩ := p.geo
  have itS : ∀ {q}, scratchRet c.m0 c.S q → q ≠ c.it := fun hs e => p.inTaskOff.2.2.1 (by rw [e] at hs; exact hs)
  -- the head's code wrote `IN_TASK` and the frame's low bytes
  have same0 : ∀ q, ¬ DispW site c.ctx sh.data q → st.data.dmem.get? q = sh.data.dmem.get? q := fun q hq => by
    by_cases hf : InRange c.base 304 q
    · exact A.keep.frame q hq hf
    · refine A.keep.same q fun hx => ?_
      rcases hx with hx | hx | hx | hx
      · exact hq (.inl hx)
      · exact hf hx
      · exact hq (.inr (.inr (.inr (.inl hx))))
      · exact hq (.inr (.inr (.inr (.inr hx))))
  have M1 : Mid c σ' st.data.dmem := h.mid.write p A.keep.kept fun q hq => by
    by_cases hpm : 2 ≤ c.T ∧ PoolMem c.pool c.wp c.T sh.data.dmem q
    · exact A.pool q hpm.1 hpm.2
    · refine same0 q fun hx => ?_
      rcases AtOpen.dispW p hS h hx with hx | hx | hx
      · exact hq (.inr hx)
      · exact hq (.inl hx.1)
      · exact hpm ⟨hx.1, (h.mid.poolMem p).2 hx⟩
  have B1 : Body c st.data.dmem := h.body.keep fun i h56 hi => same0 _ fun hx => by
    obtain ⟨hs, e⟩ := p.fr_stk hS hi
    rcases AtOpen.dispW p hS h hx with hx | hx | hx
    · exact itS hs hx
    · have := hx.2
      omega
    · exact (p.pool_off (.inl (.inl hx))).1 hs
  have hwf := frame_wf (ret := (Host.addrOf (k + 186)).toBitVec) p hS M1
  generalize hE : Env.ofMachine st.data [(c.base, 304)] (fun _ => 0) (Host.addrOf (k + 186)).toBitVec = E at hwf
  have hr0 : E.regions[0]? = some (c.base, 304) := by subst hE; rfl
  have hm0 : Match E (init [304] [(.rsp, .ptr 0 16)]) st.data := by
    subst hE
    exact match_ofMachine_ro ⟨rfl, trivial⟩ ⟨A.rsp, trivial⟩ trivial trivial trivial
  obtain ⟨lv, hw, hok⟩ : ∃ lv, run code jtW [] 181 (init [304] [(.rsp, .ptr 0 16)]) = some lv ∧
      (lv.all inlineGood) = true := ⟨_, wInline, by decide +kernel⟩
  refine walk_cases hk hw hwf (fun lf hlf => ?_) A.pc hm0 fun lf hlf s h' => ?_
  · have h := List.all_eq_true.mp hok lf hlf
    simp only [inlineGood, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [h.1.1.1.1.1.1.1]
    subst hE
    rfl
  obtain ⟨hm, -, hpc⟩ := h'
  have hg := List.all_eq_true.mp hok lf hlf
  simp only [inlineGood, Bool.and_eq_true, decide_eq_true_eq] at hg
  obtain ⟨⟨⟨⟨⟨⟨⟨g1', g2'⟩, g3'⟩, g4'⟩, g5'⟩, g6'⟩, hwi⟩, hkp⟩ := hg
  rw [g1'] at hpc
  have hout : ∀ q, ¬ InRange c.base 304 q → s.data.dmem.get? q = st.data.dmem.get? q := fun q hq =>
    (ProverX64V3Clmul.Trace.get?_of_unwritten hm hwf hwi fun r hr b sz hb hin => by
      obtain rfl := List.mem_singleton.mp hr
      rw [hr0] at hb
      cases hb
      exact hq hin).trans (by subst hE; rfl)
  have hfr : ∀ i, 16 ≤ i → i < 304 → s.data.dmem.get? (c.fr i) = st.data.dmem.get? (c.fr i) := fun i h16 hi => by
    have h := hm.mem 0 c.base 304 hr0 i hi
    unfold memByte at h
    rw [ProverX64V3Clmul.Runtime.keepsOff_none hkp hi fun ab hab => by
      obtain rfl := List.mem_singleton.mp hab
      exact fun hx => by omega] at h
    subst hE
    exact h
  have frS : ∀ {q}, InRange c.base 304 q → scratchRet c.m0 c.S q := fun {q} hq => by
    rw [NativeRustcX64.Sym.inRange_iff (by omega)] at hq
    exact p.stk_iff.2 (by omega)
  have ep : ∀ o : Nat, (Sym.ptr 0 o).eval E = c.fr o := fun o => by
    subst hE
    show c.base + BitVec.ofInt 64 o = c.base + BitVec.ofNat 64 o
    rw [BitVec.ofInt_natCast]
  have hr15 := (A.regs (.r15, nS) (.tail _ (.head _))).trans HK.cnt
  have hrbp := (A.regs (.rbp, WithMessage.itS) (.head _)).trans HK.it
  refine .done _ ⟨hpc.1, hpc.2, (hm.regs .rsp _ g2').trans (ep 8), (hm.regs .rdi _ g3').trans (ep 128), hm.regs .rsi _ g4',
    (hm.regs .rdx _ g5').trans ?_, (hm.regs .rbp _ g6').trans ?_, hm.df.trans ?_, M1.write p (fun q hq => ?_)
    fun q hq => hout q fun hx => hq (.inl (frS hx)), B1.keep fun i h56 hi => hfr i (by omega) hi⟩
  · subst hE; exact hr15
  · subst hE; exact hrbp
  · subst hE; exact A.df
  · exact hm.kept_ro hwf q (by subst hE; exact hq)

/-- **From the closure's return to 188**: `IN_TASK` is clear. -/
theorem lone_clear (hk : NativeRustcX64.Placed code k) {st : MachineState} (hpc : st.pc = Host.addrOf (k + 186))
    (hsp : rspOf st.data = c.base + 16#64) (hbp : reg st.data .rbp = c.it)
    (hwf : (Env.ofMachine st.data [(c.base, 304), (c.it, 1)]).WFRo) :
    Eventually (step1 Host.exe) (fun s => s.pc = Host.addrOf (k + 188) ∧ rspOf s.data = c.base + 16#64 ∧
      s.data.df = st.data.df ∧ Kept st.data.dmem s.data.dmem ∧ SameOutside st.data.dmem s.data.dmem (fun q => q = c.it) ∧
      s.data.dmem.get? c.it = some 0) st := by
  have hm0 : Match (Env.ofMachine st.data [(c.base, 304), (c.it, 1)]) clearS st.data :=
    match_ofMachine_ro ⟨rfl, rfl, trivial⟩ ⟨hsp, hbp.trans (ProverX64V3Clmul.Trace.add_ofInt_zero _).symm, trivial⟩ trivial trivial
      trivial
  obtain ⟨lv, hw, hok⟩ : ∃ lv, run code jtW [188] 186 clearS = some lv ∧ (lv.all clearGood) = true :=
    ⟨_, wClear, by decide +kernel⟩
  refine walk_cases hk hw hwf (fun lf hlf => ?_) hpc hm0 fun lf hlf s h' => ?_
  · have h := List.all_eq_true.mp hok lf hlf
    simp only [clearGood, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [h.1.1.1]
    trivial
  obtain ⟨hm, -, hpc'⟩ := h'
  have hg := List.all_eq_true.mp hok lf hlf
  simp only [clearGood, Bool.and_eq_true, decide_eq_true_eq] at hg
  obtain ⟨⟨⟨g1, g2⟩, hwi⟩, w1⟩ := hg
  rw [g1] at hpc'
  have hb1 : (Env.ofMachine st.data [(c.base, 304), (c.it, 1)]).regions[1]? = some (c.it, 1) := rfl
  refine .done _ ⟨hpc', hm.regs .rsp _ g2, hm.df, fun q hq => hm.kept_ro hwf q hq, fun q hq =>
    ProverX64V3Clmul.Trace.get?_of_unwritten hm hwf hwi fun r hr b sz hb hin' => ?_, ?_⟩
  · obtain rfl := List.mem_singleton.mp hr
    rw [hb1] at hb
    cases hb
    exact hq (ProverX64V3Clmul.Runtime.eq_of_inRange_one hin')
  · have h := hm.mem 1 c.it 1 hb1 0 (by decide)
    unfold memByte at h
    have hf := ProverX64V3Clmul.Runtime.wroteAt_get w1 0 (by decide)
    rw [Nat.add_zero] at hf
    rw [hf, show c.it + BitVec.ofNat 64 0 = c.it from BitVec.add_zero _] at h
    exact h.trans (congrArg some (show NativeRustcX64.Sym.byteOf (BitVec.ofNat 64 0) 0 = 0 by decide))

namespace AtLone

variable (A : AtLone c k σ' e) (p : c.Pre StpS Bad Host.exe) (hS : S + 1048 ≤ c.S)
include A p hS

omit A hS in
theorem rspN (A : AtLone c k σ' e) (h296 : 296 ≤ c.S) : (rspOf e).toNat = c.base.toNat + 8 := by
  have hb := base_toNat p h296
  obtain ⟨g1, g2, -⟩ := p.geo
  rw [A.rsp]
  exact toNat_add_ofNat _ _ (by omega)

/-- The bytes that the dispatch of one worker takes are of the call's stack. -/
theorem stk (hq : LoneStk S e q) : scratchRet c.m0 c.S q ∧ q.toNat < c.base.toNat + 24 := by
  have hb := base_toNat p (by omega)
  have he := rspN p A (by omega)
  obtain ⟨g1, g2, -⟩ := p.geo
  unfold LoneStk at hq
  exact ⟨p.stk_iff.2 (by omega), by omega⟩

/-- **The room of the claim.** -/
theorem room : LoneRoom c.rt S c.sc.tbs c.sc.off c.cell σ' c.sc.lines e := by
  have h0 : 0 < c.T := p.topo
  have hb := base_toNat p (by omega)
  have he := rspN p A (by omega)
  obtain ⟨g1, g2, -⟩ := p.geo
  have M := A.mid
  refine ⟨M.rt, ProverX64V3Clmul.Ntt.Transform.tls_one (M.ready p).1.2.2.2.1 h0, fun i hi => p.poolReady.2.1 i (by omega), by omega,
    by omega, fun q hq => ?_, fun q hq => ?_⟩
  · have hs := (A.stk p hS hq).1
    exact ⟨M.offRt h0 (p.stk_took hs) (p.stk_got hs) fun hx => p.scrStack q hx hs, M.kept q (p.stk_took hs) (p.stk_some hs)⟩
  · have hr : DispatchReads c.pool c.wp c.T c.cell c.m0.dmem q := by
      rcases hq with (h | h | h) | h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr (.inl h)))
      · exact .inr (.inr (.inr (.inr h)))
    obtain ⟨a1, a2, a3, a4, -⟩ := p.pool_off (.inl hr)
    have hm := p.reads_some (.inl hr)
    exact ⟨fun hx => a1 (A.stk p hS hx).1, M.offRt h0 (not_took a2 hm) a3 a4, M.kept q (not_took a2 hm) hm⟩

/-- **A byte that the claim uses is its own.** -/
theorem byte (h1 : ¬ LoneStk S e q ∨ (rspOf e).toNat + 8 ≤ q.toNat)
    (h2 : ¬ PoolBytes c.σ c.T c.pool c.wp c.cell c.sc.tbs c.m0.dmem q) (h3 : GotApart q 1) (h4 : ¬ c.σ.own q)
    (h5 : ¬ InRegions (c.sc.regions c.T) q) (h6 : (c.m0.dmem.get? q).isSome) :
    ¬ (c.lone Stp S σ' e).Local q ∧ (e.dmem.get? q).isSome ∧ ¬ RtMem σ' 1 c.sc.lines e.dmem q ∧
      ¬ (c.lone Stp S σ' e).Barred q ∧ ∀ w < 1, ¬ InRange (scratchCell (c.sc.tbs w) c.sc.off) scratchCellBytes q := by
  have H := A.room p hS
  have hm := A.mid.kept q (not_took h4 h6) h6
  obtain ⟨f1, f2⟩ := H.free (job := c.job) h1 (fun hx => h2 (.inl (.inr (.inr (.inr (.inl hx))))))
    fun hx => LoneRoom.slot_got hx h3
  obtain ⟨f3, f4⟩ := LoneRoom.off_mem (A.mid.offRt p.topo (not_took h4 h6) h3 h5) hm
  exact ⟨f1, hm, f3, f2, f4⟩

/-- **The places of the sink's bytes.** -/
theorem place (hC : c.j.Composes c.J c.H) : JobPlace (c.lone Stp S σ' e) c.part := by
  have S0 := p.sinkStart (P := c.part) rfl rfl rfl
  have R := A.room p hS
  have M := A.mid
  obtain ⟨eH, hiff⟩ := jobByte_same p.heap.1 fun q hq => M.job_eq p hC hq
  have stat : ∀ {q}, DispatchStatics c.cell q ∨ InRange (addrOf globalPanicCountLabel) 8 q →
      DispatchReads c.pool c.wp c.T c.cell c.m0.dmem q := fun h => by
    rcases h with (h | h | h) | h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr (.inl h)))
    · exact .inr (.inr (.inr (.inr h)))
  have jb : ∀ {q}, JobByte c.J c.H c.m0.dmem q → ¬ LoneStk S e q ∧ GotApart q 1 ∧ ¬ c.σ.own q ∧
      ¬ InRegions (c.sc.regions c.T) q ∧ ¬ DispatchReads c.pool c.wp c.T c.cell c.m0.dmem q ∧
        ¬ (2 ≤ c.T ∧ LateMem c.σ c.T c.sc.tbs q) := fun {q} hq => by
    obtain ⟨⟨o1, o2, o3⟩, o4, o5⟩ := S0.job q hq
    refine ⟨fun hx => (S0.stk q (A.stk p hS hx).1).2 hq, o2, o1, fun ⟨r, hr, hx⟩ => ?_, o4, o5⟩
    obtain ⟨i, hi, hr⟩ := List.mem_flatMap.mp hr
    have hi := List.mem_range.mp hi
    rcases List.mem_cons.mp hr with rfl | hr
    · exact o3 i hi (.inl hx)
    · obtain rfl := List.mem_singleton.mp hr
      exact o3 i hi (.inr hx)
  refine ⟨fun q hq => ?_, fun q hq _ => ?_, fun b hb => ?_, fun b hb q hin hf => ?_, fun q hq => ?_⟩
  · have hq : JobByte c.J c.H c.m0.dmem q := (hiff q).1 hq
    obtain ⟨b1, b2, b3, b4, b5, -⟩ := jb hq
    have hm0 := p.job_some hC hq
    have hm := M.kept q (not_took b3 hm0) hm0
    obtain ⟨f1, f2⟩ := R.free (job := c.job) (.inl b1) (fun h => b5 (.inr (.inr (.inr (.inl h))))) fun h => LoneRoom.slot_got h b2
    obtain ⟨f3, f4⟩ := LoneRoom.off_mem (M.offRt p.topo (not_took b3 hm0) b2 b4) hm
    exact ⟨f1, hm, fun h => f3 (src_iff.1 h), f2, f4⟩
  · have hq : JobByte c.J c.H c.m0.dmem q := (hiff q).1 hq
    obtain ⟨b1, b2, -, -, b5, -⟩ := jb hq
    exact R.unfixed b1 (fun h => b5 (stat h)) b2
  · have hb : b ∈ c.H c.m0.dmem := by rw [← eH]; exact hb
    show b ∈ σ'.live
    rw [M.live]
    exact S0.live b hb
  · obtain ⟨h1, h2, h3⟩ := S0.fresh q hf
    have hns : ¬ LoneStk S e q := fun h => (S0.stk q (A.stk p hS h).1).1 hf
    have hb : b ∈ σ'.live := hb
    have hg : GotApart q 1 := fun l hl i hi h => M.rt.2.2.2.1 b hb l hl i hi (by rw [BarFix.one h]; exact hin)
    obtain ⟨f1, f2⟩ := R.free (job := c.job) (.inl hns) (fun h => h1 (.inr (.inr (.inr (.inl h))))) fun h => LoneRoom.slot_got h hg
    exact ⟨f1, f2, R.unfixed hns (fun h => h1 (stat h)) hg⟩
  · refine S0.src q (M.rtMem (fun _ h => h) ?_)
    rcases src_iff.1 hq with h | h | ⟨i, hi, h⟩
    · exact .inl h
    · exact .inr (.inl h)
    · have hi : i < 1 := hi
      exact .inr (.inr ⟨i, Nat.lt_of_lt_of_le hi p.topo, h⟩)

/-- **What the run of the claim needs.** -/
theorem run {kc ka kf kr N0 : Nat} (hC : c.j.Composes c.J c.H) (hst : c.j.Steps)
    (hsink : ProverAsm.Commit.X64.Keep.Sink.SinkSpecTo StpS c.rt c.Ss c.a.sink c.j c.J c.H)
    (hkc : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.WithMessageClosure1.code kc)
    (hka : NativeRustcX64.Placed ProverX64V3Clmul.Std.AllocGlobal2.code ka)
    (hkf : NativeRustcX64.Placed ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code kf)
    (hkr : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.Register.code kr)
    (hnull : ∀ st, ClaimNull (ProverX64V3Clmul.Runtime.ReservePcsSeg.growCalls kf) st → Stp st) (hstp : ∀ st, StpS st → Stp st)
    (hlib : LoneLib c.rt (c.sc.tbs 0))
    (hL : ProverX64V3Clmul.Ntt.GatheredRun.RunLayersWide N0) (h1 : c.Ss + 240 ≤ S) (h2 : c.rt.budget + 368 ≤ S)
    (h3 : c.rt.budget + N0 + 288 ≤ S) :
    MsgRun Stp (c.lone Stp S σ' e) c.msgArgs kc ka kf kr N0 c.part Bad c.claim e := by
  have R := A.room p hS
  have h296 : 296 ≤ c.S := by omega
  have he := rspN p A h296
  have hb := base_toNat p h296
  obtain ⟨g1, g2, -⟩ := p.geo
  have hpos : 0 < c.tasks := Nat.two_pow_pos _
  refine { site := ?_, place := A.place p hS hC, reads := p.heap.1, comp := hC, steps := hst
           sink := hsink.mono hstp, lib := hlib, stop := fun _ h => h, co := ⟨hpos, Nat.le_refl _, Nat.zero_lt_one⟩
           start := rfl, first := rfl, rsp := rfl }
  have use : ∀ q, c.msgArgs.R q → ¬ (c.lone Stp S σ' e).Local q ∧ (e.dmem.get? q).isSome ∧ ¬ LocalJob.S0 (c.lone Stp S σ' e) q ∧
      ¬ (c.lone Stp S σ' e).Barred q ∧ ∀ w < 1, ¬ InRange (scratchCell (c.sc.tbs w) c.sc.off) scratchCellBytes q := fun q hq => by
    have b := p.byte h296 hq
    rcases b.got with g | ⟨l, hl, hx⟩
    · have h : ¬ LoneStk S e q ∨ (rspOf e).toNat + 8 ≤ q.toNat := by
        by_cases h : LoneStk S e q
        · have := (b.stk (A.stk p hS h).1).1
          exact .inr (by omega)
        · exact .inl h
      obtain ⟨a1, a2, a3, a4, a5⟩ := A.byte (Stp := Stp) p hS h b.pool g b.own b.scr b.some
      exact ⟨a1, a2, fun h => a3 (src_iff.1 h), a4, a5⟩
    · have hsym : l ∈ runtimeSyms ∧ l ≠ "__tls_get_addr" := by
        simp only [ProverX64V3Clmul.Ntt.GatheredRun.GJob.gotSyms, List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp [runtimeSyms], by decide⟩
      obtain ⟨a1, a2, a3, a4, a5⟩ := R.got_free (job := c.job) (stop := Stp) hsym.1 hsym.2 hx
      exact ⟨a1, a2, fun h => a3 (src_iff.1 h), a4, a5⟩
  have eH : c.H e.dmem = c.H c.m0.dmem := (jobByte_same p.heap.1 fun q hq => A.mid.job_eq p hC hq).1
  refine msg_at (D := c.lone Stp S σ' e) (P := c.part) p h296 hkc hka hkf hkr hL R.entryOk
    (ProverX64V3Clmul.Ntt.Transform.lone_barFix R) hnull rfl p.topo rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl h1 h2 h3
    (fun w _ => ?_) (fun q hq => ?_) use (fun q hq => ?_) A.body.words eH
  · show S ≤ (rspOf e).toNat ∧ (rspOf e).toNat + 8 ≤ 2 ^ 64
    omega
  · have h := R.stacks hq
    refine (p.stack q (A.stk p hS ?_).1).2.1
    unfold LoneStk
    omega
  · obtain ⟨⟨a1, a2, a3, a4⟩, a5, -, -⟩ := p.ins_off hq
    refine A.mid.far a1 a2 (p.ins_some hq) fun e => ?_
    obtain ⟨r, hr, hx⟩ := hq
    rw [e] at hx
    exact (WCall.Pre.ins_mem hr).elim (fun h => p.it_arg ⟨r, h, hx⟩) fun h => p.it_ro ⟨r, h, hx⟩

/-- **The runtime's step** at the closure's return. -/
theorem back {ka kf kc : Nat} (hC : c.j.Composes c.J c.H) {st : MachineState} {γ : Ghost}
    (F : MsgFin (c.lone Stp S σ' e) c.claim e (γ.tok 0) st)
    (R : Alone (c.lone Stp S σ' e) c.msgArgs kc ka kf c.part c.m0.dmem c.claim e c.tasks γ st.data.dmem) :
    ∃ σ2 ls2, Back c σ' e σ2 ls2 st.data := by
  have S0 := p.sinkStart (P := c.part) rfl rfl rfl
  have h296 : 296 ≤ c.S := by omega
  have he := rspN p A h296
  have hb := base_toNat p h296
  obtain ⟨g1, g2, -⟩ := p.geo
  have M := A.mid
  have h0 : 0 < c.T := p.topo
  obtain ⟨eH, hiff⟩ := jobByte_same p.heap.1 fun q (hq : JobByte c.J c.H c.m0.dmem q) => M.job_eq p hC hq
  have stk : ∀ q, scratchRet e S q → scratchRet c.m0 c.S q := fun q hq => by
    have hq : InRange (rspOf e - BitVec.ofNat 64 S) (S + 8) q := hq
    have e1 := ProverAsm.Commit.X64.toNat_sub_ofNat (x := rspOf e) (n := S) (by omega)
    rw [NativeRustcX64.Sym.inRange_iff (by omega)] at hq
    exact p.stk_iff.2 (by omega)
  have hjob : JobHeap σ' c.T c.sc.tbs c.sc.off c.sc.lines c.H e.dmem := fun b hb => by
    have hb' : b ∈ c.H c.m0.dmem := by rw [← eH]; exact hb
    refine ⟨by rw [M.live]; exact S0.live b hb', fun q hq => ?_⟩
    obtain ⟨⟨o1, o2, o3⟩, -⟩ := S0.job q (.inr ⟨b, hb', hq⟩)
    exact ⟨fun hx => not_took o1 (p.job_some hC (.inr ⟨b, hb', hq⟩)) (M.own q hx), o2, o3⟩
  exact R.runtime rfl rfl h0 (M.ready p).1.2.2.2.1 F.2.2.2.2
    (fun w hw _ q hq => ⟨fun hx => (S0.job q ((hiff q).1 hx)).1.2.2 w hw (.inl hq),
      fun hx => p.scrStack q (cell_region hw hq) (stk q hx)⟩) hjob rfl st.data rfl

/-- **What the call leaves**, from the closure's return at `st` and the memory `d` with `IN_TASK` clear. -/
theorem settled {ka kf kc : Nat} (hC : c.j.Composes c.J c.H) {st : MachineState} {d : DataMem} {γ : Ghost}
    {σ2 : RtState} {ls2 : Nat → BitVec 64 × Nat} (B : Back c σ' e σ2 ls2 st.data)
    (R : Alone (c.lone Stp S σ' e) c.msgArgs kc ka kf c.part c.m0.dmem c.claim e c.tasks γ st.data.dmem)
    (hk : Kept st.data.dmem d) (hs : SameOutside st.data.dmem d fun q => q = c.it) (hc : d.get? c.it = some 0) :
    Settled c σ2 ls2 d := by
  have S0 := p.sinkStart (P := c.part) rfl rfl rfl
  have h296 : 296 ≤ c.S := by omega
  have he := rspN p A h296
  have hb := base_toNat p h296
  obtain ⟨g1, g2, -⟩ := p.geo
  have M := A.mid
  have h0 : 0 < c.T := p.topo
  have hj : ∀ q, JobByte c.J c.H c.m0.dmem q → e.dmem.get? q = c.m0.dmem.get? q := fun q hq => M.job_eq p hC hq
  obtain ⟨eH, hiff⟩ := jobByte_same p.heap.1 hj
  have gone : ∀ q, LocalJob.S0 (c.lone Stp S σ' e) q → RtMem c.σ c.T c.sc.lines c.m0.dmem q := fun q hq => M.rtMem (fun _ h => h) (by
    rcases src_iff.1 hq with h | h | ⟨i, hi, h⟩
    · exact .inl h
    · exact .inr (.inl h)
    · have hi : i < 1 := hi
      exact .inr (.inr ⟨i, by omega, h⟩))
  have rtm : ∀ q, RtMem σ' c.T c.sc.lines e.dmem q → RtMem c.σ c.T c.sc.lines c.m0.dmem q := fun q hq => M.rtMem (fun _ h => h) hq
  have stk : ∀ q, scratchRet e S q → scratchRet c.m0 c.S q ∧ q.toNat < c.base.toNat + 16 := fun q hq => by
    have hq : InRange (rspOf e - BitVec.ofNat 64 S) (S + 8) q := hq
    have e1 := ProverAsm.Commit.X64.toNat_sub_ofNat (x := rspOf e) (n := S) (by omega)
    rw [NativeRustcX64.Sym.inRange_iff (by omega)] at hq
    exact ⟨p.stk_iff.2 (by omega), by omega⟩
  -- a byte that the run does not write
  have same : ∀ q, ¬ JobByte c.J c.H c.m0.dmem q → ¬ (scratchRet c.m0 c.S q ∧ q.toNat < c.base.toNat + 16) →
      ¬ InRange (scratchCell (c.sc.tbs 0) c.sc.off) scratchCellBytes q → ¬ RtMem c.σ c.T c.sc.lines c.m0.dmem q → q ≠ c.it →
      d.get? q = e.dmem.get? q := fun q h1 h2 h3 h4 h5 =>
    (hs q h5).trans (R.same q fun hx => by
      rcases hx with hx | hx | hx | hx
      · exact h1 ((hiff q).1 hx)
      · exact h2 (stk q hx)
      · exact h3 hx
      · exact h4 (gone q hx))
  -- a byte of the pool's
  have pool : ∀ q, PoolBytes c.σ c.T c.pool c.wp c.cell c.sc.tbs c.m0.dmem q → (c.m0.dmem.get? q).isSome → q ≠ c.it →
      ¬ JobByte c.J c.H c.m0.dmem q → d.get? q = c.m0.dmem.get? q := fun q hq hm hi hjb => by
    obtain ⟨a1, a2, -, a4, -⟩ := p.pool_off hq
    refine (same q hjb (fun hx => a1 hx.1) (fun hx => a4 (cell_region h0 hx)) (fun hx => ?_) hi).trans (M.far a1 a2 hm hi)
    rcases hx with hx | hx | ⟨i, hi, hx⟩
    · exact a2 hx
    · exact ProverAsm.Runtime.not_none_of_some hm hx
    · exact a4 (line_region hi hx)
  have reads : ∀ q, DispatchReads c.pool c.wp c.T c.cell c.m0.dmem q → d.get? q = c.m0.dmem.get? q := fun q hq =>
    pool q (.inl hq) (p.reads_some (.inl hq)) (fun e => p.inTaskPool.1 (.inl (by
      rw [← show q = c.sc.tbs 0 + addrOf inTaskDtpoffLabel from e]
      exact hq))) fun hx => (S0.job q hx).2.1 hq
  have ids : 2 ≤ c.T → ∀ q, IdMem c.T c.sc.tbs q → d.get? q = c.m0.dmem.get? q := fun hT q hq => by
    have hl : LateMem c.σ c.T c.sc.tbs q := .inr hq
    have hpb := WCall.Pre.late_pool hT hl
    obtain ⟨i, hi0, hi, hq'⟩ := hq
    refine pool q hpb (PoolReady.tlsByte p.poolReady hi (.inr (.inl hq'))).1 (fun e => ?_) fun hx => (S0.job q hx).2.2 ⟨hT, hl⟩
    exact (p.poolReady.2.2.2.1 hT).1 (by rw [← show q = c.sc.tbs 0 + addrOf inTaskDtpoffLabel from e]; exact hl)
  obtain ⟨⟨r1, r2, r3, r4, r5, r6, r7⟩, hnew, hhole, hkept, hheap⟩ := B
  -- `IN_TASK`'s byte is none of the runtime's, of the scratches' and of the job's
  have itO := p.inTaskOff
  have itM : (c.m0.dmem.get? c.it).isSome := Option.isSome_iff_exists.mpr ⟨_, p.inTask⟩
  have itR : ¬ RtMem c.σ c.T c.sc.lines c.m0.dmem c.it := fun hx => by
    rcases hx with hx | hx | ⟨i, hi, hx⟩
    · exact itO.1 hx
    · exact ProverAsm.Runtime.not_none_of_some itM hx
    · exact p.it_scr (line_region hi hx)
  have jn : ∀ q, JobByte c.J c.H st.data.dmem q → JobByte c.J c.H c.m0.dmem q ∨ c.j.Fresh q := fun q hq =>
    (R.byte hq).imp (hiff q).1 fun hx => p.fresh q (gone q hx)
  have joinJ : ∀ q, JobByte c.J c.H st.data.dmem q → d.get? q = st.data.dmem.get? q := fun q hq => hs q fun e =>
    (jn q hq).elim (fun hx => p.itJob.1 (by rw [← e]; exact hx)) fun hx => p.itJob.2 (by rw [← e]; exact hx)
  obtain ⟨eH2, hiff2⟩ := jobByte_same p.heap.1 joinJ
  have kept : KeptOff (RtMem c.σ c.T c.sc.lines c.m0.dmem) c.m0.dmem d := fun q h1 h2 =>
    hk q (hkept q (fun hx => h1 (rtm q hx)) (M.kept q (fun hx => h1 (hx.imp_right .inl)) h2))
  have own : ∀ q, σ2.own q → RtMem c.σ c.T c.sc.lines c.m0.dmem q := fun q hq => rtm q (r5 q hq)
  have lines : ∀ i < c.T, ∀ q, InRange (lineBlock (ls2 i)).1 (lineBlock (ls2 i)).2 q → RtMem c.σ c.T c.sc.lines c.m0.dmem q :=
    fun i hi q hq => rtm q (r3 i hi q hq)
  have thr : SameThreads c.σ σ2 := ⟨r7.1.trans M.thr.1, r7.2.trans M.thr.2⟩
  obtain ⟨d1, a1, a2⟩ := R.rel
  refine ⟨fun hT => ?_, kept, own, lines, thr,
    ProverX64V3Clmul.Runtime.RtAt.of_same r1 hk hs (fun q hq ho => itR (by rw [← show q = c.it from hq]; exact own q ho))
      (fun l hl i hi hq => itO.2.1 l hl i hi (by
        rw [show gotAddr l + BitVec.ofNat 64 i = c.sc.tbs 0 + addrOf inTaskDtpoffLabel from hq]
        exact BarFix.self _)),
    tls_of_same r2 hk hs fun i hi q hq e => p.it_scr (by rw [← show q = c.it from e]; exact cell_region hi hq),
    fun b hb hn => r4 b (by rw [M.live]; exact hb) hn, fun b hb hn q hq => rtm q (r6 b hb (by rw [M.live]; exact hn) q hq),
    fun b hb hn => ?_, fun b hb => ?_, fun hT => ?_, fun q hq => reads q (.inr hq), fun q hq hn => ?_, hc, A.body.keep fun i h56 hi => ?_,
    firsts c.part c.tasks, d1, ?_, a1, fun q hq => ?_⟩
  · refine .of_agree (fun q h1 h2 => kept q (fun hx => h1 (.inl hx)) h2) (fun q hq => .inl (own q hq)) (fun i hi q hq => .inl (lines i hi q hq))
      thr (ProverX64V3Clmul.Runtime.PoolAt.array (p.poolReady.1.2.1 hT).pool).2 (fun q hq => reads q (.inl ⟨hT, ?_⟩)) fun q hq => ids hT q ?_
    · exact hq.elim (fun hq => .inl (BarFix.sub hq (by decide) (by decide))) fun hq => .inr (.inl hq)
    · obtain ⟨i, h0, hi, hq⟩ := hq
      exact ⟨i, h0, hi, by rwa [← (p.poolReady.1.2.2.2.1 i hi).2.2.2.2.1]⟩
  · rw [eH2]
    exact hnew b hb (by rw [M.live]; exact hn)
  · rw [eH2] at hb
    exact hheap b hb
  · exact (PoolIdle.of_pre (p.poolReady.1.2.1 hT)).of_agree fun i hi =>
      reads _ (.inl ⟨hT, .inl (ProverX64V3Clmul.Runtime.inRange_add (by decide) hi)⟩)
  · rw [hs q fun e => ProverAsm.Runtime.not_none_of_some itM (by rw [← e]; exact hn)]
    exact hhole q hq (M.hole q hq hn)
  · obtain ⟨hst, e1⟩ := p.fr_stk h296 hi
    obtain ⟨s1, -, -⟩ := p.stack _ hst
    exact same _ s1 (fun hx => by omega) (fun hx => p.scrStack _ (cell_region h0 hx) hst) (fun hx => by
      rcases hx with hx | hx | ⟨i, hi, hx⟩
      · exact p.stk_own hst hx
      · exact ProverAsm.Runtime.not_none_of_some (p.stk_some hst) hx
      · exact p.scrStack _ (line_region hi hx) hst) fun e => itO.2.2.1 (by rw [e] at hst; exact hst)
  · have e2 : firsts c.part c.tasks = (List.range c.tasks).map fun i => i * 2 ^ c.k := by
      show (List.range c.tasks).map (fun t => 0 + t * 2 ^ c.k) = _
      exact List.map_congr_left fun i _ => Nat.zero_add _
    rw [e2]
  · by_cases hq' : JobByte c.J c.H st.data.dmem q
    · exact (joinJ q hq').trans (a2 q fun hx => hx.1 hq')
    have hq := hq.resolve_left fun hx => hq' ((hiff2 q).1 hx)
    have hit : q ≠ c.it := fun hx => hq (.inr (.inl hx))
    have hD : ¬ DispatchMem c.S c.σ c.pool c.wp c.T c.sc c.m0 q := fun hx => hq (.inl hx)
    have ns : ¬ scratchRet c.m0 c.S q := fun hx => by
      have hx' := p.stk_iff.1 hx
      by_cases h : q.toNat < (rspOf c.m0).toNat
      · refine hD (.inl ?_)
        show InRange (rspOf c.m0 - BitVec.ofNat 64 c.S) c.S q
        rw [NativeRustcX64.Sym.inRange_iff (by rw [p.lo]; omega), p.lo]
        omega
      · refine hq (.inr (.inr ?_))
        rw [NativeRustcX64.Sym.inRange_iff (by omega)]
        omega
    refine (hs q hit).trans (a2 q fun hx => ?_)
    rcases hx.2 with (hx | hx | hx) | hx
    · exact ns (stk q hx).1
    · exact hD (.inr (.inr (.inr (.inr (.inl ⟨0, h0, .inl hx⟩)))))
    · rcases gone q hx with hx | hx | ⟨i, hi, hx⟩
      · exact hD (.inr (.inl hx))
      · exact hD (.inr (.inr (.inl hx)))
      · exact hD (.inr (.inr (.inr (.inr (.inl ⟨i, hi, .inr hx⟩)))))
    · exact hx (M.same q fun hx => hx.elim ns fun hx => hx.elim (fun hx => hD (.inr (hx.imp_right .inl))) hit)

end AtLone

/-- **The job on the caller's own thread**, from 181 to 188. -/
theorem lone_run {kc ka kf kr N0 : Nat} (p : c.Pre StpS Bad Host.exe) (hk : NativeRustcX64.Placed code k) (hS : S + 1048 ≤ c.S)
    (hC : c.j.Composes c.J c.H) (hst : c.j.Steps)
    (hsink : ProverAsm.Commit.X64.Keep.Sink.SinkSpecTo StpS c.rt c.Ss c.a.sink c.j c.J c.H)
    (hkc : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.WithMessageClosure1.code kc)
    (hka : NativeRustcX64.Placed ProverX64V3Clmul.Std.AllocGlobal2.code ka)
    (hkf : NativeRustcX64.Placed ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code kf)
    (hkr : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.Register.code kr)
    (hnull : ∀ st, ClaimNull (ProverX64V3Clmul.Runtime.ReservePcsSeg.growCalls kf) st → Stp st) (hstp : ∀ st, StpS st → Stp st)
    (hlib : LoneLib c.rt (c.sc.tbs 0))
    (hL : ProverX64V3Clmul.Ntt.GatheredRun.RunLayersWide N0) (h1 : c.Ss + 240 ≤ S) (h2 : c.rt.budget + 368 ≤ S)
    (h3 : c.rt.budget + N0 + 288 ≤ S) (h : At56 c k σ' sh) {st : MachineState} (hi : AtInl site k c.ctx headRs sh.data st) :
    Eventually (step1 Host.exe) (fun st' => Stp st' ∨ At188 c k st') st := by
  have h296 : 296 ≤ c.S := by omega
  have hb := base_toNat p h296
  obtain ⟨g1, g2, g3⟩ := p.geo
  refine (inline_enter p hk h296 h hi).bind fun ⟨e, pc⟩ ⟨e1, A⟩ => ?_
  have e1 : pc = Kraken.label! closureLabel := e1
  subst e1
  have he : (rspOf e).toNat = c.base.toNat + 8 := AtLone.rspN p A h296
  have hj : ∀ q, JobByte c.J c.H c.m0.dmem q → e.dmem.get? q = c.m0.dmem.get? q := fun q hq => A.mid.job_eq p hC hq
  obtain ⟨-, inv, ready⟩ := p.jobReady hC hj
  have R := A.run p hS hC hst hsink hkc hka hkf hkr hnull hstp hlib hL h1 h2 h3
  have hstk : ∀ q, scratchRet e S q → scratchRet c.m0 c.S q := fun q hq => by
    have hq : InRange (rspOf e - BitVec.ofNat 64 S) (S + 8) q := hq
    have e1 := ProverAsm.Commit.X64.toNat_sub_ofNat (x := rspOf e) (n := S) (by omega)
    rw [NativeRustcX64.Sym.inRange_iff (by omega)] at hq
    exact p.stk_iff.2 (by omega)
  have hlt : c.tasks < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by have := p.rate.2.2; omega)
  have hso : StackOk e S := ⟨by omega, by omega, fun i hi => by
    have hs := hstk _ (ProverX64V3Clmul.Runtime.inRange_add (by omega) hi)
    exact A.mid.kept _ (p.stk_took hs) (p.stk_some hs)⟩
  have hal : (rspOf e).toNat % 16 = 8 := by omega
  refine (msg_alone (B := c.m0.dmem) R ⟨A.rdi, by rw [A.rsi]; rfl, by rw [A.rdx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt],
    hso, hal, fun _ _ hx => hx, (A.mid.ready p).1.2.2.1, trivial, trivial, A.df⟩
    (fun h => h.elim) rfl inv ready fun q hq => hj q ((jobByte_same p.heap.1 hj).2 q |>.1 hq)).bind fun s hs => ?_
  rcases hs with hs | ⟨γ, F, hA⟩
  · exact .done _ (.inl hs)
  obtain ⟨σ2, ls2, B⟩ := A.back p hS hC F hA
  obtain ⟨f1, f2, f3, f4, -⟩ := F
  have itM : (c.m0.dmem.get? c.it).isSome := Option.isSome_iff_exists.mpr ⟨_, p.inTask⟩
  have itO := p.inTaskOff
  have mp : ∀ q, ¬ RtMem c.σ c.T c.sc.lines c.m0.dmem q → (c.m0.dmem.get? q).isSome → (s.data.dmem.get? q).isSome := fun q h1 h2 =>
    B.2.2.2.1 q (fun hx => h1 (A.mid.rtMem (fun _ h => h) hx)) (A.mid.kept q (fun hx => h1 (hx.imp_right .inl)) h2)
  have hit : ¬ RtMem c.σ c.T c.sc.lines c.m0.dmem c.it := fun hx => by
    rcases hx with hx | hx | ⟨i, hi, hx⟩
    · exact itO.1 hx
    · exact ProverAsm.Runtime.not_none_of_some itM hx
    · exact p.it_scr (line_region hi hx)
  have frm : ∀ i < 304, (s.data.dmem.get? (c.fr i)).isSome := fun i hi => by
    have hst := (p.fr_stk h296 hi).1
    refine mp _ (fun hx => ?_) (p.stk_some hst)
    rcases hx with hx | hx | ⟨i, hi, hx⟩
    · exact p.stk_own hst hx
    · exact ProverAsm.Runtime.not_none_of_some (p.stk_some hst) hx
    · exact p.scrStack _ (line_region hi hx) hst
  have itN : c.it.toNat < 2 ^ 64 := c.it.isLt
  have hwf : (Env.ofMachine s.data [(c.base, 304), (c.it, 1)]).WFRo := by
    refine (Env.wf_of (env := Env.ofMachine s.data [(c.base, 304), (c.it, 1)]) ⟨⟨fun i hi => frm i hi, ?_⟩,
      ⟨fun i hi => ?_, ?_⟩, trivial⟩ (List.pairwise_cons.mpr ⟨?_, List.pairwise_singleton _ _⟩)).toWFRo
    · show c.base.toNat + 304 ≤ 2 ^ 64
      omega
    · obtain rfl : i = 0 := by omega
      show (s.data.dmem.get? (c.it + BitVec.ofNat 64 0)).isSome
      rw [show c.it + BitVec.ofNat 64 0 = c.it from BitVec.add_zero _]
      exact mp _ hit itM
    · show c.it.toNat + 1 ≤ 2 ^ 64
      omega
    · intro y hy
      obtain rfl := List.mem_singleton.mp hy
      refine ProverX64V3Clmul.Trace.apart_of_not_inRange (show 0 < 304 by decide) (show 0 < 1 by decide) fun i hi hin => ?_
      obtain rfl : i = 0 := by omega
      have hin : InRange (c.fr 0) 304 (c.it + BitVec.ofNat 64 0) := by
        unfold WCall.fr
        rw [BitVec.add_zero]
        exact hin
      rw [show c.it + BitVec.ofNat 64 0 = c.it from BitVec.add_zero _] at hin
      obtain ⟨j, -, hj, e⟩ := WCall.Pre.fr_in hin
      exact itO.2.2.1 (by
        have hst := (p.fr_stk h296 (o := j) (by omega)).1
        rw [← e] at hst
        exact hst)
  refine (lone_clear hk (f1.trans A.ret) (f2.trans ?_) ((f3 .rbp rfl).trans A.rbp) hwf).mono fun st' ⟨e1, e2, e3, e4, e5, e6⟩ =>
    .inr ⟨e1, e2, e3.trans f4, σ2, ls2, A.settled p hS hC B hA e4 e5 e6⟩
  rw [A.rsp]
  bv_omega

end

end

#guard_axioms lone_run

end ProverX64V3Clmul.Ntt.WithMessage
