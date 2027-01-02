module

public import ProverX64V3Clmul.Ntt.RowsDisp.Start
public import ProverX64V3Clmul.Ntt.RowsDisp.After
public import ProverAsm.Runtime.X64.LoneDisp
public import ProverX64V3Clmul.Ntt.RowsDisp.LoneRec
import ProverAsm.Heavy

/-!
# A dispatch of `rows`: from the job's first directive to its end, on the pool or in this thread

`Armed` is what holds before the job: `IN_TASK` is set, the record, the task count, and the frame as at the base but for
the site's words. `Ended` is what holds after it, with the job's result `G`. `pool_end` and `lone_end` prove it for a
site and a job.

- `Joined.joEnv_wf`, `ArgOk`: the release reads `rows`' stack argument, which nobody writes.
- `inline_run`: the inline path to the job's entry.
- `clear_of`, `clear_run`: the store that clears `IN_TASK`.
-/

namespace ProverX64V3Clmul.Ntt.RowsDisp

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Ntt.AdditiveNttF64Rows (code)
open ProverX64V3Clmul.Ntt.Transform (po_add po_in po_off Released eq_one cmp_eq_nat)
open ProverX64V3Clmul.Runtime (keepsOff wroteAt)

set_option Elab.async false

@[expose] public section

/-- **`rows`' stack argument** is data memory that nobody writes: off the call's stack, the runtime, the scratches, what
a dispatch reads, the output and `IN_TASK`. -/
structure ArgOk [Host] (c : Call) (O : BitVec 64 → Prop) : Prop where
  nw : NoWrap (c.fr 616) 8
  own : ∀ q, InRange (c.fr 616) 8 q → ¬ c.σ.own q
  stack : ∀ q, InRange (c.fr 616) 8 q → ¬ scratchRet c.m0 c.S q
  scr : ∀ q, InRange (c.fr 616) 8 q → ¬ InRegions (c.sc.regions c.T) q
  pool : ∀ q, InRange (c.fr 616) 8 q → ¬ PoolBytes c.σ c.T c.pool c.wp c.cell c.sc.tbs c.m0.dmem q
  out : ∀ q, InRange (c.fr 616) 8 q → ¬ O q
  task : ∀ q, InRange (c.fr 616) 8 q → q ≠ c.it
  some : Mapped c.m0.dmem (c.fr 616) 8

/-! ## The inline path's checks -/

/-- There is no task. -/
def noneB (nR : Reg64) : SBool := .cmp .eq .W64 (.bin .and .W64 (.reg nR) (.reg nR)) (.lit 0)

/-- With a task or more, the inline path goes to the call. -/
def inGood (mid : Nat) (lf : Leaf) : Bool :=
  decide (lf.stop = .at mid) && decide (lf.S.reg .rsp = some (.ptr 0 8)) &&
    Open.callee.all (fun r => decide (lf.S.reg r = some (.reg r))) && ProverX64V3Clmul.Trace.writesIn [] lf.S

/-- **The state at the job's entry**: its environment at the frame's offset `o`, the tasks from `0` to `nR`, the return
address. -/
def clGood (nR : Reg64) (o : Nat) (S : SState) : Bool :=
  decide (S.reg .rsp = some (.ptr 0 0)) && decide (S.reg .rdi = some (.ptr 0 (o : Int))) &&
    decide (S.reg .rsi = some (.lit 0)) && decide (S.reg .rdx = some (.reg nR)) &&
    Open.callee.all (fun r => decide (S.reg r = some (.reg r))) &&
    ProverX64V3Clmul.Trace.writesIn [0] S && keepsOff 0 616 [(0, 8)] S.mem

/-! ## The clearing store's checks -/

/-- After the job: region `0` the frame, `1` the `IN_TASK` byte, its address in `r`. -/
def ceS (r : Reg64) : SState := initRo [] [616, 1] [(.rsp, .ptr 0 8), (r, .ptr 1 0)] [] [] []

def ceEnv [Host] (B it : BitVec 64) (d : MachineData) : Env :=
  { Env.ofMachine d [(B, 616), (it, 1)] with roRegions := [] }

def ceGood (r : Reg64) (rs : List Reg64) (S : SState) : Bool :=
  decide (S.reg .rsp = some (.ptr 0 8)) && decide (S.reg r = some (.ptr 1 0)) &&
    rs.all (fun y => decide (S.reg y = some (.reg y))) &&
    ProverX64V3Clmul.Trace.writesIn [1] S && wroteAt 1 0 1 (.lit 0) S.mem

/-! ## Before and after the job -/

/-- The frame's offsets that neither the site nor the code before it writes. -/
def PubSite.Off (X : PubSite) (i : Nat) : Prop :=
  (∀ w ∈ X.wr, i < w.1 ∨ w.1 + w.2 ≤ i) ∧ ∀ w ∈ X.pre, i < w.1 ∨ w.1 + w.2 ≤ i

/-- **Before the job.** -/
structure Armed [Host] (X : PubSite) (c : Call) (O : BitVec 64 → Prop) (σ : RtState)
    (ls : Nat → BitVec 64 × Nat) (d : MachineData) : Prop where
  rsp : rspOf d = c.fbase + 8#64
  df : d.df = false
  tasks : (reg d X.nR).toNat = c.n
  record : c.Rec O σ ls d.dmem
  set : d.dmem.get? c.it = some 1
  frame : ∀ i, 8 ≤ i → i < 616 → X.Off i → d.dmem.get? (c.fr i) = c.m0.dmem.get? (c.fr i)

/-- **After the job**, `v` the byte of `IN_TASK` and `G` the job's result. -/
structure Ended [Host] (X : PubSite) (c : Call) (O : BitVec 64 → Prop) (G : DataMem → Prop) (v : UInt8)
    (d : DataMem) : Prop where
  record : ∃ σ' ls', c.Rec O σ' ls' d
  task : d.get? c.it = some v
  frame : ∀ i, 8 ≤ i → i < 616 → X.Off i → d.get? (c.fr i) = c.m0.dmem.get? (c.fr i)
  good : G d

end

public section

section
variable [Host] {k S : Nat} {X : PubSite} {c : Call} {O : BitVec 64 → Prop} {σ : RtState}
  {ls : Nat → BitVec 64 × Nat} {W : Claim → BitVec 64 → Prop} {Q : Claim → List (BitVec 64 × Nat) → DataMem → Prop}
  {G : DataMem → Prop}

/-! ## The stack argument -/

/-- The argument's word in memory that keeps what the record keeps. -/
theorem ArgOk.keep (A : ArgOk c O) (hp : Pre X c) {d : DataMem}
    (hm : SameOutside c.m0.dmem d (c.RecW O)) {i : Nat} (hi : i < 8) :
    d.get? (c.fr 616 + BitVec.ofNat 64 i) = c.m0.dmem.get? (c.fr 616 + BitVec.ofNat 64 i) := hm _ fun hx => by
  have hq := ProverAsm.Runtime.inRange_ofLt (a := c.fr 616) hi
  have hg := not_gone (A.own _ hq) (A.some i hi) (A.scr _ hq)
  rcases hx with hx | hx | hx | hx | hx | ⟨hT, hx | hx⟩
  · exact A.task _ hq hx
  · exact A.out _ hq hx
  · exact A.stack _ hq hx
  · exact hg hx
  · exact A.scr _ hq hx
  · exact A.pool _ hq (.inl (.inl ⟨hT, .inl hx⟩))
  · rcases Call.Rec.lateFree_mem hp hT hx with hx | hx
    · exact A.pool _ hq (.inl (.inl hx))
    · exact A.pool _ hq (late_pool hT hx)

/-- **The memory of the release's walk** is well formed. -/
theorem Joined.joEnv_wf (hp : Pre X c) (hT : 2 ≤ c.T) (A : ArgOk c O) {s0 : MachineData} {st : MachineState}
    (h : Joined X c k O Q s0 st) : (joEnv c.fbase c.pool st.data).WFRo := by
  have z := ProverX64V3Clmul.Trace.apart_symm (a := c.fr 616) (n := 8) (b := c.fbase) (n' := 616)
    (ProverX64V3Clmul.Trace.apart_of_not_inRange (by decide) (by decide) fun i hi hx =>
      A.stack _ hx (hp.fr_stk (ProverX64V3Clmul.Runtime.inRange_add (by decide) hi)))
  refine ProverX64V3Clmul.Ntt.RowsDisp.joEnv_wf h.env (fun i hi => ?_) A.nw z
    (ProverX64V3Clmul.Trace.apart_of_not_inRange (by decide) (by decide)
      fun i hi hx => A.pool _ (ProverAsm.Runtime.inRange_ofLt (a := c.fr 616) hi) (.inl (.inl ⟨hT, .inl hx⟩)))
  have e := A.keep hp h.mem hi
  show (st.data.dmem.get? (c.fr 616 + BitVec.ofNat 64 i)).isSome
  rw [e]
  exact A.some i hi

/-- A word of the frame in the release's walk. -/
theorem jo_load {d : MachineData} {o : Nat} {y : BitVec 64} (hw : WordAt d.dmem (c.fr o) 8 y.toNat) :
    (joEnv c.fbase c.pool d).load 0 o 8 = y := by
  rw [ProverX64V3Clmul.Trace.eval_load (env := joEnv c.fbase c.pool d) (r := 0) (off := o) hw,
    ProverX64V3Clmul.Trace.ofNat_toNat']

/-- The argument in the release's walk. -/
theorem Joined.arg_load (hp : Pre X c) (A : ArgOk c O) {s0 : MachineData} {st : MachineState}
    (h : Joined X c k O Q s0 st) {v : BitVec 64} (hv : WordAt c.m0.dmem (c.fr 616) 8 v.toNat) :
    (joEnv c.fbase c.pool st.data).load 4 0 8 = v := by
  have hw : WordAt st.data.dmem (c.fr 616 + BitVec.ofNat 64 0) 8 v.toNat := by
    rw [show c.fr 616 + BitVec.ofNat 64 0 = c.fr 616 from BitVec.add_zero _]
    exact hv.of_agree fun i hi => A.keep hp h.mem hi
  rw [ProverX64V3Clmul.Trace.eval_load (env := joEnv c.fbase c.pool st.data) (r := 4) (off := 0) hw,
    ProverX64V3Clmul.Trace.ofNat_toNat']

/-- A word of the frame that the site does not write, after the wait. -/
theorem Joined.word {s0 : MachineData} {st : MachineState} (h : Joined X c k O Q s0 st) {o v : Nat}
    (ho : 8 ≤ o ∧ o + 8 ≤ 616 ∧ ∀ w ∈ X.wr, o + 8 ≤ w.1 ∨ w.1 + w.2 ≤ o) (hw : WordAt s0.dmem (c.fr o) 8 v) :
    WordAt st.data.dmem (c.fr o) 8 v := hw.of_agree fun i hi => by
  rw [show c.fr o + BitVec.ofNat 64 i = c.fr (o + i) from po_off _ _ _]
  exact h.frame _ (by omega) (by omega) fun w hw => by
    have := ho.2.2 w hw
    omega

/-! ## The inline path -/

/-- **A site's inline path** to the job's entry, with a task or more: a test of the task count, then the call. -/
theorem inline_run (hk : NativeRustcX64.Placed code k) {start mid ret o : Nat} {nR : Reg64} {l : Label}
    {cuts : List Nat} {lv : List Leaf} {S1 : SState} (hw : run code jtD cuts start tcS = some lv)
    (hok : ProverX64V3Clmul.DispKit.leavesOk (inGood mid) [(noneB nR, true)] lv = true)
    (hw1 : run code jtD [] mid tcS = some [⟨[], S1, .call l ret⟩]) (hg : clGood nR o S1 = true)
    (hnR : nR ∈ Open.callee) {B : BitVec 64} {st : MachineState}
    (hwf : (tcEnv k ret B st.data).WFRo) (hpc : st.pc = Host.addrOf (k + start)) (hsp : rspOf st.data = B + 8#64)
    (hn : (reg st.data nR).toNat ≠ 0) :
    Eventually (step1 Host.exe) (fun s => s.pc = Kraken.label! l ∧
      retOf s.data = Host.addrOf (k + ret) ∧ rspOf s.data = B ∧ reg s.data .rdi = B + BitVec.ofNat 64 o ∧
      reg s.data .rsi = 0 ∧ reg s.data .rdx = reg st.data nR ∧ (∀ r ∈ Open.callee, reg s.data r = reg st.data r) ∧
      s.data.df = st.data.df ∧ Kept st.data.dmem s.data.dmem ∧
      SameOutside st.data.dmem s.data.dmem (InRange B 8)) st := by
  have eN : (noneB nR).eval (tcEnv k ret B st.data) = false := by
    show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (reg st.data nR) (reg st.data nR)) (BitVec.ofNat 64 0) = false
    rw [cmp_eq_nat]
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.and_self]
    exact decide_eq_false hn
  refine Eventually.bind (walk_cases hk hw hwf (ProverX64V3Clmul.DispKit.leavesOk_retOk hok) hpc (tc_match hsp)
    (R := fun s => s.pc = Host.addrOf (k + mid) ∧ rspOf s.data = B + 8#64 ∧
      (∀ r ∈ Open.callee, reg s.data r = reg st.data r) ∧ s.data.df = st.data.df ∧ Kept st.data.dmem s.data.dmem ∧
      ∀ q, s.data.dmem.get? q = st.data.dmem.get? q) fun lf hlf s h' => ?_) fun s1 ⟨a1, a2, a3, a4, a5, a6⟩ => ?_
  · obtain ⟨hm, hcs, hpc'⟩ := h'
    have hg := ProverX64V3Clmul.DispKit.leaf_good hok (fun y hy => by
      obtain rfl := List.mem_singleton.mp hy
      exact eN) hlf hcs
    simp only [inGood, Bool.and_eq_true, decide_eq_true_eq] at hg
    obtain ⟨⟨⟨g0, g1⟩, g2⟩, g3⟩ := hg
    rw [g0] at hpc'
    exact .done _ ⟨hpc', hm.regs .rsp _ g1, fun r hr => hm.regs r _ (of_decide_eq_true (List.all_eq_true.mp g2 r hr)),
      hm.df, fun q hq => hm.kept_ro hwf q hq, fun q => ProverX64V3Clmul.Trace.get?_of_unwritten hm hwf g3
        fun r hr => absurd hr List.not_mem_nil⟩
  have hwf1 : (tcEnv k ret B s1.data).WFRo :=
    ⟨hwf.noWrap, fun r b n hb i hi => a5 _ (hwf.mapped r b n hb i hi), hwf.disjointOf⟩
  simp only [clGood, Bool.and_eq_true, decide_eq_true_eq] at hg
  obtain ⟨⟨⟨⟨⟨⟨g1, g2⟩, g3⟩, g4⟩, g5⟩, hwi⟩, hkp⟩ := hg
  have hoff : (Sym.ptr 0 (o : Int)).eval (tcEnv k ret B s1.data) = B + BitVec.ofNat 64 o := by
    show B + BitVec.ofInt 64 (o : Int) = _
    rw [BitVec.ofInt_natCast]
  have hb0 : (tcEnv k ret B s1.data).regions[0]? = some (B, 616) := rfl
  refine walk_then hk hw1 hwf1 ⟨rfl, trivial⟩ a1 (tc_match a2) ⟨fun s ⟨hm, _, hpc'⟩ => .done _ ?_, trivial⟩
  refine ⟨hpc'.1, hpc'.2, (hm.regs .rsp _ g1).trans (ProverX64V3Clmul.Trace.add_ofInt_zero _),
    (hm.regs .rdi _ g2).trans hoff,
    hm.regs .rsi _ g3, (hm.regs .rdx _ g4).trans (a3 nR hnR),
    fun r hr => (hm.regs r _ (of_decide_eq_true (List.all_eq_true.mp g5 r hr))).trans (a3 r hr), hm.df.trans a4,
    fun q hq => hm.kept_ro hwf1 q (a5 q hq), fun q hq => Eq.trans ?_ (a6 q)⟩
  by_cases hin : InRange B 616 q
  · obtain ⟨i, hi, rfl⟩ := Fragment.off_of_inRange (hwf.noWrap 0 B 616 hb0) hin
    have h := hm.mem 0 B 616 hb0 i hi
    unfold memByte at h
    rw [ProverX64V3Clmul.Runtime.keepsOff_none hkp hi fun ab hab => by
      obtain rfl := List.mem_singleton.mp hab
      exact fun hx => hq (ProverX64V3Clmul.Runtime.inRange_add (by decide) hx.2)] at h
    exact h
  · refine ProverX64V3Clmul.Trace.get?_of_unwritten hm hwf1 hwi fun r hr b sz hb hin' => ?_
    obtain rfl := List.mem_singleton.mp hr
    rw [hb0] at hb
    cases hb
    exact hin hin'

/-! ## The job -/

/-- **Across the store that sets `IN_TASK`** and the head's own words in the frame. -/
theorem Fresh.armed {d0 d d' : MachineData} (F : Fresh c O σ ls d0 d) (hX : X.Ok) (hp : Pre X c) (hi : TaskOk c)
    (hm : d0.dmem = c.m0.dmem) (hrsp : rspOf d' = c.fbase + 8#64) (hdf : d'.df = d.df)
    (hn : (reg d' X.nR).toNat = c.n) (hk : Kept d.dmem d'.dmem)
    (hs : SameOutside d.dmem d'.dmem fun q => X.InPre c.fbase q ∨ InRange c.it 1 q)
    (ht : d'.dmem.get? c.it = some 1) : Armed X c O σ ls d' where
  rsp := hrsp
  df := hdf.trans F.df
  tasks := hn
  record := F.record.code hp hi hk fun q hq => hs q fun hx => hq (hx.imp (fun ⟨w, hw, hx⟩ =>
    hp.fr_stk (BarFix.sub hx (hX.pre w hw).2 (by decide))) eq_one)
  set := ht
  frame := fun i h8 hlt hn => by
    have hB : c.fbase.toNat + 616 ≤ 2 ^ 64 := hp.fr_nw
    rw [← hm]
    refine (hs _ fun hx => ?_).trans (F.frame i h8 hlt)
    rcases hx with ⟨w, hw, hx⟩ | hx
    · have hw' := hX.pre w hw
      have hx : InRange (c.fbase + BitVec.ofNat 64 w.1) w.2 (c.fbase + BitVec.ofNat 64 i) := hx
      rw [po_in hw'.1 (by omega), po_add (by omega)] at hx
      have := hn.2 w hw
      omega
    · refine hi.frame hp ?_
      rw [← eq_one hx]
      exact ProverX64V3Clmul.Runtime.inRange_add (by decide) hlt

/-- **What the claims read is as at the base.** -/
theorem Armed.reads {d : MachineData} (R : Armed X c O σ ls d) (hX : X.Ok) (hp : Pre X c) {q : BitVec 64}
    (hq : c.Reads X O q) :
    d.dmem.get? q = c.m0.dmem.get? q := by
  have hB : c.fbase.toNat + 616 ≤ 2 ^ 64 := hp.fr_nw
  rcases hq with ⟨h1, h2, h3, h4⟩ | hq
  · obtain ⟨i, hlt, rfl⟩ := Fragment.off_of_inRange (show NoWrap c.fbase 616 from hB) h1
    rw [po_add (by omega)] at h2
    refine R.frame i (by omega) hlt ⟨fun w hw => Classical.byContradiction fun hx => h3 ⟨w, hw, ?_⟩,
      fun w hw => Classical.byContradiction fun hx => h4 ⟨w, hw, ?_⟩⟩
    · have hw' := hX.wr w hw
      refine (po_in hw'.1 (by omega)).mpr ?_
      rw [po_add (by omega)]
      omega
    · have hw' := hX.pre w hw
      refine (po_in hw'.1 (by omega)).mpr ?_
      rw [po_add (by omega)]
      omega
  · exact R.record.same hp hq.own hq.stack hq.scr hq.some hq.task hq.out fun hT =>
      ⟨fun hx => hq.pool (.inl (.inl hx)), fun hx => hq.pool (late_pool hT hx)⟩

/-- **The job on the pool**: from the site's first directive to where `join` ends, the release of the pool's locks. -/
theorem pool_end {st : MachineState} (R : Armed X c O σ ls st.data) (hk : NativeRustcX64.Placed code k) (hX : X.Ok)
    (hp : Pre X c) (hi : TaskOk c) (hO : OutOk c O) (hr : OutRo c X O) (hT : 2 ≤ c.T) (hS : S + drainFrame + 608 ≤ c.S)
    (hbud : c.rt.budget ≤ S) (hpc : st.pc = Host.addrOf (k + X.start))
    (hd : DrainSpecMachine c.rt S c.cell c.sc.off) {Stp : MachineState → Prop} (hStp : StopsOk Stp) {own : Prop → MachineState → Prop} (hC : CauseStops own Stp) {Rs : Claim → BitVec 64 → Prop} {n : Claim → Nat}
    {B : Prop → Disp → Claim → MachineData → Nat → List (BitVec 64 × Nat) → MachineState → Prop}
    (hW : ∀ c' q, ClaimOf c.T c.n c' → W c' q → O q) (hQ : ∀ c' bs d, Q c' bs d → bs = [])
    (hG : ∀ d cs, Tiles c.T 0 c.n cs → (∀ c' ∈ cs, ∃ bs, Q c' bs d) → G d)
    (hGs : ∀ d d', G d → (∀ q, O q → d'.get? q = d.get? q) → G d')
    (hJ : PoolSite X c ls σ st.data → ∀ o m, DrainEntry X c k S ls σ st.data o m → ∀ slot : BitVec 64 → Prop,
      (∀ q, slot q → scratchRet c.m0 c.S q) → ∀ (short : Prop) stk mem D, D = c.disp X S σ ls m slot stk mem (fun s => own short s ∨ Stp s) → EntryAt D →
      BarFix D → ProverAsm.Runtime.Placed D.S D.T D.stk D.σ D.m D.mem → @LocalJob (Host.because short) D True False Rs W Q n (B short D))
    {P : MachineState → Prop} (join : ∀ s2, Joined X c k O Q st.data s2 →
      Eventually (step1 Host.exe) (fun s => Released c.pool s2.data.dmem s.data.dmem ∧ P s) s2) :
    Eventually (step1 Host.exe) (fun s => Stp s ∨ (P s ∧ Ended X c O G 1 s.data.dmem ∧
      ∀ i, 8 ≤ i → i < 616 → (∀ w ∈ X.wr, i < w.1 ∨ w.1 + w.2 ≤ i) →
        s.data.dmem.get? (c.fr i) = st.data.dmem.get? (c.fr i))) st := by
  have hS0 : PoolSite X c ls σ st.data := R.record.poolSite hp hi hO (fun q hq => ⟨hr.ro hT q hq, hr.vt q hq⟩) hT R.rsp
    R.df R.tasks
  refine (hS0.run R.record hk hX hp hO hS hbud hpc hd hStp hC hW hQ (hJ hS0)).bind fun s2 h2 => ?_
  rcases h2 with h2 | h2
  · exact .done _ (.inl h2)
  refine (join s2 h2).mono fun s ⟨hrel, hP⟩ => .inr ⟨hP, ?_⟩
  have hfr : ∀ i < 616, s.data.dmem.get? (c.fr i) = s2.data.dmem.get? (c.fr i) := fun i hlt => hrel.far _ fun hx =>
    (hp.pool_off (.inl (.inl ⟨hT, .inl hx⟩))).1
      (hp.fr_stk (ProverX64V3Clmul.Runtime.inRange_add (a := c.fbase) (n := 616) (by decide) hlt))
  refine ⟨?_, fun i h8 hlt hn => (hfr i hlt).trans (h2.frame i h8 hlt hn)⟩
  have hfar : ∀ q, ¬ PoolBytes c.σ c.T c.pool c.wp c.cell c.sc.tbs c.m0.dmem q →
      s.data.dmem.get? q = s2.data.dmem.get? q := fun q hq =>
    hrel.far q fun hx => hq (.inl (.inl ⟨hT, .inl hx⟩))
  obtain ⟨cs, hcs, hq⟩ := h2.claims
  exact {
    record := h2.record _ hrel
    task := by
      rw [hfar _ hi.pool, h2.task hi]
      exact R.set
    frame := fun i h8 hlt hn => by
      exact (hfr i hlt).trans ((h2.frame i h8 hlt hn.1).trans (R.frame i h8 hlt hn))
    good := hGs _ _ (hG _ cs hcs hq) fun q hx => hfar q (hO.pool q hx) }

/-- **The job in this thread**, from its entry `s` on, `d1` the state before the inline path. -/
theorem lone_end {Stp : MachineState → Prop} {d1 : MachineData} {s : MachineState} (R : Armed X c O σ ls d1) (hX : X.Ok) (hp : Pre X c)
    (hi : TaskOk c)
    (hO : OutOk c O) (hS : S + 608 ≤ c.S) (hn0 : 1 ≤ c.n) (hrsp : rspOf s.data = c.fbase)
    (hdi : reg s.data .rdi = c.fr X.env) (hsi : reg s.data .rsi = 0) (hdx : reg s.data .rdx = reg d1 X.nR)
    (hdf : s.data.df = d1.df) (hkp : Kept d1.dmem s.data.dmem)
    (hsm : SameOutside d1.dmem s.data.dmem (InRange c.fbase 8))
    (hW : ∀ c' q, ClaimOf c.T c.n c' → W c' q → O q) (hQ : ∀ c' bs d, Q c' bs d → bs = [])
    (hG : ∀ d bs, Q ⟨0, c.n, 0⟩ bs d → G d)
    (claim : c.Rec O σ ls s.data.dmem → (∀ q, c.Reads X O q → s.data.dmem.get? q = c.m0.dmem.get? q) →
      ClaimPre S (X.job c) c.cell (fun _ => True) (fun _ => False) (fun _ _ => True) ⟨0, c.n, 0⟩ s.data →
      Eventually (step1 Host.exe) (fun st => Stp st ∨ LoneEnd (loneDisp c.rt S c.sc.tbs c.sc.off (X.job c) c.cell σ
        ls s.data Stp) c.T W Q ⟨0, c.n, 0⟩ s.data st) s) :
    Eventually (step1 Host.exe) (fun st => Stp st ∨ ((st.pc = retOf s.data ∧ rspOf st.data = c.fbase + 8#64 ∧
      st.data.df = false ∧ ∀ r, calleeSaved r = true → reg st.data r = reg s.data r) ∧
      Ended X c O G 1 st.data.dmem ∧
      ∀ i, 8 ≤ i → i < 616 → st.data.dmem.get? (c.fr i) = d1.dmem.get? (c.fr i))) s := by
  have hB : c.fbase.toNat + 616 ≤ 2 ^ 64 := hp.fr_nw
  have slot : ∀ q, InRange c.fbase 8 q → scratchRet c.m0 c.S q := fun q hq =>
    hp.fr_stk (Nat.lt_of_lt_of_le hq (by decide))
  have L : c.Rec O σ ls s.data.dmem := R.record.code hp hi hkp fun q hq => hsm q fun hx => hq (.inl (slot q hx))
  have frame2 : ∀ i, 8 ≤ i → i < 616 → s.data.dmem.get? (c.fr i) = d1.dmem.get? (c.fr i) := fun i h8 hlt =>
    hsm _ fun hx => by
      have hx : InRange c.fbase 8 (c.fbase + BitVec.ofNat 64 i) := hx
      rw [NativeRustcX64.Sym.inRange_iff (by omega), po_add (by omega)] at hx
      omega
  have hb2 : ∀ q, c.Reads X O q → s.data.dmem.get? q = c.m0.dmem.get? q := fun q hq => by
    refine (hsm q fun hx => ?_).trans (R.reads hX hp hq)
    rcases hq with hq | hq
    · have h16 := hq.2.1
      rw [NativeRustcX64.Sym.inRange_iff (by omega)] at hx
      omega
    · exact hq.stack (slot q hx)
  obtain ⟨hst, hal8⟩ := hp.callee_ok (N := S) hS hrsp fun q hq => L.kept q (hp.stk_gone hq) (hp.stk_some hq)
  refine (claim L hb2 ⟨hdi, by rw [hsi]; rfl, by rw [hdx]; exact R.tasks, hst, hal8, fun _ _ h => h,
    (L.ready hp hi hO).1.2.2.1, trivial, trivial, hdf.trans R.df⟩).mono fun st h => h.imp_right fun F => ?_
  have hWn : ∀ q, W ⟨0, c.n, 0⟩ q → O q := fun q hq =>
    hW ⟨0, c.n, 0⟩ q ⟨hn0, Nat.le_refl _, hp.T_pos⟩ hq
  have hfar : ∀ q, ¬ (O q ∨ (scratchRet c.m0 c.S q ∧ q.toNat < c.fbase.toNat + 8) ∨
      InRegions (c.sc.regions c.T) q ∨ c.Gone q) → st.data.dmem.get? q = s.data.dmem.get? q := fun q hq =>
    F.same q fun hx => hq (L.toCore.lone_write hp hS hrsp hWn hx)
  obtain ⟨bs, -, -, hq, -⟩ := id F.run
  have hfr : ∀ i, 8 ≤ i → i < 616 → st.data.dmem.get? (c.fr i) = d1.dmem.get? (c.fr i) := fun i h8 hlt => by
    have hst := hp.fr_stk (ProverX64V3Clmul.Runtime.inRange_add (a := c.fbase) (n := 616) (by decide) hlt)
    refine (hfar _ ?_).trans (frame2 i h8 hlt)
    rintro (hx | hx | hx | hx)
    · exact hO.stack _ hx hst
    · have := hx.2
      rw [show c.fr i = c.fbase + BitVec.ofNat 64 i from rfl, po_add (by omega)] at this
      omega
    · exact hp.entry.scr _ hx hst
    · exact hp.stk_gone hst hx
  refine ⟨⟨F.pc, F.rsp.trans (by rw [hrsp]), F.df, F.regs⟩, ⟨L.lone hp hO hS hrsp hWn (fun _ _ hq => hQ _ _ _ hq) F, ?_,
    fun i h8 hlt hn => (hfr i h8 hlt).trans (R.frame i h8 hlt hn), hG _ bs hq⟩, hfr⟩
  · refine (hfar _ ?_).trans ((hsm _ fun hx => hi.stack (slot _ hx)).trans R.set)
    rintro (hx | hx | hx | hx)
    · exact hO.task _ hx rfl
    · exact hi.stack hx.1
    · exact hi.scr hx
    · exact hi.gone hx

/-- **Across the store that clears `IN_TASK`.** -/
theorem Ended.clear {v w : UInt8} {d d' : DataMem} (h : Ended X c O G v d) (hp : Pre X c) (hi : TaskOk c)
    (hO : OutOk c O) (hk : Kept d d') (hs : SameOutside d d' (InRange c.it 1)) (ht : d'.get? c.it = some w)
    (hGs : ∀ d d', G d → (∀ q, O q → d'.get? q = d.get? q) → G d') : Ended X c O G w d' where
  record := by
    obtain ⟨σ', ls', L⟩ := h.record
    exact ⟨σ', ls', L.code hp hi hk fun q hq => hs q fun hx => hq (.inr (eq_one hx))⟩
  task := ht
  frame := fun i h8 hlt hn => (hs _ fun hx => hi.frame hp (by
    rw [← eq_one hx]
    exact ProverX64V3Clmul.Runtime.inRange_add (by decide) hlt)).trans (h.frame i h8 hlt hn)
  good := hGs _ _ h.good fun q hq => hs q fun hx => hO.task q hq (eq_one hx)

/-- **A walk whose only store clears `IN_TASK`**, from any state `S0` that fits the machine. -/
theorem clear_of (hk : NativeRustcX64.Placed code k) {start stop : Nat} {S0 S1 : SState}
    (hw : run code jtD [stop] start S0 = some [⟨[], S1, .at stop⟩])
    (hg : (ProverX64V3Clmul.Trace.writesIn [1] S1 && wroteAt 1 0 1 (.lit 0) S1.mem) = true)
    (hp : Pre X c) (hi : TaskOk c) (hO : OutOk c O)
    (hGs : ∀ d d', G d → (∀ q, O q → d'.get? q = d.get? q) → G d') {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + start)) (hm0 : Match (ceEnv c.fbase c.it st.data) S0 st.data)
    (h : Ended X c O G 1 st.data.dmem) :
    Eventually (step1 Host.exe) (fun s => s.pc = Host.addrOf (k + stop) ∧
      Match (ceEnv c.fbase c.it st.data) S1 s.data ∧ SameOutside st.data.dmem s.data.dmem (InRange c.it 1) ∧
      Ended X c O G 0 s.data.dmem) st := by
  obtain ⟨σ', ls', L⟩ := h.record
  have z : ∀ a : BitVec 64, a + BitVec.ofNat 64 0 = a := BitVec.add_zero
  have aIF : Apart c.fbase 616 c.it 1 := ProverX64V3Clmul.Trace.apart_of_not_inRange (by decide) (by decide)
    fun i h1 hx => hi.frame hp (by
      obtain rfl : i = 0 := by omega
      rwa [z] at hx)
  have hwf : (ceEnv c.fbase c.it st.data).WFRo := by
    refine Env.wf_of_ro ⟨⟨fun i hlt => ?_, hp.fr_nw⟩, ⟨fun i hlt => ?_, ?_⟩,
      trivial⟩ fun r r' b b' n n' _ hne h1 h2 => ?_
    · have hq := hp.fr_stk (ProverX64V3Clmul.Runtime.inRange_add (a := c.fbase) (n := 616) (by decide) hlt)
      exact L.kept _ (hp.stk_gone hq) (hp.stk_some hq)
    · obtain rfl : i = 0 := by omega
      show (st.data.dmem.get? (c.it + BitVec.ofNat 64 0)).isSome
      rw [z, h.task]
      rfl
    · show c.it.toNat + 1 ≤ 2 ^ 64
      have := c.it.isLt
      omega
    · have hr : r < 2 := (List.getElem?_eq_some_iff.mp h1).1
      have hr' : r' < 2 := (List.getElem?_eq_some_iff.mp h2).1
      rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl <;>
        rcases (show r' = 0 ∨ r' = 1 by omega) with rfl | rfl <;> cases h1 <;> cases h2
      · exact absurd rfl hne
      · exact aIF
      · exact ProverX64V3Clmul.Trace.apart_symm aIF
      · exact absurd rfl hne
  obtain ⟨g4, g5⟩ := Bool.and_eq_true_iff.mp hg
  have hr1 : (ceEnv c.fbase c.it st.data).regions[1]? = some (c.it, 1) := rfl
  refine walk_then hk hw hwf ⟨trivial, trivial⟩ hpc hm0 ⟨fun s ⟨hm, _, hpc'⟩ => .done _ ?_, trivial⟩
  have hs : SameOutside st.data.dmem s.data.dmem (InRange c.it 1) := fun q hq =>
    ProverX64V3Clmul.Trace.get?_of_unwritten hm hwf g4 fun r hr b sz hb hin' => by
      obtain rfl := List.mem_singleton.mp hr
      rw [hr1] at hb
      cases hb
      exact hq hin'
  refine ⟨hpc', hm, hs, h.clear hp hi hO (fun q hq => hm.kept_ro hwf q hq) hs ?_ hGs⟩
  have h := hm.mem 1 c.it 1 hr1 0 (by decide)
  unfold memByte at h
  have hf := ProverX64V3Clmul.Runtime.wroteAt_get g5 0 (by decide)
  rw [Nat.add_zero] at hf
  rw [hf, z] at h
  exact h.trans (congrArg some (show NativeRustcX64.Sym.byteOf (BitVec.ofNat 64 0) 0 = 0 by decide))

/-- **The store that clears `IN_TASK`**, whose address is in the register `r`; the registers `rs` are kept. -/
theorem clear_run (hk : NativeRustcX64.Placed code k) {start stop : Nat} {r : Reg64} {rs : List Reg64} {S1 : SState}
    (hw : run code jtD [stop] start (ceS r) = some [⟨[], S1, .at stop⟩]) (hg : ceGood r rs S1 = true)
    (hp : Pre X c) (hi : TaskOk c) (hO : OutOk c O)
    (hGs : ∀ d d', G d → (∀ q, O q → d'.get? q = d.get? q) → G d') {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + start)) (hsp : rspOf st.data = c.fbase + 8#64) (hr : reg st.data r = c.it)
    (h : Ended X c O G 1 st.data.dmem) :
    Eventually (step1 Host.exe) (fun s => s.pc = Host.addrOf (k + stop) ∧ rspOf s.data = c.fbase + 8#64 ∧
      s.data.df = st.data.df ∧ reg s.data r = c.it ∧ (∀ y ∈ rs, reg s.data y = reg st.data y) ∧
      Ended X c O G 0 s.data.dmem) st := by
  have hm0 : Match (ceEnv c.fbase c.it st.data) (ceS r) st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, trivial⟩ ⟨?_, ?_, trivial⟩ trivial trivial trivial
    · show reg st.data .rsp = c.fbase + BitVec.ofInt 64 8
      exact hsp
    · show reg st.data r = c.it + BitVec.ofInt 64 0
      rw [hr, ProverX64V3Clmul.Trace.add_ofInt_zero]
  simp only [ceGood, Bool.and_eq_true, decide_eq_true_eq] at hg
  obtain ⟨⟨⟨⟨g1, g2⟩, g3⟩, g4⟩, g5⟩ := hg
  exact (clear_of hk hw (Bool.and_eq_true_iff.mpr ⟨g4, g5⟩) hp hi hO hGs hpc hm0 h).mono fun s ⟨b1, hm, _, b2⟩ =>
    ⟨b1, hm.regs .rsp _ g1, hm.df, (hm.regs r _ g2).trans (ProverX64V3Clmul.Trace.add_ofInt_zero _),
      fun y hy => hm.regs y _ (of_decide_eq_true (List.all_eq_true.mp g3 y hy)), b2⟩

/-- **The runtime and the pool after the job**, as the statement says it, no block freed. -/
theorem Ended.dispatchRt {v : UInt8} {st : MachineData} (h : Ended X c O G v st.dmem) (hp : Pre X c) (hi : TaskOk c)
    (hO : OutOk c O) : ∃ σ' ls', DispatchRt c.rt c.σ σ' c.pool c.wp c.cell c.T c.sc [] ls' c.m0 st ∧
      c.Rec O σ' ls' st.dmem := by
  obtain ⟨σ', ls', L⟩ := h.record
  exact ⟨σ', ls', L.dispatchRt hp hi hO rfl, L⟩

end

end

#guard_axioms inline_run
#guard_axioms pool_end
#guard_axioms lone_end
#guard_axioms clear_run
#guard_axioms clear_of
#guard_axioms Ended.dispatchRt

end ProverX64V3Clmul.Ntt.RowsDisp
