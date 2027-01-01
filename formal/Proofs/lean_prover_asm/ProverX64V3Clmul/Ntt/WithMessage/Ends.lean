module

public import ProverX64V3Clmul.Ntt.WithMessage.Enter
public import ProverAsm.Contract.Commit.SinkDispatch
import all ProverX64V3Clmul.Ntt.WithMessage.Walks
import ProverAsm.Runtime.LibcWitness.Steps
import ProverAsm.Heavy

/-!
# `DeepPass::with_message`: the end

- `Settled`: what a dispatch leaves, on the pool or on the caller's own thread, when `IN_TASK` is clear again (188).
- `Settled.post`: it is the contract's return. `leave`: the code from 188 to the caller.
-/

namespace ProverX64V3Clmul.Ntt.WithMessage

open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters
open ProverAsm.Runtime hiding Buf
open ProverAsm.Contract.Commit ProverAsm.Contract.Commit.TransformJobs
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Ntt.DeepPassWithMessage (code)

set_option Elab.async false

@[expose] public section

/-- A static that a dispatch reads, or the panic count. -/
def Stat [Kraken.Labels] (c : WCall) (q : BitVec 64) : Prop :=
  InRange (addrOf topologyLabel) topoBytes q ∨ InRange (addrOf poolLabel) poolStaticBytes q ∨ InRange c.cell 8 q ∨
    InRange (addrOf globalPanicCountLabel) 8 q

/-- **What a dispatch leaves** in the memory `d`, the runtime at `σ2`, the workers' lines `ls2`. `rel`: on the job's bytes,
and on each byte that the call does not write, memory is the sink's effects on the blocks `bs` in order. -/
structure Settled [Kraken.Labels] (c : WCall) (σ2 : RtState) (ls2 : Nat → BitVec 64 × Nat) (d : DataMem) : Prop where
  since : 2 ≤ c.T → CallSince c.T c.pool c.wp [] c.σ c.sc.lines c.m0.dmem σ2 ls2 d
  kept : KeptOff (RtMem c.σ c.T c.sc.lines c.m0.dmem) c.m0.dmem d
  own : ∀ q, σ2.own q → RtMem c.σ c.T c.sc.lines c.m0.dmem q
  lines : ∀ i < c.T, ∀ q, InRange (lineBlock (ls2 i)).1 (lineBlock (ls2 i)).2 q → RtMem c.σ c.T c.sc.lines c.m0.dmem q
  threads : SameThreads c.σ σ2
  rt : RtAt c.rt σ2 d
  tls : TlsScratch σ2 c.T c.sc.tbs c.sc.off ls2 d
  live : ∀ b ∈ c.σ.live, (∀ i < c.T, b ≠ lineBlock (c.sc.lines i)) → b ∈ σ2.live
  new : ∀ b ∈ σ2.live, b ∉ c.σ.live → ∀ q, InRange b.1 b.2 q → RtMem c.σ c.T c.sc.lines c.m0.dmem q
  newIn : NewLiveIn c.σ σ2 c.T c.sc.lines ls2 (c.H d)
  heap : JobHeap σ2 c.T c.sc.tbs c.sc.off ls2 c.H d
  idle : 2 ≤ c.T → PoolIdle c.pool c.wp c.T d
  stat : ∀ q, Stat c q → d.get? q = c.m0.dmem.get? q
  hole : ∀ q, InHole q → (c.m0.dmem.get? q).isNone → (d.get? q).isNone
  clear : d.get? c.it = some 0
  body : Body c d
  rel : ∃ bs e, bs.Perm ((List.range c.tasks).map fun i => i * 2 ^ c.k) ∧ c.j.Same e (runBlocks c.j c.blk bs c.m0.dmem) ∧
    ∀ q, JobByte c.J c.H d q ∨ ¬ (DispatchMem c.S c.σ c.pool c.wp c.T c.sc c.m0 q ∨ q = c.it ∨ InRange (rspOf c.m0) 8 q) →
      d.get? q = e.get? q

/-- **At 188**, the dispatch over. -/
structure At188 [Host] (c : WCall) (k : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 188)
  rsp : rspOf st.data = c.base + 16#64
  df : st.data.df = false
  mem : ∃ σ2 ls2, Settled c σ2 ls2 st.data.dmem

/-- The leaf at the return. -/
def leaveGood (lf : Leaf) : Bool :=
  decide (lf.stop = .ret (.load 0 296 8)) && decide (lf.S.reg .rsp = some (.ptr 0 304)) &&
    savedRegs.all (fun y => decide (lf.S.reg y.1 = some (.load 0 y.2 8))) && ProverX64V3Clmul.Trace.writesIn [] lf.S

end

public section

section
variable [Kraken.Labels] {c : WCall} {StpS : MachineState → Prop} {Bad : BitVec 64 → Prop} {exe : Executable} {σ2 : RtState}
  {ls2 : Nat → BitVec 64 × Nat} {d : DataMem} {q : BitVec 64}

/-- `IN_TASK`'s byte is none of the sink's. -/
theorem WCall.Pre.itJob (p : c.Pre StpS Bad exe) : ¬ JobByte c.J c.H c.m0.dmem c.it ∧ ¬ c.j.Fresh c.it := p.inTaskJob

/-- A byte off the sink's is after the sink's effects as at the entry. -/
theorem WCall.Pre.same_m0 (p : c.Pre StpS Bad exe) (hC : c.j.Composes c.J c.H) {bs : List Nat} {e : DataMem}
    (he : c.j.Same e (runBlocks c.j c.blk bs c.m0.dmem)) (h1 : ¬ JobByte c.J c.H c.m0.dmem q) (h2 : ¬ c.j.Fresh q)
    (h3 : ∀ i < c.T, ¬ InRange (scratchCell (c.sc.tbs i) c.sc.off) scratchCellBytes q) : e.get? q = c.m0.dmem.get? q :=
  (p.same e _ he q (fun hx => h1 (.inl hx)) h2 fun ⟨i, hi, hx⟩ => h3 i hi hx).trans
    (runBlocks_off hC (fun hx => h1 (.inl hx)) h2 bs c.m0.dmem fun hx => h1 (.inr hx))

/-- **What a dispatch leaves is the contract's return**, for a machine with the caller's registers back. -/
theorem Settled.post (p : c.Pre StpS Bad exe) (hS : 296 ≤ c.S) (hC : c.j.Composes c.J c.H) {m' : MachineData}
    (h : Settled c σ2 ls2 m'.dmem) (hr : ∀ r, calleeSaved r = true → reg m' r = reg c.m0 r) (hdf : m'.df = false) :
    WithMessagePost c.rt c.S c.σ c.T c.pool c.wp c.cell c.sc c.a c.j c.H c.m0 m' ∧ HoleKept c.m0 m' := by
  obtain ⟨bs, e, hb, he, hrel⟩ := h.rel
  have ready : PoolReady σ2 c.T c.pool c.wp c.cell { c.sc with lines := ls2 } m'.dmem :=
    poolReady_of_since p.entry h.since h.threads (fun b hb h1 _ => h.live b hb h1) h.tls h.idle
      fun q hq _ => h.stat q hq
  -- a new block that is no line is in the job's heap
  have newJ : ∀ q, NewLive c.σ σ2 c.T c.sc.lines ls2 q → JobByte c.J c.H m'.dmem q := fun q ⟨b, hb, h1, h2, hq⟩ =>
    .inr ⟨b, (h.newIn b hb h1).resolve_right fun ⟨i, hi, hx⟩ => h2 i hi hx, hq⟩
  have itO := p.inTaskOff
  refine ⟨⟨σ2, ls2, bs, e, ⟨?_, ?_⟩, ?_, ⟨⟨h.rt, fun b hb h1 _ => h.live b hb fun i hi hx => h1 ?_, ready, fun q hq => ?_,
    fun i hi q hq => .inl (h.lines i hi q hq), fun b hb hn q hq => .inl (h.new b hb hn q hq), fun q hq => ?_,
    h.threads⟩, ⟨hr, fun q hq hm => h.kept q hq hm⟩, hdf, fun q hq => ?_⟩, h.heap⟩,
    h.hole⟩
  · have e1 : 2 ^ c.a.N / 2 ^ c.a.enc.blockLog c.T = c.tasks := p.tasks_div
    rw [e1]
    have e2 : (fun i => 0 + i * 2 ^ c.a.enc.blockLog c.T) = fun i => i * 2 ^ c.k := funext fun i => Nat.zero_add _
    rw [e2]
    exact hb
  · exact Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 p.k_le)
  · rw [← runBlocks_eq]
    exact he
  · rw [hx]
    exact List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩
  · obtain ⟨hT, hq | hq | ⟨i, hi, hw, hq⟩⟩ := hq
    · exact .inl ⟨hT, .inl hq⟩
    · exact .inl ⟨hT, .inr (.inl hq)⟩
    · replace hq : InRange (threadOf m'.dmem c.wp i + BitVec.ofNat 64 threadParker) 4 q := hq
      rcases (h.since hT).started i hi hw with ⟨s1, s2⟩ | ⟨s1, s2⟩
      · rw [s2] at hq
        exact .inl ⟨hT, .inr (.inr ⟨i, hi, s1, hq⟩)⟩
      · rw [s2] at hq
        refine .inr ⟨i, s1, hi, ?_⟩
        unfold InRange threadParker threadBytes at *
        bv_omega
  · rcases h.own q hq with hx | hx | ⟨i, hi, hx⟩
    · exact .inl hx
    · exact .inr (.inl hx)
    · exact .inr (.inr ⟨_, List.mem_append_right _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩), hx⟩)
  · by_cases hj : JobByte c.J c.H m'.dmem q
    · exact hrel q (.inl hj)
    have hD : ¬ DispatchMem c.S c.σ c.pool c.wp c.T c.sc c.m0 q := fun hx => hq (.inl ⟨hx, fun hn => hj (newJ q hn)⟩)
    by_cases hi : q = c.it
    · subst hi
      have hcell : ∀ i < c.T, ¬ InRange (scratchCell (c.sc.tbs i) c.sc.off) scratchCellBytes c.it := fun i hi hx =>
        p.it_scr (cell_region hi hx)
      rw [p.same_m0 hC he p.itJob.1 p.itJob.2 hcell, h.clear]
      exact p.inTask.symm
    by_cases hr : InRange (rspOf c.m0) 8 q
    · have top : c.fr 296 = rspOf c.m0 := BitVec.sub_add_cancel _ _
      rw [← top] at hr
      obtain ⟨i, h1, h2, rfl⟩ := WCall.Pre.fr_in hr
      have hs := (p.fr_stk hS (o := i) (by omega)).1
      obtain ⟨s1, -, s3⟩ := p.stack _ hs
      have hb := h.body.ret (i - 296) (by omega)
      rw [Nat.add_sub_cancel' h1] at hb
      rw [p.same_m0 hC he s1 s3 fun i hi hx => p.scrStack _ (cell_region hi hx) hs]
      exact hb
    exact hrel q (.inr fun hx => hx.elim hD fun hx => hx.elim hi hr)

end

section
variable [Host] {c : WCall} {StpS : MachineState → Prop} {Bad : BitVec 64 → Prop} {k : Nat}

/-- **From 188 to the caller.** -/
theorem leave (p : c.Pre StpS Bad Host.exe) (hk : NativeRustcX64.Placed code k) (hS : 296 ≤ c.S)
    (hC : c.j.Composes c.J c.H) {st : MachineState} (h : At188 c k st) :
    Eventually (step1 Host.exe) (fun st' => st'.pc = retOf c.m0 ∧ rspOf st'.data = rspOf c.m0 + 8#64 ∧
      WithMessagePost c.rt c.S c.σ c.T c.pool c.wp c.cell c.sc c.a c.j c.H c.m0 st'.data ∧ HoleKept c.m0 st'.data) st := by
  obtain ⟨σ2, ls2, M⟩ := h.mem
  have hb := base_toNat p hS
  obtain ⟨g1, g2, g3⟩ := p.geo
  let env : Env := Env.ofMachine st.data [(c.base, 304)]
  have hr0 : env.regions[0]? = some (c.base, 304) := rfl
  have keptS : ∀ o < 304, (st.data.dmem.get? (c.fr o)).isSome := fun o ho => by
    have hs := (p.fr_stk hS ho).1
    refine M.kept _ (fun hx => ?_) (p.stk_some hs)
    rcases hx with hx | hx | ⟨i, hi, hx⟩
    · exact p.stk_own hs hx
    · exact ProverAsm.Runtime.not_none_of_some (p.stk_some hs) hx
    · exact p.scrStack _ (line_region hi hx) hs
  have hwf : env.WFRo := by
    refine Env.wf_of_ro ⟨⟨fun i hi => keptS i hi, by
      unfold NoWrap
      show c.base.toNat + 304 ≤ 2 ^ 64
      omega⟩, trivial⟩ fun r r' b b' n n' _ hne h1 h2 => ?_
    have hr1 : r < 1 := (List.getElem?_eq_some_iff.mp h1).1
    have hr2 : r' < 1 := (List.getElem?_eq_some_iff.mp h2).1
    exact absurd (by omega) hne
  have hm0 : Match env (init [304] [(.rsp, .ptr 0 16)]) st.data :=
    match_ofMachine_ro ⟨rfl, trivial⟩ ⟨h.rsp, trivial⟩ trivial trivial trivial
  obtain ⟨lv, hw, hok⟩ : ∃ lv, run code jtW [] 188 (init [304] [(.rsp, .ptr 0 16)]) = some lv ∧
      (lv.all leaveGood) = true := ⟨_, wLeave, by decide +kernel⟩
  refine walk_cases hk hw hwf (fun lf hlf => ?_) h.pc hm0 fun lf hlf st' h' => ?_
  · have h := List.all_eq_true.mp hok lf hlf
    simp only [leaveGood, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [h.1.1.1]
    trivial
  obtain ⟨hm, -, hpc⟩ := h'
  have hg := List.all_eq_true.mp hok lf hlf
  simp only [leaveGood, Bool.and_eq_true, decide_eq_true_eq] at hg
  obtain ⟨⟨⟨e1, e2⟩, e3⟩, e4⟩ := hg
  have hsame : st'.data.dmem = st.data.dmem := Std.ExtHashMap.ext_getElem? fun q =>
    ProverX64V3Clmul.Trace.get?_of_unwritten hm hwf e4 fun r hr => absurd hr List.not_mem_nil
  have hrsp : rspOf st'.data = rspOf c.m0 + 8#64 := (hm.regs .rsp _ e2).trans (by
    show c.base + BitVec.ofInt 64 304 = rspOf c.m0 + 8#64
    unfold WCall.base
    bv_omega)
  have sv : ∀ y ∈ savedRegs, reg st'.data y.1 = reg c.m0 y.1 := fun y hy =>
    (hm.regs y.1 _ (of_decide_eq_true (List.all_eq_true.mp e3 y hy))).trans
      ((ProverX64V3Clmul.Trace.eval_load (env := env) (r := 0) (off := y.2) (M.body.saved y hy)).trans (by
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]))
  have hdf : st'.data.df = false := hm.df.trans h.df
  have M' : Settled c σ2 ls2 st'.data.dmem := by rw [hsame]; exact M
  have hP := M'.post p hS hC (fun r hr => ?_) hdf
  · rw [e1] at hpc
    refine .done _ ⟨hpc.trans ?_, hrsp, hP.1, hP.2⟩
    have top : c.fr 296 = rspOf c.m0 := BitVec.sub_add_cancel _ _
    have hm : Mapped c.m0.dmem (rspOf c.m0) 8 := fun i hi => p.stk_some (p.stk_iff.2 (by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega))
    have hlt := Quiet.WordAt.lt64 (d := c.m0.dmem) (a := rspOf c.m0) ⟨hm, rfl⟩
    have hx : WordAt c.m0.dmem (rspOf c.m0) 8 (BitVec.ofNat 64 (wordOf c.m0.dmem (rspOf c.m0) 8)).toNat := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
      exact ⟨hm, rfl⟩
    have hy : WordAt st.data.dmem (c.fr 296) 8 (BitVec.ofNat 64 (wordOf c.m0.dmem (rspOf c.m0) 8)).toNat := by
      rw [top]
      refine hx.of_agree fun i hi => ?_
      have h := M.body.ret i hi
      have e : c.fr (296 + i) = rspOf c.m0 + BitVec.ofNat 64 i := by
        rw [← top]
        unfold WCall.fr
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      rw [e] at h
      exact h
    rw [ProverAsm.Runtime.LibcWitness.retOf_word hx]
    refine congrArg Int64.ofBitVec ?_
    refine (ProverX64V3Clmul.Trace.eval_load (env := env) (r := 0) (off := 296) hy).trans ?_
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · have hr := calleeSaved_mem hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact sv (.rbx, 248) (List.mem_of_getElem? (i := 0) rfl)
    · exact sv (.rbp, 288) (List.mem_of_getElem? (i := 5) rfl)
    · exact sv (.r12, 256) (List.mem_of_getElem? (i := 1) rfl)
    · exact sv (.r13, 264) (List.mem_of_getElem? (i := 2) rfl)
    · exact sv (.r14, 272) (List.mem_of_getElem? (i := 3) rfl)
    · exact sv (.r15, 280) (List.mem_of_getElem? (i := 4) rfl)

end

end

#guard_axioms Settled.post

end ProverX64V3Clmul.Ntt.WithMessage
