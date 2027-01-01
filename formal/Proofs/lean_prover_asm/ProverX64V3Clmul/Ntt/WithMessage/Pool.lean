module

public import ProverX64V3Clmul.Ntt.WithMessage.Ends
public import ProverX64V3Clmul.Ntt.DeepMsg.Pool
public import ProverAsm.Contract.Commit.SinkSite
import all ProverX64V3Clmul.Ntt.WithMessage.Walks
import ProverAsm.Heavy

/-!
# `DeepPass::with_message`: the dispatch on the pool

From `POOL`'s test (72) to 188, with two tasks and two threads or more.

- `At56.openPre`, `AtOpen`: the kit's facts at the store that opens the dispatch, and the dispatch there (`AtOpen.at`).
- `AtOpen.byte`: a byte that no claim writes, in a claim's memory.
- `WCall.Pre.sinkStart`, `WCall.Pre.jobReady`: the sink's bytes and its job at the entry.
- `AtOpen.tramp`: the closure's code for each legal place of the claims' stacks (`msgTrampOk`).
- `pool_run`: the dispatch. It stops where the sink stops, or at a refused allocation of a scratch, or it comes to 188.
-/

namespace ProverX64V3Clmul.Ntt.WithMessage

open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters
open ProverAsm.Runtime hiding Buf
open ProverAsm.Contract.Commit ProverAsm.Contract.Commit.TransformJobs
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.DispKit
open ProverX64V3Clmul.Ntt.DeepPassWithMessage (code)
open ProverX64V3Clmul.Ntt.DeepMsg (MsgAt msgTrampOk)

set_option Elab.async false

@[expose] public section

/-- **At the store that opens the dispatch** (100), from the head at `d0`, for claims with `S` bytes of stack. `m` is the
sequential view of `drain`'s call. -/
structure AtOpen [Host] (c : WCall) (k S : Nat) (σ' : RtState) (sh o : MachineState) (m : MachineData) : Prop where
  head : At56 c k σ' sh
  two : 2 ≤ c.T
  core : AtCore site k c.ctx .r14 100 c.tasks sh.data o
  shut : ∃ v, entryClosed ≤ v ∧ WordAt o.data.dmem (c.pool + BitVec.ofNat 64 poolEntry) 8 v
  it : reg o.data .rbp = c.it
  m_eq : m = view k S c.T c.pool c.wp (c.base + 16#64) σ'.thr o.data
  facts : OpenFacts site c.ctx σ' c.sc.lines c.tasks S sh.data o.data m

/-- The job. -/
abbrev WCall.job [Kraken.Labels] (c : WCall) : Job := site.job c.ctx c.tasks

/-- The bytes that the sink's calls write, beside the runtime's: the job's, `Fresh`, and the scratches' cells. -/
def Given (c : WCall) (q : BitVec 64) : Prop :=
  JobByte c.J c.H c.m0.dmem q ∨ c.j.Fresh q ∨ ∃ i < c.T, InRange (scratchCell (c.sc.tbs i) c.sc.off) scratchCellBytes q

end

public section

section
variable [Kraken.Labels] {c : WCall} {StpS : MachineState → Prop} {Bad : BitVec 64 → Prop} {exe : Executable} {σ' : RtState}
  {q : BitVec 64}

namespace WCall.Pre

variable (p : c.Pre StpS Bad exe)
include p

omit p in
/-- What a late worker writes is among the pool's bytes. -/
theorem late_pool (hT : 2 ≤ c.T) (hq : LateMem c.σ c.T c.sc.tbs q) :
    PoolBytes c.σ c.T c.pool c.wp c.cell c.sc.tbs c.m0.dmem q := by
  rcases hq with hq | ⟨i, h0, hi, hq⟩
  · exact .inr (.inr ⟨hT, hq⟩)
  · exact .inr (.inl ⟨i, hi, .inr hq⟩)

/-- A worker's entry lies in the workers' array. -/
theorem entry_arr (hT : 2 ≤ c.T) {i : Nat} (hi : i < c.T)
    (hq : InRange (c.wp + BitVec.ofNat 64 (workerBytes * i)) workerBytes q) : InRange c.wp (workerBytes * c.T) q := by
  have hnw : NoWrap c.wp (workerBytes * c.T) := (ProverX64V3Clmul.Runtime.PoolAt.array (p.poolReady.1.2.1 hT).pool).2
  have h1 := Nat.mul_le_mul_left workerBytes (Nat.succ_le_of_lt hi)
  unfold NoWrap workerBytes at hnw
  unfold InRange workerBytes at hq ⊢
  unfold workerBytes at h1
  bv_omega

/-- A worker's `WORKER_ID` is not in the pool's memory: that is made of live blocks. -/
theorem id_pool (hT : 2 ≤ c.T) (hq : IdMem c.T c.sc.tbs q) : ¬ PoolMem c.pool c.wp c.T c.m0.dmem q := by
  obtain ⟨i, h0, hi, hq⟩ := hq
  obtain ⟨-, -, -, -, -, -, hb⟩ := p.poolReady.1.2.2.2.1 i hi
  have hb := hb q (.inr (.inl hq))
  obtain ⟨l1, l2, l3, -⟩ := p.poolReady.1.2.2.2.2.2.2.1 hT
  rintro ⟨-, hx | hx | ⟨j, hj, hw, hx⟩⟩
  · exact hb _ l1 hx
  · exact hb _ l2 hx
  · refine hb _ (l3 j hj hw).1 ?_
    replace hx : InRange (threadOf c.m0.dmem c.wp j + BitVec.ofNat 64 threadParker) 4 q := hx
    unfold InRange threadParker threadBytes at *
    bv_omega

/-- **The sink's bytes at the entry.** -/
theorem sinkStart {Loc : Type} {P : SinkParts Loc} (e1 : P.j = c.j) (e2 : P.J = c.J) (e3 : P.H = c.H) :
    SinkStart P c.S c.σ c.T c.pool c.wp c.cell c.sc c.m0 := by
  have off : ∀ q, JobByte c.J c.H c.m0.dmem q → OffRt c.σ c.T c.sc.tbs c.sc.off c.sc.lines q := fun q hq => by
    rcases hq with hq | ⟨b, hb, hx⟩
    · obtain ⟨h1, h2, h3⟩ := p.jobGot q hq
      exact ⟨h2, h1, fun i hi hx => hx.elim (fun hx => (p.cells i hi q hx).1 (.inl hq)) (h3 i hi)⟩
    · exact (p.heap.2.1 b hb).2 q hx
  refine ⟨?_, ?_, fun q hq => ?_, fun q hq => ?_, fun q hq => ?_, fun q hq => ?_, fun b hb => ?_, fun q hq => ?_, ?_, ?_⟩
  · rw [e1]; exact p.ready.1
  · rw [e2, e3]; exact p.heap.1
  · rw [e1, e2, e3]
    obtain ⟨h1, -, h3⟩ := p.stack q hq
    exact ⟨h3, h1⟩
  · rw [e2, e3] at hq
    exact ⟨off q hq, p.job q (.inl hq)⟩
  · rw [e3] at hq
    exact p.heapRo q (.inl hq)
  · rw [e1] at hq
    exact ⟨(p.job q (.inr hq)).1, p.heapRo q (.inr hq), (p.job q (.inr hq)).2⟩
  · rw [e3] at hb
    exact (p.heap.2.1 b hb).1
  · rw [e1]; exact p.fresh q hq
  · rw [e1]; exact p.trans
  · rw [e1, e2]
    exact fun d d' h q h1 h2 h3 => p.same d d' h q h1 h2 h3

omit [Kraken.Labels] p in
/-- A block's number of words. -/
theorem blk_length (b : Nat) : (c.blk b).length = 2 ^ c.k * c.a.numNtts := by
  unfold WCall.blk blockRows
  rw [List.length_map, List.length_range]

/-- **The job is ready** in each memory that has the job's bytes of the entry. -/
theorem jobReady (hC : c.j.Composes c.J c.H) {mem : DataMem}
    (ha : ∀ q, JobByte c.J c.H c.m0.dmem q → mem.get? q = c.m0.dmem.get? q) :
    c.j.Ready 0 (2 ^ c.a.N) c.k c.blk mem ∧ c.j.Inv mem ∧ ∀ i < c.tasks, BlockReady c.j 0 c.k c.blk i mem := by
  obtain ⟨r1, r2, r3⟩ := p.ready
  have ag : AgreeJH c.J c.H c.m0.dmem mem := fun q hq => (ha q hq).symm
  have i1 : c.j.Inv mem := hC.inv _ _ ag r1
  have i2 : ∀ f, 0 ≤ f → f < 0 + 2 ^ c.a.N → ¬ c.j.Done mem f := fun f h1 h2 => hC.notDone _ _ ag f (r2 f h1 h2)
  have i3 : ∀ i < 2 ^ c.a.N / 2 ^ c.k, c.j.Pre (0 + i * 2 ^ c.k) (c.blk (0 + i * 2 ^ c.k)) mem := fun i hi =>
    hC.pre _ _ ag _ _ (r3 i hi)
  have hd := p.tasks_div
  refine ⟨⟨i1, i2, i3⟩, i1, fun i hi => ⟨i3 i (by rw [hd]; exact hi), i2 _ (Nat.zero_le _) ?_, ?_⟩⟩
  · rw [Nat.zero_add, Nat.zero_add, ← p.dom]
    exact Nat.mul_lt_mul_of_pos_right hi (Nat.two_pow_pos _)
  · rw [blk_length, Nat.zero_add]
    exact hC.fits _ _ ag _ _ _ (p.fits i (by
      show i < 2 ^ c.a.N / 2 ^ c.k
      rw [hd]
      exact hi))

/-- The job's bytes are data memory. -/
theorem job_some (hC : c.j.Composes c.J c.H) (hq : JobByte c.J c.H c.m0.dmem q) : (c.m0.dmem.get? q).isSome := by
  rcases hq with hj | ⟨b, hb, hx⟩
  · exact hC.mapped _ _ p.ready.1 hj
  · exact live_mapped ⟨p.runtime.2.1, p.runtime.2.2.1, p.runtime.2.2.2.2.1⟩ (p.heap.2.1 b hb).1 hx

/-- **What the sink's calls write** is off the call's stack, off `IN_TASK`, and off what a dispatch reads. -/
theorem given_off (hq : Given c q) : ¬ scratchRet c.m0 c.S q ∧ q ≠ c.it ∧
    ¬ DispatchReads c.pool c.wp c.T c.cell c.m0.dmem q ∧
      ¬ InRange (addrOf withMessageVtableLabel + BitVec.ofNat 64 vtableCall) 8 q := by
  have vt : InRange (addrOf withMessageVtableLabel + BitVec.ofNat 64 vtableCall) 8 q →
      InRegions (c.a.regions (reg c.m0 .rsi) c.ev c.tb ++ tableRegions runLayersTables ++ withMessageRo c.a) q := fun hx =>
    ⟨_, List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)), hx⟩
  rcases hq with hq | hq | ⟨i, hi, hq⟩
  · exact ⟨fun hs => (p.stack q hs).1 hq, fun e => p.itJob.1 (by rw [← e]; exact hq),
      (p.job q (.inl hq)).1, fun hx => (p.inputs q (vt hx)).1 hq⟩
  · exact ⟨fun hs => (p.stack q hs).2.2 hq, fun e => p.itJob.2 (by rw [← e]; exact hq),
      (p.job q (.inr hq)).1, fun hx => (p.inputs q (vt hx)).2 hq⟩
  · have hr := cell_region hi hq
    exact ⟨p.scrStack q hr, fun e => p.it_scr (by rw [← e]; exact hr), fun hx => (p.pool_off (.inl hx)).2.2.2.1 hr,
      fun hx => (p.ro_off ⟨_, vt_mem (c := c), hx⟩).2.2.2 hr⟩

end WCall.Pre

/-- What the runtime may take later, from the memory `m` of the same call, it may take at the entry, or it is a line. -/
theorem Mid.rtMem {d m : DataMem} (h : Mid c σ' d) (hk : Kept d m) (hq : RtMem σ' c.T c.sc.lines m q) :
    RtMem c.σ c.T c.sc.lines c.m0.dmem q := by
  rcases hq with hq | hq | ⟨i, hi, hq⟩
  · exact (h.own q hq).imp_right .inl
  · refine Classical.byContradiction fun hn => ProverAsm.Runtime.not_none_of_some (hk q (h.kept q (fun hx => hn (hx.imp_right .inl)) ?_)) hq
    cases hm : c.m0.dmem.get? q with
    | none => exact absurd (.inr (.inl (by rw [hm]; rfl))) hn
    | some v => rfl
  · exact .inr (.inr ⟨i, hi, hq⟩)

end

section
variable [Host] {c : WCall} {StpS Stp : MachineState → Prop} {Bad : BitVec 64 → Prop} {k S : Nat} {σ' : RtState}
  {sh o : MachineState} {m : MachineData} {q : BitVec 64}

/-- **The kit's facts of the head as the pool's entry.** -/
theorem At56.openPre (p : c.Pre StpS Bad Host.exe) (hS : 296 ≤ c.S) (hT : 2 ≤ c.T) (h : At56 c k σ' sh) :
    OpenPre site c.ctx σ' c.sc.lines sh.data := by
  have pm : ∀ {q}, PoolMem c.pool c.wp c.T sh.data.dmem q → DispatchReads c.pool c.wp c.T c.cell c.m0.dmem q := fun hq =>
    .inl ((h.mid.poolMem p).1 hq)
  have off : ∀ {q}, ¬ scratchRet c.m0 c.S q → q ≠ c.it → ¬ PoolMem c.pool c.wp c.T c.m0.dmem q →
      OffPub site c.ctx sh.data.dmem q := fun h1 h2 h3 =>
    ⟨fun hx => h1 ((stkE hS).1 hx), h2, fun hx => h3 ((h.mid.poolMem p).1 hx)⟩
  have late : ∀ {q}, LateMem σ' c.T c.sc.tbs q → LateMem c.σ c.T c.sc.tbs q := fun hq => lateMem_same h.mid.thr hq
  have hit := (p.poolReady.2.2.2.1 hT)
  refine ⟨h.mid.entry p hS hT h.rsp, fun q hq hl => ?_, fun q hq => ?_, fun i hi q hq => ?_, fun q hq => ?_, fun q hq => ?_⟩
  · exact (p.pool_off (WCall.Pre.late_pool hT (late hl))).2.2.2.2 ⟨_, List.mem_append_right _ (vt_mem (c := c)), hq⟩
  · obtain ⟨i, h0, hi, hq⟩ := hq
    have e : σ'.tls i = c.sc.tbs i := by
      rw [h.mid.thr.1]
      exact (p.poolReady.1.2.2.2.1 i hi).2.2.2.2.1
    rw [e] at hq
    have hq : IdMem c.T c.sc.tbs q := ⟨i, h0, hi, hq⟩
    have hl : LateMem c.σ c.T c.sc.tbs q := .inr hq
    exact off (p.pool_off (WCall.Pre.late_pool hT hl)).1 (fun e => hit.1 (by have e' : c.sc.tbs 0 + addrOf inTaskDtpoffLabel = q := e.symm; rw [e']; exact hl))
      (p.id_pool hT hq)
  · have hr := cell_region hi hq
    exact off (p.scrStack q hr) (fun e => p.it_scr (by rw [← e]; exact hr)) fun hx => (p.pool_off (.inl (.inl hx))).2.2.2.1 hr
  · exact off (p.shared.2.2.2.2.1 hT q hq).1
      (fun e => p.inTaskPool.2 hT (by have e' : c.sc.tbs 0 + addrOf inTaskDtpoffLabel = q := e.symm; rw [e']; exact hq))
      (hit.2.2 q hq).1
  · have hl := late hq
    obtain ⟨l1, l2, l3, l4⟩ := p.poolReady.2.2.1 hT q hl
    exact ⟨fun hx => (p.pool_off (WCall.Pre.late_pool hT hl)).1 ((stkE hS).1 hx),
      fun e => hit.1 (by have e' : c.sc.tbs 0 + addrOf inTaskDtpoffLabel = q := e.symm; rw [e']; exact hl),
      fun hx => hx.elim (fun hx => l3 (.inl hx)) fun hx => hx.elim (fun hx => l3 (.inr (.inl hx))) l4,
      fun hx => l3 (.inr (.inr hx))⟩

/-- **From `POOL`'s test to the store that opens the dispatch.** -/
theorem to_open (p : c.Pre StpS Bad Host.exe) (hk : NativeRustcX64.Placed code k) (hS : 296 ≤ c.S)
    (hSd : S + drainFrame + 296 ≤ c.S) (h : At56 c k σ' sh) {st : MachineState} (hp : AtPool head k c.ctx c.tasks sh.data st) :
    Eventually (step1 Host.exe) (fun o => ∃ m, AtOpen c k S σ' sh o m) st := by
  have hT : 2 ≤ c.T := hp.T2
  have HK := h.headK p hS
  have hI := HK.inv
  obtain ⟨lv, hw, hok⟩ := open_lock
  refine (lock_core hk HK hw hok (by decide +kernel) (by decide +kernel) hp).2.2.mono fun o ⟨hc, lf, hex, hm⟩ => ?_
  simp only [openMore, Bool.and_eq_true, decide_eq_true_eq] at hex
  obtain ⟨h1, h2, -, -, h5, -⟩ := view_regs (k := k) (S := S) (T := c.T) (p := c.pool) (wp := c.wp) (F := c.base + 16#64)
    (thr := σ'.thr) (o := o.data)
  obtain ⟨m1, m2, m3⟩ := view_mem (k := k) (S := S) (T := c.T) (p := c.pool) (wp := c.wp) (base := c.base) (thr := σ'.thr)
    (o := o.data)
  refine ⟨_, h, hT, hc, ?_, ?_, rfl, openFacts hI (h.openPre p hS hT) h.rsp hT (by decide +kernel) (by decide +kernel)
    (show S + drainFrame + 8 ≤ c.S - 288 by omega) hc.mem (h2.trans (show c.base + 16#64 - 8#64 = c.base + 8#64 by bv_omega)) h1 (m1.trans hc.df) m2 m3⟩
  · obtain ⟨v, hv, hw⟩ := (hI.pool hT).closed
    refine ⟨v, hv, hw.of_agree fun i hi => ?_⟩
    have hun := Option.isNone_iff_eq_none.mp (List.all_eq_true.mp hex.1 i (List.mem_range.mpr hi))
    have hb := hm.mem 3 c.pool 640 rfl (256 + i) (by omega)
    unfold memByte at hb
    rw [hun] at hb
    rw [show poolEntry = 256 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hb.trans (hp.pool _ hT ⟨hT, .inl (ProverX64V3Clmul.Runtime.inRange_add (by decide) (by unfold poolBytes; omega))⟩)
  · refine (hm.regs .rbp _ hex.2).trans ((hp.regs (.rbp, itS) List.mem_cons_self).trans ?_)
    exact HK.it

namespace AtOpen

variable (A : AtOpen c k S σ' sh o m) (p : c.Pre StpS Bad Host.exe) (hS : 296 ≤ c.S) (hSd : S + drainFrame + 296 ≤ c.S)
include A p hS hSd

omit hS hSd in
/-- What the call did from its entry to `drain`'s call. -/
theorem since : CallSince c.T c.pool c.wp [] c.σ c.sc.lines c.m0.dmem σ' c.sc.lines m.dmem :=
  (A.head.mid.since p A.two).trans A.facts.sinceV

/-- `drain`'s stack is below the frame. -/
theorem stk (hq : scratchRet m (S + drainFrame) q) : scratchRet c.m0 c.S q ∧ q.toNat < c.base.toNat + 16 := by
  refine ⟨(stkE hS).1 (A.facts.scr q hq), ?_⟩
  obtain ⟨g1, g2, -⟩ := p.geo
  have hb := base_toNat p hS
  have e8 : (rspOf m).toNat = c.base.toNat + 8 := by
    rw [A.facts.rsp]
    exact toNat_add_ofNat _ _ (by
      show c.base.toNat + 8 < _
      omega)
  have e := ProverAsm.Commit.X64.toNat_sub_ofNat (x := rspOf m) (n := S + drainFrame) (by omega)
  have hq : InRange (rspOf m - BitVec.ofNat 64 (S + drainFrame)) (S + drainFrame + 8) q := hq
  rw [NativeRustcX64.Sym.inRange_iff (by omega)] at hq
  omega

omit hSd in
/-- **The memory of `drain`'s call at a byte** that the publication does not write. -/
theorem mem_eq (h1 : scratchRet c.m0 c.S q → c.base.toNat + 40 ≤ q.toNat ∧ q.toNat < c.base.toNat + 304)
    (h2 : q ≠ c.it) (h3 : ¬ PoolMem c.pool c.wp c.T c.m0.dmem q) : m.dmem.get? q = sh.data.dmem.get? q := by
  obtain ⟨g1, g2, -⟩ := p.geo
  have hb := base_toNat p hS
  have K := A.facts.memV.keep
  have hlo : c.ctx.lo.toNat + (c.S - 288 - 8) = c.base.toNat := (frameOk p hS).lo
  have h3' : ¬ PoolMem c.pool c.wp c.T sh.data.dmem q := fun hx => h3 ((A.head.mid.poolMem p).1 hx)
  have lowN : ¬ InRange c.ctx.lo (c.S - 288 - 8) q := fun hx => by
    rw [NativeRustcX64.Sym.inRange_iff (by omega)] at hx
    have := h1 (p.stk_iff.2 (by omega))
    omega
  by_cases hf : InRange c.base 304 q
  · have hf' := hf
    rw [NativeRustcX64.Sym.inRange_iff (by omega)] at hf'
    have h40 := h1 (p.stk_iff.2 (by omega))
    refine K.frame q (fun hx => ?_) hf
    rcases hx with hx | hx | ⟨s, hs, hx⟩ | hx | hx
    · exact h2 hx
    · have hx : InRange c.base 16 q := hx
      rw [NativeRustcX64.Sym.inRange_iff (by omega)] at hx
      omega
    · have hs : s ∈ [((28 : Nat), (4 : Nat), DVal.zero), (32, 8, DVal.lock)] := hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl
      · obtain ⟨i, a1, a2, rfl⟩ := WCall.Pre.fr_in (c := c) (o := 28) (n := 4) hx
        rw [(p.fr_stk hS (by omega)).2] at h40
        omega
      · obtain ⟨i, a1, a2, rfl⟩ := WCall.Pre.fr_in (c := c) (o := 32) (n := 8) hx
        rw [(p.fr_stk hS (by omega)).2] at h40
        omega
    · exact h3' hx.2
    · exact lowN hx
  · refine K.same q fun hx => ?_
    rcases hx with hx | hx | hx | hx
    · exact h2 hx
    · exact hf hx
    · exact h3' hx.2
    · exact lowN hx

omit hSd in
/-- **The job's bytes at `drain`'s call** are the entry's. -/
theorem job_eq (hC : c.j.Composes c.J c.H)
    (hq : JobByte c.J c.H c.m0.dmem q) : m.dmem.get? q = c.m0.dmem.get? q := by
  have S0 := p.sinkStart (P := siteParts Unit c.Ss c.a.sink c.j c.J (dispatchRo c.T) c.H 0 c.k c.blk) rfl rfl rfl
  obtain ⟨o1, o2, o3, -⟩ := p.given_off (.inl hq)
  have hown := (S0.job q hq).1.1
  have hm := p.job_some hC hq
  exact (A.mem_eq p hS (fun hx => absurd hx o1) o2 fun hx => o3 (.inl hx)).trans (A.head.mid.far o1 hown hm o2)

section
variable {stk : Nat → BitVec 64} {mem : DataMem} {slot : BitVec 64 → Prop}

omit hS hSd in
/-- `AtOpen.free`, with the dispatch written out. -/
private theorem free0 (hS : 296 ≤ c.S) (hSd : S + drainFrame + 296 ≤ c.S)
    (En : EntryAt (dispOf c.rt S c.T c.sc.tbs c.sc.off c.job c.cell σ' c.sc.lines 0 m slot (fun _ => False) Stp stk mem)) (Pl : ProverAsm.Runtime.Placed S c.T stk σ' m mem)
    (h1 : scratchRet c.m0 c.S q → c.base.toNat + 40 ≤ q.toNat ∧ q.toNat < c.base.toNat + 304) (h2 : q ≠ c.it)
    (h3 : ¬ PoolBytes c.σ c.T c.pool c.wp c.cell c.sc.tbs c.m0.dmem q) (h4 : ¬ c.σ.own q)
    (h5 : ¬ InRegions (c.sc.regions c.T) q) (h6 : (c.m0.dmem.get? q).isSome) (h7 : GotApart q 1) :
    let D := dispOf c.rt S c.T c.sc.tbs c.sc.off c.job c.cell σ' c.sc.lines 0 m slot (fun _ => False) Stp stk mem
    (¬ D.Local q ∧ (D.mem.get? q).isSome ∧ ¬ LocalJob.S0 D q ∧ ¬ D.Barred q ∧
      ∀ w < D.T, ¬ InRange (scratchCell (D.tbs w) D.off) scratchCellBytes q) ∧ D.mem.get? q = sh.data.dmem.get? q := by
  intro D
  have hp : ¬ PoolMem c.pool c.wp c.T c.m0.dmem q := fun hx => h3 (.inl (.inl hx))
  have hmq := A.mem_eq p hS h1 h2 hp
  have hsm : (sh.data.dmem.get? q).isSome := A.head.mid.kept q (fun hx => hx.elim h4 (ProverAsm.Runtime.not_none_of_some h6)) h6
  have hm : (m.dmem.get? q).isSome := by rw [hmq]; exact hsm
  have hsc : ¬ scratch m (S + drainFrame) q := fun hx => by
    obtain ⟨s1, s2⟩ := A.stk p hS hSd (BarFix.toRet hx)
    have := h1 s1
    omega
  obtain ⟨b1, b2⟩ := free_byte (S' := S) (job := c.job) (lines := c.sc.lines) (md := m) (c0 := 0) (stk := stk) (mem := mem)
    (slot := slot) (priv := fun _ => False) (stop := Stp) A.two p.entry (A.since p) A.facts.rdi h3 h7 not_false
  have hn : ¬ ∃ w < D.T, D.Stk w q := Pl.off hm hsc
  have hrt : ¬ RtMem σ' c.T c.sc.lines m.dmem q := by
    rintro (hx | hx | ⟨w, hw, hx⟩)
    · exact (A.head.mid.own q hx).elim h4 (ProverAsm.Runtime.not_none_of_some h6)
    · exact ProverAsm.Runtime.not_none_of_some hm hx
    · exact h5 (line_region hw hx)
  refine ⟨⟨fun hl => ?_, Pl.mapped hm, fun hx => hrt (Pl.rtMem (src_iff.1 hx)), b1, fun w hw hx => h5 (cell_region hw hx)⟩,
    (Pl.eq hn).trans hmq⟩
  exact (show D.Stacks q ∨ D.Id q ∨ D.Ctr q from hl).elim (fun hx =>
    (show (∃ w < D.T, D.Stk w q) ∨ scratch D.m (D.S + drainFrame) q from hx).elim hn hsc) fun hx =>
      hx.elim b2 (En.not_ctr b1)

omit hS hSd in
/-- **A byte off all that the dispatch uses**, in the claims' memory: as at the head, and shared. -/
theorem free (hS : 296 ≤ c.S) (hSd : S + drainFrame + 296 ≤ c.S)
    {D : Disp} (hD : dispOf c.rt S c.T c.sc.tbs c.sc.off c.job c.cell σ' c.sc.lines 0 m slot (fun _ => False) Stp stk mem = D)
    (En : EntryAt D) (Pl : ProverAsm.Runtime.Placed S c.T stk σ' m mem)
    (h1 : scratchRet c.m0 c.S q → c.base.toNat + 40 ≤ q.toNat ∧ q.toNat < c.base.toNat + 304) (h2 : q ≠ c.it)
    (h3 : ¬ PoolBytes c.σ c.T c.pool c.wp c.cell c.sc.tbs c.m0.dmem q) (h4 : ¬ c.σ.own q)
    (h5 : ¬ InRegions (c.sc.regions c.T) q) (h6 : (c.m0.dmem.get? q).isSome) (h7 : GotApart q 1) :
    (¬ D.Local q ∧ (D.mem.get? q).isSome ∧ ¬ LocalJob.S0 D q ∧ ¬ D.Barred q ∧
      ∀ w < D.T, ¬ InRange (scratchCell (D.tbs w) D.off) scratchCellBytes q) ∧ D.mem.get? q = sh.data.dmem.get? q := by
  subst hD
  exact A.free0 p hS hSd En Pl h1 h2 h3 h4 h5 h6 h7

omit hS hSd in
/-- **The job's heap in the claims' memory** is the entry's. -/
theorem heap_eq (hS : 296 ≤ c.S) (hSd : S + drainFrame + 296 ≤ c.S) (hC : c.j.Composes c.J c.H)
    {D : Disp} (Pl : ProverAsm.Runtime.Placed D.S D.T D.stk D.σ D.m D.mem) (e1 : D.S = S) (e2 : D.m = m) :
    c.H D.mem = c.H c.m0.dmem := by
  refine (p.heap.1 c.m0.dmem D.mem fun q hq => ?_).symm
  have hq : JobByte c.J c.H c.m0.dmem q := hq
  have hj := A.job_eq p hS hC hq
  have hns := (p.given_off (.inl hq)).1
  have hm : (D.m.dmem.get? q).isSome := by rw [e2, hj]; exact p.job_some hC hq
  have hsc : ¬ scratch D.m (D.S + drainFrame) q := fun hx => by
    rw [e1, e2] at hx
    exact hns (A.stk p hS hSd (BarFix.toRet hx)).1
  have hn := Pl.off hm hsc
  have he : D.mem.get? q = m.dmem.get? q := by rw [← e2]; exact Pl.eq hn
  exact (he.trans hj).symm

omit hS hSd in
/-- **The closure's code is the claims' own code**, at each legal place of the claims' stacks. -/
theorem tramp {kc ka kf kr N0 : Nat} (hS : 296 ≤ c.S) (hSd : S + drainFrame + 296 ≤ c.S) (hC : c.j.Composes c.J c.H)
    (hBad : ∀ q, Bad q → InHole q)
    (hk : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.WithMessageClosure1.code kc)
    (hka : NativeRustcX64.Placed ProverX64V3Clmul.Std.AllocGlobal2.code ka)
    (hkf : NativeRustcX64.Placed ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code kf)
    (hkr : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.Register.code kr)
    (hnull : ∀ st, ClaimNull (ProverX64V3Clmul.Runtime.ReservePcsSeg.growCalls kf) st → Stp st)
    (hL : ProverX64V3Clmul.Ntt.GatheredRun.RunLayersWide N0) (h1 : c.Ss + 240 ≤ S) (h2 : c.rt.budget + 368 ≤ S)
    (h3 : c.rt.budget + N0 + 288 ≤ S) {D : Disp}
    (hD : dispOf c.rt S c.T c.sc.tbs c.sc.off c.job c.cell σ' c.sc.lines 0 m slot (fun _ => False) Stp stk mem = D)
    (En : EntryAt D) (hB : BarFix D) (Pl : ProverAsm.Runtime.Placed S c.T stk σ' m mem) {Loc : Type} (P : SinkParts Loc)
    (e1 : P.S = c.Ss) (e2 : P.sink = c.a.sink) (e3 : P.j = c.j) (e4 : P.J = c.J) (e5 : P.H = c.H) (e6 : P.first = 0)
    (e7 : P.k = c.k) (e8 : P.blk = c.blk) (J : JobPlace D P) (r : ProverX64V3Clmul.Ntt.HandOver.HoSinkRep D P)
    (hlen : ∀ c i, 0 < (P.segs c i).length) (hwords : ∀ d, AlignedWords (P.L d)) (Q : DataMem × (Claim → Loc) → Prop)
    (steps : Claim → List (DataMem × Loc → DataMem × Loc)) (l0 : Claim → Loc) :
    ∃ X, TrampOk D P X Q Bad steps l0 c.j.Same (SinkEnd D P steps l0 c.j.Same) := by
  have use := fun {q} => A.free (q := q) p hS hSd hD En Pl
  have got : ∀ {l q}, l ∈ ProverX64V3Clmul.Ntt.GatheredRun.GJob.gotSyms → InRange (gotAddr l) 8 q → _ := fun {l q} hl hq =>
    ProverX64V3Clmul.Ntt.Transform.got_byte (l := l) (q := q) En hB (by subst hD; exact Pl) (by subst hD; exact A.facts.rtV.2.2) hl hq
  have EO : LocalJob.EntryOk D := by subst hD; exact En.ok Pl
  have itS : ∀ {q}, scratchRet c.m0 c.S q → q ≠ c.it := fun hs e => p.inTaskOff.2.2.1 (by rw [e] at hs; exact hs)
  have ins : ∀ q, InRegions c.ins q → _ := fun q hq => by
    obtain ⟨⟨a1, a2, a3, a4⟩, a5, -, -⟩ := p.ins_off hq
    refine use (fun hx => absurd hx a1) (fun e => ?_) a5 a2 a4 (p.ins_some hq) a3
    obtain ⟨r, hr, hx⟩ := hq
    rw [e] at hx
    exact (WCall.Pre.ins_mem hr).elim (fun h => p.it_arg ⟨r, h, hx⟩) fun h => p.it_ro ⟨r, h, hx⟩
  have frm : ∀ i, 56 ≤ i → i < 304 → _ := fun i h56 hi => by
    obtain ⟨hs, e⟩ := p.fr_stk hS hi
    exact use (q := c.fr i) (fun _ => by omega) (itS hs) (fun hx => (p.pool_off hx).1 hs) (p.stk_own hs)
      (fun hx => p.scrStack _ hx hs) (p.stk_some hs) (p.stk_got hs)
  refine ⟨_, msgTrampOk (x := c.msgArgs) (k := kc) (ka := ka) (kf := kf) (kr := kr) (N0 := N0) J ?_ r hlen hwords⟩
  have room : ∀ w < c.T, S ≤ (stk w).toNat ∧ (stk w).toNat + 8 ≤ 2 ^ 64 := fun w hw => ⟨(Pl.room w hw).1, (Pl.room w hw).2.1⟩
  have he : FrameWords c D.mem := (A.head.body.keep fun i h56 hi => (frm i h56 hi).2).words
  have PD : ProverAsm.Runtime.Placed D.S D.T D.stk D.σ D.m D.mem := by subst hD; exact Pl
  have off : ∀ q, D.Stacks q → ¬ Bad q := fun q hq hx => by
    have sc : scratch D.m (D.S + drainFrame) q → False := fun hx' => by
      rw [← hD] at hx'
      exact (p.stack q (A.stk p hS hSd (BarFix.toRet hx')).1).2.1 hx
    exact (show (∃ w < D.T, D.Stk w q) ∨ scratch D.m (D.S + drainFrame) q from hq).elim
      (fun hx' => (PD.stk hx').2.elim sc fun hx' => hx'.2.2 (hBad q hx)) sc
  have hHm : c.H D.mem = c.H c.m0.dmem := A.heap_eq p hS hSd hC PD (by subst hD; rfl) (by subst hD; rfl)
  subst hD
  refine msg_at p hS hk hka hkf hkr hL EO hB hnull rfl (Nat.le_refl c.T) rfl rfl rfl rfl rfl
    e1 e2 e3 e4 e5 e6 e7 e8 h1 h2 h3 room off (fun q hq => ?_) (fun q hq => ?_) he ?_
  · rcases hq with hq | ⟨l, hl, hq⟩
    · rcases WCall.Pre.cases hq with ⟨i, h1, h2, rfl⟩ | hq
      · exact (frm i h1 (by omega)).1
      · exact (ins q hq).1
    · obtain ⟨a1, a2, a3, a4, a5⟩ := got hl hq
      exact ⟨a1, a2, fun hx => a3 (src_iff.1 hx), a4, a5⟩
  · obtain ⟨⟨a1, a2, a3, a4⟩, a5, -, -⟩ := p.ins_off hq
    refine ((ins q hq).2).trans (A.head.mid.far a1 a2 (p.ins_some hq) fun e => ?_)
    obtain ⟨r, hr, hx⟩ := hq
    rw [e] at hx
    exact (WCall.Pre.ins_mem hr).elim (fun h => p.it_arg ⟨r, h, hx⟩) fun h => p.it_ro ⟨r, h, hx⟩
  · exact hHm

end

/-! ## After the wait -/

omit A hSd in
/-- What the kit says that a dispatch writes, in the call's own terms. -/
theorem dispW (h : At56 c k σ' sh) (hq : DispW site c.ctx sh.data q) :
    q = c.it ∨ (scratchRet c.m0 c.S q ∧ q.toNat < c.base.toNat + 40) ∨ PoolMem c.pool c.wp c.T c.m0.dmem q := by
  obtain ⟨g1, g2, -⟩ := p.geo
  have hb := base_toNat p hS
  have low : ∀ {i}, i < 40 → q = c.fr i → scratchRet c.m0 c.S q ∧ q.toNat < c.base.toNat + 40 := fun {i} h e => by
    obtain ⟨a1, a2⟩ := p.fr_stk hS (o := i) (by omega)
    rw [e]
    exact ⟨a1, by omega⟩
  rcases hq with hx | hx | ⟨s, hs, hx⟩ | hx | hx
  · exact .inl hx
  · have hx : InRange (c.fr 0) 16 q := by
      unfold WCall.fr
      rw [BitVec.add_zero]
      exact hx
    obtain ⟨i, a1, a2, e⟩ := WCall.Pre.fr_in hx
    exact .inr (.inl (low (by omega) e))
  · have hs : s ∈ [((28 : Nat), (4 : Nat), DVal.zero), (32, 8, DVal.lock)] := hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · obtain ⟨i, a1, a2, e⟩ := WCall.Pre.fr_in (c := c) (o := 28) (n := 4) hx
      exact .inr (.inl (low (by omega) e))
    · obtain ⟨i, a1, a2, e⟩ := WCall.Pre.fr_in (c := c) (o := 32) (n := 8) hx
      exact .inr (.inl (low (by omega) e))
  · exact .inr (.inr ((h.mid.poolMem p).1 hx.2))
  · have hlo : c.ctx.lo.toNat + (c.S - 288 - 8) = c.base.toNat := (frameOk p hS).lo
    have hx : InRange c.ctx.lo (c.S - 288 - 8) q := hx
    rw [NativeRustcX64.Sym.inRange_iff (by omega)] at hx
    have el : c.ctx.lo.toNat = (rspOf c.m0).toNat - c.S := p.lo
    exact .inr (.inl ⟨p.stk_iff.2 (by omega), by omega⟩)

omit hS hSd in
/-- **A byte that the dispatch keeps**: none of its own, of the sink's, of the pool's threads' and of the runtime's. -/
theorem kept_byte (hS : 296 ≤ c.S) {σ2 : RtState} {ls2 : Nat → BitVec 64 × Nat} {d2 : DataMem} {st' : MachineState}
    (E : OpenEnd site k c.ctx σ' c.sc.lines (Given c) sh.data d2 σ2 ls2 st')
    (h1 : scratchRet c.m0 c.S q → c.base.toNat + 40 ≤ q.toNat) (h2 : q ≠ c.it)
    (h3 : ¬ PoolMem c.pool c.wp c.T c.m0.dmem q) (h3' : ¬ LateMem c.σ c.T c.sc.tbs q) (h4 : ¬ c.σ.own q)
    (h5 : ∀ i < c.T, ¬ InRange (lineBlock (c.sc.lines i)).1 (lineBlock (c.sc.lines i)).2 q)
    (h6 : (c.m0.dmem.get? q).isSome) (h7 : ¬ Given c q) : st'.data.dmem.get? q = sh.data.dmem.get? q := by
  refine E.same q fun hx => ?_
  rcases hx with hx | hx | hx | hx
  · rcases dispW p hS A.head hx with hx | hx | hx
    · exact h2 hx
    · have := h1 hx.1
      omega
    · exact h3 hx
  · exact h7 hx
  · rcases hx with hx | ⟨i, h0, hi, hx⟩
    · exact h3' (lateMem_same A.head.mid.thr hx)
    · exact h3 ⟨A.two, .inr (.inl (p.entry_arr A.two hi hx))⟩
  · rcases A.head.mid.rtMem (fun _ h => h) hx with hx | hx | ⟨i, hi, hx⟩
    · exact h4 hx
    · exact ProverAsm.Runtime.not_none_of_some h6 hx
    · exact h5 i hi hx

/-- **What the dispatch leaves for the caller.** `d2` is the memory at the end of the wait. -/
theorem settled {σ2 : RtState} {ls2 : Nat → BitVec 64 × Nat}
    {d2 : DataMem} {st' : MachineState} {bs : List Nat} {slot : BitVec 64 → Prop}
    (r : RtStep c.rt c.T c.sc.tbs c.sc.off σ' c.sc.lines σ2 ls2 m { m with dmem := d2 })
    (hnew : NewLiveIn σ' σ2 c.T c.sc.lines ls2 (c.H d2)) (hheap : JobHeap σ2 c.T c.sc.tbs c.sc.off ls2 c.H d2)
    (hgrown : ∀ q, HeapAt c.H d2 q → HeapAt c.H c.m0.dmem q ∨ c.j.Fresh q) (hhole : HoleKept m { m with dmem := d2 })
    (hord : bs.Perm ((List.range c.tasks).map fun i => i * 2 ^ c.k))
    (hrel : SinkRel c.j (fun q => (m.dmem.get? q ≠ c.m0.dmem.get? q ∨
      DispFree (dispOf c.rt S c.T c.sc.tbs c.sc.off c.job c.cell σ' c.sc.lines 0 m slot (fun _ => False) Stp (fun _ => 0) m.dmem) q) ∧
        ¬ JobByte c.J c.H d2 q) d2 (runBlocks c.j c.blk bs c.m0.dmem))
    (E : OpenEnd site k c.ctx σ' c.sc.lines (Given c) sh.data d2 σ2 ls2 st') : Settled c σ2 ls2 st'.data.dmem := by
  have M := A.head.mid
  have hT := A.two
  have K := A.facts.memV.keep
  have pool : ∀ {q}, InRange c.pool poolBytes q → DispatchReads c.pool c.wp c.T c.cell c.m0.dmem q := fun hx =>
    .inl ⟨hT, .inl hx⟩
  have given : ∀ {q}, JobByte c.J c.H d2 q → Given c q := fun hq => hq.elim (fun hq => .inl (.inl hq)) fun hq =>
    (hgrown _ hq).elim (fun hq => .inl (.inr hq)) fun hq => .inr (.inl hq)
  have joinJ : ∀ q, JobByte c.J c.H d2 q → st'.data.dmem.get? q = d2.get? q := fun q hq => by
    obtain ⟨-, o2, o3, -⟩ := p.given_off (given hq)
    exact E.join q o2 fun hx => o3 (pool hx)
  obtain ⟨eH, hiff⟩ := jobByte_same p.heap.1 joinJ
  obtain ⟨e, he, hrel⟩ := hrel
  have loose : ∀ {q}, Loose c.σ c.T c.sc.lines [] c.m0.dmem q → RtMem c.σ c.T c.sc.lines c.m0.dmem q := fun hq =>
    hq.elim id fun ⟨_, hx, _⟩ => absurd hx List.not_mem_nil
  have L := (M.since p hT).trans E.since
  refine ⟨fun _ => L, fun q h1 h2 => L.kept q (fun hx => h1 (loose hx)) h2, fun q hq => loose (L.own q hq),
    fun i hi q hq => loose (L.lines i hi q hq), L.threads, E.rt, E.tls, fun b hb hn => r.2.2.2.1 b (by rw [M.live]; exact hb) hn,
    fun b hb hn q hq => M.rtMem K.kept (r.2.2.2.2.2.1 b hb (by rw [M.live]; exact hn) q hq), fun b hb hn => ?_, fun b hb => ?_,
    fun _ => E.idle, fun q hq => ?_, fun q hq hn => ?_, E.it, A.head.body.keep fun i h56 hi => ?_, bs, e, hord, he, fun q hq => ?_⟩
  · rw [eH]
    exact hnew b hb (by rw [M.live]; exact hn)
  · rw [eH] at hb
    exact hheap b hb
  · -- the statics
    have hr : DispatchReads c.pool c.wp c.T c.cell c.m0.dmem q := .inr hq
    obtain ⟨a1, a2, a3, a4, -⟩ := p.pool_off (.inl hr)
    have hit : q ≠ c.it := fun e => p.inTaskPool.1 (.inl (by rw [← show q = c.sc.tbs 0 + addrOf inTaskDtpoffLabel from e]; exact hr))
    have hm := p.reads_some (.inl hr)
    refine (A.kept_byte p hS E (fun hx => absurd hx a1) hit (fun hx => p.shared.1 q hx hq) (fun hx => ?_) a2
      (fun i hi hx => a4 (line_region hi hx)) hm fun hx => (p.given_off hx).2.2.1 hr).trans (M.far a1 a2 hm hit)
    obtain ⟨-, -, l3, l4⟩ := p.poolReady.2.2.1 hT q hx
    exact hq.elim (fun hq => l3 (.inl hq)) fun hq => hq.elim (fun hq => l3 (.inr (.inl hq))) fun hq =>
      hq.elim (fun hq => l3 (.inr (.inr hq))) l4
  · -- the hole
    have ns : ¬ scratchRet c.m0 c.S q := fun hx => ProverAsm.Runtime.not_none_of_some (p.stk_some hx) hn
    have hit : q ≠ c.it := fun e => by
      rw [e, show c.m0.dmem.get? c.it = some 0 from p.inTask] at hn
      cases hn
    have np : ¬ PoolMem c.pool c.wp c.T c.m0.dmem q := fun hx =>
      ProverAsm.Runtime.not_none_of_some (p.reads_some (.inl (.inl hx))) hn
    have e1 := A.mem_eq p hS (fun hx => absurd hx ns) hit np
    have h2 : (m.dmem.get? q).isNone := by rw [e1]; exact M.hole q hq hn
    rw [E.join q hit fun hx => np ⟨hT, .inl hx⟩]
    exact hhole q hq h2
  · -- the frame
    obtain ⟨hs, e⟩ := p.fr_stk hS hi
    refine A.kept_byte p hS E (fun _ => by omega) (fun e => p.inTaskOff.2.2.1 (by rw [e] at hs; exact hs))
      (fun hx => (p.pool_off (.inl (.inl hx))).1 hs) (fun hx => (p.pool_off (WCall.Pre.late_pool hT hx)).1 hs) (p.stk_own hs)
      (fun i hi hx => p.scrStack _ (line_region hi hx) hs) (p.stk_some hs) fun hx => (p.given_off hx).1 hs
  · -- the effects
    by_cases hj : JobByte c.J c.H d2 q
    · exact (joinJ q hj).trans (hrel q fun hx => hx.2 hj)
    have hq := hq.resolve_left fun hx => hj ((hiff q).1 hx)
    have hD : ¬ DispatchMem c.S c.σ c.pool c.wp c.T c.sc c.m0 q := fun hx => hq (.inl hx)
    have hit : q ≠ c.it := fun hx => hq (.inr (.inl hx))
    obtain ⟨g1, g2, -⟩ := p.geo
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
    have np : ¬ PoolMem c.pool c.wp c.T c.m0.dmem q := fun hx => hD (.inr (.inr (.inr (.inl (.inl hx)))))
    have nt : ¬ c.Took q := fun hx => hD (.inr (hx.imp_right .inl))
    have nr : ¬ RtMem c.σ c.T c.sc.lines c.m0.dmem q := fun hx => by
      rcases hx with hx | hx | ⟨i, hi, hx⟩
      · exact nt (.inl hx)
      · exact nt (.inr hx)
      · exact hD (.inr (.inr (.inr (.inr (.inl ⟨i, hi, .inr hx⟩)))))
    have low : ∀ {o : Nat}, o + 8 ≤ 640 → ¬ InRange (c.pool + BitVec.ofNat 64 o) 8 q := fun ho hx =>
      np ⟨hT, .inl (BarFix.sub hx ho (by decide))⟩
    refine (E.join q hit fun hx => np ⟨hT, .inl hx⟩).trans (hrel q fun hx => ?_)
    rcases hx.1 with hx | hx
    · exact hx ((A.mem_eq p hS (fun hx => absurd hx ns) hit np).trans
        (M.same q fun hx => hx.elim ns fun hx => hx.elim nt hit))
    · have hx : scratch m (S + drainFrame) q ∨ InRange (reg m .rdi + BitVec.ofNat 64 poolCounter) 8 q ∨
          Counts (reg m .rdi) q ∨ LateFree σ' (BitVec.ofNat 64 (wordOf m.dmem (reg m .rdi + BitVec.ofNat 64 poolWorkers)
            8)) c.T c.sc.tbs q ∨ RtMem σ' c.T c.sc.lines m.dmem q ∨
          ∃ w < c.T, InRange (scratchCell (c.sc.tbs w) c.sc.off) scratchCellBytes q := hx
      have ew : BitVec.ofNat 64 (wordOf m.dmem (reg m .rdi + BitVec.ofNat 64 poolWorkers) 8) = c.wp := there_wp A.facts.there
      have erdi : reg m .rdi = c.pool := A.facts.rdi
      rw [ew, erdi] at hx
      rcases hx with hx | hx | hx | hx | hx | ⟨w, hw, hx⟩
      · exact ns (A.stk p hS hSd (BarFix.toRet hx)).1
      · exact low (by decide) hx
      · exact hx.elim (low (by decide)) (low (by decide))
      · rcases hx with hx | ⟨i, h0, hi, hx⟩
        · exact hD (.inr (.inr (.inr (.inl (.inr ⟨hT, lateMem_same M.thr hx⟩)))))
        · exact np ⟨hT, .inr (.inl (p.entry_arr hT hi hx))⟩
      · exact nr (M.rtMem K.kept hx)
      · exact hD (.inr (.inr (.inr (.inr (.inl ⟨w, hw, .inl hx⟩)))))

end AtOpen

omit [Host] in
/-- The job's vtable is one of `transform`'s. -/
theorem vtable_mem [Kraken.Labels] : ∃ v ∈ transformVtables, c.job.vtable = addrOf v.1 :=
  ⟨(withMessageVtableLabel, closureLabel), by decide +kernel, rfl⟩

/-- The numbers of the dispatch. -/
theorem WCall.Pre.counts (p : c.Pre StpS Bad Host.exe) (hT : 2 ≤ c.T) : CounterRoom c.T c.tasks 0 ∧ 0 < c.tasks := by
  have hnw : NoWrap c.wp (workerBytes * c.T) := (ProverX64V3Clmul.Runtime.PoolAt.array (p.poolReady.1.2.1 hT).pool).2
  have h1 : c.tasks ≤ 2 ^ 48 := Nat.pow_le_pow_right (by decide) (by have := p.rate.2.2; omega)
  unfold NoWrap workerBytes at hnw
  refine ⟨⟨Nat.zero_le _, ?_⟩, Nat.two_pow_pos _⟩
  rcases Nat.le_total c.T (c.tasks / 4) with h | h
  · rw [Nat.max_eq_right h]
    omega
  · rw [Nat.max_eq_left h]
    omega

/-- **The dispatch on the pool**, from `POOL`'s test to 188. -/
theorem pool_run {kc ka kf kr N0 : Nat} (p : c.Pre StpS Bad Host.exe) (hk : NativeRustcX64.Placed code k) (hS : 296 ≤ c.S)
    (hSd : S + drainFrame + 296 ≤ c.S) (hC : c.j.Composes c.J c.H) (hst : c.j.Steps) (hBad : ∀ q, Bad q → InHole q)
    (hkc : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.WithMessageClosure1.code kc)
    (hka : NativeRustcX64.Placed ProverX64V3Clmul.Std.AllocGlobal2.code ka)
    (hkf : NativeRustcX64.Placed ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code kf)
    (hkr : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.Register.code kr)
    (hnull : ∀ st, ClaimNull (ProverX64V3Clmul.Runtime.ReservePcsSeg.growCalls kf) st → Stp st)
    (hok : StopsOk Stp) (hstp : ∀ st, StpS st → Stp st) (hd : DrainSpecMachine c.rt S c.cell c.sc.off)
    (hL : ProverX64V3Clmul.Ntt.GatheredRun.RunLayersWide N0) (h1 : c.Ss + 240 ≤ S) (h2 : c.rt.budget + 368 ≤ S)
    (h3 : c.rt.budget + N0 + 288 ≤ S) (h : At56 c k σ' sh) {st : MachineState}
    (hp : AtPool head k c.ctx c.tasks sh.data st) :
    Eventually (step1 Host.exe) (fun st' => Stp st' ∨ At188 c k st') st := by
  obtain ⟨Loc, steps, l0, L, W, hlin, hready, hwords, hreal⟩ := p.admissible
  have e1 : 2 ^ c.a.N / 2 ^ c.k = c.tasks := p.tasks_div
  have HK := h.headK p hS
  refine (to_open p hk hS hSd h hp).bind fun o ⟨m, A⟩ => ?_
  have hT := A.two
  obtain ⟨hroom, hn0⟩ := p.counts hT
  have hDA : DispatchAt c.rt S c.T c.sc.tbs c.sc.off c.job c.cell σ' c.sc.lines c.wp o m (waitCtx c.pool m).Slot
      (fun _ => False) (Host.addrOf (k + 131)) (JO k S c.T c.pool c.wp (c.base + 16#64) σ'.thr o.data)
      (Quiet.Inv (waitCtx c.pool m) (k + 113) waitTable) Stp := by
    have OF := A.facts
    rw [A.m_eq] at OF ⊢
    exact dispatchAt hok hk HK.inv hT rfl p.poolReady.1.2.2.2.2.1 p.poolReady.2.1 hroom
      (show S + drainFrame + 8 ≤ c.S - 288 by omega) (show c.rt.budget ≤ S + drainFrame by omega) A.core A.shut OF
  have hsl : ∀ q, ¬ (waitCtx c.pool m).Slot q := fun q ⟨_, ho, _⟩ => absurd ho List.not_mem_nil
  have hA : SiteOn c.m0 m c.S S c.pool (waitCtx c.pool m).Slot fun _ => False :=
    ⟨A.facts.rdi, A.facts.pre.1, fun q hq => (A.stk p hS hSd hq).1,
      fun q hq => hq.elim (fun hq => absurd hq (hsl q)) False.elim⟩
  have jm : ∀ q, JobByte c.J c.H c.m0.dmem q → m.dmem.get? q = c.m0.dmem.get? q := fun q hq => A.job_eq p hS hC hq
  obtain ⟨eH, hiff⟩ := jobByte_same p.heap.1 jm
  have JE : ∀ {P : SinkParts Loc}, P.j = c.j → P.J = c.J → P.H = c.H → P.Ro = dispatchRo c.T → ∀ stk mem,
      JobEntry (dispOf c.rt S c.T c.sc.tbs c.sc.off c.job c.cell σ' c.sc.lines 0 m (waitCtx c.pool m).Slot
        (fun _ => False) Stp stk mem) P := fun e1 e2 e3 e4 stk mem =>
    (p.sinkStart e1 e2 e3).jobEntry (by rw [e1, e2, e3]; exact hC) e4 hT p.entry (A.since p) hA
      vtable_mem A.facts.rtV
      (fun b hb _ _ => by rw [h.mid.live]; exact hb) (by rw [e2, e3]; exact jm)
      fun _ ⟨_, hr, _⟩ => absurd hr List.not_mem_nil
  have ready : ReadySteps (c.j.Ready 0 (2 ^ c.a.N) c.k c.blk) c.j.Inv l0
      (fun cl d => ∀ i, cl.start ≤ i → i < cl.stop → BlockReady c.j 0 c.k c.blk i d) steps c.tasks := by
    have e : (fun cl d => ∀ i, cl.start ≤ i → i < cl.stop → BlockReady c.j 0 c.k c.blk i d) =
        c.a.enc.claimReady c.j c.k := by
      funext cl d
      refine propext ⟨fun h i h1 h2 => ?_, fun h i h1 h2 => ?_⟩
      · obtain ⟨a1, a2, a3⟩ := h i h1 h2
        rw [WCall.Pre.blk_length] at a3
        exact ⟨a2, a3, a1⟩
      · obtain ⟨a1, a2, a3⟩ := h i h1 h2
        refine ⟨a3, a1, ?_⟩
        rw [WCall.Pre.blk_length]
        exact a2
    rw [e, ← e1]
    exact hready
  have hreal : SinkStepsRealizedOnceTo StpS Bad (dispatchRo c.T) Host.exe c.rt c.Ss c.a.sink c.j c.J c.H c.T c.tasks
      0 c.k c.blk L W steps l0 (c.j.Ready 0 (2 ^ c.a.N) c.k c.blk) c.j.Same := by
    rw [← e1]
    exact hreal
  have safe : ∀ stk mem, ProverAsm.Runtime.Placed S c.T stk σ' m mem → ∃ (Y : Type) (Inv : Y → Conf → Prop)
      (fp : Y → Conf → Nat → Foot), Safe (dispOf c.rt S c.T c.sc.tbs c.sc.off c.job c.cell σ' c.sc.lines 0 m
        (waitCtx c.pool m).Slot (fun _ => False) Stp stk mem)
      (SinkEnd (dispOf c.rt S c.T c.sc.tbs c.sc.off c.job c.cell σ' c.sc.lines 0 m (waitCtx c.pool m).Slot
        (fun _ => False) Stp stk mem) (siteParts Loc c.Ss c.a.sink c.j c.J (dispatchRo c.T) c.H 0 c.k c.blk) steps l0
          c.j.Same) Inv fp := fun stk mem Pl => by
    have J0 := JE (P := siteParts Loc c.Ss c.a.sink c.j c.J (dispatchRo c.T) c.H 0 c.k c.blk) rfl rfl rfl rfl stk mem
    have hmem : ∀ q, JobByte c.J c.H c.m0.dmem q → mem.get? q = c.m0.dmem.get? q := fun q hq => by
      have hq' := J0.off q ((hiff q).2 hq)
      exact (Pl.eq (Pl.off hq'.2.2.2.1 hq'.1)).trans (jm q hq)
    obtain ⟨g1, -, g3⟩ := p.jobReady hC hmem
    have En := hDA.entry stk mem
    refine sink_safe (D := dispOf c.rt S c.T c.sc.tbs c.sc.off c.job c.cell σ' c.sc.lines 0 m
      (waitCtx c.pool m).Slot (fun _ => False) Stp stk mem) (Bad := Bad) (L := L) (W := W)
      (blk := c.blk) hreal hstp ready g1 g3 (fun w hw => ⟨c.sc.lines w, ((En.ok Pl).tls w hw).1, rfl⟩) ?_
    intro bsteps Op Rep Bl Rd Wr Priv segs At hlen hc Q
    exact A.tramp p hS hSd hC hBad hkc hka hkf hkr hnull hL h1 h2 h3 rfl En (hDA.pool stk mem) Pl
      ⟨c.Ss, c.a.sink, c.j, c.J, dispatchRo c.T, c.H, 0, c.k, c.blk, L, W, bsteps, Op, Rep, Bl, Rd, Wr, Priv, segs, At⟩
      rfl rfl rfl rfl rfl rfl rfl rfl ((JE rfl rfl rfl rfl stk mem).place En Pl)
      (ProverX64V3Clmul.Ntt.HandOver.HoSinkRep.of_code hc p.heap.1) hlen hwords Q steps l0
  refine (sink_dispatch (P := siteParts Loc c.Ss c.a.sink c.j c.J (dispatchRo c.T) c.H 0 c.k c.blk) hd hDA safe).bind
    fun st h' => h'.elim (fun h' => .done _ (.inl h')) fun ⟨w1, w2, w3, γ, w4⟩ => ?_
  have fin := fun {G : BitVec 64 → Prop} {e : DataMem} => sink_end (P := siteParts Loc c.Ss c.a.sink c.j c.J
      (dispatchRo c.T) c.H 0 c.k c.blk) hDA w4 (JE rfl rfl rfl rfl) (be := c.a.enc.blockEff c.j c.k) hlin (fun mem hm =>
      p.jobReady hC fun q hq => (hm q ((hiff q).2 hq)).trans (jm q hq)) (fun _ _ => rfl) hC hst
    p.trans (fun d d' h q h1 h2 h3 => p.same d d' h q h1 h2 h3) hn0 (Nat.dvd_zero _) (G := G) (e := e)
  have ew : BitVec.ofNat 64 (wordOf m.dmem (reg m .rdi + BitVec.ofNat 64 poolWorkers) 8) = c.wp := there_wp hDA.there
  have erdi : reg m .rdi = c.pool := A.facts.rdi
  obtain ⟨_, _, -, -, -, -, -, -, -, -, -, a8⟩ := fin (G := fun _ => False) (e := m.dmem) (fun _ hq => hq.elim)
    ⟨m.dmem, hC.refl _, fun _ _ => rfl⟩
  obtain ⟨ls2, bs, b1, b2, b3, b3', b4, b5, b6, bid, b7, b8⟩ := fin (G := fun q => m.dmem.get? q ≠ c.m0.dmem.get? q)
    (e := c.m0.dmem) (fun q hq => ⟨fun hj => hq (jm q (.inl hj)), fun hj => hq (jm q ((hiff q).1 (.inr hj)))⟩)
    ⟨c.m0.dmem, hC.refl _, fun q hq => Classical.not_not.mp hq⟩
  have keep : ∀ {q}, ¬ scratch m (S + drainFrame) q →
      (∀ {o}, o + 8 ≤ poolBytes → o + 8 ≤ 392 → ¬ InRange (c.pool + BitVec.ofNat 64 o) 8 q) →
      ¬ RtMem σ' c.T c.sc.lines m.dmem q → ¬ LateFree σ' c.wp c.T c.sc.tbs q → ¬ Given c q →
      st.data.dmem.get? q = m.dmem.get? q := fun {q} q1 q2 q3 q4 q5 => by
    refine sinkRel_same hC (fun d d' h q h1 h2 h3 => p.same d d' h q h1 h2 h3) a8 (fun hx => q5 (.inl ((hiff q).1 hx)))
      (fun hx => q5 (.inr (.inl hx))) (fun hx => q5 (.inr (.inr hx))) fun ⟨hx, _⟩ => ?_
    have hx : scratch m (S + drainFrame) q ∨ InRange (reg m .rdi + BitVec.ofNat 64 poolCounter) 8 q ∨
        Counts (reg m .rdi) q ∨ LateFree σ' (BitVec.ofNat 64 (wordOf m.dmem (reg m .rdi + BitVec.ofNat 64 poolWorkers)
          8)) c.T c.sc.tbs q ∨ RtMem σ' c.T c.sc.lines m.dmem q ∨
        ∃ w < c.T, InRange (scratchCell (c.sc.tbs w) c.sc.off) scratchCellBytes q := hx.resolve_left id
    rw [ew, erdi] at hx
    rcases hx with hx | hx | hx | hx | hx | hx
    · exact q1 hx
    · exact q2 (by decide) (by decide) hx
    · exact hx.elim (q2 (by decide) (by decide)) (q2 (by decide) (by decide))
    · exact q4 hx
    · exact q3 hx
    · exact q5 (.inr (.inr hx))
  have hv := view_regs (k := k) (S := S) (T := c.T) (p := c.pool) (wp := c.wp) (F := c.base + 16#64) (thr := σ'.thr)
    (o := o.data)
  rw [← A.m_eq] at hv
  obtain ⟨-, v2, v3, v4, -, -⟩ := hv
  obtain ⟨r1, r2, r3, r4⟩ := wait_out hk w2 w1
  refine (after_wait_of (un := 131) (lockO := 32) (kr := [.rbp]) (Bf := Given c) hk HK (h.openPre p hS hT) hT
    (by decide +kernel) (by decide +kernel) rfl (fun _ => by decide) wUnlock (by decide +kernel)
    (show S + drainFrame + 8 ≤ c.S - 288 by omega) (fun q hq => ?_) A.facts b1 b5 keep bid (by rw [erdi] at w3; exact w3) b6 w1 ?_
    (r2.trans v3) r4 fun x v hx => ?_).mono fun st' E => .inr ⟨E.pc, E.rsp, E.df, _, _, A.settled p hS hSd b1 b2 b3
      (fun q hq => (b3' q hq).imp_left fun ⟨b, hb, hx⟩ => ⟨b, (congrArg (b ∈ ·) eH).mp hb, hx⟩) b4 ?_ b8 E⟩
  · obtain ⟨o1, o2, o3, o4⟩ := p.given_off hq
    refine ⟨fun hx => o1 ((stkE hS).1 hx), fun hx => ?_⟩
    rcases hx with ⟨-, hx⟩ | hx | (hx | hx | hx) | hx | hx
    · exact o3 (.inl ((h.mid.poolMem p).1 hx))
    · exact o2 (ProverX64V3Clmul.Runtime.eq_of_inRange_one hx)
    · exact o3 (.inr (.inl hx))
    · exact o3 (.inr (.inr (.inl hx)))
    · exact o3 (.inr (.inr (.inr (.inr hx))))
    · exact o2 (ProverX64V3Clmul.Runtime.eq_of_inRange_one hx)
    · exact o3 (.inr (.inr (.inr (.inl hx))))
  · refine r1.trans ?_
    rw [v2]
    show c.base + 16#64 - 8#64 + 8#64 = c.base + 16#64
    bv_omega
  · have hx : x = .rbp ∧ v = .it := by
      simp only [knDrain, site, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, decide_eq_true_eq] at hx
      exact ⟨hx.2.symm, hx.1.2.symm⟩
    obtain ⟨rfl, rfl⟩ := hx
    exact r3.trans (v4.trans A.it)
  · have e2 : (fun i => 0 + i * 2 ^ c.k) = fun i => i * 2 ^ c.k := funext fun i => Nat.zero_add _
    rw [← e2]
    exact b7

end

end

#guard_axioms pool_run

end ProverX64V3Clmul.Ntt.WithMessage
