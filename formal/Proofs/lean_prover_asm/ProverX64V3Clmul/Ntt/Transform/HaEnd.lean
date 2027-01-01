module

public import ProverX64V3Clmul.Ntt.Transform.HaPool
public import ProverX64V3Clmul.Ntt.Transform.MdRecord
public import ProverX64V3Clmul.Ntt.Transform.PoWait
public import ProverX64V3Clmul.Ntt.Transform.TpLate
public import ProverAsm.Contract.Commit.SinkDispatch
public import ProverX64V3Clmul.Ntt.Transform.HaJoin
public import ProverX64V3Clmul.Ntt.Transform.TpPool
import ProverX64V3Clmul.Runtime.ReservePcsSeg
import ProverAsm.Contract.Commit.BlockLog
import ProverAsm.Heavy

/-!
# `transform`: from the end of the last job to the return

- `Call.EndAt`: the sink has had each block, the runtime is at `σ`, and the frame has the words for the return. `f` is
  the defer flag.
- `Call.EndAt.toReturn`: from 1418 to the return address, with `TransformPost` and the plan (`ExactPlanAt`). `IN_TASK` is clear, and RDX is
  `deep_start`.
- `Call.EndAt.clear`: a write of `IN_TASK`'s byte keeps `Call.EndAt`.
- `Call.EndAt.returns`: the same from 1414, before `IN_TASK` is cleared.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit ProverAsm.Contract.Commit.TransformJobs

set_option Elab.async false

@[expose] public section

/-- **The bytes that may differ from `transform`'s entry** after `hand_over`: those before it, the job's, and the
result. -/
def Call.HandW [Kraken.Labels] (c : Call) (it q : BitVec 64) : Prop :=
  c.LateS it q ∨ JobByte c.J c.H c.m0.dmem q ∨ c.j.Fresh q ∨ InRange (reg c.m0 .rdi) 48 q

/-- The bytes where memory may differ from the sink's effect on the entry's, but for the job's. -/
def Call.EndW [Kraken.Labels] (c : Call) (it q : BitVec 64) : Prop :=
  DispatchMem c.S c.σ c.pool c.wp c.T c.sc c.m0 q ∨ InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) q ∨
    InRange c.a.src 32 q ∨ q = it

/-- **The plan that an encode returns** in its result at `res`, for `T` threads: `deep_start`, `max_g`, and the defer
flag, which is set if the deep layers are some but not all of them. -/
def ExactPlanAt (T : Nat) (a : TransformArgs) (res : BitVec 64) (d : DataMem) : Prop :=
  let deep := planDeepStart T a.N a.numNtts a.start
  UsizeAt d (off res 24) deep ∧ UsizeAt d (off res 32) (planFit (2 ^ 17) a.numNtts) ∧
    BytesAt d (off res 40) [if 0 < deep ∧ deep < a.N then 1 else 0]

/-- **After the sink's last call**, the runtime at `σ`, the workers' lines `ls`, `bs` the blocks in the order of the
sink's calls, `f` the defer flag: the window's rows are finished, or with the flag they are the rows before the deep
layers. -/
structure Call.EndAt [Kraken.Labels] (c : Call) (it : BitVec 64) (f : Bool) (bs : List Nat)
    (ls : Nat → BitVec 64 × Nat) (σ : RtState) (m : MachineData) : Prop where
  rsp : rspOf m = c.fbase + 8#64
  df : m.df = false
  flag : (reg m .rbp).toNat % 256 = if f then 1 else 0
  late : c.LateRt (c.HandW it) σ ls m.dmem
  words : 2 ≤ c.T → PoolWords c.pool c.wp c.T m.dmem
  new : NewLiveIn c.σ σ c.T c.sc.lines ls (c.H m.dmem)
  heap : JobHeap σ c.T c.sc.tbs c.sc.off ls c.H m.dmem
  grown : ∀ q, HeapAt c.H m.dmem q → HeapAt c.H c.m0.dmem q ∨ c.j.Fresh q
  order : Blocks c.a.firstRow c.a.windowRows (c.a.blockLog c.T) bs
  sink : SinkRel c.j (fun q => ¬ JobByte c.J c.H m.dmem q ∧ c.EndW it q) m.dmem (runBlocks c.j c.blk bs c.m0.dmem)
  half : c.a.windowRows < 2 ^ c.a.N → f = true
  ret : ∀ q, InRange (rspOf c.m0) 8 q → m.dmem.get? q = c.m0.dmem.get? q
  saved : ∀ y ∈ [(Reg64.rbx, 576), (.r12, 584), (.r13, 592), (.r14, 600), (.r15, 608), (.rbp, 616)],
    WordAt m.dmem (c.fr y.2) 8 (reg c.m0 y.1).toNat
  res : WordAt m.dmem (c.fr 528) 8 (reg c.m0 .rdi).toNat
  plan : planFit (2 ^ 17) c.a.numNtts < 2 ^ 64 ∧ (f = true ↔ c.ds < c.a.N) ∧
    (∀ y ∈ [(32, c.a.N), (72, c.a.numNtts), (136, c.a.start), (64, c.ds), (168, planFit (2 ^ 17) c.a.numNtts)],
      WordAt m.dmem (c.fr y.1) 8 y.2) ∧
    ∀ r < c.a.windowRows, ∀ l < c.a.numNtts, BytesAt m.dmem (off c.a.w (8 * (r * c.a.numNtts + l)))
      (if f = true then beforeDeepAt c.a.N c.a.start c.ds c.a.lane (c.a.firstRow + r) l
        else codewordAt c.a.N c.a.start c.a.lane (c.a.firstRow + r) l).toBytes

end

public section

section
variable [Host] {Stp StpS : MachineState → Prop} {k S Ss : Nat} {c : Call} {it : BitVec 64} {ls : Nat → BitVec 64 × Nat} {σ : RtState}
  {Bad : BitVec 64 → Prop} {bs : List Nat} {f : Bool}

/-- **The job's bytes and `Fresh`** are none of the pool's bytes, and not on the call's stack. -/
theorem Pre.job_off (hp : Pre c)
    (hP : TransformPreOnceTo StpS Bad Host.exe c.rt c.S Ss c.σ c.T c.pool c.wp c.cell c.sc c.a c.j c.J c.H c.m0)
    (hT : 2 ≤ c.T) {q : BitVec 64}
    (hq : PoolBytes c.σ c.T c.pool c.wp c.cell c.sc.tbs c.m0.dmem q ∨ scratchRet c.m0 c.S q) :
    ¬ (JobByte c.J c.H c.m0.dmem q ∨ c.j.Fresh q) := by
  have S0 : SinkStart (siteParts Unit Ss c.a.sink c.j c.J (dispatchRo c.T) c.H c.a.firstRow (c.a.blockLog c.T) c.blk)
      c.S c.σ c.T c.pool c.wp c.cell c.sc c.m0 := .of_pre hP
  have hPR : PoolReady c.σ c.T c.pool c.wp c.cell c.sc c.m0.dmem := hp.pre.2.2.2.1
  rcases hq with hq | hq
  · rcases poolBytes_late hT hPR hq with hr | hr
    · exact fun h => h.elim (fun h => (S0.job q h).2.1 hr) fun h => (S0.fresh q h).1 hr
    · exact fun h => h.elim (fun h => (S0.job q h).2.2 ⟨hT, hr⟩) fun h => (S0.fresh q h).2.2 ⟨hT, hr⟩
  · exact fun h => h.elim (S0.stk q hq).2 (S0.stk q hq).1

/-- A byte of the call's stack below the return address is in the stack that a dispatch may write. -/
theorem Pre.scr_of (hp : Pre c) {q : BitVec 64} (h : scratchRet c.m0 c.S q) (hn : ¬ InRange (rspOf c.m0) 8 q) :
    scratch c.m0 c.S q := by
  obtain ⟨g1, g2, -, -⟩ := hp.geo
  have h1 := hp.stk_iff.mp h
  have e : (rspOf c.m0 - BitVec.ofNat 64 c.S).toNat = (rspOf c.m0).toNat - c.S :=
    ProverAsm.Commit.X64.toNat_sub_ofNat g1
  rw [NativeRustcX64.Sym.inRange_iff (by omega)] at hn
  unfold scratch
  rw [NativeRustcX64.Sym.inRange_iff (by rw [e]; omega), e]
  omega

/-- What the pool's threads may write is the pool's memory or `LateMem`. -/
theorem lateFree_mem (hp : Pre c) (hT : 2 ≤ c.T) {q : BitVec 64} (h : LateFree c.σ c.wp c.T c.sc.tbs q) :
    PoolMem c.pool c.wp c.T c.m0.dmem q ∨ LateMem c.σ c.T c.sc.tbs q := by
  rcases h with h | ⟨i, h0, hi, h⟩
  · exact .inr h
  refine .inl ⟨hT, .inr (.inl ?_)⟩
  have hPR : PoolReady c.σ c.T c.pool c.wp c.cell c.sc c.m0.dmem := hp.pre.2.2.2.1
  have hnw : c.wp.toNat + 24 * c.T ≤ 2 ^ 64 := (ProverX64V3Clmul.Runtime.PoolAt.array (hPR.1.2.1 hT).pool).2
  have hx : InRange (c.wp + BitVec.ofNat 64 (24 * i)) 24 q := h
  rw [po_in (by decide) (by omega)] at hx
  show InRange c.wp (24 * c.T) q
  rw [NativeRustcX64.Sym.inRange_iff hnw]
  omega

/-- **A byte that the code before `hand_over` may change** is one that `transform`'s contract does not state, but for
the return address and `IN_TASK`. -/
theorem Call.LateW.free (hp : Pre c) {q : BitVec 64} (h : c.LateW it q) (hn : ¬ InRange (rspOf c.m0) 8 q)
    (hi : q ≠ it) : DispatchMem c.S c.σ c.pool c.wp c.T c.sc c.m0 q ∨
      InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) q ∨ InRange c.a.src 32 q := by
  have hr8 : reg c.m0 .r8 = c.a.src := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, _, _, -, -, -, -, -, -, -, -, -, -, hr8, -⟩ := hp.pre
    exact hr8
  rcases h with (h | h | h) | h | h | h | ⟨r, hr, h⟩ | ⟨hT, h⟩
  · exact .inl (.inl (hp.scr_of (hp.fr_stk (Nat.lt_of_lt_of_le h (by decide))) hn))
  · rw [hr8] at h
    exact .inr (.inr (Nat.lt_of_lt_of_le h (by decide)))
  · exact absurd (eq_one h) hi
  · exact .inr (.inl h)
  · exact .inl (.inl (hp.scr_of h hn))
  · rcases h with h | h | ⟨i, hi, h⟩
    · exact .inl (.inr (.inl h))
    · exact .inl (.inr (.inr (.inl h)))
    · exact .inl (.inr (.inr (.inr (.inr (.inl ⟨i, hi, .inr h⟩)))))
  · obtain ⟨i, hi, hr⟩ := List.mem_flatMap.mp hr
    have hi := List.mem_range.mp hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact .inl (.inr (.inr (.inr (.inr (.inl ⟨i, hi, .inl h⟩)))))
    · exact .inl (.inr (.inr (.inr (.inr (.inl ⟨i, hi, .inr h⟩)))))
  · rcases h with h | h
    · exact .inl (.inr (.inr (.inr (.inl (.inl ⟨hT, .inl h⟩)))))
    · exact .inl (.inr (.inr (.inr (.inl ((lateFree_mem hp hT h).imp_right fun h => ⟨hT, h⟩)))))

/-- The same with the source's record. -/
theorem Call.LateS.free (hp : Pre c) {q : BitVec 64} (h : c.LateS it q) (hn : ¬ InRange (rspOf c.m0) 8 q)
    (hi : q ≠ it) : DispatchMem c.S c.σ c.pool c.wp c.T c.sc c.m0 q ∨
      InRange c.a.w (8 * (c.a.windowRows * c.a.numNtts)) q ∨ InRange c.a.src 32 q := by
  rcases h with h | h
  · exact h.free hp hn hi
  · obtain ⟨-, -, -, -, -, -, -, -, hr8, -⟩ := hp.args
    rw [hr8] at h
    exact .inr (.inr h)

omit [Host] in
/-- The popped registers are the callee-saved ones. -/
theorem endRegs_saved : ∀ r, calleeSaved r = true → ∃ y ∈ endRegs, y.1 = r := by
  intro r
  cases r <;> decide

/-- The window and the return address keep what the end's code does not write. -/
theorem Pre.res_off (hp : Pre c) {q : BitVec 64} (hq : InRange (reg c.m0 .rdi) 48 q) :
    ¬ scratchRet c.m0 c.S q ∧ ¬ c.σ.own q ∧ GotApart q 1 ∧
      ¬ PoolBytes c.σ c.T c.pool c.wp c.cell c.sc.tbs c.m0.dmem q := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, ev, tb, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, hR, -, -, -, hSA, -⟩ := hp.pre
  have hr : (reg c.m0 .rdi, 48) ∈ c.a.regions (reg c.m0 .rdi) (reg c.m0 .rsi) ev tb ++
      tableRegions transformTables := List.mem_append_left _ (by simp [TransformArgs.regions])
  obtain ⟨h1, h2, h3⟩ := region_off hp hR hr hq
  exact ⟨h1, h2, h3, fun hx => (hSA.2.2.2.1 q hx).2.2.2 ⟨_, List.mem_append_right _ hr, hq⟩⟩

/-- `HandW` is off the bytes that a ready pool fixes. -/
theorem Pre.fixed_offH (hp : Pre c)
    (hP : TransformPreOnceTo StpS Bad Host.exe c.rt c.S Ss c.σ c.T c.pool c.wp c.cell c.sc c.a c.j c.J c.H c.m0)
    (hsh : c.OffShared it) (hin : c.InlShared it) {q : BitVec 64} (hq : PoolFixed c.T c.wp c.cell q) :
    ¬ c.HandW it q := fun hx => by
  have hr : DispatchReads c.pool c.wp c.T c.cell c.m0.dmem q := fixed_reads hq
  have S0 : SinkStart (siteParts Unit Ss c.a.sink c.j c.J (dispatchRo c.T) c.H c.a.firstRow (c.a.blockLog c.T) c.blk)
      c.S c.σ c.T c.pool c.wp c.cell c.sc c.m0 := .of_pre hP
  rcases hx with hx | hx | hx | hx
  · exact hp.fixed_offS hsh hin hq hx
  · exact (S0.job q hx).2.1 hr
  · exact (S0.fresh q hx).1 hr
  · exact (hp.res_off hx).2.2.2 (.inl hr)

/-- **From 1418 to the return**, after the sink's last call: `IN_TASK` is clear, and RDX is `deep_start`. -/
theorem Call.EndAt.toReturn (hk : NativeRustcX64.Placed AdditiveNttF64Transform.code k) (hp : Pre c)
    (hP : TransformPreOnceTo StpS Bad Host.exe c.rt c.S Ss c.σ c.T c.pool c.wp c.cell c.sc c.a c.j c.J c.H c.m0)
    (hit : c.ItOk it) (hsh : c.OffShared it) (hs : c.PubShared it) (hin : c.InlShared it) (hc : c.CallerOff it)
    (hso : c.SinkOff it) (hC : c.j.Composes c.J c.H) {s : MachineState} (h : c.EndAt it f bs ls σ s.data)
    (h0 : s.data.dmem.get? it = some 0) (hdx : WordAt s.data.dmem (c.fr 64) 8 (reg s.data .rdx).toNat)
    (hpc : s.pc = Host.addrOf (k + 1418)) :
    Eventually (step1 Host.exe) (fun st => st.pc = retOf c.m0 ∧ rspOf st.data = rspOf c.m0 + 8#64 ∧
      TransformPost c.rt c.S c.σ c.T c.pool c.wp c.cell c.sc c.a c.j c.H c.m0 st.data ∧ HoleKept c.m0 st.data ∧
        ExactPlanAt c.T c.a (reg c.m0 .rdi) st.data.dmem) s := by
  have hjo := hP.2.2.2.2.2.2.1
  have S0 : SinkStart (siteParts Unit Ss c.a.sink c.j c.J (dispatchRo c.T) c.H c.a.firstRow (c.a.blockLog c.T) c.blk)
      c.S c.σ c.T c.pool c.wp c.cell c.sc c.m0 := .of_pre hP
  have R := h.late
  obtain ⟨hds, hdN⟩ := hp.ds_pos
  have rR : ∀ {q}, InRange (reg c.m0 .rdi) 48 q → InRegions c.regs q := fun hq =>
    ⟨(reg c.m0 .rdi, 48), by simp [Call.regs], hq⟩
  obtain ⟨hfacts, -⟩ := hp.entry_facts
  have hrn : NoWrap (reg c.m0 .rdi) 48 := (hfacts (reg c.m0 .rdi, 48) (by simp)).1
  have rGone : ∀ {q}, InRange (reg c.m0 .rdi) 48 q → ¬ c.RtGone q := fun hq =>
    hp.regs_gone hit hin hs hc (hp.res_off hq).2.1 (.inl (rR hq))
  have iR : ¬ InRange (reg c.m0 .rdi) 48 it := fun hx => hit.1 (rR hx)
  have hwf : (endEnv c.fbase (reg c.m0 .rdi) s.data).WFRo := by
    have a01 : Apart c.fbase 632 (reg c.m0 .rdi) 48 := ProverX64V3Clmul.Trace.apart_of_not_inRange (by decide)
      (by decide) fun i hi hx => (hp.res_off (ProverX64V3Clmul.Runtime.inRange_add (by decide) hi)).1 (hp.fr_stk hx)
    refine Env.wf_of_ro (env := endEnv c.fbase (reg c.m0 .rdi) s.data) ⟨⟨fun i hi => ?_, hp.fr_nw⟩,
      ⟨fun i hi => ?_, hrn⟩, trivial⟩ ?_
    · have hq := hp.fr_stk (ProverX64V3Clmul.Runtime.inRange_add (a := c.fbase) (n := 632) (by decide) hi)
      exact R.kept _ (hp.stk_gone hs hq) (hp.stk_some hq)
    · have hq := ProverX64V3Clmul.Runtime.inRange_add (a := reg c.m0 .rdi) (n := 48) (by decide) hi
      exact R.kept _ (rGone hq) (hp.regs_free hit hin hs hc (.inl (rR hq))).2.2
    · intro r r' b b' n n' _ hne h1 h2
      have hr : r < 2 := (List.getElem?_eq_some_iff.mp h1).1
      have hr' : r' < 2 := (List.getElem?_eq_some_iff.mp h2).1
      rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl <;>
        rcases (show r' = 0 ∨ r' = 1 by omega) with rfl | rfl <;> cases h1 <;> cases h2
      · exact absurd rfl hne
      · exact a01
      · exact ProverX64V3Clmul.Trace.apart_symm a01
      · exact absurd rfl hne
  have load : ∀ {o v : Nat}, WordAt s.data.dmem (c.fbase + BitVec.ofNat 64 o) 8 v →
      (endEnv c.fbase (reg c.m0 .rdi) s.data).load 0 o 8 = BitVec.ofNat 64 v := fun hw =>
    ProverX64V3Clmul.Trace.eval_load (env := endEnv c.fbase (reg c.m0 .rdi) s.data) (r := 0) hw
  have top : c.fbase + BitVec.ofNat 64 624 = rspOf c.m0 := BitVec.sub_add_cancel _ _
  have hret : Int64.ofBitVec ((endEnv c.fbase (reg c.m0 .rdi) s.data).load 0 624 8) = retOf c.m0 := by
    have hm : Mapped c.m0.dmem (rspOf c.m0) 8 := fun j hj => hp.stk_some (hp.fr_stk (by
      rw [← top, po_off]
      exact ProverX64V3Clmul.Runtime.inRange_add (by decide) (by omega)))
    have e : (endEnv c.fbase (reg c.m0 .rdi) s.data).load 0 624 8 = (retOf c.m0).toBitVec :=
      ProverX64V3Clmul.Runtime.ReservePcsSeg.load_w8 (b := c.fbase) (n := 632) rfl (by
        rw [top]
        exact (ProverX64V3Clmul.Runtime.ReservePcsSeg.W8.of_ret hm).move fun j hj =>
          h.ret _ (ProverX64V3Clmul.Runtime.inRange_add (by decide) hj))
    rw [e]
    exact Int64.ofBitVec_toBitVec _
  refine (hand_out hk hwf hpc h.rsp h.res h.flag).mono
    fun s2 ⟨q1, q2, q3, q4, q5, q6, q8, q8', q9⟩ => ⟨q1.trans hret, ?_, ?_⟩
  · rw [q2, ← top, po_off]
  have rSub : ∀ {q}, InRange (reg c.m0 .rdi) 41 q → InRange (reg c.m0 .rdi) 48 q := fun hq =>
    Nat.lt_of_lt_of_le hq (by decide)
  have R2 : c.LateRt (c.HandW it) σ ls s2.data.dmem := R.write q5 q6 (fun q hq => by
    have hq := rSub hq
    obtain ⟨-, -, o3, o4⟩ := hp.res_off hq
    exact ⟨rGone hq, o3, (hp.regs_free hit hin hs hc (.inl (rR hq))).2.1,
      fun hT hx => o4 (.inl (.inl ⟨hT, .inr (.inl hx)⟩)), .inr (.inr (.inr hq))⟩)
    fun q hq => c.not_idMem (hp.res_off (rSub hq)).2.2.2
  have hfix : ∀ q, PoolFixed c.T c.wp c.cell q → ¬ c.HandW it q := fun q hq => hp.fixed_offH hP hsh hin hq
  have ready := R2.ready hp (fun hT => (h.words hT).keep fun q hq => q6 q fun hx =>
    (hp.res_off (rSub hx)).2.2.2 (.inl (.inl ⟨hT, .inl hq⟩))) hfix
  have late : ∀ {q}, ¬ InRange (reg c.m0 .rdi) 48 q → s2.data.dmem.get? q = s.data.dmem.get? q := fun {q} h3 =>
    q6 q fun hx => h3 (rSub hx)
  have jOff : ∀ {q}, JobByte c.J c.H s.data.dmem q → JobByte c.J c.H c.m0.dmem q ∨ c.j.Fresh q := fun hq =>
    hq.elim (fun hq => .inl (.inl hq)) fun hq => (h.grown _ hq).imp_left .inr
  have jLate : ∀ q, JobByte c.J c.H s.data.dmem q → s2.data.dmem.get? q = s.data.dmem.get? q := fun q hq =>
    late fun hx => (jOff hq).elim (hjo.result q hx).1 (hjo.result q hx).2
  obtain ⟨eH, -⟩ := jobByte_same S0.reads jLate
  have eH : c.H s2.data.dmem = c.H s.data.dmem := eH
  obtain ⟨d, e1, e2⟩ := h.sink
  obtain ⟨g3, g5, g4, hrows⟩ := h.plan
  have hBf := ProverAsm.Contract.Commit.BlockLog.blockLog_of_pre hp.pre
  have resW : ∀ {a o v : Nat}, (a, o) ∈ endWords → v < 2 ^ 64 → WordAt s.data.dmem (c.fr o) 8 v →
      UsizeAt s2.data.dmem (off (reg c.m0 .rdi) a) v := fun {a o v} hm hv hw => by
    have hx := q8 _ hm
    have hw : WordAt s.data.dmem (c.fbase + BitVec.ofNat 64 o) 8 v := hw
    rw [load hw, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv] at hx
    exact ProverAsm.Bus.X64.usizeAt_of_wordAt hx hv
  obtain ⟨-, -, -, -, -, -, -, -, -, -, _, _, -, -, hwinA, -, -, hsN, hN63, -, -, -, -⟩ := id hp.pre
  have lt64 : ∀ {x : Nat}, x ≤ c.a.N → x < 2 ^ 64 := fun hx => by omega
  have hdeep : (reg s.data .rdx).toNat = c.ds := hdx.2.symm.trans (g4 (64, c.ds) (by simp)).2
  have sv : ∀ y ∈ endRegs, reg s2.data y.1 = reg c.m0 y.1 := fun y hy => by
    have hw : WordAt s.data.dmem (c.fbase + BitVec.ofNat 64 y.2) 8 (reg c.m0 y.1).toNat := h.saved y hy
    rw [q4 y hy, load hw, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have r24 : UsizeAt s2.data.dmem (off (reg c.m0 .rdi) 24) c.ds := by
    rw [hdeep] at q8'
    exact ProverAsm.Bus.X64.usizeAt_of_wordAt q8' (lt64 hdN)
  have r32 : UsizeAt s2.data.dmem (off (reg c.m0 .rdi) 32) (planFit (2 ^ 17) c.a.numNtts) :=
    resW (a := 32) (o := 168) (by decide) g3 (g4 (168, planFit (2 ^ 17) c.a.numNtts) (by simp))
  have r40 : BytesAt s2.data.dmem (off (reg c.m0 .rdi) 40) [if f = true then 1 else 0] := fun j hj => by
    have hj : j < 1 := hj
    obtain rfl : j = 0 := by omega
    rw [show off (reg c.m0 .rdi) 40 + BitVec.ofNat 64 0 = off (reg c.m0 .rdi) 40 from BitVec.add_zero _]
    exact q9
  refine ⟨?_, R2.hole, r24, r32, ?_⟩
  swap
  · have e : (if f = true then (1 : UInt8) else 0) = if 0 < c.ds ∧ c.ds < c.a.N then 1 else 0 :=
      if_congr ⟨fun e => ⟨hds, g5.1 e⟩, fun e => g5.2 e.2⟩ rfl rfl
    rwa [e] at r40
  refine ⟨σ, ls, f, c.ds, planFit (2 ^ 17) c.a.numNtts, bs, d, h.order, ?_, ⟨⟨R2.rt, fun b hb hns _ => R2.live b hb
    fun i hi e => hns (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, e.symm⟩), ready, fun q hq => ?_,
    fun i hi p hx => .inl (R2.lines i hi p hx), fun b hb hnb p hx => .inl (R2.fresh b hb hnb p hx), fun p hx => ?_,
    R2.threads⟩, ⟨fun r hr => ?_, R2.kept⟩, q3.trans h.df, fun q hq => ?_⟩, fun b hb => ?_, ?_, ?_, ?_, r24,
    r32, Nat.le_max_right _ _, hdN, r40, fun e => ⟨hds, g5.1 e⟩, h.half, fun r hr l hl j hj => ?_⟩
  · rw [← runBlocks_eq]
    exact e1
  · exact PoolMem.back R2.woken (fun hT q hq => R2.mem q (hfix q (.inr (.inr ⟨hT, hq⟩)))) hq
  · rcases R2.own p hx with hx | hx | ⟨i, hi, hx⟩
    · exact .inl hx
    · exact .inr (.inl hx)
    · exact .inr (.inr ⟨_, List.mem_append_right _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩), hx⟩)
  · obtain ⟨y, hy, rfl⟩ := endRegs_saved r hr
    exact sv y hy
  · -- memory
    have nr : ¬ InRange (reg c.m0 .rdi) 48 q := fun hx => hq (.inr (.inl hx))
    by_cases hi : q = it
    · subst hi
      refine (late nr).trans (h0.trans (hso.clear.symm.trans (Eq.symm ?_)))
      refine (S0.agree _ _ e1 q (fun hx => hso.inTask.1 (.inl hx)) hso.inTask.2
        fun ⟨w, hw, hx⟩ => hc.itScr (cell_region hw hx)).trans ?_
      exact runBlocks_off hC (fun hx => hso.inTask.1 (.inl hx)) hso.inTask.2 bs _ fun hx => hso.inTask.1 (.inr hx)
    by_cases hD : DispatchMem c.S c.σ c.pool c.wp c.T c.sc c.m0 q
    · -- in a new block of the job's heap
      have hN : NewLive c.σ σ c.T c.sc.lines ls q := Classical.not_not.mp fun hn => hq (.inl ⟨hD, hn⟩)
      obtain ⟨b, hb, hbn, hbl, hbq⟩ := hN
      have hbH : b ∈ c.H s.data.dmem := (h.new b hb hbn).resolve_right fun ⟨i, hi, e⟩ => hbl i hi e
      have hj : JobByte c.J c.H s.data.dmem q := .inr ⟨b, hbH, hbq⟩
      exact (jLate q hj).trans (e2 q fun hx => hx.1 hj)
    · refine (late nr).trans (e2 q fun ⟨_, hx⟩ => ?_)
      rcases hx with hx | hx | hx | hx
      · exact hD hx
      · exact hq (.inr (.inr (.inl hx)))
      · exact hq (.inr (.inr (.inr hx)))
      · exact hi hx
  · rw [eH] at hb
    exact h.heap b hb
  · have hx := resW (a := 0) (o := 32) (v := c.a.N) (by decide) (lt64 (Nat.le_refl _)) (g4 (32, c.a.N) (by simp))
    rwa [show off (reg c.m0 .rdi) 0 = reg c.m0 .rdi from BitVec.add_zero _] at hx
  · exact resW (a := 8) (o := 72) (by decide) hwinA.2.2.1.1 (g4 (72, c.a.numNtts) (by simp))
  · exact resW (a := 16) (o := 136) (by decide) (lt64 hsN) (g4 (136, c.a.start) (by simp))
  · -- the rows
    refine Eq.trans ?_ (hrows r hr l hl j hj)
    have hj8 : j < 8 := by
      have hj := hj
      rwa [ProverAsm.Commit.X64.Keep.length_toBytes] at hj
    have hlt : 8 * (r * c.a.numNtts + l) + j < 8 * (c.a.windowRows * c.a.numNtts) := by
      have := Nat.mul_le_mul_right c.a.numNtts (Nat.succ_le_of_lt hr)
      rw [Nat.succ_mul] at this
      omega
    refine late fun hx => (hp.regs_free hit hin hs hc (.inl (rR hx))).1 ?_
    rw [show ∀ x, off c.a.w x = c.a.w + BitVec.ofNat 64 x from fun _ => rfl, po_off]
    exact ProverAsm.Runtime.inRange_ofLt hlt

/-- **The same state after a write of `IN_TASK`'s byte alone.** -/
theorem Call.EndAt.clear (hp : Pre c)
    (hP : TransformPreOnceTo StpS Bad Host.exe c.rt c.S Ss c.σ c.T c.pool c.wp c.cell c.sc c.a c.j c.J c.H c.m0)
    (hit : c.ItOk it) (hs : c.PubShared it) (hin : c.InlShared it) (hc : c.CallerOff it) (hcp : c.CallerPool it)
    (hso : c.SinkOff it) {s s1 : MachineData} (h : c.EndAt it f bs ls σ s) (p2 : rspOf s1 = c.fbase + 8#64)
    (p3 : s1.df = s.df) (p4 : reg s1 .rbp = reg s .rbp) (p6 : Kept s.dmem s1.dmem)
    (p7 : SameOutside s.dmem s1.dmem (InRange it 1)) : c.EndAt it f bs ls σ s1 := by
  have S0 : SinkStart (siteParts Unit Ss c.a.sink c.j c.J (dispatchRo c.T) c.H c.a.firstRow (c.a.blockLog c.T) c.blk)
      c.S c.σ c.T c.pool c.wp c.cell c.sc c.m0 := .of_pre hP
  have itFr : ¬ InRange c.fbase 632 it := fun hx => hc.itStack (hp.fr_stk hx)
  obtain ⟨g3, g5, g4, hrows⟩ := id h.plan
  -- all but `it` is as before
  have same : ∀ {q}, q ≠ it → s1.dmem.get? q = s.dmem.get? q := fun hq => p7 _ fun hx => hq (eq_one hx)
  have fw : ∀ {o v : Nat}, o + 8 ≤ 632 → WordAt s.dmem (c.fr o) 8 v → WordAt s1.dmem (c.fr o) 8 v :=
    fun {o v} ho hw => hw.of_agree fun i hi => same fun e => itFr (by
      rw [← e, show c.fr o = c.fbase + BitVec.ofNat 64 o from rfl, po_off]
      exact ProverX64V3Clmul.Runtime.inRange_add (by decide) (by omega))
  have jOff : ∀ {q}, JobByte c.J c.H s.dmem q → q ≠ it := fun hq e => by
    rw [e] at hq
    rcases hq with hq | hq
    · exact hso.inTask.1 (.inl hq)
    · exact (h.grown _ hq).elim (fun hq => hso.inTask.1 (.inr hq)) hso.inTask.2
  obtain ⟨eH, hiff⟩ := jobByte_same S0.reads fun q (hq : JobByte c.J c.H s.dmem q) => same (jOff hq)
  have eH : c.H s1.dmem = c.H s.dmem := eH
  have itQ := (hp.wd_quiet hit hin hs hc hcp (.inr (.inr (self_one it)))).1
  obtain ⟨d, e1, e2⟩ := h.sink
  refine ⟨p2, p3.trans h.df, by rw [p4]; exact h.flag,
    h.late.write p6 p7 (fun q hq => ?_) (fun q hq => by rw [eq_one hq]; exact itQ.ids), fun hT =>
      (h.words hT).keep fun q hq => same fun e => hcp.it (.inl (.inl ⟨hT, .inl (e ▸ hq)⟩)), by rw [eH]; exact h.new,
      fun b hb => h.heap b (by rw [← eH]; exact hb), fun q ⟨b, hb, hx⟩ => h.grown q ⟨b, by rw [← eH]; exact hb, hx⟩,
      h.order, ⟨d, e1, fun q hq => ?_⟩, h.half, fun q hq => (same fun e => hc.itStack ?_).trans (h.ret q hq),
      fun y hy => fw ?_ (h.saved y hy), fw (by decide) h.res,
      g3, g5, fun y hy => fw ?_ (g4 y hy), fun r hr l hl j hj =>
        (same fun e => ?_).trans (hrows r hr l hl j hj)⟩
  · rw [eq_one hq]
    exact ⟨itQ.gone, itQ.got, itQ.scr, itQ.array, .inl (.inl itQ.late)⟩
  · by_cases hi : q = it
    · exact absurd ⟨fun hj => jOff ((hiff q).1 hj) hi, .inr (.inr (.inr hi))⟩ hq
    · exact (same hi).trans (e2 q fun hx => hq ⟨fun hj => hx.1 ((hiff q).1 hj), hx.2⟩)
  · rw [← e]
    obtain ⟨g1, g2, -, -⟩ := hp.geo
    refine hp.stk_iff.mpr ?_
    rw [NativeRustcX64.Sym.inRange_iff g2] at hq
    omega
  · exact (show ∀ y ∈ [(Reg64.rbx, 576), (.r12, 584), (.r13, 592), (.r14, 600), (.r15, 608), (.rbp, 616)],
      y.2 + 8 ≤ 632 by decide) y hy
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl <;> exact Nat.le_of_ble_eq_true rfl
  · refine (hp.regs_free hit hin hs hc (.inr e)).1 ?_
    have hj8 : j < 8 := by
      have hj := hj
      rwa [ProverAsm.Commit.X64.Keep.length_toBytes] at hj
    have hlt : 8 * (r * c.a.numNtts + l) + j < 8 * (c.a.windowRows * c.a.numNtts) := by
      have := Nat.mul_le_mul_right c.a.numNtts (Nat.succ_le_of_lt hr)
      rw [Nat.succ_mul] at this
      omega
    rw [show ∀ x, off c.a.w x = c.a.w + BitVec.ofNat 64 x from fun _ => rfl, po_off]
    exact ProverAsm.Runtime.inRange_ofLt hlt

/-- The memory of the clear of `IN_TASK` is well formed: the frame and `IN_TASK`'s byte. -/
theorem Call.EndAt.clearEnv {s : MachineData} (h : c.EndAt it f bs ls σ s) (hp : Pre c) (hit : c.ItOk it)
    (hs : c.PubShared it) (hin : c.InlShared it) (hc : c.CallerOff it) :
    (Transform.clearEnv c.fbase it s).WFRo := by
  have itGone : ¬ c.RtGone it := hp.regs_gone hit hin hs hc hit.2.1 (.inr rfl)
  have itFr : ¬ InRange c.fbase 632 it := fun hx => hc.itStack (hp.fr_stk hx)
  have z : ∀ a : BitVec 64, a + BitVec.ofNat 64 0 = a := BitVec.add_zero
  have a01 : Apart c.fbase 632 it 1 := ProverX64V3Clmul.Trace.apart_of_not_inRange (by decide) (by decide)
    fun i hi hx => itFr (by
      obtain rfl : i = 0 := by omega
      rwa [z] at hx)
  refine Env.wf_of_ro (env := Transform.clearEnv c.fbase it s) ⟨⟨fun i hi => ?_, hp.fr_nw⟩, ⟨fun i hi => ?_, ?_⟩,
    trivial⟩ ?_
  · have hq := hp.fr_stk (ProverX64V3Clmul.Runtime.inRange_add (a := c.fbase) (n := 632) (by decide) hi)
    exact h.late.kept _ (hp.stk_gone hs hq) (hp.stk_some hq)
  · obtain rfl : i = 0 := by omega
    rw [z]
    exact h.late.kept _ itGone hit.2.2.1
  · show it.toNat + 1 ≤ 2 ^ 64
    have := it.isLt
    omega
  · intro r r' b b' n n' _ hne h1 h2
    have hr : r < 2 := (List.getElem?_eq_some_iff.mp h1).1
    have hr' : r' < 2 := (List.getElem?_eq_some_iff.mp h2).1
    rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl <;>
      rcases (show r' = 0 ∨ r' = 1 by omega) with rfl | rfl <;> cases h1 <;> cases h2
    · exact absurd rfl hne
    · exact a01
    · exact ProverX64V3Clmul.Trace.apart_symm a01
    · exact absurd rfl hne

/-- **From 1414 to the return**, after the sink's last call. -/
theorem Call.EndAt.returns (hk : NativeRustcX64.Placed AdditiveNttF64Transform.code k) (hp : Pre c)
    (hP : TransformPreOnceTo StpS Bad Host.exe c.rt c.S Ss c.σ c.T c.pool c.wp c.cell c.sc c.a c.j c.J c.H c.m0)
    (hit : c.ItOk it) (hsh : c.OffShared it) (hs : c.PubShared it) (hin : c.InlShared it) (hc : c.CallerOff it)
    (hcp : c.CallerPool it) (hso : c.SinkOff it) (hC : c.j.Composes c.J c.H) {s : MachineState}
    (h : c.EndAt it f bs ls σ s.data) (hitw : WordAt s.data.dmem (c.fbase + BitVec.ofNat 64 8) 8 it.toNat)
    (hpc : s.pc = Host.addrOf (k + 1414)) :
    Eventually (step1 Host.exe) (fun st => st.pc = retOf c.m0 ∧ rspOf st.data = rspOf c.m0 + 8#64 ∧
      TransformPost c.rt c.S c.σ c.T c.pool c.wp c.cell c.sc c.a c.j c.H c.m0 st.data ∧ HoleKept c.m0 st.data ∧
        ExactPlanAt c.T c.a (reg c.m0 .rdi) st.data.dmem) s := by
  have itFr : ¬ InRange c.fbase 632 it := fun hx => hc.itStack (hp.fr_stk hx)
  obtain ⟨-, -, g4, -⟩ := id h.plan
  have hd64 : c.ds < 2 ^ 64 := by
    obtain ⟨_, _, -, -, -, -, -, h63, -⟩ := hp.args
    have := hp.ds_pos.2
    omega
  refine (hand_clear hk (h.clearEnv hp hit hs hin hc) hpc h.rsp hitw (g4 (64, c.ds) (by simp))).bind
    fun s1 ⟨p1, p2, p3, p4, p5, p6, p7, p8⟩ => ?_
  refine (h.clear hp hP hit hs hin hc hcp hso p2 p3 p4 p6 p7).toReturn hk hp hP hit hsh hs hin hc hso hC p8 ?_ p1
  rw [p5, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd64]
  refine (g4 (64, c.ds) (by simp)).of_agree fun i hi => p7 _ fun hx => itFr ?_
  rw [← eq_one hx, show c.fr 64 = c.fbase + BitVec.ofNat 64 64 from rfl, po_off]
  exact ProverX64V3Clmul.Runtime.inRange_add (by decide) (by omega)

end

end

#guard_axioms Call.EndAt.toReturn
#guard_axioms Call.EndAt.returns

end ProverX64V3Clmul.Ntt.Transform
