module

public import ProverX64V3Clmul.Ntt.WithMessage.Walks
public import ProverAsm.Contract.Commit.RowsMessage
public import ProverX64V3Clmul.Runtime.EntryLater
public import ProverAsm.Commit.X64.Mem
public import ProverX64V3Clmul.Trace.Common
import ProverAsm.Heavy

/-!
# `DeepPass::with_message`'s call: its premises by byte

- `WCall`: the numbers and addresses of a call, and its entry's data `m0`. `WCall.Pre`: the contract's premise.
- `Mid`: memory and the runtime after the call of `__tls_get_addr`: the call's stack and `IN_TASK` changed, and the
  runtime made a step that keeps its live blocks. `Mid.write`: the code's own writes keep it.
- `Mid.ready`, `Mid.since`, `Mid.entry`, `Mid.headInv`: the pool is ready there, and the dispatch's premises
  (`DispKit`) hold.
-/

namespace ProverX64V3Clmul.Ntt.WithMessage

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverAsm.Contract.Commit ProverAsm.Contract.Commit.TransformJobs
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64

set_option Elab.async false

@[expose] public section

/-- **A call of `with_message`**: the runtime `rt` at `σ`, `S` bytes of stack, `Ss` for the sink's calls; the pool, the
arguments, the sink's job, and the entry's data `m0`. -/
structure WCall where
  rt : Runtime
  S : Nat
  Ss : Nat
  σ : RtState
  T : Nat
  pool : BitVec 64
  wp : BitVec 64
  cell : BitVec 64
  sc : Scratches
  a : WithMessageArgs
  ev : BitVec 64
  tb : BitVec 64
  j : SinkJob
  J : BitVec 64 → Prop
  H : DataMem → List (BitVec 64 × Nat)
  m0 : MachineData

namespace WCall

/-- The frame's base, 16 bytes below RSP in the body. -/
def base (c : WCall) : BitVec 64 := rspOf c.m0 - BitVec.ofNat 64 296

/-- The log of the rows of a task. -/
def k (c : WCall) : Nat := c.a.enc.blockLog c.T

/-- The number of tasks. -/
def tasks (c : WCall) : Nat := 2 ^ (c.a.N - c.k)

variable [Kraken.Labels] (c : WCall)

/-- `IN_TASK`'s address on the calling thread. -/
def it : BitVec 64 := c.sc.tbs 0 + addrOf inTaskDtpoffLabel

/-- The call as the pool's kit takes it. -/
def ctx : ProverX64V3Clmul.DispKit.DispCtx :=
  ⟨c.rt, ⟨c.T, c.pool, c.wp, c.it, c.cell, 0, c.sc.tbs, c.sc.off⟩, c.base, rspOf c.m0 - BitVec.ofNat 64 c.S, c.S - 288⟩

/-- The regions of the call's arguments. -/
abbrev args : List (BitVec 64 × Nat) := c.a.regions (reg c.m0 .rsi) c.ev c.tb

/-- The read-only regions. -/
abbrev ros : List (BitVec 64 × Nat) := tableRegions runLayersTables ++ withMessageRo c.a

/-- The bytes that the runtime may take: its own, and what is not mapped at the entry. -/
def Took (q : BitVec 64) : Prop := c.σ.own q ∨ (c.m0.dmem.get? q).isNone

/-- **The contract's premise** for the call. -/
abbrev Pre (StpS : MachineState → Prop) (Bad : BitVec 64 → Prop) (exe : Executable) : Prop :=
  WithMessagePre StpS Bad exe c.rt c.S c.Ss c.σ c.T c.pool c.wp c.cell c.sc c.a c.ev c.tb c.j c.J c.H c.m0

end WCall

/-- **From `__tls_get_addr`'s call to the job's start**, the runtime at `σ'` and the memory `d`: only the call's stack,
`IN_TASK` and what the runtime may take have changed. -/
structure Mid [Kraken.Labels] (c : WCall) (σ' : RtState) (d : DataMem) : Prop where
  rt : RtAt c.rt σ' d
  own : ∀ q, σ'.own q → c.Took q
  live : σ'.live = c.σ.live
  thr : SameThreads c.σ σ'
  kept : KeptOff c.Took c.m0.dmem d
  hole : ∀ p, InHole p → (c.m0.dmem.get? p).isNone → (d.get? p).isNone
  same : SameOutside c.m0.dmem d fun q => scratchRet c.m0 c.S q ∨ c.Took q ∨ q = c.it

end

public section

section
variable [Kraken.Labels] {c : WCall} {StpS : MachineState → Prop} {Bad : BitVec 64 → Prop} {exe : Executable} {σ' : RtState}
  {d : DataMem} {q : BitVec 64}

/-! ## The entry's bytes -/

omit [Kraken.Labels] in
/-- A worker's cell is one of the scratches' regions. -/
theorem cell_region {i : Nat} (hi : i < c.T) (hq : InRange (scratchCell (c.sc.tbs i) c.sc.off) scratchCellBytes q) :
    InRegions (c.sc.regions c.T) q :=
  ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_self⟩, hq⟩

omit [Kraken.Labels] in
/-- A worker's line is one of the scratches' regions. -/
theorem line_region {i : Nat} (hi : i < c.T) (hq : InRange (lineBlock (c.sc.lines i)).1 (lineBlock (c.sc.lines i)).2 q) :
    InRegions (c.sc.regions c.T) q :=
  ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_of_mem _ List.mem_cons_self⟩, hq⟩

/-- One byte of a range off the GOT slots. -/
theorem gotApart_one {a : BitVec 64} {n : Nat} (h : GotApart a n) (hq : InRange a n q) : GotApart q 1 :=
  fun l hl i hi hx => h l hl i hi (by rwa [BarFix.one hx])

/-- The vtable's `call` slot is one of the read-only regions. -/
theorem vt_mem : (addrOf withMessageVtableLabel + BitVec.ofNat 64 vtableCall, 8) ∈ c.ros :=
  List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))

/-- The bytes of a worker's line: none of the runtime's, in no GOT slot, data memory. -/
theorem line_byte {σ : RtState} {lines : Nat → BitVec 64 × Nat} {T off : Nat} {tbs : Nat → BitVec 64}
    (ht : TlsScratch σ T tbs off lines d) (hl : LiveApart σ d) (hg : GotSlots σ d) {i : Nat} (hi : i < T)
    (hq : InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 q) :
    ¬ σ.own q ∧ GotApart q 1 ∧ (d.get? q).isSome := by
  have hpos : 0 < (lines i).2 := Nat.pos_of_ne_zero fun h => by
    unfold lineBlock InRange at hq
    rw [h] at hq
    exact Nat.not_lt_zero _ hq
  have hb := (ht i hi).2.1 hpos
  have e := ProverAsm.Runtime.eq_add_of_inRange hq
  exact ⟨by rw [e]; exact hl.1 _ hb _ hq, gotApart_one (hg.2.1 _ hb) hq, BarFix.mapped (hl.2.2 _ hb).1 hq⟩

namespace WCall.Pre

variable (p : c.Pre StpS Bad exe)
include p

theorem geo : c.S ≤ (rspOf c.m0).toNat ∧ (rspOf c.m0).toNat + 8 ≤ 2 ^ 64 ∧ (rspOf c.m0).toNat % 16 = 8 :=
  ⟨p.runtime.1.1, p.runtime.1.2.1, p.align⟩

theorem lo : (rspOf c.m0 - BitVec.ofNat 64 c.S).toNat = (rspOf c.m0).toNat - c.S :=
  ProverAsm.Commit.X64.toNat_sub_ofNat p.geo.1

theorem stk_iff : scratchRet c.m0 c.S q ↔ (rspOf c.m0).toNat - c.S ≤ q.toNat ∧ q.toNat < (rspOf c.m0).toNat + 8 := by
  obtain ⟨h1, h2, -⟩ := p.geo
  unfold scratchRet
  rw [NativeRustcX64.Sym.inRange_iff (by rw [p.lo]; omega), p.lo]
  omega

theorem stk_some (hq : scratchRet c.m0 c.S q) : (c.m0.dmem.get? q).isSome := by
  obtain ⟨h1, h2, -⟩ := p.geo
  obtain ⟨i, hi, e⟩ := Fragment.off_of_inRange (by unfold NoWrap; rw [p.lo]; omega) hq
  rw [e]
  exact p.runtime.1.2.2 i hi

theorem stk_own (hq : scratchRet c.m0 c.S q) : ¬ c.σ.own q := p.runtime.2.2.2.1 q hq

theorem stk_took (hq : scratchRet c.m0 c.S q) : ¬ c.Took q := fun h =>
  h.elim (p.stk_own hq) (ProverAsm.Runtime.not_none_of_some (p.stk_some hq))

theorem stk_got (hq : scratchRet c.m0 c.S q) : GotApart q 1 := fun l hl i hi hx =>
  p.runtime.2.2.2.2.2 l hl i hi (by rwa [BarFix.one hx])

/-- `SharedApart` for a byte that the pool's code uses. -/
theorem pool_off (hq : PoolBytes c.σ c.T c.pool c.wp c.cell c.sc.tbs c.m0.dmem q) :
    ¬ scratchRet c.m0 c.S q ∧ ¬ c.σ.own q ∧ GotApart q 1 ∧ ¬ InRegions (c.sc.regions c.T) q ∧
      ¬ InRegions (c.args ++ c.ros) q := by
  obtain ⟨h1, h2, h3, h4⟩ := p.shared.2.2.2.1 q hq
  refine ⟨h1, h2, h3, fun ⟨r, hr, hx⟩ => h4 ⟨r, List.mem_append_left _ hr, hx⟩, fun ⟨r, hr, hx⟩ =>
    h4 ⟨r, List.mem_append_right _ ?_, hx⟩⟩
  rwa [List.append_assoc]

theorem reads_some (hq : PoolReads c.pool c.wp c.T c.cell c.sc.tbs c.sc.off c.m0.dmem q) : (c.m0.dmem.get? q).isSome :=
  PoolReady.reads_mapped p.poolReady hq

/-- What a dispatch reads, and the workers' cells, are off the stack and none of the runtime's. -/
theorem reads_off (hq : PoolReads c.pool c.wp c.T c.cell c.sc.tbs c.sc.off c.m0.dmem q) :
    ¬ scratchRet c.m0 c.S q ∧ ¬ c.Took q := by
  have hm := p.reads_some hq
  rcases hq with hq | ⟨i, hi, hq⟩
  · obtain ⟨h1, h2, -⟩ := p.pool_off (.inl hq)
    exact ⟨h1, fun h => h.elim h2 (ProverAsm.Runtime.not_none_of_some hm)⟩
  · exact ⟨p.scrStack q (cell_region hi hq), fun h => h.elim
      ((p.poolReady.1.2.2.2.1 i hi).2.2.2.1 q hq).1 (ProverAsm.Runtime.not_none_of_some hm)⟩

/-- `IN_TASK`'s byte is in no worker's scratch, in no argument and in no read-only region. -/
theorem it_scr : ¬ InRegions (c.sc.regions c.T) c.it := fun ⟨r, hr, hx⟩ => p.inTaskOff.2.2.2
  ⟨r, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hr)), hx⟩

theorem it_arg : ¬ InRegions c.args c.it := fun ⟨r, hr, hx⟩ => p.inTaskOff.2.2.2
  ⟨r, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hr)), hx⟩

theorem it_ro : ¬ InRegions c.ros c.it := fun ⟨r, hr, hx⟩ => p.inTaskOff.2.2.2
  ⟨r, by rw [List.append_assoc]; exact List.mem_append_right _ hr, hx⟩

/-- A dispatch does not read `IN_TASK`'s byte, and it is in no worker's cell. -/
theorem it_reads : ¬ PoolReads c.pool c.wp c.T c.cell c.sc.tbs c.sc.off c.m0.dmem c.it := fun h =>
  h.elim (fun h => p.inTaskPool.1 (.inl h)) fun ⟨_, hi, h⟩ => p.it_scr (cell_region hi h)

theorem topo : 1 ≤ c.T := by
  obtain ⟨_, _, -, -, -, -, h⟩ := p.poolReady.1.1
  exact h

/-- **A read-only byte** is off the stack, none of the runtime's, in no GOT slot and in no worker's scratch. -/
theorem ro_off (hq : InRegions c.ros q) :
    ¬ scratchRet c.m0 c.S q ∧ ¬ c.σ.own q ∧ GotApart q 1 ∧ ¬ InRegions (c.sc.regions c.T) q := by
  obtain ⟨r, hr, hq⟩ := hq
  obtain ⟨o1, o2, o3⟩ := p.regions.2.1 r hr
  obtain ⟨g1, g2, -⟩ := p.geo
  have e := ProverAsm.Runtime.eq_add_of_inRange hq
  refine ⟨ProverX64V3Clmul.Runtime.not_inRange_of_apart (ProverX64V3Clmul.Trace.apart_symm o1.2) (by
      unfold NoWrap
      rw [p.lo]
      omega) o1.1 hq, by rw [e]; exact o2 _ hq, gotApart_one o3 hq, fun hs => ?_⟩
  refine p.scratch q hs ⟨r, ?_, hq⟩
  rw [List.append_assoc]
  exact List.mem_append_right _ hr

/-- **A byte of the arguments** is off the stack, none of the runtime's, in no GOT slot and in no worker's scratch. -/
theorem arg_off (hq : InRegions c.args q) :
    ¬ scratchRet c.m0 c.S q ∧ ¬ c.σ.own q ∧ GotApart q 1 ∧ ¬ InRegions (c.sc.regions c.T) q := by
  obtain ⟨r, hr, hq⟩ := hq
  obtain ⟨o1, o2, o3⟩ := p.regions.1.1 r hr
  obtain ⟨g1, g2, -⟩ := p.geo
  have e := ProverAsm.Runtime.eq_add_of_inRange hq
  refine ⟨ProverX64V3Clmul.Runtime.not_inRange_of_apart (ProverX64V3Clmul.Trace.apart_symm o1.2) (by
      unfold NoWrap
      rw [p.lo]
      omega) o1.1 hq, by rw [e]; exact o2 _ hq, gotApart_one o3 hq, fun hs => ?_⟩
  refine p.scratch q hs ⟨r, ?_, hq⟩
  rw [List.append_assoc]
  exact List.mem_append_left _ hr

/-- **The pool's facts at the entry**, for no block that the call gives back. -/
theorem entry : ProverAsm.Runtime.EntryOk c.rt c.S c.σ c.T c.pool c.wp c.cell c.sc [] (addrOf withMessageVtableLabel)
    c.m0 := by
  have hv := vt_mem (c := c)
  refine ⟨p.runtime, p.poolReady, SharedApart.of_sub p.shared (fun _ h => absurd h List.not_mem_nil) fun _ h =>
    absurd h List.not_mem_nil, p.scrStack, fun _ ⟨_, h, _⟩ => absurd h List.not_mem_nil,
    fun _ _ _ ⟨_, h, _⟩ => absurd h List.not_mem_nil, fun q hq => ?_⟩
  obtain ⟨o1, o2, -, o4⟩ := p.ro_off ⟨_, hv, hq⟩
  refine ⟨BarFix.mapped p.vtable.1.1 hq, o2, o1, ?_⟩
  rw [List.append_nil]
  exact o4

end WCall.Pre

/-! ## After the call of the library -/

/-- The entry's own memory. -/
theorem WCall.Pre.mid0 (p : c.Pre StpS Bad exe) : Mid c c.σ c.m0.dmem :=
  ⟨⟨p.runtime.2.1, p.runtime.2.2.1, p.runtime.2.2.2.2.1⟩, fun _ h => .inl h, rfl, ⟨rfl, rfl⟩, fun _ _ h => h, fun _ _ h => h,
    fun _ _ => rfl⟩

namespace Mid

variable (p : c.Pre StpS Bad exe) (h : Mid c σ' d)
include p h

theorem reads (hq : PoolReads c.pool c.wp c.T c.cell c.sc.tbs c.sc.off c.m0.dmem q) : d.get? q = c.m0.dmem.get? q :=
  h.same q fun hx => hx.elim (p.reads_off hq).1 fun hx => hx.elim (p.reads_off hq).2 fun e => p.it_reads (by rw [← e]; exact hq)

/-- The workers' array is the entry's. -/
theorem array (hT : 2 ≤ c.T) (hq : InRange c.wp (workerBytes * c.T) q) : d.get? q = c.m0.dmem.get? q :=
  h.reads p (.inl (.inl ⟨hT, .inr (.inl hq)⟩))

/-- The workers' `WORKER_ID`s are the entry's. -/
theorem ids (hq : IdMem c.T c.sc.tbs q) : d.get? q = c.m0.dmem.get? q := by
  obtain ⟨i, h0, hi, hx⟩ := hq
  obtain ⟨h1, h2, -⟩ := p.pool_off (.inr (.inl ⟨i, hi, .inr hx⟩))
  have hm := (PoolReady.tlsByte p.poolReady hi (.inr (.inl hx))).1
  refine h.same q fun hy => hy.elim h1 fun h => h.elim (fun h => h.elim h2 (ProverAsm.Runtime.not_none_of_some hm)) fun e => ?_
  exact p.inTaskPool.1 (.inr (.inl ⟨i, hi, .inr (by have e' : c.sc.tbs 0 + addrOf inTaskDtpoffLabel = q := e.symm; rw [e']; exact hx)⟩))

omit p in
theorem kept_own : KeptOff c.σ.own c.m0.dmem d := fun q h1 h2 =>
  h.kept q (fun hx => hx.elim h1 (ProverAsm.Runtime.not_none_of_some h2)) h2

/-- **The pool is ready.** -/
theorem ready : PoolReady σ' c.T c.pool c.wp c.cell c.sc d :=
  PoolReady.of_agree p.poolReady h.thr h.rt.2.1 h.kept_own (fun _ hq _ => h.reads p hq)
    (fun _ hb => by rw [h.live]; exact hb) (fun _ hb => by rw [← h.live]; exact hb) h.own fun _ hq => h.ids p hq

/-- The pool's memory is that of the entry. -/
theorem poolMem : PoolMem c.pool c.wp c.T d q ↔ PoolMem c.pool c.wp c.T c.m0.dmem q :=
  ProverX64V3Clmul.Runtime.poolMem_congr_of (fun hT _ hq => h.array p hT hq) q

/-- **What the call did so far**, for the pool. -/
theorem since (hT : 2 ≤ c.T) : CallSince c.T c.pool c.wp [] c.σ c.sc.lines c.m0.dmem σ' c.sc.lines d :=
  .call (G := fun _ => False) (Rel := fun _ => False) (fun q h1 h2 => h.kept_own q (fun hx => h1 (.inl hx)) h2)
    (fun q hq => (h.own q hq).imp_right .inl) h.thr (fun _ h => h.elim) (fun _ h => h.elim)
    (ProverX64V3Clmul.Runtime.PoolAt.array (p.poolReady.1.2.1 hT).pool).2
    (fun q hq => hq.elim (fun hq => h.reads p (.inl (.inl ⟨hT, .inl (BarFix.sub hq (by decide) (by decide))⟩)))
      (h.array p hT))
    fun q ⟨i, h0, hi, hq⟩ => h.ids p ⟨i, h0, hi, by rwa [← (p.poolReady.1.2.2.2.1 i hi).2.2.2.2.1]⟩

omit p in
/-- A byte off the stack, none of the runtime's and mapped is the entry's. -/
theorem far (h1 : ¬ scratchRet c.m0 c.S q) (h2 : ¬ c.σ.own q) (h3 : (c.m0.dmem.get? q).isSome) (h4 : q ≠ c.it) :
    d.get? q = c.m0.dmem.get? q :=
  h.same q fun hx => hx.elim h1 fun hx => hx.elim (fun hx => hx.elim h2 (ProverAsm.Runtime.not_none_of_some h3)) h4

/-- **The code's own writes**, on the call's stack and in `IN_TASK`. -/
theorem write {d' : DataMem} (hk : Kept d d') (hs : SameOutside d d' fun q => scratchRet c.m0 c.S q ∨ q = c.it) :
    Mid c σ' d' := by
  have itO := p.inTaskOff
  have itT : ¬ c.Took c.it := fun hx => hx.elim itO.1 (ProverAsm.Runtime.not_none_of_some (by
    rw [show c.m0.dmem.get? c.it = _ from p.inTask]
    rfl))
  have off : ∀ q, scratchRet c.m0 c.S q ∨ q = c.it → ¬ c.Took q ∧ GotApart q 1 := fun q hq => by
    rcases hq with hq | rfl
    · exact ⟨p.stk_took hq, p.stk_got hq⟩
    · exact ⟨itT, itO.2.1⟩
  refine ⟨ProverX64V3Clmul.Runtime.RtAt.of_same h.rt hk hs (fun q hq ho => (off q hq).1 (h.own q ho))
    fun l hl i hi hq => (off _ hq).2 l hl i hi (BarFix.self _), h.own, h.live, h.thr, fun q h1 h2 => hk q (h.kept q h1 h2),
    fun q h1 h2 => ?_, fun q hq => (hs q fun hx => hq (hx.imp_right .inr)).trans (h.same q hq)⟩
  rw [hs q fun hx => (off q hx).1 (.inr h2)]
  exact h.hole q h1 h2

end Mid

/-! ## The head of the dispatch -/

/-- The bytes that a dispatch uses, as the kit names them: what it reads, `IN_TASK`, and the workers' lines. -/
theorem Mid.shared (p : c.Pre StpS Bad exe) (h : Mid c σ' d) (hq : c.ctx.X.Shared c.sc.lines d q) :
    DispatchReads c.pool c.wp c.T c.cell c.m0.dmem q ∨ q = c.it ∨
      ∃ i < c.T, InRange (lineBlock (c.sc.lines i)).1 (lineBlock (c.sc.lines i)).2 q := by
  rcases hq with (⟨-, hq⟩ | hq | hq) | (hq | hq | hq) | hq | hq
  · exact .inl (.inl ((h.poolMem p).1 hq))
  · exact .inr (.inl (ProverX64V3Clmul.Runtime.eq_of_inRange_one hq))
  · exact .inr (.inr hq)
  · exact .inl (.inr (.inl hq))
  · exact .inl (.inr (.inr (.inl hq)))
  · exact .inl (.inr (.inr (.inr (.inr hq))))
  · exact .inr (.inl (ProverX64V3Clmul.Runtime.eq_of_inRange_one hq))
  · exact .inl (.inr (.inr (.inr (.inl hq))))

theorem base_toNat (p : c.Pre StpS Bad exe) (hS : 296 ≤ c.S) : c.base.toNat = (rspOf c.m0).toNat - 296 :=
  ProverAsm.Commit.X64.toNat_sub_ofNat (Nat.le_trans hS p.geo.1)

theorem stkE (hS : 296 ≤ c.S) : site.Stk c.ctx q ↔ scratchRet c.m0 c.S q := by
  have e : c.S - 288 - 8 + 304 = c.S + 8 := by omega
  show InRange _ (c.S - 288 - 8 + 304) q ↔ InRange _ (c.S + 8) q
  rw [e]
  exact Iff.rfl

theorem frameOk (p : c.Pre StpS Bad exe) (hS : 296 ≤ c.S) : ProverX64V3Clmul.DispKit.FrameOk site c.ctx := by
  have hb := base_toNat p hS
  have hl := p.lo
  obtain ⟨g1, g2, g3⟩ := p.geo
  refine ⟨show 8 ≤ c.S - 288 by omega, ?_, ?_, by decide, ?_⟩
  · show (rspOf c.m0 - BitVec.ofNat 64 c.S).toNat + (c.S - 288 - 8) = c.base.toNat
    omega
  · show c.base.toNat + 304 ≤ 2 ^ 64
    omega
  · show c.base.toNat % 16 = 0
    omega

/-- **The kit's facts at the dispatch's head.** -/
theorem Mid.headInv (p : c.Pre StpS Bad exe) (hS : 296 ≤ c.S) {m : MachineData} (h : Mid c σ' m.dmem)
    (itD : m.dmem.get? c.it = some 0) :
    ProverX64V3Clmul.DispKit.HeadInv site c.ctx σ' c.sc.lines m := by
  have R := h.ready p
  have itO := p.inTaskOff
  have itP := p.inTaskPool.1
  have tls : TlsScratch σ' c.T c.sc.tbs c.sc.off c.sc.lines m.dmem := R.1.2.2.2.1
  have line : ∀ {q i}, i < c.T → InRange (lineBlock (c.sc.lines i)).1 (lineBlock (c.sc.lines i)).2 q →
      ¬ σ'.own q ∧ GotApart q 1 ∧ (m.dmem.get? q).isSome := fun hi hq => line_byte tls h.rt.2.1 h.rt.2.2 hi hq
  have itS : (c.m0.dmem.get? c.it).isSome := by rw [show c.m0.dmem.get? c.it = _ from p.inTask]; rfl
  have rd : ∀ {q}, DispatchReads c.pool c.wp c.T c.cell c.m0.dmem q → ¬ σ'.own q ∧ GotApart q 1 ∧ (m.dmem.get? q).isSome ∧
      ¬ scratchRet c.m0 c.S q := fun {q} hq => by
    have h1 := p.reads_off (.inl hq)
    have h2 := p.pool_off (.inl hq)
    exact ⟨fun hx => h1.2 (h.own q hx), h2.2.2.1, by rw [h.reads p (.inl hq)]; exact p.reads_some (.inl hq), h1.1⟩
  have vtO : ∀ {q}, InRange (addrOf withMessageVtableLabel + BitVec.ofNat 64 vtableCall) 8 q → _ := fun {q} hq =>
    p.ro_off ⟨_, vt_mem (c := c), hq⟩
  refine ⟨frameOk p hS, fun q hq => ?_, fun q hq hs => ?_, fun q hq ho => ?_, fun l hl i hi hq => ?_, h.rt,
    ⟨R.1.1, ?_, R.1.2.2.1, p.topo, p.shared.2.1, p.shared.2.2.1, p.panic.1.1, fun hs => itP ?_, fun hs => itP ?_, fun ho =>
      (h.own _ ho).elim itO.1 (ProverAsm.Runtime.not_none_of_some itS), itO.2.1⟩, R.1.2.1, tls, fun q hq => ?_, fun q hq => ?_,
    fun i hi q hq hs => ?_, ⟨⟨?_, p.vtable.2⟩, fun i hi => ?_⟩⟩
  · have hq := (stkE hS).1 hq
    exact h.kept q (p.stk_took hq) (p.stk_some hq)
  · have hq := (stkE hS).1 hq
    rcases h.shared p hs with hs | rfl | ⟨i, hi, hs⟩
    · exact (rd hs).2.2.2 hq
    · exact itO.2.2.1 hq
    · exact p.scrStack q (line_region hi hs) hq
  · exact p.stk_took ((stkE hS).1 hq) (h.own q ho)
  · exact p.runtime.2.2.2.2.2 l hl i hi ((stkE hS).1 hq)
  · refine ProverX64V3Clmul.Runtime.wordAt_zero_iff.2 fun i hi => ?_
    obtain rfl : i = 0 := by omega
    show m.dmem.get? (c.it + BitVec.ofNat 64 0) = some 0
    rw [show c.it + BitVec.ofNat 64 0 = c.it from BitVec.add_zero _]
    exact itD
  · rcases hs with hs | hs | hs
    · exact .inl (.inr (.inl hs))
    · exact .inl (.inr (.inr (.inl hs)))
    · exact .inl (.inr (.inr (.inr (.inr hs))))
  · exact .inl (.inr (.inr (.inr (.inl hs))))
  · rcases h.shared p hq with hs | rfl | ⟨i, hi, hs⟩
    · exact ⟨(rd hs).1, fun _ => (rd hs).2.1⟩
    · exact ⟨fun ho => (h.own _ ho).elim itO.1 (ProverAsm.Runtime.not_none_of_some itS), fun _ => itO.2.1⟩
    · exact ⟨(line hi hs).1, fun _ => (line hi hs).2.1⟩
  · rcases h.shared p hq with hs | rfl | ⟨i, hi, hs⟩
    · exact (rd hs).2.2.1
    · rw [itD]; rfl
    · exact (line hi hs).2.2
  · have hr := line_region hi hq
    have hs : c.ctx.X.Shared c.sc.lines m.dmem q := ProverX64V3Clmul.DispKit.DispPool.shared_of_fixed hs
    have no : ∀ q, InRegions (c.sc.regions c.T) q → ¬ DispatchReads c.pool c.wp c.T c.cell c.m0.dmem q ∧ q ≠ c.it :=
      fun q hr => ⟨fun hx => (p.pool_off (.inl hx)).2.2.2.1 hr, fun e => p.it_scr (e ▸ hr)⟩
    rename_i hf
    rcases hf with ⟨-, hf⟩ | hf | (hf | hf | hf) | hf | hf
    · exact (no q hr).1 (.inl ((h.poolMem p).1 hf))
    · exact (no q hr).2 (ProverX64V3Clmul.Runtime.eq_of_inRange_one hf)
    · exact (no q hr).1 (.inr (.inl hf))
    · exact (no q hr).1 (.inr (.inr (.inl hf)))
    · exact (no q hr).1 (.inr (.inr (.inr (.inr hf))))
    · exact (no q hr).2 (ProverX64V3Clmul.Runtime.eq_of_inRange_one hf)
    · exact (no q hr).1 (.inr (.inr (.inr (.inl hf))))
  · refine p.vtable.1.of_agree fun i hi => ?_
    have hq := ProverAsm.Runtime.inRange_ofLt (a := addrOf withMessageVtableLabel + BitVec.ofNat 64 vtableCall) hi
    exact h.far (vtO hq).1 (vtO hq).2.1 (BarFix.mapped p.vtable.1.1 hq) fun e => p.it_ro (e ▸ ⟨_, vt_mem (c := c), hq⟩)
  · have hq := ProverAsm.Runtime.inRange_ofLt (a := addrOf withMessageVtableLabel + BitVec.ofNat 64 vtableCall) hi
    refine ⟨fun hx => (vtO hq).1 ((stkE hS).1 hx), fun hx => ?_⟩
    rcases h.shared p hx with hs | e | ⟨i, hi, hs⟩
    · refine (p.pool_off (.inl hs)).2.2.2.2 ⟨_, List.mem_append_right _ (vt_mem (c := c)), hq⟩
    · exact p.it_ro (e ▸ ⟨_, vt_mem (c := c), hq⟩)
    · exact (vtO hq).2.2.2 (line_region hi hs)

/-- **The pool's facts at the head**, for the head's stack. -/
theorem Mid.entry (p : c.Pre StpS Bad exe) (hS : 296 ≤ c.S) (hT : 2 ≤ c.T) {m : MachineData} (h : Mid c σ' m.dmem)
    (hsp : rspOf m = c.base + 16#64) : ProverAsm.Runtime.EntryOk c.rt (c.S - 288 + 8) σ' c.T c.pool c.wp c.cell c.sc []
      (addrOf withMessageVtableLabel) m := by
  have hf := frameOk p hS
  have hstk : ∀ q, scratchRet m (c.S - 288 + 8) q → scratchRet c.m0 c.S q := fun q hq =>
    (stkE hS).1 (hf.stk_iff.2 (by
      have h1 := (ProverX64V3Clmul.DispKit.head_scratchRet hf hsp).1 hq
      have h2 := hf.lo
      have : site.fsz = 304 := rfl
      omega))
  have hb := base_toNat p hS
  obtain ⟨g1, g2, g3⟩ := p.geo
  have hr : (rspOf m).toNat = (rspOf c.m0).toNat - 280 := by
    rw [hsp, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, toNat_add_ofNat _ _ (by omega), hb]
    omega
  refine EntryOk.later hT p.entry (h.since p hT) (fun b hb _ _ => by rw [h.live]; exact hb)
    (fun q hq => ?_) ⟨⟨by omega, by omega, fun i hi => ?_⟩, h.rt.1, h.rt.2.1, fun q hq ho => p.stk_took (hstk q hq) (h.own q ho), h.rt.2.2,
      fun l hl i hi hq => p.runtime.2.2.2.2.2 l hl i hi (hstk _ hq)⟩ (h.ready p) hstk
    (fun q hq hs => p.scrStack q hq (hstk q hs)) (fun _ ⟨_, h, _⟩ => absurd h List.not_mem_nil)
    (fun _ ⟨_, h, _⟩ => absurd h List.not_mem_nil) fun q hq => ?_
  · obtain ⟨h1, h2, -⟩ := p.shared.2.2.2.2.1 hT q hq
    exact h.far h1 h2 ((p.shared.2.2.2.2.2 hT).1 q (.inr hq)) fun e =>
      p.inTaskPool.2 hT (by have e' : c.sc.tbs 0 + addrOf inTaskDtpoffLabel = q := e.symm; rw [e']; exact hq)
  · have hq := hstk _ (ProverAsm.Runtime.inRange_ofLt (a := rspOf m - BitVec.ofNat 64 (c.S - 288 + 8)) hi)
    exact h.kept _ (p.stk_took hq) (p.stk_some hq)
  · obtain ⟨o1, o2, o3, o4⟩ := p.entry.vt q hq
    refine ⟨by rw [h.far o3 o2 o1 fun e => p.it_ro (by rw [← e]; exact ⟨_, vt_mem (c := c), hq⟩)]; exact o1, fun ho => (h.own q ho).elim o2 (ProverAsm.Runtime.not_none_of_some o1),
      fun hs => o3 (hstk q hs), o4⟩

end

end

#guard_axioms Mid.write
#guard_axioms Mid.headInv
#guard_axioms Mid.entry

end ProverX64V3Clmul.Ntt.WithMessage
