module

public import ProverAsm.Contract.Commit.TransformOnce
public import ProverX64V3Clmul.Ntt.Transform.MdRepl
public import ProverX64V3Clmul.Ntt.Transform.TpPool
public import ProverX64V3Clmul.Ntt.Transform.TpTls
public import ProverX64V3Clmul.Ntt.Transform.HaPool
public import ProverX64V3Clmul.Ntt.Transform.WpLate
import ProverX64V3Clmul.Ntt.GatheredRun.Closed
import ProverX64V3Clmul.Ntt.Transform.PoGathered
import ProverAsm.Heavy

/-!
# `transform`: the premises of its parts, from the entry's precondition

The parts of `transform` take facts on the caller's memory that `TransformPre` does not say (`Call.ItOk`,
`Call.PubShared`, `Call.MidRo`, …). `Call.Entry.of_pre` gives all of them from `TransformPreOnce`: from its clauses
`CallerMem`, `DispatchOff` and `JobOff`. `Call.Entry` holds them together, for `IN_TASK`'s byte `it`.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit
open ProverX64V3Clmul.Ntt.GatheredRun (srcTable srcArm SrcTableAt)

set_option Elab.async false

@[expose] public section

/-- The dispatcher's `IN_TASK` byte. -/
abbrev Call.inTask [Kraken.Labels] (c : Call) : BitVec 64 := c.sc.tbs 0 + addrOf inTaskDtpoffLabel

/-- `CallerMem` of the call `c`. -/
abbrev Call.Mem [Kraken.Labels] (c : Call) : Prop :=
  CallerMem c.S c.σ c.T c.pool c.wp c.cell c.sc c.a c.inTask c.m0

/-- **What the parts of `transform` take of the entry**, `it` the dispatcher's `IN_TASK` byte. -/
structure Call.Entry [Kraken.Labels] (c : Call) (it : BitVec 64) : Prop where
  pre : Pre c
  itOk : c.ItOk it
  arg : ∀ q, InRange (off (rspOf c.m0) 8) 8 q → ¬ c.σ.own q ∧ ¬ scratchRet c.m0 c.S q
  offShared : c.OffShared it
  pub : c.PubShared it
  tp : c.TpShared it
  inl : c.InlShared it
  tls : c.ScratchTls it
  inTaskTls : c.InTaskTls it
  pass : c.PassShared it
  caller : c.CallerOff it
  callerPool : c.CallerPool it
  mid : c.MidRo it
  sink : c.SinkOff it
  vt : ∀ v ∈ transformVtables, c.VtOff it v.1
  clear : c.m0.dmem.get? it = some 0
  lanes : c.a.numNtts ≤ 4096
  msgNe : c.a.msgPtr ≠ 0
  winNe : c.a.w ≠ 0

end

public section

theorem runVt_mem : (gatheredRunVtableLabel, (transformVtables.lookup gatheredRunVtableLabel).getD "") ∈
    transformVtables := by
  decide +kernel

theorem replVt_mem : (replicateVtableLabel, (transformVtables.lookup replicateVtableLabel).getD "") ∈
    transformVtables := by
  decide +kernel

section
variable [Host] {c : Call}

/-- **A caller's byte is none that may differ from the entry**, but for `IN_TASK`'s. -/
theorem Pre.byte_lateS (hp : Pre c) {it q : BitVec 64}
    (h : CallerByte c.S c.σ c.T c.pool c.wp c.cell c.sc c.a c.m0 q) (hi : q ≠ it) : ¬ c.LateS it q :=
  hp.far_lateS h.stack (not_gone h.own h.mapped h.scr) h.scr h.window h.source hi fun hT => hp.late_bytes hT h.pool

/-- What the pool's threads may write at any time is of the pool's bytes. -/
theorem byte_late {q : BitVec 64} (h : CallerByte c.S c.σ c.T c.pool c.wp c.cell c.sc c.a c.m0 q) (hT : 2 ≤ c.T) :
    ¬ LateMem c.σ c.T c.sc.tbs q := by
  rintro (hx | ⟨i, -, hi, hx⟩)
  · exact h.pool (.inr (.inr ⟨hT, hx⟩))
  · exact h.pool (.inr (.inl ⟨i, hi, .inr hx⟩))

/-- **The `call` slot of a vtable of `transform`** is off all that the call and the pool's threads write. -/
theorem vtOff_of (hm : c.Mem) {l f : Label} (hv : (l, f) ∈ transformVtables) : c.VtOff c.inTask l :=
  fun hT q hq => by
    obtain ⟨h, hi⟩ := hm.ro _ (vtable_ro hv) q hq
    exact ⟨h.own, h.stack, h.scr, h.source, hi, fun hx => h.pool (.inl (.inl hx)), byte_late h hT⟩

/-- `IN_TASK`'s byte is in none of the cuts' regions, and not in the runtime's memory. -/
theorem itOk_of_mem (hp : Pre c) (hm : c.Mem) : c.ItOk c.inTask := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, ev, tb, hN, hrdx, -⟩ := hp.pre
  have hA := hm.itArgs ev tb hN
  have hR := hm.inTask
  refine ⟨?_, hR.own, hR.mapped, fun l hl i hi he => hR.got l hl i hi (he ▸ self_one _)⟩
  have arg : ∀ r ∈ c.a.regions (reg c.m0 .rdi) (reg c.m0 .rsi) ev tb, ¬ InRange r.1 r.2 c.inTask :=
    fun r hr hq => hA ⟨r, List.mem_append_left _ hr, hq⟩
  rintro ⟨r, hr, hq⟩
  simp only [Call.regs, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  · -- the frame, the return address and the stack argument
    have hst := hR.stack
    have hag := hm.itArg
    have hfr : ¬ InRange c.fbase 632 c.inTask := fun hx => hst (hp.fr_stk hx)
    have hnw : c.fbase.toNat + 632 ≤ 2 ^ 64 := hp.fr_nw
    have hq : InRange c.fbase (624 + 16) c.inTask := hq
    have hsp : off (rspOf c.m0) 8 = c.fbase + 632#64 := by
      show rspOf c.m0 + 8#64 = rspOf c.m0 - 624#64 + 632#64
      bv_omega
    rw [hsp] at hag
    unfold InRange at hq hfr hag
    bv_omega
  · rw [hrdx] at hq
    exact arg (c.a.win, windowBytes) (by simp [TransformArgs.regions])
      (Nat.lt_of_lt_of_le hq (show 33 ≤ windowBytes by decide))
  · exact arg (reg c.m0 .rsi, 48) (List.mem_append_right _ List.mem_cons_self) hq
  · exact hR.source hq
  · exact arg (reg c.m0 .rdi, 48) (by simp [TransformArgs.regions]) hq
  · exact hR.pool (.inl (.inr (.inl hq)))

/-- `IN_TASK`'s byte is in none of the inputs, and the window's record is data memory. -/
theorem inlShared_of_mem (hm : c.Mem) : c.InlShared c.inTask where
  far ev tb hN q hq he := by
    subst he
    obtain ⟨r, hr, hq⟩ := hq
    refine hm.itArgs ev tb hN ⟨r, ?_, hq⟩
    simp only [Call.inRs, TransformArgs.regions, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
    rcases hr with (rfl | rfl) | rfl | hr | hr
    · exact .inl (.inl (.inr (.inl rfl)))
    · exact .inl (.inl (.inr (.inr (.inl rfl))))
    · exact .inl (.inl (.inr (.inr (.inr (.inr rfl)))))
    · exact .inl (.inr hr)
    · exact .inr hr
  win := hm.record

/-- `SCRATCH`'s `tls_index`, for the closures that take their thread's scratch. -/
theorem scratchTls_of (hm : c.Mem) : c.ScratchTls c.inTask := by
  have R := hm.ro _ scratchIndex_ro
  exact {
    index := hm.scratchIndex
    own := fun q hq => (R q hq).1.own
    stack := fun q hq => (R q hq).1.stack
    got := fun q hq => (R q hq).1.got
    scr := fun q hq => (R q hq).1.scr
    src := fun q hq => (R q hq).1.source
    inTask := fun q hq => (R q hq).2
    pool := fun q hq => (R q hq).1.pool
    window := fun q hq => (R q hq).1.window
    windowVt := fun q hw hq => (hm.ro _ (vtable_ro runVt_mem) q hq).1.window hw
    dtp := hm.dtpoff
    cxa := hm.cxa }

/-- The jump table of the gathered pass's closure, and the words that a worker's start only reads. -/
theorem passShared_of (hp : Pre c) (hm : c.Mem) : c.PassShared c.inTask := by
  have R := hm.ro _ passTable_ro
  have hPR : PoolReady c.σ c.T c.pool c.wp c.cell c.sc c.m0.dmem := hp.pre.2.2.2.1
  exact {
    ro := fun hT q hq => by
      obtain ⟨p1, p2⟩ := (hPR.2.2.2.1 hT).2.2 q hq
      exact ⟨p1, p2⟩
    table := ⟨hm.table.1, fun i hi => by
      have h := hm.table.2 i hi
      interval_cases i <;> exact h⟩
    own := fun q hq => (R q hq).1.own
    stack := fun q hq => (R q hq).1.stack
    got := fun q hq => (R q hq).1.got
    scr := fun q hq => (R q hq).1.scr
    src := fun q hq => (R q hq).1.source
    inTask := fun q hq => (R q hq).2
    pool := fun q hq => (R q hq).1.pool
    window := fun q hq => (R q hq).1.window }

/-- `IN_TASK`'s byte is none of the bytes that a dispatch reads and no worker's `WORKER_ID` (which the pool's threads write,
`PoolReady`), and the scratches are off the stack. -/
theorem offShared_of (hp : Pre c) (hD : DispatchOff c.S c.σ c.T c.pool c.wp c.sc c.m0) (hm : c.Mem) : c.OffShared c.inTask := by
  have cell : ∀ i < c.T, ∀ q, InRange (scratchCell (c.sc.tbs i) c.sc.off) scratchCellBytes q →
      InRegions (c.sc.regions c.T) q := fun i hi q hq =>
    ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_self⟩, hq⟩
  refine ⟨fun q hq he => ?_, fun i hi q hq => hD.scr q (cell i hi q hq), fun q hq he => ?_⟩
  · subst he
    rcases hq with hq | ⟨i, hi, hq⟩
    · exact hm.inTask.pool (.inl hq)
    · exact hm.inTask.scr (cell i hi _ hq)
  · obtain ⟨i, h0, hi, hq⟩ := hq
    have hPR : PoolReady c.σ c.T c.pool c.wp c.cell c.sc c.m0.dmem := hp.pre.2.2.2.1
    subst he
    exact (hPR.2.2.2.1 (by omega)).1 (.inr ⟨i, h0, hi, hq⟩)

/-- `IN_TASK`'s `tls_index` is in place, and none of the bytes that may differ after the transpose. -/
theorem inTaskTls_of (hp : Pre c) (hm : c.Mem) : c.InTaskTls c.inTask := by
  have R := hm.ro _ inTaskIndex_ro
  exact ⟨hm.inTaskIndex, fun q hq => (R q hq).1.source, fun q hq hx => hp.byte_lateS (R q hq).1 (R q hq).2 (.inl hx)⟩

/-- The read-only data that the code from 820 on needs. -/
theorem midRo_of (hp : Pre c) (hm : c.Mem) : c.MidRo c.inTask := by
  have R := hm.ro _ inTaskIndex_ro
  have V := hm.ro _ (vtable_ro replVt_mem)
  exact ⟨fun q hq => hp.byte_lateS (V q hq).1 (V q hq).2, fun q hq => (V q hq).1.pool, hm.inTaskIndex,
    fun q hq => hp.byte_lateS (R q hq).1 (R q hq).2⟩

/-- **The facts that the parts of `transform` take**, from the clauses of `TransformPreOnce`. -/
theorem Call.Entry.of_clauses (hp : Pre c) (hD : DispatchOff c.S c.σ c.T c.pool c.wp c.sc c.m0)
    (hI : InTaskOff c.inTask c.a c.j c.J c.H c.m0) (hm : c.Mem) : c.Entry c.inTask where
  pre := hp
  itOk := itOk_of_mem hp hm
  arg q hq := ⟨(hm.arg q hq).own, (hm.arg q hq).stack⟩
  offShared := offShared_of hp hD hm
  pub := ⟨hD.scr, hm.itRo, vtOff_of hm runVt_mem⟩
  tp := ⟨vtOff_of hm tlmVt_mem, fun q hw hq => (hm.ro _ (vtable_ro tlmVt_mem) q hq).1.window hw⟩
  inl := inlShared_of_mem hm
  tls := scratchTls_of hm
  inTaskTls := inTaskTls_of hp hm
  pass := passShared_of hp hm
  caller := ⟨fun q hq => (hm.arg q hq).window, fun q hq => (hm.arg q hq).scr, hm.inTask.stack, hm.inTask.scr⟩
  callerPool := ⟨fun q hq => (hm.arg q hq).pool, hm.inTask.pool⟩
  mid := midRo_of hp hm
  sink := hI
  vt _ hv := vtOff_of hm hv
  clear := hI.clear
  lanes := hm.lanes
  msgNe := hm.msgNe
  winNe := hm.winNe

end

end

#guard_axioms itOk_of_mem
#guard_axioms Call.Entry.of_clauses

end ProverX64V3Clmul.Ntt.Transform
