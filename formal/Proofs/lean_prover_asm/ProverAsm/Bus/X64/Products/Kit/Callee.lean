module

public import ProverAsm.Bus.X64.Products.Kit.Frame
public import Bridge.ProverAsm.Statement.Tables
import ProverAsm.Heavy

/-!
# What a callee asks of the shared state, at any cut

`RoAt ts`: at the entry no code of the call writes the read-only regions `ts` (the tables, the vtables, the `tls_index`es), and the pool is off them. `Lent rs`: the regions that the body hands to a
callee, each in the body's own memory above the callee's stack. From these, a cut gives the clauses that the contracts of the callees share: `Regions`, `RegionsRo`, `RodataSafe`, `ScratchPre`,
`PanicFree`, `SharedApart`, `TablesAt`, `VtablesAt`, `InlineDispatchPre`.
-/

namespace ProverAsm.Bus.X64.Products.Kit

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Bus.X64.Products.RowText

set_option linter.unusedSectionVars false

@[expose] public section

/-- **Read-only regions at the entry**: data memory off all that the call, the pool and its threads may write. They may have bytes in common with what a worker's start only reads (`ThreadRo`). -/
structure RoAt [Kraken.Labels] (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (blocks : List (BitVec 64 × Nat)) (rw : List (BitVec 64 × Nat)) (m0 : MachineData)
    (ts : List (BitVec 64 × Nat)) : Prop where
  map : ∀ r ∈ ts, Mapped m0.dmem r.1 r.2
  off : ∀ r ∈ ts, OffStack m0 S r.1 r.2
  free : ∀ q, InRegions ts q → ¬ σ.own q ∧ ¬ InRegions (sc.regions T ++ (rw ++ blocks)) q ∧
    (¬ PoolMem pool wp T m0.dmem q ∧ (2 ≤ T → ¬ LateMem σ T sc.tbs q)) ∧ q ≠ tb + addrOf inTaskDtpoffLabel

/-- The read-only regions are also off the statics that a dispatch reads and off each `WORKER_ID` word. -/
def OffPool [Kraken.Labels] (σ : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches) (m0 : MachineData) (ts : List (BitVec 64 × Nat)) : Prop :=
  ∀ q, InRegions ts q → ¬ (DispatchReads pool wp T cell m0.dmem q ∨ WorkerMem σ wp T sc.tbs m0.dmem q)

/-- **What the body hands to a callee** with `Sr` bytes of stack: regions of its own memory, above the callee's stack and return address. -/
def Lent (S Sr : Nat) (rw : List (BitVec 64 × Nat)) (own : List (BitVec 64 × Nat)) (m0 m : MachineData) (rs : List (BitVec 64 × Nat)) : Prop :=
  ∀ r ∈ rs, NoWrap r.1 r.2 ∧ ∀ q, InRange r.1 r.2 q → Mine S rw own m0 q ∧ ¬ scratchRet m Sr q

end

public section

section
variable [Kraken.Labels] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {rw W : List (BitVec 64 × Nat)}
  {m0 m : MachineData} {lines' : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} {f : Nat} {q : BitVec 64} {ts rs : List (BitVec 64 × Nat)}

local notation "Kept'" => KeptAt rt S σ T pool wp tb cell sc
local notation "Home'" => Home rt S σ T pool wp tb cell sc blocks rw W m0
local notation "Ro'" => RoAt S σ T pool wp tb cell sc blocks rw m0

omit [Kraken.Labels] in
theorem inRange_lt' {a : BitVec 64} {n i : Nat} (hi : i < n) : InRange a n (a + BitVec.ofNat 64 i) := by
  unfold InRange
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hi

/-- The pool's memory is none of the statics that a dispatch reads. -/
theorem pool_statics {d : DataMem} (h : PoolReady σ T pool wp cell sc d) (hq : PoolMem pool wp T d q) :
    ¬ (InRange (addrOf topologyLabel) topoBytes q ∨ InRange (addrOf poolLabel) poolStaticBytes q ∨ InRange cell 8 q ∨ InRange (addrOf globalPanicCountLabel) 8 q) := fun hx ↦ by
  obtain ⟨h1, h2⟩ := (h.1.2.1 hq.1).statics q hq
  rcases hx with hx | hx | hx | hx
  · exact h1 (.inl hx)
  · exact h1 (.inr (.inl hx))
  · exact h1 (.inr (.inr hx))
  · exact h2 hx

/-- **The threads are ready to start** at a cut. -/
theorem _root_.ProverAsm.Bus.X64.Products.RowText.BodyKept.startReady (H : Home') (h : Kept' f blocks W m0 σ' lines' own m) : StartReady σ' T sc.tbs m.dmem := by
  have hD := h.run
  have hK := h.kept
  have hst : ∀ q, StartMem σ' T sc.tbs q ↔ StartMem σ T sc.tbs q := fun q ↦ by unfold StartMem; rw [h.threads.2]
  have h0 : StartReady σ T sc.tbs m.dmem := H.start.of_agree
    (fun h2 q hq hm ↦ hK q (fun hx ↦ by
      have hP := H.poolByte (q := q) (.inr (.inl (.inr ⟨h2, hq⟩)))
      exact hx.elim hP.2.1 fun ⟨r, hr, hin⟩ ↦ hP.2.2 ⟨r, List.mem_append_right _ hr, hin⟩) hm)
    fun h2 q hq ↦ by
      obtain ⟨h1, h3, -, h5⟩ := H.threadRo h2 q hq
      obtain ⟨h6, h7⟩ := (H.ready.2.2.2.1 h2).2.2 q hq
      by_cases he : q = tb + addrOf inTaskDtpoffLabel
      · have e1 := h.inTask.byte (i := 0) (by omega)
        have e2 := H.task0.byte (i := 0) (by omega)
        rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at e1 e2
        rw [he, e1, e2]
      · exact h.quiet H ((H.start h2).1 q (.inr hq)) h3 h1 (fun ⟨r, hr, hin⟩ ↦ h5 ⟨r, List.mem_append_left _ hr, hin⟩) h6 (fun _ ↦ h7) he
          fun ⟨r, hr, hin⟩ ↦ h5 ⟨r, List.mem_append_right _ hr, hin⟩
  exact fun h2 ↦ ⟨fun q hq ↦ (h0 h2).1 q (hq.imp_left (hst q).mp), ⟨fun q hq ↦ (h0 h2).2.1.1 q ((hst q).mp hq), (h0 h2).2.1.2⟩, (h0 h2).2.2⟩

theorem RoAt.sub {ts' : List (BitVec 64 × Nat)} (R : Ro' ts) (h : ∀ r ∈ ts', r ∈ ts) : Ro' ts' :=
  ⟨fun r hr ↦ R.map r (h r hr), fun r hr ↦ R.off r (h r hr), fun q ⟨r, hr, hq⟩ ↦ R.free q ⟨r, h r hr, hq⟩⟩

theorem RoAt.append {ts' : List (BitVec 64 × Nat)} (R : Ro' ts) (R' : Ro' ts') : Ro' (ts ++ ts') :=
  ⟨fun r hr ↦ (List.mem_append.mp hr).elim (R.map r) (R'.map r), fun r hr ↦ (List.mem_append.mp hr).elim (R.off r) (R'.off r),
    fun q ⟨r, hr, hq⟩ ↦ (List.mem_append.mp hr).elim (fun hr ↦ R.free q ⟨r, hr, hq⟩) fun hr ↦ R'.free q ⟨r, hr, hq⟩⟩

/-- What the pool and its threads read or write now, they did at the entry. -/
theorem _root_.ProverAsm.Bus.X64.Products.RowText.BodyKept.shared_back (h : Kept' f blocks W m0 σ' lines' own m) (hq : DispatchReads pool wp T cell m.dmem q ∨ WorkerMem σ' wp T sc.tbs m.dmem q) :
    DispatchReads pool wp T cell m0.dmem q ∨ WorkerMem σ wp T sc.tbs m0.dmem q := by
  have hD := h.run
  have hK := h.kept
  have start : 2 ≤ T → StartMem σ' T sc.tbs q → WorkerMem σ wp T sc.tbs m0.dmem q := fun h2 hq ↦
    (lateMem_threads h.threads (.inl hq)).elim (fun hq ↦ .inr ⟨h2, hq⟩) fun ⟨i, _, hi, hin⟩ ↦ .inl ⟨i, hi, .inr hin⟩
  rcases hq with (hq | hq) | hq
  · rcases hD.2.2.2.1 q hq with hq | ⟨i, h0, hi, hin⟩
    · exact .inl (.inl hq)
    · exact .inr (.inr ⟨by omega, .inl ⟨i, h0, hi, .inl hin⟩⟩)
  · exact .inl (.inr hq)
  · rcases hq with ⟨i, hi, ⟨h2, h0, hw, hq⟩ | hq⟩ | ⟨h2, hq⟩
    · rw [((h.ready.1.2.2.2.2.2.2.1 h2).2.2.2 i h0 hi).2.2.1 hw] at hq
      exact .inr (start h2 (.inl ⟨i, h0, hi, .inl hq⟩))
    · exact .inr (.inl ⟨i, hi, .inr hq⟩)
    · exact .inr (start h2 hq)

/-- A scratch's byte now: a cell's, or the runtime's now. -/
theorem scr_now (hq : InRegions (Scratches.regions { sc with lines := lines' } T) q) :
    (∃ i < T, InRange (scratchCell (sc.tbs i) sc.off) scratchCellBytes q) ∨ RtMem σ' T lines' m.dmem q := by
  obtain ⟨r, hr, hq⟩ := hq
  obtain ⟨i, hi, hr⟩ := List.mem_flatMap.mp hr
  have hi := List.mem_range.mp hi
  rcases List.mem_cons.mp hr with rfl | hr
  · exact .inl ⟨i, hi, hq⟩
  · rw [List.mem_singleton.mp hr] at hq
    exact .inr (.inr (.inr ⟨i, hi, hq⟩))

/-- A byte of a callee's stack or its return address is on the body's stack. -/
theorem _root_.ProverAsm.Bus.X64.Products.RowText.BodyKept.callee_ret (H : Home') (h : Kept' f blocks W m0 σ' lines' own m) (hf : 8 ≤ f) (hSr : Sr + f ≤ S) (hq : scratchRet m Sr q) : scratch m0 S q := by
  have h1 := H.rsp
  have h2 : (rspOf m).toNat = (rspOf m0).toNat - f := by rw [h.rsp, H.sub (by omega)]
  have hsub : (rspOf m - BitVec.ofNat 64 Sr).toNat = (rspOf m0).toNat - f - Sr := by
    rw [NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), h2]
  unfold scratchRet at hq
  rw [inRange_iff (by rw [hsub]; omega), hsub] at hq
  exact H.stk.mpr (by omega)

theorem stk_ret (H : Home') (hq : scratch m0 S q) : scratchRet m0 S q := H.stkR.mpr (by have := H.stk.mp hq; omega)

/-- **`IN_TASK` is none of the bytes that the pool and its threads use**, if a dispatch does not read it. -/
theorem Home.task_shared (H : Home') (hd : ¬ DispatchReads pool wp T cell m0.dmem (tb + addrOf inTaskDtpoffLabel)) :
    ¬ (DispatchReads pool wp T cell m0.dmem (tb + addrOf inTaskDtpoffLabel) ∨ WorkerMem σ wp T sc.tbs m0.dmem (tb + addrOf inTaskDtpoffLabel)) := by
  have late : 2 ≤ T → ¬ LateMem σ T sc.tbs (tb + addrOf inTaskDtpoffLabel) := H.taskPool.2
  rintro (hx | ⟨i, hi, ⟨h2, h0, hw, hx⟩ | hx⟩ | ⟨h2, hx⟩)
  · exact hd hx
  · rw [((H.ready.1.2.2.2.2.2.2.1 h2).2.2.2 i h0 hi).2.2.1 hw] at hx
    exact late h2 (.inl (.inl ⟨i, h0, hi, .inl hx⟩))
  · by_cases h0 : i = 0
    · subst h0
      have hc : cell = sc.tbs 0 + addrOf workerIdDtpoffLabel := H.ready.1.2.2.2.2.1
      exact hd (.inr (.inr (.inr (.inl (hc ▸ hx)))))
    · exact late (by omega) (.inr ⟨i, by omega, hi, hx⟩)
  · exact late h2 (.inl hx)

/-- **`IN_TASK` at a cut**: data memory off all that a callee may write, and off what the pool uses. -/
theorem _root_.ProverAsm.Bus.X64.Products.RowText.BodyKept.task_now (H : Home') (h : Kept' f blocks W m0 σ' lines' own m) (hd : ¬ DispatchReads pool wp T cell m0.dmem (tb + addrOf inTaskDtpoffLabel)) (hf : 8 ≤ f) (hSr : Sr + f ≤ S) :
    (m.dmem.get? (tb + addrOf inTaskDtpoffLabel)).isSome ∧ ¬ σ'.own (tb + addrOf inTaskDtpoffLabel) ∧ ¬ scratchRet m Sr (tb + addrOf inTaskDtpoffLabel) ∧
      ¬ InRegions (Scratches.regions { sc with lines := lines' } T) (tb + addrOf inTaskDtpoffLabel) ∧
      ¬ (DispatchReads pool wp T cell m.dmem (tb + addrOf inTaskDtpoffLabel) ∨ WorkerMem σ' wp T sc.tbs m.dmem (tb + addrOf inTaskDtpoffLabel)) := by
  have hrt : ¬ RtMem σ' T lines' m.dmem (tb + addrOf inTaskDtpoffLabel) := fun hx ↦ (h.back hx).elim H.task_rt fun ⟨r, hr, hin⟩ ↦ H.task_blocks ⟨r, List.mem_append_right _ hr, hin⟩
  refine ⟨by simpa using h.inTask.1 0 (by decide), fun hx ↦ hrt (.inl hx), fun hx ↦ H.taskOff.1 (stk_ret H (h.callee_ret H hf hSr hx)), fun hx ↦ ?_, fun hx ↦ H.task_shared hd (h.shared_back hx)⟩
  rcases scr_now (σ' := σ') (m := m) hx with ⟨i, hi, hc⟩ | hx
  · obtain ⟨r, hr, hin⟩ := cell_region hi hc
    exact H.taskOff.2 ⟨r, List.mem_append_left _ hr, hin⟩
  · exact hrt hx

section
variable (H : Home rt S σ T pool wp tb cell sc blocks rw W m0) (h : KeptAt rt S σ T pool wp tb cell sc f blocks W m0 σ' lines' own m)
include H h

/-- **A read-only byte now**: the entry's, and off all that a callee may write. -/
theorem RoAt.now (R : Ro' ts) (hq : InRegions ts q) : m.dmem.get? q = m0.dmem.get? q ∧ (m.dmem.get? q).isSome ∧ ¬ σ'.own q ∧ ¬ InRegions (Scratches.regions { sc with lines := lines' } T) q ∧
    ¬ PoolMem pool wp T m.dmem q ∧ ¬ scratchRet m0 S q := by
  obtain ⟨h1, h2, h3, h4⟩ := R.free q hq
  obtain ⟨r, hr, hin⟩ := hq
  have hm := mapped_in (R.map r hr) hin
  have hs : ¬ scratchRet m0 S q := fun hx ↦ by
    have hw : NoWrap (rspOf m0 - BitVec.ofNat 64 S) (S + 8) := by
      unfold NoWrap
      have := H.rsp
      rw [H.sub le_rfl]
      omega
    exact not_both_of_apart (R.off r hr).2 (R.off r hr).1 hw hin hx
  have hsc : ¬ InRegions (sc.regions T) q := fun ⟨r, hr, hin⟩ ↦ h2 ⟨r, List.mem_append_left _ hr, hin⟩
  have hb : ¬ InRegions (rw ++ blocks) q := fun ⟨r, hr, hin⟩ ↦ h2 ⟨r, List.mem_append_right _ hr, hin⟩
  have he : m.dmem.get? q = m0.dmem.get? q := h.quiet H hm h1 hs hsc h3.1 h3.2 h4 hb
  have hrt : ¬ RtMem σ' T lines' m.dmem q := fun hx ↦ (h.back hx).elim
    (fun hx ↦ hx.elim h1 fun hx ↦ hx.elim (not_none_of_some hm) fun ⟨i, hi, hl⟩ ↦ hsc (line_region hi hl)) fun ⟨r, hr, hin⟩ ↦ hb ⟨r, List.mem_append_right _ hr, hin⟩
  exact ⟨he, he ▸ hm, fun hx ↦ hrt (.inl hx), fun hx ↦ (scr_now hx).elim (fun ⟨i, hi, hc⟩ ↦ hsc (cell_region hi hc)) hrt, fun hx ↦ (h.run.2.2.2.1 q hx).elim h3.1 fun ⟨i, h0, hi, hin⟩ ↦ h3.2 (by omega) (.inl (.inl ⟨i, h0, hi, .inl hin⟩)), hs⟩

/-- **A lent byte now** is off the runtime, the scratches, the pool and what is only read. -/
theorem Lent.now (hS : 48 ≤ S) (hL : Lent S Sr rw own m0 m rs) (hq : InRegions rs q) : ¬ σ'.own q ∧ ¬ InRegions (Scratches.regions { sc with lines := lines' } T) q ∧
    ¬ (DispatchReads pool wp T cell m.dmem q ∨ WorkerMem σ' wp T sc.tbs m.dmem q) ∧ ¬ scratchRet m Sr q ∧ q ≠ tb + addrOf inTaskDtpoffLabel ∧ (∀ l ∈ runtimeSyms, ∀ i < 8, q ≠ gotAddr l + BitVec.ofNat 64 i) := by
  obtain ⟨r, hr, hin⟩ := hq
  obtain ⟨hm, hs⟩ := (hL r hr).2 q hin
  obtain ⟨h1, h2, h3, -, h5⟩ := h.mine H hS hm
  exact ⟨fun hx ↦ h2 (.inl hx), fun hx ↦ (scr_now hx).elim (fun hc ↦ h1 (.inr (.inr hc))) h2, fun hx ↦ h1 ((h.shared_back hx).elim .inl fun hx ↦ .inr (.inl hx)), hs, h5, h3⟩

theorem Lent.ro (hL : Lent S Sr rw own m0 m rs) (R : Ro' ts) (hq : InRegions rs q) : ¬ InRegions ts q := fun ht ↦ by
  obtain ⟨h1, h2, h3, h4⟩ := R.free q ht
  have hs := (R.now H h ht).2.2.2.2.2
  have hb : ¬ InRegions (rw ++ blocks) q := fun ⟨r, hr, hin⟩ ↦ h2 ⟨r, List.mem_append_right _ hr, hin⟩
  have hrt : ¬ RtMem σ T sc.lines m0.dmem q := fun hx ↦ hx.elim h1 fun hx ↦ hx.elim
    (fun hx ↦ by obtain ⟨r, hr, hin⟩ := ht; exact not_none_of_some (mapped_in (R.map r hr) hin) hx) fun ⟨i, hi, hl⟩ ↦ by
      obtain ⟨r, hr, hin⟩ := line_region hi hl
      exact h2 ⟨r, List.mem_append_left _ hr, hin⟩
  obtain ⟨r, hr, hin⟩ := hq
  rcases ((hL r hr).2 q hin).1 with ⟨hm, -⟩ | hm | ⟨b, hb', hm⟩
  · exact hs (stk_ret H hm)
  · exact hb (inl_reg hm)
  · exact (h.own_src hb' hm).elim hrt fun ⟨r, hr, hin⟩ ↦ hb ⟨r, List.mem_append_right _ hr, hin⟩

/-- A region whose bytes are off a callee's stack. -/
theorem offStack_of (hf : 8 ≤ f) (hSr : Sr + f ≤ S) {a : BitVec 64} {n : Nat} (hw : NoWrap a n) (hq : ∀ q, InRange a n q → ¬ scratchRet m Sr q) (h0 : n = 0 → Apart a n (rspOf m - BitVec.ofNat 64 Sr) (Sr + 8)) :
    OffStack m Sr a n := by
  by_cases hn : n = 0
  · exact ⟨hw, h0 hn⟩
  · refine ⟨hw, Fragment.apart_of_disjoint (by omega) (by omega) hw ?_ hq⟩
    have h1 := H.rsp
    have h2 : (rspOf m).toNat = (rspOf m0).toNat - f := by rw [h.rsp, H.sub (by omega)]
    unfold NoWrap
    rw [NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), h2]
    omega

/-- **The read-only data is safe.** -/
theorem RoAt.rodataSafe (R : Ro' ts) : RodataSafe σ' pool wp T m.dmem ts := fun r hr ↦ by
  have key : ∀ i < r.2, InRegions ts (r.1 + BitVec.ofNat 64 i) := fun i hi ↦ ⟨r, hr, inRange_lt' hi⟩
  exact ⟨fun i hi ↦ (R.now H h (key i hi)).2.1, fun i hi ↦ ⟨(R.now H h (key i hi)).2.2.1, fun hp ↦ (R.now H h (key i hi)).2.2.2.2.1 hp⟩⟩

theorem RoAt.offStack (R : Ro' ts) (hf : 8 ≤ f) (hSr : Sr + f ≤ S) {r : BitVec 64 × Nat} (hr : r ∈ ts) : OffStack m Sr r.1 r.2 := by
  obtain ⟨hw, ha⟩ := R.off r hr
  refine ⟨hw, ?_⟩
  have h1 := H.rsp
  have h2 : (rspOf m).toNat = (rspOf m0).toNat - f := by rw [h.rsp, H.sub (by omega)]
  have h3 := H.sub (n := S) le_rfl
  unfold Apart at ha ⊢
  rw [NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), h2]
  omega

/-- **The regions**, pairwise apart. An empty one has to be off the stack by its address. -/
theorem Lent.regions (hS : 48 ≤ S) (hf : 8 ≤ f) (hSr : Sr + f ≤ S) (hL : Lent S Sr rw own m0 m rs) (h0 : ∀ r ∈ rs, r.2 = 0 → Apart r.1 r.2 (rspOf m - BitVec.ofNat 64 Sr) (Sr + 8))
    (hp : rs.Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2) : Regions σ' m Sr rs := by
  refine ⟨fun r hr ↦ ⟨offStack_of H h hf hSr (hL r hr).1 (fun q hq ↦ ((hL r hr).2 q hq).2) (h0 r hr), fun i hi ↦ (hL.now H h hS ⟨r, hr, inRange_lt' hi⟩).1, fun l hl i hi hin ↦ ?_⟩, hp⟩
  exact (hL.now H h hS ⟨r, hr, hin⟩).2.2.2.2.2 l hl i hi rfl

theorem Lent.regionsRo (hS : 48 ≤ S) (hf : 8 ≤ f) (hSr : Sr + f ≤ S) (hL : Lent S Sr rw own m0 m rs) (h0 : ∀ r ∈ rs, r.2 = 0 → Apart r.1 r.2 (rspOf m - BitVec.ofNat 64 Sr) (Sr + 8))
    (hp : rs.Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2) (R : Ro' ts) (hg : ∀ t ∈ ts, GotApart t.1 t.2) (ht : ∀ t ∈ ts, 0 < t.2) (ht0 : ∀ r ∈ rs, r.2 = 0 → ∀ t ∈ ts, Apart t.1 t.2 r.1 r.2) : RegionsRo σ' m Sr rs ts := by
  refine ⟨hL.regions H h hS hf hSr h0 hp, fun t hr ↦ ⟨R.offStack H h hf hSr hr, fun i hi ↦ (R.now H h ⟨t, hr, inRange_lt' hi⟩).2.2.1, hg t hr⟩, fun t hr r hr' ↦ ?_⟩
  by_cases hn : r.2 = 0
  · exact ht0 r hr' hn t hr
  · exact Fragment.apart_of_disjoint (ht t hr) (by omega) (R.off t hr).1 (hL r hr').1 fun _ hq hq' ↦ hL.ro H h R ⟨r, hr', hq'⟩ ⟨t, hr, hq⟩

theorem Lent.scratchPre (hS : 48 ≤ S) (hL : Lent S Sr rw own m0 m rs) (R : Ro' ts) : ScratchPre T { sc with lines := lines' } (rs ++ ts) := fun _ hq ⟨r, hr, hin⟩ ↦
  (List.mem_append.mp hr).elim (fun hr ↦ (hL.now H h hS ⟨r, hr, hin⟩).2.1 hq) fun hr ↦ (R.now H h ⟨r, hr, hin⟩).2.2.2.1 hq

/-- **The panic counter** is apart from what a callee writes. -/
theorem Lent.panicFree (hS : 48 ≤ S) (hf : 8 ≤ f) (hSr : Sr + f ≤ S) (hw : NoWrap TranscriptTier.panicCountAddr 8) (hL : Lent S Sr rw own m0 m rs) (hO : OffPool σ T pool wp cell sc m0 ts) :
    PanicFree Sr (rs ++ ts ++ Scratches.regions { sc with lines := lines' } T) m := by
  have hp : ∀ q, InRange TranscriptTier.panicCountAddr 8 q → DispatchReads pool wp T cell m.dmem q := fun q hq ↦ .inr (.inr (.inr (.inr hq)))
  refine ⟨offStack_of H h hf hSr hw (fun q hq hx ↦ ?_) (by omega), fun q ⟨r, hr, hq⟩ ⟨r', hr', hin⟩ ↦ ?_⟩
  · exact (H.shared q (h.shared_back (.inl (hp q hq)))).1 (stk_ret H (h.callee_ret H hf hSr hx))
  · rw [List.mem_singleton.mp hr] at hq
    rcases List.mem_append.mp hr' with hr' | hr'
    · rcases List.mem_append.mp hr' with hr' | hr'
      · exact (hL.now H h hS ⟨r', hr', hin⟩).2.2.1 (.inl (hp q hq))
      · exact hO q ⟨r', hr', hin⟩ (h.shared_back (.inl (hp q hq)))
    · have hb := h.shared_back (.inl (hp q hq))
      rcases scr_now (σ' := σ') (m := m) ⟨r', hr', hin⟩ with ⟨i, hi, hc⟩ | hx
      · obtain ⟨r, hr, hin⟩ := cell_region hi hc
        exact (H.shared q hb).2.2 ⟨r, List.mem_append_left _ hr, hin⟩
      · have hP := H.poolByte (q := q) (hb.elim .inl fun hb ↦ .inr (.inl hb))
        exact (h.back hx).elim hP.2.1 fun ⟨r, hr, hin⟩ ↦ hP.2.2 ⟨r, List.mem_append_right _ hr, hin⟩

/-- **The pool and what its threads use** are apart from what a callee writes. -/
theorem Lent.sharedApart (hS : 48 ≤ S) (hf : 8 ≤ f) (hSr : Sr + f ≤ S) (hL : Lent S Sr rw own m0 m rs) (hO : OffPool σ T pool wp cell sc m0 ts) :
    SharedApart σ' Sr pool wp T cell { sc with lines := lines' } (rs ++ ts) m ts := by
  have stk : ∀ q, ¬ scratchRet m0 S q → ¬ scratchRet m Sr q := fun q hn hx ↦ hn (stk_ret H (h.callee_ret H hf hSr hx))
  have hrt : ∀ q, ¬ σ.own q → (m0.dmem.get? q).isSome → ¬ InRegions (sc.regions T ++ (rw ++ blocks)) q → ¬ RtMem σ' T lines' m.dmem q := fun q h1 hm h2 hx ↦ by
    rcases h.back hx with (hx | hx | ⟨i, hi, hl⟩) | ⟨r, hr, hin⟩
    · exact h1 hx
    · exact not_none_of_some hm hx
    · obtain ⟨r, hr, hin⟩ := line_region hi hl
      exact h2 ⟨r, List.mem_append_left _ hr, hin⟩
    · exact h2 ⟨r, List.mem_append_right _ (List.mem_append_right _ hr), hin⟩
  have hst : StartReady σ' T sc.tbs m.dmem := h.startReady H
  refine ⟨fun q hq hx ↦ ?_, H.wraps.1, H.wraps.2, fun q hq ↦ ?_, fun h2 q hq ↦ ?_, hst⟩
  · exact pool_statics h.ready hq hx
  · have hb := h.shared_back hq
    obtain ⟨h1, -, h3⟩ := H.shared q hb
    have hP := H.poolByte (q := q) (hb.elim .inl fun hb ↦ .inr (.inl hb))
    have hrt' : ¬ RtMem σ' T lines' m.dmem q := fun hx ↦ (h.back hx).elim hP.2.1 fun ⟨r, hr, hin⟩ ↦ hP.2.2 ⟨r, List.mem_append_right _ hr, hin⟩
    refine ⟨stk q h1, fun hx ↦ hrt' (.inl hx), H.got q hb, fun ⟨r, hr, hin⟩ ↦ ?_⟩
    rcases List.mem_append.mp hr with hr | hr
    · rcases scr_now (σ' := σ') (m := m) ⟨r, hr, hin⟩ with ⟨i, hi, hc⟩ | hx
      · obtain ⟨r, hr, hin⟩ := cell_region hi hc
        exact h3 ⟨r, List.mem_append_left _ hr, hin⟩
      · exact hrt' hx
    · rcases List.mem_append.mp hr with hr | hr
      · exact (hL.now H h hS ⟨r, hr, hin⟩).2.2.1 hq
      · exact hO q ⟨r, hr, hin⟩ hb
  · obtain ⟨h1, h3, h4, h5⟩ := H.threadRo h2 q hq
    have hm := (H.start h2).1 q (.inr hq)
    have hrt' := hrt q h3 hm h5
    refine ⟨stk q h1, fun hx ↦ hrt' (.inl hx), h4, fun hx ↦ ?_, fun r hr hin ↦ ?_⟩
    · rcases scr_now (σ' := σ') (m := m) hx with ⟨i, hi, hc⟩ | hx
      · obtain ⟨r, hr, hin⟩ := cell_region hi hc
        exact h5 ⟨r, List.mem_append_left _ hr, hin⟩
      · exact hrt' hx
    · rcases List.mem_append.mp hr with hr | hr
      · exfalso
        rcases ((hL r hr).2 q hin).1 with ⟨hm', -⟩ | hm' | ⟨b, hb', hm'⟩
        · exact h1 (stk_ret H hm')
        · exact h5 (inr_reg (inl_reg hm'))
        · exact h.own_rt hb' hm' |>.elim ((h.own_src hb' hm').elim (fun hx ↦ absurd hx (by
            rintro (hx | hx | ⟨i, hi, hl⟩)
            · exact h3 hx
            · exact not_none_of_some hm hx
            · obtain ⟨r, hr, hin⟩ := line_region hi hl
              exact h5 ⟨r, List.mem_append_left _ hr, hin⟩)) fun ⟨r, hr, hin⟩ ↦ absurd ⟨r, List.mem_append_right _ (List.mem_append_right _ hr), hin⟩ h5)
      · exact hr

/-- **The tables** hold their bytes. -/
theorem RoAt.tablesAt {ts : List (Label × List UInt8)} (R : Ro' (tableRegions ts)) (hf : 8 ≤ f) (hSr : Sr + f ≤ S) (hT : TablesAt m0 S ts) : TablesAt m Sr ts := fun t ht ↦ by
  obtain ⟨⟨hb, ha⟩, hm, hw, -⟩ := hT t ht
  have hr : ((Kraken.label! t.1).toBitVec, t.2.length) ∈ tableRegions ts := List.mem_map.mpr ⟨t, ht, rfl⟩
  have key : ∀ i < t.2.length, InRegions (tableRegions ts) ((Kraken.label! t.1).toBitVec + BitVec.ofNat 64 i) := fun i hi ↦ ⟨_, hr, inRange_lt' hi⟩
  refine ⟨⟨fun i hi ↦ ?_, ha⟩, fun i hi ↦ (R.now H h (key i hi)).2.1, hw, (R.offStack H h hf hSr hr).2⟩
  exact (R.now H h (key i hi)).1.trans (hb i hi)

/-- The stack is data memory. -/
theorem _root_.ProverAsm.Bus.X64.Products.RowText.BodyKept.stk_map (hq : scratchRet m0 S q) : (m.dmem.get? q).isSome := by
  have hK := h.kept
  obtain ⟨h1, h2⟩ := H.stk_rt hq
  exact hK q (fun hx ↦ hx.elim h2 fun ⟨r, hr, hin⟩ ↦ H.stk_blocks hq ⟨r, List.mem_append_right _ hr, hin⟩) h1

/-- A scratch is off a callee's stack. -/
theorem _root_.ProverAsm.Bus.X64.Products.RowText.BodyKept.scr_stack (hf : 8 ≤ f) (hSr : Sr + f ≤ S) (hq : InRegions (Scratches.regions { sc with lines := lines' } T) q) : ¬ scratchRet m Sr q := fun hx ↦ by
  have hs := stk_ret H (h.callee_ret H hf hSr hx)
  rcases scr_now (σ' := σ') (m := m) hq with ⟨i, hi, hc⟩ | hx
  · exact H.scrStack q (cell_region hi hc) hs
  · exact (h.back hx).elim (H.stk_rt hs).2 fun ⟨r, hr, hin⟩ ↦ H.stk_blocks hs ⟨r, List.mem_append_right _ hr, hin⟩

/-- **The panic counter** is read-only data for the allocator and the pool. -/
theorem _root_.ProverAsm.Bus.X64.Products.RowText.BodyKept.panicSafe : RodataSafe σ' pool wp T m.dmem [(TranscriptTier.panicCountAddr, 8)] := fun r hr ↦ by
  obtain rfl := List.mem_singleton.mp hr
  have hp : NoPanic m.dmem := h.ready.1.2.2.2.2.2.2.2.2
  refine ⟨fun i hi ↦ hp.1 i hi, fun i hi ↦ ?_⟩
  have hq : InRange (addrOf globalPanicCountLabel) 8 (addrOf globalPanicCountLabel + BitVec.ofNat 64 i) := inRange_lt' hi
  refine ⟨fun hx ↦ ?_, fun hx ↦ pool_statics h.ready hx (.inr (.inr (.inr hq)))⟩
  have hP := H.poolByte ((h.shared_back (.inl (.inr (.inr (.inr (.inr hq)))))).elim .inl fun hb ↦ .inr (.inl hb))
  exact (h.back (.inl hx)).elim hP.2.1 fun ⟨r, hr, hin⟩ ↦ hP.2.2 ⟨r, List.mem_append_right _ hr, hin⟩

/-- **A word of read-only data.** -/
theorem RoAt.word (R : Ro' ts) {r : BitVec 64 × Nat} (hr : r ∈ ts) {o n v : Nat} (ho : o + n ≤ r.2) (hw : WordAt m0.dmem (r.1 + BitVec.ofNat 64 o) n v) : WordAt m.dmem (r.1 + BitVec.ofNat 64 o) n v :=
  hw.of_agree fun i hi ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact (R.now H h ⟨r, hr, inRange_lt' (by omega)⟩).1

/-- **The jobs' vtables** hold their trampolines. -/
theorem RoAt.vtablesAt {vs : List (Label × Label)} (R : Ro' (vtableRegions (dispatchVtables vs))) (hV : VtablesAt m0.dmem vs) : VtablesAt m.dmem vs := fun v hv ↦
  ⟨R.word H h (r := (addrOf v.1, vtableCall + 8)) (List.mem_map.mpr ⟨(v.1, vtableCall + 8), List.mem_map.mpr ⟨v, hv, rfl⟩, rfl⟩) (Nat.le_refl _) (hV v hv).1, (hV v hv).2⟩

/-- **A `tls_index`.** -/
theorem RoAt.tlsIndexAt {t : BitVec 64} (R : Ro' ts) (ht : (t, 16) ∈ ts) (h0 : TlsIndexAt m0.dmem t) : TlsIndexAt m.dmem t :=
  ⟨fun _ hi ↦ (R.now H h ⟨_, ht, inRange_lt' hi⟩).2.1, h0.2.1, R.word H h (r := (t, 16)) (o := 8) ht (Nat.le_refl 16) h0.2.2⟩

/-- **What an inlined dispatch asks.** -/
theorem RoAt.inlineDispatch (hf : 8 ≤ f) (hSr : Sr + f ≤ S) (htb : sc.tbs 0 = tb) {vs : List (Label × Label)} (R : Ro' (vtableRegions (dispatchVtables vs) ++ tlsIndexRegions [addrOf inTaskTlsIndexLabel]))
    (h0 : TlsIndexAt m0.dmem (addrOf inTaskTlsIndexLabel)) : InlineDispatchPre Sr σ' T pool wp { sc with lines := lines' } vs m := by
  have hx := R.tlsIndexAt H h (List.mem_append_right _ (List.mem_singleton.mpr rfl)) h0
  exact ⟨R.rodataSafe H h, fun _ hq ↦ h.scr_stack H hf hSr hq, hx.1, hx.2.2, by rw [show (Scratches.tbs { sc with lines := lines' } 0) = tb from htb]; exact h.inTask⟩

end

end

end

end ProverAsm.Bus.X64.Products.Kit

