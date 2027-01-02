import ProverX64V3Clmul.Runtime.Witness.Joint.States.BodyState
import ProverAsm.Heavy

/-!
# The entry of a callee of `prove_execution`: the clauses that the contracts share

`Grown.lean` has the clauses for a machine whose stack is at `0x800008`, off all arguments. A callee of `prove_execution` has its stack below the body's frame, with the return address at `0x3FE488`, so the arguments are off that
stack where they are in the frame, in the caller's objects below `0x1FF008` or in a heap block (`Out`).

`At`: the machine `m` has the memory of a state of `Grown.lean`, and that RSP. `rt`, `regionsRo`, `shared`, `panic`, `scratch`, `tables`, `regsOff` are the clauses for it. The other clauses of `Grown.lean` name no stack.
-/

namespace ProverAsm.Witness.LowStack

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime
open ProverAsm.Runtime.LibcWitness.Two (End tbE pE wE)
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Witness.EntryProve ProverAsm.Witness.ImageWindows
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Witness.Commit (Ent)
open ProverAsm.Witness.WarmProve (ThreadFacts scW cellW)
open ProverAsm.Witness.Grown hiding At
open ProverAsm.Witness.ColdFill (work_low regs_low)
open ProverAsm.Witness.WriterStart (image_where)
open ProverAsm.Witness.States (holeLib)

/-- A byte that is not on the callee's stack. -/
def Far (q : BitVec 64) : Prop := q.toNat < 0x1FF008 ∨ 0x3FE490 ≤ q.toNat

/-- A region of the arguments, off the callee's stack: a part of the caller's frames or of a held block. -/
def Out (ns : List Nat) (r : BitVec 64 × Nat) : Prop :=
  (∃ R, Arg ns R ∧ R.1.toNat ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ R.1.toNat + R.2) ∧ 0 < r.2 ∧ (r.1.toNat + r.2 ≤ 0x1FF008 ∨ 0x3FE490 ≤ r.1.toNat)

/-- **The entry of a callee**: `m` has the memory of the state `M`, and its stack is below the body's frame. -/
structure At [Host] [End] (G C : Label → Nat) (S : Nat) (σ : RtState) (d : DataMem) (ns : List Nat) (es : List Ent) (M m : MachineData) : Prop where
  base : Grown.At G C 0x400000 σ d ns es M
  dmem : m.dmem = M.dmem
  rsp : rspOf m = 0x3FE488#64
  room : S ≤ 0x1FF480

section
variable [Host] [End] {G C : Label → Nat} {S : Nat} {q : BitVec 64} {σ : RtState} {d : DataMem} {ns : List Nat} {es : List Ent} {M m : MachineData} {r : BitVec 64 × Nat}
variable (h : At G C S σ d ns es M m)
include h

theorem At.stackAt (hq : scratchRet m S q) : ¬ Far q := by
  have := h.room
  unfold scratchRet at hq
  rw [h.rsp, show (0x3FE488#64 : BitVec 64) = BitVec.ofNat 64 0x3FE488 from rfl, ProverAsm.Witness.WriterStart.low_of (by omega) (by decide)] at hq
  have := ProverAsm.Runtime.LibcWitness.rgN hq (by omega)
  unfold Far
  omega

theorem At.offStack {a : BitVec 64} {n : Nat} (hw : NoWrap a n) (hp : 0 < n) (hq : ∀ q, InRange a n q → Far q) : OffStack m S a n := by
  refine ⟨hw, ProverAsm.Witness.Grown.apart_of hw ?_ hp (by omega) fun q h1 h2 ↦ h.stackAt h2 (hq q h1)⟩
  have := h.room
  unfold NoWrap
  rw [h.rsp, show (0x3FE488#64 : BitVec 64) = BitVec.ofNat 64 0x3FE488 from rfl, ProverAsm.Witness.WriterStart.low_of (by omega) (by decide), ProverAsm.Witness.EntryLoaded.nat_ofNat (by omega)]
  omega

theorem At.outWrap (hr : Out ns r) : NoWrap r.1 r.2 := by
  obtain ⟨⟨R, hR, h1, h2⟩, -⟩ := hr
  have := h.base.args.wrap hR
  unfold NoWrap at *
  omega

/-- A byte of the region is one of its frame or block. -/
theorem At.outByte (hr : Out ns r) (hq : InRange r.1 r.2 q) : ∃ R, Arg ns R ∧ InRange R.1 R.2 q := by
  have h1 := (NativeRustcX64.Sym.inRange_iff (h.outWrap hr)).1 hq
  obtain ⟨⟨R, hR, h2, h3⟩, -⟩ := hr
  exact ⟨R, hR, (NativeRustcX64.Sym.inRange_iff (h.base.args.wrap hR)).2 (by omega)⟩

theorem At.wrapOf (hr : Out ns r ∨ r = itR ∨ Fix r) : NoWrap r.1 r.2 ∧ 0 < r.2 := by
  rcases hr with hr | hr
  · exact ⟨h.outWrap hr, hr.2.1⟩
  · exact h.base.wrap (.inr hr)

/-- What the clauses need of a byte, for the machine of `Grown.lean`. -/
theorem At.ok (hr : Out ns r ∨ r = itR ∨ Fix r) (hq : InRange r.1 r.2 q) : Ok C 0x400000 σ M q := by
  rcases hr with hr | hr
  · obtain ⟨R, hR, hq⟩ := h.outByte hr hq
    exact h.base.arg_ok hR hq
  · exact h.base.ok (.inr hr) hq

/-- The regions that a contract names, off the callee's stack. -/
theorem At.far (hr : Out ns r ∨ r = itR ∨ Fix r) (hq : InRange r.1 r.2 q) : Far q := by
  rcases hr with hr | rfl | hr
  · have := (NativeRustcX64.Sym.inRange_iff (h.outWrap hr)).1 hq
    have := hr.2.2
    unfold Far
    omega
  · have hq : InRange (tbP + addrOf inTaskDtpoffLabel) 1 q := by rw [WarmProve.tb_eq]; exact hq
    have := WriterStart.task_at h.base.hF hq
    exact .inr (by omega)
  · have := image_where h.base.hF (List.mem_append_left _ hr.2) hq
    unfold Far
    omega

theorem At.off (hr : Out ns r ∨ r = itR ∨ Fix r) : OffStack m S r.1 r.2 := h.offStack (h.wrapOf hr).1 (h.wrapOf hr).2 fun _ ↦ h.far hr

theorem At.reg (hr : Out ns r ∨ r = itR ∨ Fix r) : OffStack m S r.1 r.2 ∧ (∀ i < r.2, ¬ (held σ).own (ProverAsm.Statement.Commit.off r.1 i)) ∧ GotApart r.1 r.2 :=
  ⟨h.off hr, fun _ hi ↦ (h.ok hr (ProverAsm.Runtime.inRange_add hi)).own, fun l hl i hi hx ↦ (h.ok hr hx).got l hl i hi (by unfold InRange; rw [BitVec.sub_self]; decide)⟩

/-- An argument and what is no argument have no common byte. -/
theorem At.outApart {r' : BitVec 64 × Nat} (hr : Out ns r) (hr' : r' = itR ∨ Fix r') : Apart r.1 r.2 r'.1 r'.2 := by
  obtain ⟨⟨R, hR, h1, h2⟩, -⟩ := hr
  have := h.base.arg_apart hR hr'
  unfold Apart at *
  omega

theorem At.rt : RtPre holeLib S (held σ) m := by
  have hS := h.room
  obtain ⟨-, h2, h3, -, h5, -⟩ := h.base.rt
  rw [RtPre, h.dmem]
  refine ⟨⟨by rw [h.rsp]; exact Nat.le_trans hS (by decide), by rw [h.rsp]; decide, fun i hi ↦ ?_⟩, h2, h3, fun q hq ho ↦ ?_, h5, fun l hl i hi hs ↦ ?_⟩
  · have := h.stackAt (ProverAsm.Runtime.inRange_add hi)
    unfold Far at this
    rw [h.dmem]
    exact h.base.some (by omega)
  · have := h.stackAt hq
    have := h.base.ownAt ho
    unfold Far at *
    omega
  · have := h.stackAt hs
    obtain ⟨e, -, h1⟩ := h.base.hF.slot l (List.mem_append_right _ hl)
    unfold Far at this
    rw [e, ProverAsm.Witness.EntryLoaded.nat_add (by omega)] at this
    omega

theorem At.regionsRo {rs ts : List (BitVec 64 × Nat)} (hr : ∀ r ∈ rs, Out ns r) (hp : rs.Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2) (ht : ∀ t ∈ ts, Fix t) :
    RegionsRo (held σ) m S (rs ++ [itR]) ts := by
  refine ⟨⟨fun r hx ↦ h.reg ?_, List.pairwise_append.2 ⟨hp, List.pairwise_singleton _ _, fun r hx r' hx' ↦ h.outApart (hr r hx) (.inl (List.mem_singleton.1 hx'))⟩⟩, fun t hx ↦ h.reg (.inr (.inr (ht t hx))), fun t hx r hx' ↦ Or.symm ?_⟩
  · exact (List.mem_append.1 hx).imp (hr r) fun hx ↦ .inl (List.mem_singleton.1 hx)
  · rcases List.mem_append.1 hx' with hx' | hx'
    · exact h.outApart (hr r hx') (.inr (ht t hx))
    · obtain rfl := List.mem_singleton.1 hx'
      exact h.base.task_apart (ht t hx)

/-- The same without `IN_TASK`. -/
theorem At.regionsRo' {rs ts : List (BitVec 64 × Nat)} (hr : ∀ r ∈ rs, Out ns r) (hp : rs.Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2) (ht : ∀ t ∈ ts, Fix t) :
    RegionsRo (held σ) m S rs ts := by
  obtain ⟨⟨h1, -⟩, h2, h3⟩ := h.regionsRo hr hp ht
  exact ⟨⟨fun r hx ↦ h1 r (List.mem_append_left _ hx), hp⟩, h2, fun t hx r hx' ↦ h3 t hx r (List.mem_append_left _ hx')⟩

theorem At.workAt (hq : DispatchReads pE wE 2 cellW m.dmem q ∨ WorkerMem (held σ) wE 2 tbE m.dmem q) : Far q := by
  rw [h.dmem] at hq
  have := work_low h.base.hF h.base.hT (h.base.back hq)
  unfold Far
  omega

theorem At.shared {L ro : List (BitVec 64 × Nat)} (hL : ∀ r ∈ L, Out ns r ∨ r = itR ∨ (Fix r ∧ r ∈ ro)) : SharedApart (held σ) S pE wE 2 cellW (scW C) L m ro := by
  have k : ∀ r ∈ L, Out ns r ∨ r = itR ∨ Fix r := fun r hr ↦ (hL r hr).imp_right (·.imp_right (·.1))
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h.base.shared (L := []) (ro := []) fun r hr ↦ absurd hr List.not_mem_nil
  have hw : ∀ q, _ → Far q := fun q ↦ h.workAt (q := q)
  rw [h.dmem] at hw
  unfold SharedApart
  rw [h.dmem]
  refine ⟨h1, h2, h3, fun q hq ↦ ?_, fun h2 q hq ↦ ?_, h6⟩
  · obtain ⟨-, g2, g3, g4⟩ := h4 q hq
    refine ⟨fun hx ↦ h.stackAt hx (hw q hq), g2, g3, fun ⟨r, hr, hx⟩ ↦ ?_⟩
    rcases List.mem_append.1 hr with hr | hr
    · exact g4 ⟨r, List.mem_append_left _ hr, hx⟩
    · exact (h.ok (k r hr) hx).work hq
  · obtain ⟨-, g2, g3, g4, -⟩ := h5 h2 q hq
    obtain ⟨r0, hr0, hx0⟩ := WarmProve.ro_fixed hq
    have h0 := image_where h.base.hF (List.mem_append_left _ hr0) hx0
    refine ⟨fun hx ↦ h.stackAt hx (by unfold Far; omega), g2, g3, g4, fun r hr hx ↦ ?_⟩
    rcases hL r hr with hr | rfl | hr
    · obtain ⟨R, hR, hx⟩ := h.outByte hr hx
      have := h.base.args.byte hR hx
      omega
    · have hx : InRange (tbP + addrOf inTaskDtpoffLabel) 1 q := by rw [WarmProve.tb_eq]; exact hx
      have := WriterStart.task_at h.base.hF hx
      omega
    · exact hr.2

theorem At.panic {L : List (BitVec 64 × Nat)} (hL : ∀ r ∈ L, Out ns r ∨ r = itR ∨ Fix r) : PanicFree S (L ++ (scW C).regions 2) m := by
  obtain ⟨h1, h2⟩ := h.base.panic (L := []) fun r hr ↦ absurd hr List.not_mem_nil
  refine ⟨h.offStack h1.1 (by decide) fun q hq ↦ h.workAt (.inl (panicByte hq)), fun q hq ⟨r, hr, hx⟩ ↦ ?_⟩
  rcases List.mem_append.1 hr with hr | hr
  · obtain ⟨r0, hr0, hq⟩ := hq
    obtain rfl := List.mem_singleton.1 hr0
    exact (h.ok (hL r hr) hx).work (.inl (panicByte hq))
  · exact h2 q hq ⟨r, List.mem_append_right _ hr, hx⟩

theorem At.scratch {L : List (BitVec 64 × Nat)} (hL : ∀ r ∈ L, Out ns r ∨ r = itR ∨ Fix r) : ScratchPre 2 (scW C) L := fun _ hq ⟨r, hr, hx⟩ ↦ (h.ok (hL r hr) hx).regs hq

theorem At.regsOff : ∀ q, InRegions ((scW C).regions 2) q → ¬ scratchRet m S q := fun q hq hx ↦ h.stackAt hx (by
  have := regs_low h.base.hT hq
  unfold Far
  omega)

theorem At.tables {ts : List (Label × List UInt8)} (ht : ∀ t ∈ ts, t ∈ proveImageAll.tables ∧ 0 < t.2.length) : TablesAt m S ts := fun t hx ↦ by
  obtain ⟨h1, h2, -⟩ := h.base.tables ht t hx
  have o := h.off (r := ((Kraken.label! t.1).toBitVec, t.2.length)) (.inr (.inr ⟨(ht t hx).2, table_fixed (ht t hx).1⟩))
  rw [← h.dmem] at h1 h2
  exact ⟨h1, h2, o.1, o.2⟩

end

#guard_axioms At.shared
#guard_axioms At.rt

end ProverAsm.Witness.LowStack
