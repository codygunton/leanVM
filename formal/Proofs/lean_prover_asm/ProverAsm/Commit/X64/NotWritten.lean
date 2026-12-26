module

public import ProverAsm.Commit.X64.RegionsRo
public import ProverAsm.Heavy
public import ProverAsm.Runtime.Fragment

/-!
# No thread of a call writes a read-only region

The regions of `RegionsRo`'s second list may share bytes, which is sound only while nothing writes them. For code that
dispatches, `DispatchMem` is all that it writes for itself, in any of its threads. `RegionsRo.not_written` says that a
byte of a read-only region is neither there nor in a writable region. The contracts with such a list, the commit's
(`ProverAsm.Contract.Commit.ReadOnly`) and the bus's, apply it to their own frames.
-/

namespace ProverAsm.Statement.Commit.X64

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit

public section

variable [Kraken.Labels] {S : Nat} {σ : RtState} {T : Nat} {pool wp : BitVec 64} {sc : Scratches} {m : MachineData}

/-- **A mapped byte that is neither the stack's, the runtime's, the pool's or its threads' nor a scratch's** is none that
code that dispatches may write for itself, in any of its threads. -/
theorem not_dispatchMem {p : BitVec 64} (hs : ¬ scratchRet m S p) (hm : (m.dmem.get? p).isSome) (ho : ¬ σ.own p)
    (hpm : ¬ (PoolMem pool wp T m.dmem p ∨ 2 ≤ T ∧ LateMem σ T sc.tbs p)) (hsc : ¬ InRegions (sc.regions T) p) :
    ¬ DispatchMem S σ pool wp T sc m p := by
  have hu : ¬ (m.dmem.get? p).isNone := fun h ↦ by
    rw [Option.isNone_iff_eq_none.mp h] at hm
    cases hm
  rintro (h | h | h | h | (⟨i, hi, h | h⟩ | h | h))
  · refine hs ?_
    unfold scratch at h
    unfold scratchRet
    unfold InRange at h ⊢
    omega
  · exact ho h
  · exact hu h
  · exact hpm h
  · exact hsc ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_self⟩, h⟩
  · exact hsc ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_of_mem _ List.mem_cons_self⟩, h⟩
  · exact ho h
  · exact hu h

/-- **The pool's threads write no byte of a region that `SharedApart` names**: what they may write is part of their own memory. -/
theorem SharedApart.not_late {cell : BitVec 64} {rs ro : List (BitVec 64 × Nat)}
    (h : SharedApart σ S pool wp T cell sc rs m ro) (hT : 2 ≤ T)
    {p : BitVec 64} (hp : LateMem σ T sc.tbs p) : ¬ InRegions rs p := fun ⟨r, hr, hin⟩ ↦
  (h.2.2.2.1 p (.inr (hp.elim (fun h ↦ .inr ⟨hT, h⟩) fun ⟨i, _, hi, h⟩ ↦ .inl ⟨i, hi, .inr h⟩))).2.2.2
    ⟨r, List.mem_append_right _ hr, hin⟩

/-- **`SharedApart` for a caller that knows more**: what the threads only read is in none of the regions, read-only ones
too. Then any list of read-only regions does. -/
theorem SharedApart.of_apart {cell : BitVec 64} {rs ro : List (BitVec 64 × Nat)}
    (h : SharedApart σ S pool wp T cell sc rs m) : SharedApart σ S pool wp T cell sc rs m ro := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨h1, h2, h3, h4, fun hT q hq ↦ ?_, h6⟩
  obtain ⟨a, b, c, d, e⟩ := h5 hT q hq
  exact ⟨a, b, c, d, fun r hr hin ↦ absurd (e r hr hin) List.not_mem_nil⟩

/-- **A byte of a read-only region is none the call may write**: none that code that dispatches writes for itself, and
in no writable region. -/
theorem RegionsRo.not_written {rs ts : List (BitVec 64 × Nat)} (hR : RegionsRo σ m S rs ts) (hst : StackOk m S)
    {t : BitVec 64 × Nat} (ht : t ∈ ts) (hm : Mapped m.dmem t.1 t.2) {p : BitVec 64} (hp : InRange t.1 t.2 p)
    (hpm : ¬ (PoolMem pool wp T m.dmem p ∨ 2 ≤ T ∧ LateMem σ T sc.tbs p)) (hsc : ¬ InRegions (sc.regions T) p) :
    ¬ DispatchMem S σ pool wp T sc m p ∧ ¬ InRegions rs p := by
  obtain ⟨hos, hno, -⟩ := hR.entry (List.mem_append_right _ ht)
  refine ⟨?_, fun ⟨r, hr, hin⟩ ↦ Fragment.not_apart hos.1 (hR.1.1 r hr).1.1 hp hin (hR.cross ht hr)⟩
  have hns := Fragment.not_scratchRet_of_offStack hst hos hp
  obtain ⟨i, hi, rfl⟩ := Fragment.off_of_inRange hos.1 hp
  exact not_dispatchMem hns (hm i hi) (hno i hi) hpm hsc

end

#guard_axioms RegionsRo.not_written

end ProverAsm.Statement.Commit.X64
