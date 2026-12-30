module

public import ProverX64V3Clmul.Execute.WalkMem.Fails
public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Common
import ProverAsm.Heavy

/-!
# `walk::<Mem>`'s `Deref` handler (x86-64): `OpOk 3`

`opOk_deref`: the prefix, the modes and the tail (`Deref.Common`) make handler `3`'s obligation. The
back edge's model step is `runOp_deref_ok` with the segments' `derefA2`, `a3` and `derefMode`, the
counts `runOp_deref_counts`; the mode's error is `runOp`'s.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E4.Deref

open ProverAsm.Model.Trace (esCnt esBc cntBump readCountsN rowCounts countsOf rowCounts_one
  rowCounts_three esCnt_append esBc_append)

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open LeanVM.Semantics (DerefMode)
open ProverAsm.Model.Execute (Op Mem asBase derefA2 derefMode emitOf runOp maxCells)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Execute.WalkMem.E3.Set (cellAt_of_lt)

@[expose] public section

variable [Host]

omit [Host] in
/-- `runOp`'s `Deref` from the segments' model values: the step when the mode's write succeeds. -/
theorem runOp_of_segs {c : Ctx} {s0 : LS} {o1 o2 o3 : Nat} {mode : DerefMode} {a2 : Nat}
    {mA mM : Mem GPow} (h1 : a1Of s0 o1 < maxCells) (h3 : s0.r.fp + o3 < maxCells)
    (ha2 : ∃ pAddr, asBase (s0.mem.read (a1Of s0 o1)).1 = some pAddr ∧
      derefA2 (mReadOf s0 o1) (s0.mem.read (a1Of s0 o1)).1 pAddr o2 = .ok (a2, mA))
    (hm : derefMode mA s0.r a2 (s0.r.fp + o3) mode = .ok mM) :
    runOp c.plan s0.ks s0.mem s0.r (.deref o1 o2 o3 mode) =
      .ok (derefBumps mM a2 (s0.r.fp + o3), { s0.r with pc := s0.r.pc + 1 }, s0.ks) := by
  obtain ⟨pAddr, hp, hq⟩ := ha2
  rw [runOp_deref_ok _ _ _ _ _ _ _ _ h1 hp, hq, cellAt_of_lt h3]
  simp only [Except.bind, hm, Except.map]

omit [Host] in
/-- `runOp`'s `Deref` fails where the mode's write does. -/
theorem runOp_of_modeErr {c : Ctx} {s0 : LS} {o1 o2 o3 : Nat} {mode : DerefMode} {a2 : Nat}
    {mA : Mem GPow} {f : ProverAsm.Model.Execute.Fault} (h1 : a1Of s0 o1 < maxCells)
    (h3 : s0.r.fp + o3 < maxCells)
    (ha2 : ∃ pAddr, asBase (s0.mem.read (a1Of s0 o1)).1 = some pAddr ∧
      derefA2 (mReadOf s0 o1) (s0.mem.read (a1Of s0 o1)).1 pAddr o2 = .ok (a2, mA))
    (hm : derefMode mA s0.r a2 (s0.r.fp + o3) mode = .error f) :
    runOp c.plan s0.ks s0.mem s0.r (.deref o1 o2 o3 mode) = .error f := by
  obtain ⟨pAddr, hp, hq⟩ := ha2
  rw [runOp_deref_ok _ _ _ _ _ _ _ _ h1 hp, hq, cellAt_of_lt h3]
  simp only [Except.bind, hm, Except.map]

/-- **`Deref`'s handler meets `OpOk 3`**, from its three segments. -/
theorem opOk_deref {K : MemWalkKit} {rt : Runtime} {S : Nat} (hB : PrefixOk K rt S)
    (hCD : ModesOk K rt S) (hE : TailOk K rt S) : OpOk K rt S 3 := by
  intro k hp c s L op m hK hrt hS ht hpre
  subst hK hrt hS
  obtain ⟨o1, o2, o3, mode, rfl⟩ : ∃ o1 o2 o3 mode, op = .deref o1 o2 o3 mode := by
    cases op <;> simp [opTag] at ht
    exact ⟨_, _, _, _, rfl⟩
  refine (hB k hp c s L o1 o2 o3 mode m rfl rfl rfl hpre).bind ?_
  rintro ⟨d1, pc1⟩ (⟨hpc1, s1, a2, hA⟩ | herr | hstop)
  rotate_left
  · obtain ⟨hkeep, hpc, s', eb, f, hon, hstep, herrAt, hnew, hrun⟩ := herr
    refine .done _ ?_
    unfold OpPostIf
    exact .inl ⟨hkeep, .inr (.inr ⟨hpc, s', eb, f, hon, hstep, herrAt, hnew, hrun⟩)⟩
  · refine .done _ ?_
    unfold OpPostIf
    exact .inr hstop
  dsimp only at hpc1
  subst hpc1
  refine (hCD k hp c s L o1 o2 o3 mode m a2 s1 d1 rfl rfl rfl hpre.on hpre.linksFit hA).bind ?_
  rintro ⟨d2, pc2⟩ (⟨hpc2, s2, hT, hmode⟩ | hmerr | hstop)
  rotate_left
  · obtain ⟨hkeep, hpc, s', eb, f, hon, hstep, herrAt, hnew, hm⟩ := hmerr
    refine .done _ ?_
    unfold OpPostIf
    exact .inl ⟨hkeep, .inr (.inr ⟨hpc, s', eb, f, hon, hstep, herrAt, hnew,
      runOp_of_modeErr hA.lt1 hA.lt3 hA.log hm⟩)⟩
  · refine .done _ ?_
    unfold OpPostIf
    exact .inr (hstop.imp (And.imp_left fun ⟨f, hf⟩ ↦ ⟨f, runOp_of_modeErr hA.lt1 hA.lt3 hA.log hf⟩))
  dsimp only at hpc2
  subst hpc2
  have htgt : ProverAsm.Model.Execute.derefTarget s.mem (a1Of s o1) o2 = a2 := by
    obtain ⟨pAddr, hp', hq⟩ := hA.log
    exact derefTarget_eq hp' hq
  have hcnt2 : s2.mem.CountsLe ∧ s2.mem.counts ≤ 30 * s.r.steps + 1 ∧
      s.r.steps < ProverAsm.Model.Execute.maxSteps := by
    obtain ⟨pAddr, -, hq⟩ := hA.log
    obtain ⟨hle2, hc2⟩ := mode_counts hpre.cnt.1 hq hmode
    have := hpre.cnt.2.1
    exact ⟨hle2, by omega, hpre.cnt.2.2.2⟩
  -- The counts at the bumps: `a1`'s read's (`derefA2` and the mode keep them).
  have hmc : s2.mem.cnt = cntBump s.mem.cnt (a1Of s o1) := by
    obtain ⟨pAddr, hp', hq⟩ := hA.log
    have h1 : s1.mem.cnt = (mReadOf s o1).cnt :=
      (ProverAsm.Model.Execute.okP_cnt_derefA2 _ _ _ _ hp' _ hq).2
    rw [ProverAsm.Model.Execute.okP_cnt_derefMode _ _ _ _ _ _ hmode, h1]
    exact read_cnt _ _
  refine (hE k hp c s L o1 o2 o3 mode m a2 _ s2 d2 rfl rfl rfl hpre.on hT htgt rfl hpre.ins hcnt2 hpre
    hmc).mono ?_
  rintro st (⟨hpc3, hkeep, s', hon, hstep, hmem, hr, hks, hes, hrdi, h1232⟩ | hstop)
  swap
  · unfold OpPostIf
    exact .inr (.inl hstop)
  have hrun := runOp_of_segs (c := c) hA.lt1 hA.lt3 hA.log hmode
  have hrun' : runOp c.plan s.ks s.mem s.r (.deref o1 o2 o3 mode) = .ok (s'.mem, s'.r, s'.ks) := by
    rw [hrun, hmem, hr, hks]
  obtain ⟨hle', hcnt', -, -⟩ := runOp_deref_counts hpre.cnt.1 hrun'
  have hmc : maxCells = 2 ^ 28 := rfl
  have h1 := hA.lt1
  unfold a1Of at h1
  unfold OpPostIf
  refine .inl ⟨hkeep, .inl ⟨s', hon, hstep, hrun', hes, hpc3, hrdi, by rw [hr], ?_, h1232, ?_⟩⟩
  · rw [hr]
    show s.r.fp < 2 ^ 32
    omega
  · refine ⟨hle', ?_, fun i ↦ ?_⟩
    · show s'.mem.counts ≤ 30 * (s.r.steps + 1)
      have := hpre.cnt.2.1
      omega
    · show s'.r.bytecodeCount i ≤ s.r.steps + 1
      rw [hr]
      exact hpre.cnt.2.2.1 i

end

#guard_axioms opOk_deref

end ProverX64V3Clmul.Execute.WalkMem.E4.Deref
