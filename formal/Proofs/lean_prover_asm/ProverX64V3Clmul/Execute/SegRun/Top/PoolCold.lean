module

public import ProverX64V3Clmul.Execute.SegRun.Top.PoolStart
import ProverAsm.Heavy

/-!
# The pool after a setup inside `segments::run` (x86-64)

With two threads or more and no pool, the segments' dispatch sets the pool up. `poolRest_of_post`: the setup gives what the ready state does not say
(`PoolRest`). `PoolHome.of_setup`: after it the pool is at home in the call.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier ProverX64V3Clmul.Runtime
open ProverAsm.Statement.Commit.X64 (Scratches PoolReady)
open ProverAsm.Contract.Prove.EntryImage
open ProverX64V3Clmul.Execute.ExecOnce (segRunFrame)
open ProverX64V3Clmul.Pool.FinishCall (live_mapped linePos)
open ProverX64V3Clmul.Trace.Append (not_own_of_live)

public section

/-- An empty line has no byte. -/
theorem scratchEmpty_byte {q : BitVec 64} : ¬ InRange (lineBlock scratchEmpty).1 (lineBlock scratchEmpty).2 q := by
  simp [InRange, lineBlock, scratchEmpty]

section
variable [Kraken.Labels] {I : Image} {rt : Runtime} {S T off : Nat} {σ σ' : RtState} {tb p wp : BitVec 64} {line : BitVec 64 × Nat} {m m' : MachineData}
  {q : BitVec 64}

/-- **A byte of the image or of the dispatcher's line** is none that a setup takes from the runtime. -/
theorem cold_not_fresh (h : ColdAt I rt σ tb off line m)
    (hq : ProverAsm.Statement.Commit.X64.InRegions (imageRegions I tb) q ∨ InRange (lineBlock line).1 (lineBlock line).2 q) :
    ¬ (σ.own q ∨ (m.dmem.get? q).isNone) := by
  rcases hq with ⟨r, hr, hq⟩ | hq
  · exact not_taken (BarFix.mapped (h.image r hr).1 hq) ((h.image r hr).2 q hq).1
  · have hl := (h.scratch 0 Nat.one_pos).2.1 (linePos hq)
    exact not_taken (live_mapped h.run.2.1 hl hq) (not_own_of_live h.run.2.1 hl hq)

/-- **What a setup leaves beside the ready state.** -/
theorem poolRest_of_post (h : ColdAt I rt σ tb off line m) (hl : ImageLink I tb) (hI : setupImage.Sub I)
    (hq : PoolInitPost rt S off σ T m m' σ' p wp) : PoolRest I σ' T p wp tb (setUpScratches σ' off line) m'.dmem := by
  obtain rfl := h.main
  obtain ⟨-, hmain, -, -, -, -, -, -, hfr, hlive, hw, ⟨hst, -⟩, -, -⟩ := hq
  have img : ∀ {q}, ProverAsm.Statement.Commit.X64.InRegions (imageRegions I (σ.tls 0)) q → ¬ (σ.own q ∨ (m.dmem.get? q).isNone) := fun hq ↦
    cold_not_fresh h (.inl hq)
  have stat : ∀ {q}, StartStatic q → ProverAsm.Statement.Commit.X64.InRegions (imageRegions I (σ.tls 0)) q := fun ⟨l, hl', hq⟩ ↦
    ⟨_, Obj.region (setupObj_in hI (start_obj l hl')), hq⟩
  -- the threads' own words were the runtime's
  have late : ∀ {q}, PoolMem p wp T m'.dmem q ∨ LateMem σ' T σ'.tls q → (σ.own q ∨ (m.dmem.get? q).isNone) ∨ StartStatic q := fun {q} hq ↦ by
    rcases hq with hq | hq
    · exact .inl (hfr q (.inl hq)).1
    · rcases lateMem_iff.1 hq with (⟨i, h0, hi, hq | ⟨l, hl', hq⟩⟩ | ⟨i, h0, hi, hq⟩) | hq
      · exact .inl (hfr q (.inr ⟨i, h0, hi, hq⟩)).1
      · exact .inl ((hw i h0 hi).2.2.1 q (.inr ⟨h0, l, hl', hq⟩)).1
      · exact .inl ((hw i h0 hi).2.2.1 q (.inl hq)).1
      · exact .inr hq
  refine ⟨hst, fun q hr ↦ ?_, fun i h0 hi q hq hr ↦ img hr ((hw i h0 hi).2.1 q hq).1⟩
  obtain ⟨r, hr, hin⟩ := hr
  obtain ⟨i, hi, hr⟩ := List.mem_flatMap.1 hr
  have hi := List.mem_range.1 hi
  rcases List.mem_cons.1 hr with rfl | hr
  · have hin : InRange (scratchCell (σ'.tls i) off) scratchCellBytes q := hin
    rcases Nat.eq_zero_or_pos i with rfl | h0
    · rw [hmain, scratchCell_obj h.loader.scratch] at hin
      have hr : ProverAsm.Statement.Commit.X64.InRegions (imageRegions I (σ.tls 0)) q := ⟨_, Obj.region (setupObj_in hI scratch_obj), hin⟩
      have key : ∀ {P : Prop}, (P → PoolMem p wp T m'.dmem q ∨ LateMem σ' T σ'.tls q) → ¬ P := fun hP hp ↦ (late (hP hp)).elim (img hr) fun ⟨l, hl', hs⟩ ↦
        obj_disjoint hl (setupObj_in hI (start_obj l hl')) (setupObj_in hI scratch_obj) nofun hs hin
      exact ⟨key .inl, key .inr⟩
    · obtain ⟨-, h2, -, h4⟩ := hw i h0 hi
      obtain ⟨k1, -, -, k4, -⟩ := h2 q hin
      refine ⟨k4, fun hq ↦ ?_⟩
      rcases lateMem_iff.1 hq with (⟨j, j0, hj, hq | ⟨l, hl', hq⟩⟩ | ⟨j, j0, hj, hq⟩) | hq
      · exact h4 q (.inl hin) _ (hlive.2.2.2 j j0 hj).1 hq
      · exact ((hw j j0 hj).2.2.1 q (.inr ⟨j0, l, hl', hq⟩)).2.2.2.2.2 i h0 hi hin
      · exact ((hw j j0 hj).2.2.1 q (.inl hq)).2.2.2.2.2 i h0 hi hin
      · exact img (stat hq) k1
  · rw [List.mem_singleton.1 hr] at hin
    have hin : InRange (lineBlock (if i = 0 then line else scratchEmpty)).1 (lineBlock (if i = 0 then line else scratchEmpty)).2 q := hin
    rcases Nat.eq_zero_or_pos i with rfl | h0
    · have hin : InRange (lineBlock line).1 (lineBlock line).2 q := hin
      have key : ∀ {P : Prop}, (P → PoolMem p wp T m'.dmem q ∨ LateMem σ' T σ'.tls q) → ¬ P := fun hP hp ↦
        (late (hP hp)).elim (cold_not_fresh h (.inr hin)) fun hs ↦ by
          obtain ⟨r, hr, hq⟩ := stat hs
          exact ((h.image r hr).2 q hq).2 _ ((h.scratch 0 Nat.one_pos).2.1 (linePos hin)) hin
      exact ⟨key .inl, key .inr⟩
    · rw [ite_eq_right (by omega)] at hin
      exact absurd hin scratchEmpty_byte

/-- **Where a byte of a pool that a setup makes comes from**: memory of the runtime's or unmapped before the setup, an object of the image or of the
dispatcher's thread, or the dispatcher's line. -/
@[expose] def ColdSrc (σ : RtState) (d : DataMem) (tb : BitVec 64) (line : BitVec 64 × Nat) (q : BitVec 64) : Prop :=
  (σ.own q ∨ (d.get? q).isNone) ∨ (∃ o ∈ setupObjs, InRange (o.at tb).1 (o.at tb).2 q) ∨ InRange (lineBlock line).1 (lineBlock line).2 q

/-- **The pool's memory and the threads' own words after a setup** were the runtime's or unmapped before it. -/
theorem fresh_of_post (hq : PoolInitPost rt S off σ T m m' σ' p wp) (hb : PoolMem p wp T m'.dmem q ∨ LateOwn σ' T σ'.tls q) :
    σ.own q ∨ (m.dmem.get? q).isNone := by
  obtain ⟨-, -, -, -, -, -, -, -, hfr, -, hw, -⟩ := hq
  rcases hb with hq | (⟨i, h0, hi, hq | ⟨l, hl', hq⟩⟩ | ⟨i, h0, hi, hq⟩)
  · exact (hfr q (.inl hq)).1
  · exact (hfr q (.inr ⟨i, h0, hi, hq⟩)).1
  · exact ((hw i h0 hi).2.2.1 q (.inr ⟨h0, l, hl', hq⟩)).1
  · exact ((hw i h0 hi).2.2.1 q (.inl hq)).1

/-- **The pool's bytes and the scratches after a setup.** -/
theorem coldSrc_of_post (h : ColdAt I rt σ tb off line m) (hq : PoolInitPost rt S off σ T m m' σ' p wp)
    (hb : PoolBytes σ' T p wp (tb + addrOf workerIdDtpoffLabel) σ'.tls m'.dmem q ∨
      ProverAsm.Statement.Commit.X64.InRegions ((setUpScratches σ' off line).regions T) q) : ColdSrc σ m.dmem tb line q := by
  obtain rfl := h.main
  obtain ⟨-, hmain, -, -, -, -, -, -, hfr, hlive, hw, -, -, -⟩ := hq
  have obj : ∀ {q}, (∃ o ∈ setupObjs, o ≠ .cell (scratchDtpoffLabel, scratchCellBytes) ∧ o ≠ .cell (inTaskDtpoffLabel, 1) ∧
      InRange (o.at (σ.tls 0)).1 (o.at (σ.tls 0)).2 q) → ColdSrc σ m.dmem (σ.tls 0) line q := fun ⟨o, h1, _, _, h2⟩ ↦ .inr (.inl ⟨o, h1, h2⟩)
  have late : 2 ≤ T → LateMem σ' T σ'.tls q → ColdSrc σ m.dmem (σ.tls 0) line q := fun _ hq ↦ by
    rcases lateMem_iff.1 hq with (⟨i, h0, hi, hq | ⟨l, hl', hq⟩⟩ | ⟨i, h0, hi, hq⟩) | hq
    · exact .inl (hfr q (.inr ⟨i, h0, hi, hq⟩)).1
    · exact .inl ((hw i h0 hi).2.2.1 q (.inr ⟨h0, l, hl', hq⟩)).1
    · exact .inl ((hw i h0 hi).2.2.1 q (.inl hq)).1
    · exact obj (ImageHere.start hq)
  rcases hb with ((hq | hq | hq | hq | hq) | ⟨i, hi, ⟨hT, h0, ho, hq⟩ | hq⟩ | ⟨hT, hq⟩) | ⟨r, hr, hin⟩
  · exact .inl (hfr q (.inl hq)).1
  · exact obj (ImageHere.static (.inl hq))
  · exact obj (ImageHere.static (.inr (.inl hq)))
  · exact obj (ImageHere.worker hq)
  · exact obj (ImageHere.static (.inr (.inr hq)))
  · exact .inl (hfr q (.inr ⟨i, h0, hi, (hlive.2.2.2 i h0 hi).2.2 ho ▸ hq⟩)).1
  · rcases Nat.eq_zero_or_pos i with rfl | h0
    · rw [hmain] at hq
      exact obj (ImageHere.worker hq)
    · exact .inl ((hw i h0 hi).2.2.1 q (.inl hq)).1
  · exact late hT (.inl hq)
  · obtain ⟨i, hi, hr⟩ := List.mem_flatMap.1 hr
    have hi := List.mem_range.1 hi
    rcases List.mem_cons.1 hr with rfl | hr
    · have hin : InRange (scratchCell (σ'.tls i) off) scratchCellBytes q := hin
      rcases Nat.eq_zero_or_pos i with rfl | h0
      · rw [hmain, scratchCell_obj h.loader.scratch] at hin
        exact .inr (.inl ⟨_, scratch_obj, hin⟩)
      · exact .inl ((hw i h0 hi).2.1 q hin).1
    · rw [List.mem_singleton.1 hr] at hin
      have hin : InRange (lineBlock (if i = 0 then line else scratchEmpty)).1 (lineBlock (if i = 0 then line else scratchEmpty)).2 q := hin
      rcases Nat.eq_zero_or_pos i with rfl | h0
      · exact .inr (.inr hin)
      · rw [ite_eq_right (by omega)] at hin
        exact absurd hin scratchEmpty_byte

end

variable [Host] {I : Image} {c : Ctx} {σ σ' : RtState} {tb p wp : BitVec 64} {off Si : Nat} {line : BitVec 64 × Nat} {m m' : MachineData}

/-- **The places of a pool that a setup makes.** -/
@[expose] def coldPlace (σ' : RtState) (tb p wp : BitVec 64) (off Sd : Nat) : PoolPlace := ⟨p, wp, tb + addrOf workerIdDtpoffLabel, σ'.tls, off, Sd⟩

/-- **The scratches' lines after a setup.** -/
@[expose] def coldLines (line : BitVec 64 × Nat) (i : Nat) : BitVec 64 × Nat := if i = 0 then line else scratchEmpty

/-- **After the pool's setup in the call, the pool is at home.** `m`, `m'`: the setup's entry and return. `stk`: the call's own stack at the setup's
entry: data memory, not the runtime's, off the image and off the dispatcher's line. -/
theorem PoolHome.of_setup (Sd : Nat) (h : ColdAt I c.rt σ tb off line m) (hl : ImageLink I tb) (hI : setupImage.Sub I) (hT : 2 ≤ c.threads)
    (hlt : c.threads < 2 ^ 64) (hs : SetupStack I Si σ tb line m) (ht : TopologyAt c.threads m.dmem)
    (stk : ∀ q, scratchRet c.m0 (c.S + segRunFrame) q → (m.dmem.get? q).isSome ∧ ¬ σ.own q ∧
      ¬ ProverAsm.Statement.Commit.X64.InRegions (imageRegions I tb) q ∧ ¬ InRange (lineBlock line).1 (lineBlock line).2 q)
    (hq : PoolInitPost c.rt Si off σ c.threads m m' σ' p wp) : PoolHome c (coldPlace σ' tb p wp off Sd) σ' (coldLines line) m'.dmem := by
  have su : SetUp I c.rt Si σ σ' tb off line c.threads p wp m m' := .of_post h hl hs hI hT ht hq
  have rest := poolRest_of_post h hl hI hq
  obtain rfl := h.main
  have hmain : σ'.tls 0 = σ.tls 0 := hq.2.1
  have hfr := hq.2.2.2.2.2.2.2.2.1
  have hw := hq.2.2.2.2.2.2.2.2.2.2.1
  have K : ImageHere I (c.S + segRunFrame) σ' (σ'.tls 0) off (c.virt m'.dmem) := by
    rw [hmain]
    exact ⟨hI, hl, su.file, ⟨su.loader.got, su.loader.weak, su.loader.tls, su.loader.scratch, su.loader.cxa⟩, su.image, su.hole, fun q hq ↦ (stk q hq).2.2.1⟩
  have off_stk : ∀ {q}, σ.own q ∨ (m.dmem.get? q).isNone → ¬ scratchRet c.m0 (c.S + segRunFrame) q := fun hq hs ↦
    not_taken (stk _ hs).1 (stk _ hs).2.1 hq
  refine PoolHome.of_image (I := I) (P := coldPlace σ' (σ.tls 0) p wp off Sd) K su.ready hlt (fun _ q hq ↦ ?_) (fun q hr hs ↦ ?_) fun _ ↦ ?_
  · rcases hq with hq | (⟨i, h0, hi, hq | ⟨l, hl', hq⟩⟩ | ⟨i, h0, hi, hq⟩)
    · obtain ⟨k1, k2, -⟩ := hfr q (.inl hq)
      refine ⟨(su.ready.1.2.1 hT).pool.2.2.2.2.2.2.2.2.2.2.2.1 q hq, k2, fun l hl' j hj hx ↦ (su.ready.1.2.1 hT).got l hl' j hj ?_, off_stk k1⟩
      rw [BarFix.one hx]
      exact hq
    · obtain ⟨k1, k2, -⟩ := hfr q (.inr ⟨i, h0, hi, hq⟩)
      have hlv := ((su.ready.1.2.2.2.2.2.2.1 hT).2.2.2 i h0 hi).1
      exact ⟨live_mapped su.run.2.1 hlv hq, k2, (su.run.2.2.2.1 _ hlv).at_byte hq, off_stk k1⟩
    · obtain ⟨k1, k2, k3, -⟩ := (hw i h0 hi).2.2.1 q (.inr ⟨h0, l, hl', hq⟩)
      exact ⟨k2, k3, (su.ready.2.1 i hi).2 q (.inr ⟨h0, l, hl', hq⟩), off_stk k1⟩
    · obtain ⟨k1, k2, k3, -⟩ := (hw i h0 hi).2.2.1 q (.inl hq)
      exact ⟨k2, k3, (su.ready.2.1 i hi).2 q (.inl hq), off_stk k1⟩
  · obtain ⟨r, hr, hin⟩ := hr
    obtain ⟨i, hi, hr⟩ := List.mem_flatMap.1 hr
    have hi := List.mem_range.1 hi
    rcases List.mem_cons.1 hr with rfl | hr
    · have hin : InRange (scratchCell (σ'.tls i) off) scratchCellBytes q := hin
      rcases Nat.eq_zero_or_pos i with rfl | h0
      · rw [hmain, scratchCell_obj h.loader.scratch] at hin
        exact (stk q hs).2.2.1 ⟨_, Obj.region (setupObj_in hI scratch_obj), hin⟩
      · exact off_stk ((hw i h0 hi).2.1 q hin).1 hs
    · rw [List.mem_singleton.1 hr] at hin
      have hin : InRange (lineBlock (if i = 0 then line else scratchEmpty)).1 (lineBlock (if i = 0 then line else scratchEmpty)).2 q := hin
      rcases Nat.eq_zero_or_pos i with rfl | h0
      · exact (stk q hs).2.2.2 hin
      · rw [ite_eq_right (by omega)] at hin
        exact absurd hin scratchEmpty_byte
  · show PoolRest I σ' c.threads p wp (σ'.tls 0) _ _
    rw [hmain]
    exact rest

end

end ProverX64V3Clmul.Execute.SegRun.Top

#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.PoolHome.of_setup
