module

public import ProverAsm.Contract.Prove.TablesKept
public import ProverAsm.Contract.Prove.ImageHere
public import ProverAsm.Contract.Layout.Build
import ProverAsm.Contract.Prove.ReadyNames
import ProverAsm.Heavy

/-!
# What the shared memory's state gives at the entry of `layout::build`

- `ready_facts`: `TABLES`, `IN_TASK`, the dispatcher's block of thread-local storage, and the number of threads below `2 ^ 64`;
- **`pool_admit`**: the pool before its first use, or between two dispatches, off the regions `P` of the call. `P` has no byte of the shared memory and of the image, but it
  may have `TABLES`' buffers.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Layout
open ProverAsm.Statement.Commit.X64 (InRegions RegionsApart ScratchPre PoolReady)
open ProverAsm.Statement.Build.X64 (gPowBlocks GPowTablesAt)

public section

section
variable [Kraken.Labels] {tb cell : BitVec 64} {off S : Nat} {σs σ : RtState} {ms m : MachineData} {H : BitVec 64 → Prop} {rt : Runtime}

/-- What the state says of `TABLES`, `IN_TASK`, the threads and `TOPOLOGY`. -/
theorem ready_facts {d : DataMem} (h : (readyVocab tb cell off σs ms).Sh.At σ d H) : GPowTablesAt σ d ∧ ProverAsm.Runtime.WordAt d (tb + addrOf inTaskDtpoffLabel) 1 0 ∧
    σ.tls 0 = tb ∧ ∀ T, TopologyAt T d → T < 2 ^ 64 := by
  obtain ⟨M, t, hv, -⟩ := vocab_iff.1 h
  refine ⟨hv.ready.tables, hv.ready.inTask, ?_, fun T hT ↦ ?_⟩
  · rcases hv.ready.pool with hc | ⟨T, pool, wp, sc, e1, -, hp, -, -⟩
    · obtain ⟨line, h1, -⟩ := hc.scratch
      exact (h1 0 Nat.one_pos).2.2.2.2.1
    · have hT : 0 < T := by
        obtain ⟨_, _, -, -, -, -, h0⟩ := hp.1.1
        exact h0
      exact (hp.1.2.2.2.1 0 hT).2.2.2.2.1.trans e1
  · rcases hv.ready.topology with h3 | ⟨T', hT', h'⟩
    · obtain ⟨_, _, -, -, h0, -⟩ := hT
      exact absurd (h3.2.symm.trans h0.2) (by decide)
    · exact topologyAt_unique h' hT ▸ hT'

/-- **The pool at the build's entry**, off the regions `P`. -/
theorem pool_admit (h : (readyVocab tb cell off σs ms).Sh.At σ m.dmem H) (hI : ImageHere proveImage S σ tb off m) (hr : RtAt rt σ m.dmem)
    {P : List (BitVec 64 × Nat)}
    (hP : ∀ q, InRegions P q → (¬ H q ∧ ¬ InRegions (imageRegions proveImage tb) q) ∨ InRegions (gPowBlocks m.dmem) q) :
    (∃ line, ColdAt proveImage rt σ tb off line m ∧ RegionsApart [(scratchCell tb off, scratchCellBytes), lineBlock line] P) ∨
      ∃ T pool wp sc, sc.tbs 0 = tb ∧ sc.off = off ∧ T < 2 ^ 64 ∧ PoolReady σ T pool wp cell sc m.dmem ∧
        (2 ≤ T → PoolPlaces σ T pool wp cell sc m.dmem) ∧ ScratchPre T sc P ∧ BlocksOffPool σ pool wp T sc.tbs m.dmem P := by
  obtain ⟨M, t, hv, hH⟩ := vocab_iff.1 h
  have clear : ∀ q, (M q ∧ ¬ InRegions (gPowBlocks m.dmem) q) ∨ InRegions (imageRegions proveImage tb) q → ¬ InRegions P q := fun q hq hp ↦ by
    rcases hP q hp with ⟨h1, h2⟩ | ⟨b, hb, hx⟩ <;> rcases hq with ⟨h3, h4⟩ | hq
    · exact h1 ((hH q).2 (.inl (.inl h3)))
    · exact h2 hq
    · exact h4 ⟨b, hb, hx⟩
    · obtain ⟨r, hr, hq⟩ := hq
      exact (hI.byte hr hq).2.2.2.2 b (gPowBlocks_live hv.ready.tables hb).1 hx
  have cellImg : ∀ q, InRange (scratchCell tb off) scratchCellBytes q → InRegions (imageRegions proveImage tb) q := fun q hq ↦ by
    refine ⟨_, Obj.region (o := .cell (scratchDtpoffLabel, scratchCellBytes))
      (show (scratchDtpoffLabel, scratchCellBytes) ∈ proveImage.locals by decide +kernel), ?_⟩
    show InRange (tb + addrOf scratchDtpoffLabel) scratchCellBytes q
    rw [← show BitVec.ofNat 64 off = addrOf scratchDtpoffLabel from hI.loader.scratch]
    exact hq
  rcases hv.ready.pool with hc | ⟨T, pool, wp, sc, e1, e2, hp, hpl, hin⟩
  · obtain ⟨line, h1, h2⟩ := hc.scratch
    refine .inl ⟨line, {
      run := hr
      once := hc.once
      std := hc.std
      worker := hv.cellEq ▸ hc.worker
      threads := hc.threads
      scratch := h1
      panic := hv.ready.panic
      random := hv.ready.random
      file := hI.file
      loader := hI.loader
      image := hI.image
      hole := hI.hole }, fun q ⟨r, hr, hx⟩ ↦ ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact clear q (.inr (cellImg q hx))
    · exact clear q (.inl (h2 q hx))
  · have hM : ∀ q, PoolMem pool wp T m.dmem q ∨ InRegions (sc.regions T) q ∨ (∃ i < T, ThreadWord sc.tbs i q) ∨ 2 ≤ T ∧ LateOwn σ T sc.tbs q →
        ¬ InRegions P q := fun q hq ↦ clear q (.inl ⟨(hin q hq).1, fun hg ↦ (hin q hq).2 (.inl hg)⟩)
    refine .inr ⟨T, pool, wp, sc, e1, e2, (ready_facts h).2.2.2 T hp.1.1, hp, hpl, fun q hq ↦ hM q (.inr (.inl hq)), fun b hb q hq hL ↦ ?_⟩
    rcases hL with hL | ⟨h2, hL⟩
    · exact hM q (.inl hL) ⟨b, hb, hq⟩
    · rcases lateMem_iff.mp hL with hL | hL
      · exact hM q (.inr (.inr (.inr ⟨h2, hL⟩))) ⟨b, hb, hq⟩
      · obtain ⟨o, ho, -, -, hx⟩ := ImageHere.start (tb := tb) hL
        exact clear q (.inr ⟨_, Obj.region (setupObj_in hI.sub ho), hx⟩) ⟨b, hb, hq⟩

end

end

#guard_axioms ready_facts
#guard_axioms pool_admit

end ProverAsm.Contract.Prove.EntryImage
