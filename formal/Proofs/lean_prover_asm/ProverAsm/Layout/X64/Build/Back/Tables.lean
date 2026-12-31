module

public import ProverAsm.Layout.X64.Build.Back.EndRet
public import ProverAsm.Contract.Prove.BuildReady
import ProverX64V3Clmul.Runtime.HoleDispatch
import ProverAsm.Heavy

/-!
# The build leaves `TABLES` and the pool's placement alone (x86-64)

`BuildPre` has `g_pow`'s `TABLES` built, so no part of the build writes it.

- `tables_quiet`: where the bytes of `TABLES` and of its two buffers are at the build's start: off all that the build
may write.
- `tables_kept`, `gPowBlocks_kept`, `tablesBuilt_kept`: at 2656 they are as at the start, from the frame clause of the
build's result.
- `PoolPlaced.dispatch`: a call that dispatches keeps the pool's placement, where it leaves `TABLES`' buffers in place
and frees none of the bytes that the pool uses. `placed_of_build`: so does the build.
-/

namespace ProverAsm.Layout.X64.Build.Back

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
    ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverAsm.Contract.Prove.EntryImage (PoolPlaced Shared gPowBlocks_same)
open ProverAsm.Layout.X64.Build.T

set_option Elab.async false

public section

section
variable [Kraken.Labels] {rt₀ rt : Runtime} {σ σ' : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches}

/-- **A call that dispatches keeps the pool's placement**: `hu` says that what the pool and its threads use and
`TABLES`' buffers are data memory, off the
runtime and none of the blocks `freed`; `hb` that the buffers are the same. -/
theorem _root_.ProverAsm.Contract.Prove.EntryImage.PoolPlaced.dispatch {freed : List (BitVec 64 × Nat)}
    {lines : Nat → BitVec 64 × Nat} {m m' : MachineData} (h : PoolPlaced σ T pool wp cell sc m.dmem)
    (hD : DispatchRt rt σ σ' pool wp cell T sc freed lines m m')
    (hu : ∀ q, Shared σ T pool wp cell sc m.dmem q ∨ InRegions (gPowBlocks m.dmem) q →
      (m.dmem.get? q).isSome ∧ ¬ σ.own q ∧ ¬ InRegions freed q)
    (hb : gPowBlocks m'.dmem = gPowBlocks m.dmem) :
    PoolPlaced σ' T pool wp cell { sc with lines := lines } m'.dmem := by
  obtain ⟨-, -, hR, hpm, hln, -, -, hth⟩ := hD
  have use : ∀ {q}, Shared σ' T pool wp cell { sc with lines := lines } m'.dmem q → Shared σ T pool wp cell sc m.dmem
      q :=
    fun {q} hq ↦ by
    rcases hq with (hq | hq) | ⟨i, hi, ⟨h2, h0, ho, hq⟩ | hq⟩ | ⟨h2, hq⟩
    · rcases hpm q hq with hx | ⟨i, h0, hi, hx⟩
      · exact .inl (.inl hx)
      · exact .inr (.inr ⟨hq.1, .inl ⟨i, h0, hi, .inl hx⟩⟩)
    · exact .inl (.inr hq)
    · rw [((hR.1.2.2.2.2.2.2.1 h2).2.2.2 i h0 hi).2.2.1 ho, hth.2] at hq
      exact .inr (.inr ⟨h2, .inl ⟨i, h0, hi, .inl hq⟩⟩)
    · exact .inr (.inl ⟨i, hi, .inr hq⟩)
    · refine .inr (.inr ⟨h2, ?_⟩)
      unfold StartMem at hq ⊢
      rwa [hth.2] at hq
  have reg : ∀ {q}, Shared σ T pool wp cell sc m.dmem q ∨ InRegions (gPowBlocks m.dmem) q → ¬ InRegions (sc.regions T) q
      →
      ¬ InRegions (({ sc with lines := lines } : Scratches).regions T) q := fun {q} hq hn ⟨r, hr, hx⟩ ↦ by
    obtain ⟨i, hi, hr⟩ := List.mem_flatMap.1 hr
    rcases List.mem_cons.1 hr with rfl | hr
    · exact hn ⟨_, List.mem_flatMap.2 ⟨i, hi, List.mem_cons_self⟩, hx⟩
    · obtain rfl := List.mem_singleton.1 hr
      obtain ⟨h1, h2, h3⟩ := hu q hq
      rcases hln i (List.mem_range.1 hi) q hx with (hy | hy | ⟨j, hj, hy⟩) | hy
      · exact h2 hy
      · exact ProverAsm.Runtime.not_none_of_some h1 hy
      · exact hn ⟨_, List.mem_flatMap.2 ⟨j, List.mem_range.2 hj, List.mem_cons_of_mem _ List.mem_cons_self⟩, hy⟩
      · exact h3 hy
  refine ⟨fun q hq ↦ reg (.inl (use hq)) (h.scratch q (use hq)), fun h2 ↦ ?_, h.tables, fun q hq ↦ ?_⟩
  · have := h.starts h2
    unfold StartApart StartMem at this ⊢
    rwa [hth.2]
  · rw [hb] at hq
    obtain ⟨h1, h2⟩ := h.buffers q hq
    exact ⟨fun hx ↦ h1 (use hx), reg (.inr hq) h2⟩

end

section
variable [Host] {rt₀ rt : Runtime} {S : Nat} {σ0 σ : RtState} {T : Nat} {pool wp cell tb : BitVec 64} {sc : Scratches}
    {a : BuildArgs} {m0 m : MachineData}
  {lines : Nat → BitVec 64 × Nat} {q : BitVec 64}

/-- **`TABLES` and its buffers at the build's start**: data memory, off the runtime, the stack, the pool, the scratches,
the frame, `IN_TASK` and the blocks that the build frees. -/
theorem tables_quiet (h : BuildPreAt .none rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0)
    (hq : InRegions ((addrOf gPowTablesLabel, 56) :: gPowBlocks m0.dmem) q) :
    (m0.dmem.get? q).isSome ∧ ¬ σ0.own q ∧ ¬ scratchRet m0 S q ∧ ¬ PoolLate σ0 pool wp T sc.tbs m0.dmem q ∧
    ¬ InRegions (sc.regions T) q ∧
      ¬ InRange (rspOf m0) 2888 q ∧ ¬ InRange (tb + addrOf inTaskDtpoffLabel) 1 q ∧ ¬ InRegions a.taken q := by
  obtain ⟨b, hb, hx⟩ := hq
  rcases List.mem_cons.1 hb with rfl | hb
  · have hT := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hTr := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    obtain ⟨hm, hn⟩ := tab_firm h hx
    exact ⟨hm, fun ho ↦ hn (.inl (.inl ho)), Fragment.not_scratchRet_of_offStack h.rtPre.1 hT hx,
      fun hy ↦ (pool_firm h (late_bytes hy) hm).2 hx, fun hy ↦ h.scratchTables hy hx,
      fun hy ↦ hTr _ ⟨_, List.mem_singleton_self _, hx⟩ ⟨_, List.mem_cons_self, hy⟩,
      fun hy ↦ hTr _ ⟨_, List.mem_singleton_self _, hx⟩ ⟨_, List.mem_cons_of_mem _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _))))), hy⟩,
      fun hy ↦ hn (.inr hy)⟩
  · have hO := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 b hb
    have hB := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hla := h.rtPre.2.2.1
    have hl := (gp_block h hb).1
    refine ⟨BarFix.mapped (hla.2.2 b hl).1 hx, fun ho ↦ ?_, Fragment.not_scratchRet_of_offStack h.rtPre.1 hO hx,
        h.gbPool b hb q hx,
      fun hy ↦ h.scratchGPow hy ⟨b, hb, hx⟩, fun hy ↦ hB _ ⟨b, hb, hx⟩ ⟨_, List.mem_cons_self, hy⟩,
      fun hy ↦ hB _ ⟨b, hb, hx⟩ ⟨_, List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _)))))), hy⟩,
      fun ⟨r, hr, hy⟩ ↦ hB _ ⟨b, hb, hx⟩ ⟨r, List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_right _ hr)))), hy⟩⟩
    obtain ⟨i, hi, rfl⟩ := inRange_eq hx
    exact hla.1 b hl i hi ho

/-- What the build may write, as its result's frame clause says it. -/
abbrev BuildMem (S : Nat) (σ0 : RtState) (pool wp : BitVec 64) (T : Nat) (sc : Scratches) (a : BuildArgs)
    (tb : BitVec 64) (m0 : MachineData)
    (p : BitVec 64) : Prop :=
  DispatchMem S σ0 pool wp T sc m0 p ∨ InRange (tb + addrOf inTaskDtpoffLabel) 1 p ∨ InRegions (proveBuildLoc.frame m0)
      p ∨ InRegions a.taken p

/-- **The build writes no byte of `TABLES` and of its buffers.** -/
theorem tables_kept (h : BuildPreAt .none rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0)
    (hs : SameOutside m0.dmem m.dmem (BuildMem S σ0 pool wp T sc a tb m0))
    (hq : InRegions ((addrOf gPowTablesLabel, 56) :: gPowBlocks m0.dmem) q) : m.dmem.get? q = m0.dmem.get? q := by
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8⟩ := tables_quiet h hq
  refine hs q ?_
  rintro ((h1 | h1 | h1 | (h1 | h1) | ⟨i, hi, h1 | h1⟩ | h1 | h1) | h1 | ⟨r, hr, h1⟩ | h1)
  · refine q3 ?_
    unfold scratch at h1
    unfold scratchRet
    exact Nat.lt_of_lt_of_le h1 (Nat.le_add_right _ _)
  · exact q2 h1
  · exact unm_none h1 q1
  · exact q4 (.inl h1)
  · exact q4 (.inr h1)
  · exact q5 ⟨_, List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_cons_self⟩, h1⟩
  · exact q5 ⟨_, List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_cons_of_mem _ List.mem_cons_self⟩, h1⟩
  · exact q2 h1
  · exact unm_none h1 q1
  · exact q7 h1
  · obtain ⟨i, hi, rfl⟩ := inRange_eq h1
    simp only [proveBuildLoc, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · refine q6 ?_
      rw [frameAt, add_ofNat_add]
      exact inR _ (by simp only at hi; omega)
    · refine q6 ?_
      rw [frameAt, add_ofNat_add]
      exact inR _ (by simp only at hi; omega)
  · exact q8 h1

/-- **`TABLES`' buffers after the build** are those of its start. -/
theorem gPowBlocks_kept (h : BuildPreAt .none rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0)
    (hs : SameOutside m0.dmem m.dmem (BuildMem S σ0 pool wp T sc a tb m0)) : gPowBlocks m.dmem = gPowBlocks m0.dmem :=
  gPowBlocks_same fun _ hi ↦ tables_kept h hs ⟨_, List.mem_cons_self, inR _ hi⟩

/-- **`TABLES` is built after the build.** -/
theorem tablesBuilt_kept (h : BuildPreAt .none rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0)
    (hs : SameOutside m0.dmem m.dmem (BuildMem S σ0 pool wp T sc a tb m0)) : TablesBuilt m.dmem := by
  have h0 := h.tablesBuilt
  unfold TablesBuilt at h0 ⊢
  rw [← h0]
  refine wordOf_congr fun i hi ↦ tables_kept h hs ⟨_, List.mem_cons_self, ?_⟩
  rw [show (48#64 : BitVec 64) = BitVec.ofNat 64 48 from rfl, add_ofNat_add]
  exact inR _ (by omega)

/-- What the pool and its threads use and `TABLES`' buffers are quiet at the build's start. -/
theorem use_quiet (h : BuildPreAt .none rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0)
    (hq : Shared σ0 T pool wp cell sc m0.dmem q ∨ InRegions (gPowBlocks m0.dmem) q) :
    (m0.dmem.get? q).isSome ∧ ¬ σ0.own q ∧ ¬ InRegions a.taken q := by
  rcases hq with hq | hq
  · have hR := h.2.2.2.2.1
    have hm : (m0.dmem.get? q).isSome := hq.elim (fun hq ↦ ProverAsm.Runtime.PoolReady.reads_mapped hR (.inl hq))
      fun hq ↦ ProverX64V3Clmul.Runtime.workerMem_mapped hR h.rtPre.2.2.1.2.2 h.frame.sharedApart.2.2.2.2.2 hq
    have hn := (pool_firm h hq hm).1
    exact ⟨hm, fun ho ↦ hn (.inl (.inl ho)), fun ht ↦ hn (.inr ht)⟩
  · obtain ⟨q1, q2, -, -, -, -, -, q8⟩ := tables_quiet h (q := q) (let ⟨b, hb, hx⟩ := hq; ⟨b, List.mem_cons_of_mem _ hb,
      hx⟩)
    exact ⟨q1, q2, q8⟩

/-- **The pool's placement after the build**, for its end's runtime and lines. -/
theorem placed_of_build (h : BuildPreAt .none rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0)
    (hP : PoolPlaced σ0 T pool wp
    cell sc m0.dmem)
    (hD : DispatchRt rt σ0 σ pool wp cell T sc a.taken lines m0 m) (hs : SameOutside m0.dmem m.dmem
    (BuildMem S σ0 pool wp T sc a tb m0)) :
    PoolPlaced σ T pool wp cell { sc with lines := lines } m.dmem :=
  hP.dispatch hD (fun _ hq ↦ use_quiet h hq) (gPowBlocks_kept h hs)

end

end

#guard_axioms ProverAsm.Contract.Prove.EntryImage.PoolPlaced.dispatch
#guard_axioms tables_kept
#guard_axioms gPowBlocks_kept
#guard_axioms tablesBuilt_kept
#guard_axioms placed_of_build

end ProverAsm.Layout.X64.Build.Back
