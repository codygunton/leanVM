module

public import ProverX64V3Clmul.Runtime.RealRun.Rows.CPool
public import ProverAsm.Runtime.X64.PoolInitReady

/-!
# The five parts of `ColdPool` from the checks of C12.08

Apart from `Rows/CPool.lean`, so that the real-run program does not import the setup's proofs. For `σ = Stop.σT` with the dispatcher's thread-locals taken out,
`T = Stop.threadCount`, `tb = Stop.tbOf`, `cell = tb + dtpoff(WORKER_ID)`, `off = scratchOff`, `line = poolLine`.
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.X64
open ProverAsm.Statement.Commit.X64 (InRegions)

public section

section
variable [Kraken.Labels] {R : Rec} {s : Stop}

/-- **`ColdPool.scratch`** from its check. -/
theorem tlsScratchT_of {tl : List (BitVec 64 × Nat)} (h : tlsScratchTB R s tl = true) :
    TlsScratch (s.σT R tl) 1 (fun _ ↦ s.tbOf) scratchOff (fun _ ↦ poolLine s) s.data.dmem := by
  simp only [tlsScratchTB, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.contains_iff_mem] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  intro i hi
  obtain rfl : i = 0 := by omega
  refine ⟨scratchAt_of h1, fun h0 ↦ h2.resolve_left (Nat.pos_iff_ne_zero.mp h0), fun j hj hij ↦ (hij (by omega)).elim, fun p hp ↦ ⟨offOwnT_of h3 hp, fun hq ↦ ?_⟩, h5, fun p hp ↦ ?_, fun p hp b hb hq ↦ ?_⟩
  · exact regionsApart_of h4 p ⟨_, List.mem_singleton_self _, hp⟩ ⟨_, List.mem_singleton_self _, hq⟩
  · rcases hp with hp | ⟨h0, _⟩
    · exact ⟨isSome_of_mapped (mappedAt_of h6.1) hp, offOwnT_of h6.2 hp, fun j hj hq ↦
        regionsApart_of h7 p ⟨_, List.mem_singleton_self _, hp⟩ ⟨_, List.mem_singleton_self _, hq⟩⟩
    · exact absurd h0 (lt_irrefl 0)
  · refine regionsApart_of h8 p ?_ ⟨b, hb, hq⟩
    rcases hp with hp | hp
    · exact ⟨_, List.mem_cons_self .., hp⟩
    · rcases hp with hp | ⟨h0, _⟩
      · exact ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), hp⟩
      · exact absurd h0 (lt_irrefl 0)

/-- **`ColdPool.cells`** from its check. -/
theorem cellsGotT_of (h : cellsGotTB s = true) : CellsGot 1 (fun _ ↦ s.tbOf) scratchOff := by
  intro i hi
  have h := regionsApart_of h
  refine ⟨fun l hl j hj hin ↦ ?_, fun p hp ↦ ?_⟩
  · exact h _ ⟨_, List.mem_cons_self .., hin⟩ ⟨(gotAddr l, 8), List.mem_map.mpr ⟨l, hl, rfl⟩, inRange_add (by omega) hj⟩
  · refine gotApart_byte h ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), ?_⟩
    rcases hp with hp | ⟨h0, _⟩
    · exact hp
    · omega

theorem inRead_disp {q : BitVec 64} (hd : DispatchStatics (s.tbOf + addrOf workerIdDtpoffLabel) q) : InRegions (poolReadRanges s) q := by
  rcases hd with h | h | h
  · exact ⟨(addrOf topologyLabel, topoBytes), by simp [poolReadRanges], h⟩
  · exact ⟨(addrOf poolLabel, poolStaticBytes), by simp [poolReadRanges], h⟩
  · exact ⟨poolWid s, by simp [poolReadRanges], h⟩

theorem inRead_panic {q : BitVec 64} (h : InRange (addrOf globalPanicCountLabel) 8 q) : InRegions (poolReadRanges s) q :=
  ⟨panicRange, by simp [poolReadRanges], h⟩

theorem inRead_task {q : BitVec 64} (h : q = s.tbOf + addrOf inTaskDtpoffLabel) : InRegions (poolReadRanges s) q :=
  ⟨(s.tbOf + addrOf inTaskDtpoffLabel, 1), by simp [poolReadRanges], by subst h; simp [InRange]⟩

theorem inRead_ro {q : BitVec 64} (h : ThreadRo q) : InRegions (poolReadRanges s) q := by
  obtain ⟨r, hr, hq⟩ := threadRo_inRegions h
  exact ⟨r, List.mem_append_right _ hr, hq⟩

/-- **`ColdPool.prog`** from its check. -/
theorem poolProg_of {tl : List (BitVec 64 × Nat)} (h : poolProgB R s tl = true) :
    ∀ q, PoolProg s.tbOf (s.tbOf + addrOf workerIdDtpoffLabel) q → (s.data.dmem.get? q).isSome ∧ ¬ (s.σT R tl).own q := by
  intro q hq
  have hin : InRegions (poolProgRanges s) q := by
    rcases hq with hd | hp | hi | hr | ⟨l, hl, hq⟩
    · obtain ⟨r, hr, hq⟩ := inRead_disp hd
      exact ⟨r, List.mem_append_left _ hr, hq⟩
    · obtain ⟨r, hr, hq⟩ := inRead_panic (s := s) hp
      exact ⟨r, List.mem_append_left _ hr, hq⟩
    · obtain ⟨r, hr, hq⟩ := inRead_task hi
      exact ⟨r, List.mem_append_left _ hr, hq⟩
    · obtain ⟨r, hr, hq⟩ := inRead_ro (s := s) hr
      exact ⟨r, List.mem_append_left _ hr, hq⟩
    · exact ⟨_, List.mem_append_right _ (List.mem_map.mpr ⟨l, hl, rfl⟩), hq⟩
  obtain ⟨r, hr, hq⟩ := hin
  have := List.all_eq_true.mp h r hr
  simp only [Bool.and_eq_true] at this
  exact ⟨isSome_of_mapped (mappedAt_of this.1) hq, offOwnT_of this.2 hq⟩

/-- **`ColdPool.starts`** from its check. -/
theorem poolStarts_of (h : poolStartsB s = true) :
    ∀ l ∈ startStatics, ∀ q, InRange (addrOf l.1) l.2 q → ¬ DispatchStatics (s.tbOf + addrOf workerIdDtpoffLabel) q ∧
      ¬ InRange (addrOf globalPanicCountLabel) 8 q ∧ q ≠ s.tbOf + addrOf inTaskDtpoffLabel ∧ ¬ ThreadRo q := by
  intro l hl q hq
  have h := regionsApart_of (List.all_eq_true.mp h l hl) q ⟨_, List.mem_singleton_self _, hq⟩
  exact ⟨fun hd ↦ h (inRead_disp hd), fun hp ↦ h (inRead_panic hp), fun hi ↦ h (inRead_task hi), fun hr ↦ h (inRead_ro hr)⟩

omit [Kraken.Labels] in
theorem scratch_scratchRet {m : MachineData} {S : Nat} {p : BitVec 64} (h : ProverAsm.Runtime.scratch m S p) : scratchRet m S p := by
  unfold ProverAsm.Runtime.scratch at h
  unfold scratchRet
  unfold InRange at h ⊢
  omega

/-- **`ColdPool.keeps`** from its check. -/
theorem poolKeeps_of {S : Nat} (h : poolKeepsB s S = true) :
    ∀ q, InRange (addrOf topologyLabel) topoBytes q ∨ InRange (s.tbOf + addrOf workerIdDtpoffLabel) 8 q ∨
      InScratch (scratchCell s.tbOf scratchOff) (poolLine s) q →
      ¬ ProverAsm.Runtime.scratch s.data S q ∧ ¬ PoolInitWrites s.threadCount s.tbOf q := by
  rw [poolKeepsB, Bool.and_eq_true] at h
  intro q hq
  have hk : InRegions (poolKeptRanges s) q := by
    rcases hq with h | h | h
    · exact ⟨(addrOf topologyLabel, topoBytes), List.mem_cons_self .., h⟩
    · exact ⟨poolWid s, List.mem_cons_of_mem _ (List.mem_cons_self ..), h⟩
    · unfold InScratch at h
      rcases h with h | h
      · exact ⟨poolCell s, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), h⟩
      · exact ⟨lineBlock (poolLine s), List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))), h⟩
  refine ⟨fun hs ↦ offStack_of h.1 q hk (scratch_scratchRet hs), ?_⟩
  rintro (hw | ⟨h2, ⟨r, hr, hq'⟩⟩)
  · exact regionsApart_of h.2 q hk ⟨_, List.mem_cons_self .., hw⟩
  · exact regionsApart_of h.2 q hk ⟨r, by rw [poolWrittenRanges, ite_eq_left h2]; exact List.mem_cons_of_mem _ hr, hq'⟩

end

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
