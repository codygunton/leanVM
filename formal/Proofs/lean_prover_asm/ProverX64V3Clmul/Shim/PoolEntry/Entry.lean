module

public import ProverX64V3Clmul.Shim.PoolEntry.EntryStatement
public import ProverX64V3Clmul.Runtime.HoleLib
import ProverAsm.Layout.FillJob.Inv
import ProverAsm.Heavy

/-!
# The build's entry state, the pool's first setup, and the claims' library

- `p05_buildEntry`: the runtime's part of the state at 118, for a process with no pool (`PoolCold`) and with one
(`PoolWarm`).
- `p05_buildColdSetup`: `pool_setup`, with a stop that the setup's own run reaches.
- `p05_claimLib`: the contracts that an inline claim uses, also for the runtime that owns the hole.
-/

namespace ProverX64V3Clmul.Shim.PoolEntry

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove.EntryImage Wave0.Runtime
open ProverAsm.Statement.Build.X64 (gPowBlocks gPowTablesLabel)

set_option Elab.async false

public section

section
variable [Host] {rt : Runtime} {S Si : Nat} {tb cell : BitVec 64} {off : Nat}

theorem p05_claimLib : P05ClaimLib rt tb cell off := by
  intro hk h
  have L := ProverX64V3Clmul.Runtime.loneLib_of_contracts (.of_kept hk h.2.2.2.2.2.1) h
  exact ⟨L, fun _ ↦ ProverX64V3Clmul.Runtime.loneLib_hole L⟩

theorem p05_buildColdSetup : P05BuildColdSetup rt Si tb off := by
  intro _ hspec hl σ line T m h2 hT hc hs ht
  refine (ProverX64V3Clmul.DispKit.eventually_runTo
    (pool_setup hspec hl setup_sub_prove σ h2 hT m ⟨hc, hs, ht⟩)).mono fun st ⟨h, hr⟩ ↦ ?_
  exact h.imp_right fun h ↦ ⟨⟨h, poolInitLabel, List.mem_cons_of_mem _ List.mem_cons_self, m, hr⟩, hr⟩

omit [Host] in
/-- A state has one count of threads. -/
theorem topologyAt_unique [Kraken.Labels] {T T' : Nat} {d : DataMem} (h : TopologyAt T d) (h' : TopologyAt T' d) :
    T = T' := by
  obtain ⟨a, b, h1, h2, -, h3, -⟩ := h
  obtain ⟨a', b', h1', h2', -, h3', -⟩ := h'
  rw [h3, h3', h1.2.symm.trans h1'.2, h2.2.symm.trans h2'.2]

/-- **An object of the image is none of the bytes that no dispatch writes** (`Still`), if it is none of the ready
statics and not `SPAWN_HOOKS`. -/
theorem not_still {σ : RtState} {M : BitVec 64 → Prop} {m : MachineData} {o : Obj} {q : BitVec 64}
    (hl : ImageLink proveImage tb)
    (h : LeftReady proveImage rt σ tb cell off M m) (ho : o.In proveImage) (h1 : ∀ l ∈ readyStatics, o ≠ .static l)
    (h2 : o ≠ .cell (spawnHooksDtpoffLabel, 16)) (hq : InRange (o.at tb).1 (o.at tb).2 q) : ¬ Still tb m.dmem q := by
  rintro (⟨b, hb, hin⟩ | ⟨l, hm, hin⟩ | hin)
  · exact ((h.image _ (Obj.region ho)).2 q hq).2 b (ProverAsm.Contract.Layout.gPowBlocks_live h.ready.tables.2 b hb) hin
  · exact obj_disjoint hl ho (b := .static l) (proveImage_statics.statics l hm) (h1 l hm) hq hin
  · exact obj_disjoint hl ho (b := .cell (spawnHooksDtpoffLabel, 16)) proveImage_statics.hooks h2 hq hin

omit [Host] in
/-- **The protected regions `rs` are off a pool between two dispatches**: off the scratches, and off all that its threads write. `hM`: what the pool holds is in `M` and none of it is `Still`. `hq`: a byte of `rs` in `M` is `Still`, and none is a static of
the pool's threads. -/
theorem warm_off [Kraken.Labels] {σ : RtState} {T : Nat} {p wp : BitVec 64} {sc : Scratches} {M : BitVec 64 → Prop} {d : DataMem} {rs : List (BitVec 64 × Nat)}
    (hM : ∀ q, PoolMem p wp T d q ∨ InRegions (sc.regions T) q ∨ (∃ i < T, ThreadWord sc.tbs i q) ∨ 2 ≤ T ∧ LateOwn σ T sc.tbs q → M q ∧ ¬ Still tb d q)
    (hq : ∀ q, InRegions rs q → ¬ StartStatic q ∧ (M q → Still tb d q)) : ScratchPre T sc rs ∧ ProverAsm.Contract.Layout.BlocksOffPool σ p wp T sc.tbs d rs := by
  refine ⟨fun q hs hg ↦ ?_, fun b hbm q hin hlate ↦ ?_⟩
  · obtain ⟨h1, h2⟩ := hM q (.inr (.inl hs))
    exact h2 ((hq q hg).2 h1)
  · have hg : InRegions rs q := ⟨b, hbm, hin⟩
    have bad : M q ∧ ¬ Still tb d q → False := fun ⟨h1, h2⟩ ↦ h2 ((hq q hg).2 h1)
    rcases hlate with hx | ⟨h2, hx⟩
    · exact bad (hM q (.inl hx))
    · rcases lateMem_iff.mp hx with hx | hx
      · exact bad (hM q (.inr (.inr (.inr ⟨h2, hx⟩))))
      · exact (hq q hg).1 hx

theorem p05_buildEntry : P05BuildEntry rt S tb off := by
  intro k σ M hold rs st _ _ m cell low guarded hl h ⟨T, hT, ht⟩ hpre hso hhold hq hplace
  refine ⟨hpre, hso, hhold, T, hT, ht, ?_⟩
  rcases h.ready.pool with hc | ⟨T', p, wp, sc, hb, ho, hr, hpl, hM⟩
  · -- no pool
    obtain ⟨line, hsc, hline⟩ := hc.scratch
    have ca : ColdAt proveImage rt σ tb off line m := ⟨h.run, hc.once, hc.std, hc.worker, hc.threads, hsc,
      h.ready.panic, h.ready.random, h.file, h.loader, h.image, h.hole⟩
    refine .inl ⟨line, ca, ?_⟩
    rintro q ⟨r, hr, hin⟩ hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · refine not_still hl h (o := .cell (scratchDtpoffLabel, scratchCellBytes)) proveImage_statics.scratch
        (fun _ _ ↦ nofun) (by decide +kernel) ?_
        ((hq q hg).2 (h.ready.thread q (.inl hin)))
      have hin : InRange (scratchCell tb off) scratchCellBytes q := hin
      rwa [scratchCell_obj h.loader.scratch] at hin
    · obtain ⟨hMq, hgp⟩ := hline q hin
      have hpos : 0 < line.2 := by
        rcases Nat.eq_zero_or_pos line.2 with h0 | h0
        · have hin : InRange line.1 (lineBytes * line.2) q := hin
          rw [h0] at hin
          exact absurd hin (Nat.not_lt_zero _)
        · exact h0
      have hlive := (hsc 0 Nat.one_pos).2.1 hpos
      rcases (hq q hg).2 hMq with hs | ⟨l, hm, hs⟩ | hs
      · exact hgp hs
      · exact ((h.image _ (Obj.region (o := .static l) (proveImage_statics.statics l hm))).2 q hs).2 _ hlive hin
      · exact ((h.image _ (Obj.region (o := .cell (spawnHooksDtpoffLabel, 16)) proveImage_statics.hooks)).2 q hs).2
          _ hlive hin
  · -- a pool between two dispatches
    obtain rfl : T' = T := topologyAt_unique hr.1.1 ht
    exact .inr ⟨p, wp, sc, hb, ho, hr, hpl, hplace _ _ _ _ hb ho hr, warm_off hM hq⟩

end

end

#guard_axioms p05_claimLib
#guard_axioms p05_buildColdSetup
#guard_axioms p05_buildEntry

end ProverX64V3Clmul.Shim.PoolEntry
