module

public import ProverX64V3Clmul.Execute.SegWalk.Alloc.Note

/-!
# `walk::<Segment>`'s allocation path (x86-64): `PathSpec`

`path_spec`: from the path's entry (4242), `fp + ptr ≥ MAX_CELLS` to the error exit 9593
(`err1_at`); else at `chk2` (4258), then `chk2_end`: the region's check (`err2_at` past
`MAX_CELLS`), `g_grow` and the cover test of `next_free`, either at `join1` directly (not covered)
or through `cov1` and the cache's insert (`ins_at`, `ins_join`); then `join1_end`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Alloc

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverAsm.Model.Execute (maxCells)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open FrameAddress (Out NoH edgeOk2_lim toNat_ofNat_lt)
open ProverAsm.Runtime.LibcWitness (wordAt_of_write)

public section

variable [Host] {ρ : RunCfg} {k : Nat} {c : HCtx} {ptr size nf : Nat}

/-- **From `chk2`**, `fp + ptr < MAX_CELLS`: the region's check, `g_grow`, `g_note`, `ensure` to
`join1`, then `join1_end`; or `ExecError::new` and the error exit 9580. -/
theorem chk2_end (hp : On ρ k c) (hE : ExecErrorNewE ρ c.rt c.S)
    (hI : CacheInsertE ρ c.rt c.S) (hcs : CacheSound c.s) (hO : OverE ρ c.rt c.S)
    (hG : GrowOneE ρ ProverAsm.Statement.RawVec.eventGrowOneSym 32 8
      c.rt c.S) (hSp : SpreadE ρ c.rt c.S) (H : PathPre c ptr size nf)
    (hpl : c.fp + ptr < maxCells) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k c.m0 8 (Out c) NoH chk2 (P0 c ptr size nf) g st) :
    Eventually ρ.tr (PathEnd ρ k c ptr size nf) st := by
  obtain ⟨hg, hsame, hdf⟩ := hA.p
  have hst := stepped0 H.toHFrame hsame
  have hreg := regions_gh (k := k) (B := chk2) (d := st.data) rfl hg
  have hb1 : (chk2.envAt k g st.data).regions[1]? = some (c.sa, 272) := by rw [hreg]; rfl
  have hnf := (nums H).2.2.1
  have hns : c.s.mem.g.strides.size < 2 ^ 64 := by
    have := FrameAddress.wordAt_lt H.on.held.gpow.1.2.2.1; simpa using this
  have hreg' := regionS_eval (env := chk2.envAt k g st.data) hg.nf hg.size hnf
  have hcov := covS_eval (env := chk2.envAt k g st.data) hg.nf hnf hg.ns hns
  have hr := cut_rsp rfl rfl hA hg
  have hg' : Gh c ptr size nf (gOf [] (chk2.envAt k g st.data)) := hg.over (by decide)
  obtain ⟨σ0, h0, tb0, hs0, -⟩ := hst
  have sc := Scalars.of_full hs0.held.full
  -- The region's check passed.
  have region : ∀ {b : Bool}, (!(regionS.eval (chk2.envAt k g st.data))) = b → b = false →
      nf + size ≤ maxCells := fun h hb ↦ by
    rw [hreg', hb] at h
    have : nf + size < 268435457 := by simpa using h
    unfold maxCells; omega
  refine hp.walk hA (cut_rs hp (B := chk2) rfl rfl hg _) wChk2 ⟨rfl, trivial, trivial, trivial, trivial⟩
    ⟨fun st' hl ↦ ?_, fun st' hl ↦ ?_, fun st' hl ↦ ?_, fun st' hl ↦ ?_, trivial⟩
  · -- Past `MAX_CELLS`: `ExecError::new`, the error exit 9580.
    obtain ⟨hm, hc, hpc⟩ := hl
    have hlt : maxCells < nf + size := by
      have : (!(regionS.eval (chk2.envAt k g st.data))) = true := hc.1
      rw [hreg'] at this
      have : ¬ nf + size < 268435457 := by simpa using this
      unfold maxCells; omega
    exact (err2_at hp hE H hA hm hpc).monoR fun _ h ↦
      h.elim (fun ⟨h1, h2⟩ ↦ .inr (.inr (.inl ⟨h1, hpl, hlt, h2⟩))) (.inr ∘ .inr ∘ .inr)
  · -- Not covered, the region not empty: the flag, `ensure`.
    obtain ⟨hm, hc, hpc⟩ := hl
    have hnl := region hc.2.2.1 rfl
    have hlt : nf < nf + size := by
      have : nfLtS.eval (chk2.envAt k g st.data) = true := hc.1
      rw [nfLtS_eval hg.nf hg.size hnf (by unfold maxCells at hnl; omega)] at this
      simpa using this
    have hnc : c.s.mem.g.covers nf = false := by
      have : (!(covS.eval (chk2.envAt k g st.data))) = true := hc.2.1
      rw [hcov] at this
      rw [covers_eq]
      simpa using this
    have hst' := write_step (E := chk2.envAt k g st.data) (s' := c.s.abandon.ensure (nf + size - 1))
      H.toHFrame (by rw [hreg]; rfl) hb1 ⟨σ0, h0, tb0, hs0, trivial⟩ hr (hm.kept_ro hA.wf)
      (hm.sameOutside_within hA.wf (edgeOk2_lim ok_chk2J1a.1))
      (fun q hq ↦ by
        simp only [limJ1a, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl
        · exact .inr (.inr rfl)
        · exact .inr (.inl rfl)
        · exact .inl rfl) rfl
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl
      (.inl (used_word H hm hb1 ok_chk2J1a_used hg sc.used hlt))
      (.inl (flag_word hm hb1 ok_chk2J1a_flag))
    refine join1_end hp hO hG hSp H hpl hnl (hA.next (B := join1) (σ := []) (p := 4)
      (lim := limJ1a) hm hpc ok_chk2J1a.1 (fresh2_none (by decide)) (fun q hq ↦ by cases hq)
      (bound_rs H rfl rfl hg') (fun a ha ↦ .inl (covered_all (σ := []) (ex := [])
        (fun _ _ ↦ rfl) ok_chk2J1a.2 (ha.elim id False.elim))) ⟨hg', hm.df.trans hdf, ?_⟩)
    rw [noteS_uncov hnc (by omega)]
    simp only [hlt, ↓reduceIte]
    exact hst'
  · -- Not covered, the region empty: the flag.
    obtain ⟨hm, hc, hpc⟩ := hl
    have hnl := region hc.2.2.1 rfl
    have hlt : ¬ nf < nf + size := by
      have : nfLtS.eval (chk2.envAt k g st.data) = false := hc.1
      rw [nfLtS_eval hg.nf hg.size hnf (by unfold maxCells at hnl; omega)] at this
      simpa using this
    have hnc : c.s.mem.g.covers nf = false := by
      have : (!(covS.eval (chk2.envAt k g st.data))) = true := hc.2.1
      rw [hcov] at this
      rw [covers_eq]
      simpa using this
    have hst' := write_step (E := chk2.envAt k g st.data) (s' := c.s.abandon)
      H.toHFrame (by rw [hreg]; rfl) hb1 ⟨σ0, h0, tb0, hs0, trivial⟩ hr (hm.kept_ro hA.wf)
      (hm.sameOutside_within hA.wf (edgeOk2_lim ok_chk2J1b.1))
      (fun q hq ↦ by
        simp only [limJ1b, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl
        · exact .inr (.inr rfl)
        · exact .inl rfl) rfl
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl (.inr ⟨by decide, rfl⟩)
      (.inl (flag_word hm hb1 ok_chk2J1b_flag))
    refine join1_end hp hO hG hSp H hpl hnl (hA.next (B := join1) (σ := []) (p := 4)
      (lim := limJ1b) hm hpc ok_chk2J1b.1 (fresh2_none (by decide)) (fun q hq ↦ by cases hq)
      (bound_rs H rfl rfl hg') (fun a ha ↦ .inl (covered_all (σ := []) (ex := [])
        (fun _ _ ↦ rfl) ok_chk2J1b.2 (ha.elim id False.elim))) ⟨hg', hm.df.trans hdf, ?_⟩)
    rw [noteS_uncov hnc (by omega)]
    simp only [hlt, ↓reduceIte]
    exact hst'
  · -- Covered: `g_grow`'s flag at `cov1`, the insert, `ensure`.
    obtain ⟨hm, hc, hpc⟩ := hl
    have hnl := region hc.2.1 rfl
    have hj : nf / 64 < c.s.mem.g.strides.size := by
      have : (!(covS.eval (chk2.envAt k g st.data))) = false := hc.1
      rw [hcov] at this
      simpa using this
    have hgb := gGrow_body c.s (nf + size)
    have hx : (flagS.eval (chk2.envAt k g st.data)).toNat % 256 ^ 1 =
        if (c.s.gGrow (nf + size)).seg.abandoned then 1 else 0 := by
      rw [flagS_byte (load_word (Env.base_eq hb1) sc.abandoned)
        (growS_eval hg.nf hg.size hnf hg.ns hns), gGrow_abandoned]
    have hst' := write_step (E := chk2.envAt k g st.data) (s' := c.s.gGrow (nf + size))
      H.toHFrame (by rw [hreg]; rfl) hb1 ⟨σ0, h0, tb0, hs0, trivial⟩ hr (hm.kept_ro hA.wf)
      (hm.sameOutside_within hA.wf (edgeOk2_lim ok_chk2Cov1.1))
      (fun q hq ↦ by simp only [limFlag, List.mem_singleton] at hq; exact .inr (.inr hq))
      (gGrow_mem _ _) hgb.1 hgb.2.2.1 hgb.2.2.2 rfl (.inr ⟨by decide, hgb.2.1⟩)
      (.inl (wordAt_of_write hm hb1 (by decide) ok_chk2Cov1_flag hx))
    obtain ⟨hA1, h24, h25⟩ := cov_at (B := cov1) H rfl rfl rfl rfl rfl rfl hj hA hg hdf hm hpc
      ok_chk2Cov1.1 ok_chk2Cov1.2 hst'
    refine (ins_at hp hI hcs H hj hA1 h24 h25).bindR fun st2 h2 ↦ ?_
    rcases h2 with ⟨g2, h2⟩ | h2
    · exact (ins_join hp H hnl h2).bindR fun _ ⟨_, h3⟩ ↦ join1_end hp hO hG hSp H hpl hnl h3
    · exact .done _ (.inr (.inr (.inr h2)))

/-- **The allocation path's contract**: from 4242, `PathSpec`. -/
theorem path_spec (hp : On ρ k c) (hE : ExecErrorNewE ρ c.rt c.S)
    (hI : CacheInsertE ρ c.rt c.S) (hcs : CacheSound c.s) (hO : OverE ρ c.rt c.S)
    (hG : GrowOneE ρ ProverAsm.Statement.RawVec.eventGrowOneSym 32 8
      c.rt c.S) (hSp : SpreadE ρ c.rt c.S) (H : PathPre c ptr size nf) :
    PathSpec ρ k c ptr size nf := by
  have hA := entry_at (k := k) H
  have hg := gE_gh H
  obtain ⟨hfp, hpt, -, -⟩ := nums H
  refine hp.walk hA (cut_rs hp (B := entry) rfl rfl hg _) wEntry ⟨trivial, rfl, trivial⟩ ⟨fun st' hl ↦ ?_, fun st' hl ↦ ?_, trivial⟩
  · -- `fp + ptr < MAX_CELLS`: at `chk2`.
    obtain ⟨hm, hc, hpc⟩ := hl
    have hpl : c.fp + ptr < maxCells := by
      have : (SBool.cmp .ult .W64 cellS (.lit 268435456)).eval (E0 k c ptr nf) = true := hc.1
      have e : (SBool.cmp .ult .W64 cellS (.lit 268435456)).eval (E0 k c ptr nf) =
          decide (c.fp + ptr < 268435456) := by
        show CmpOp.apply .ult .W64 (cellS.eval (E0 k c ptr nf)) (BitVec.ofNat 64 268435456) = _
        rw [cellS_eval (env := E0 k c ptr nf) hg.fp hg.ptr hfp hpt, FrameAddress.ult_ofNat (by omega) (by decide)]
      rw [e] at this
      unfold maxCells
      simpa using this
    have hg' : Gh c ptr size nf (gOf [] (E0 k c ptr nf)) := hg.over (by decide)
    have hsame : ∀ p, st'.data.dmem.get? p = c.m0.dmem.get? p := fun p ↦
      hm.sameOutside_within (lim := []) hA.wf ok_entryChk2.2.1 p fun ⟨q, hq, _⟩ ↦ by cases hq
    exact chk2_end hp hE hI hcs hO hG hSp H hpl (hA.next (B := chk2) (σ := []) (p := 4) (lim := [])
      hm hpc ok_entryChk2.1 (fresh2_none (by decide)) (fun q hq ↦ by cases hq)
      (bound_rs H rfl rfl hg') (fun a ha ↦ .inl (covered_all (σ := []) (ex := []) (fun _ _ ↦ rfl)
        ok_entryChk2.2.2 (ha.elim (fun h ↦ by rw [List.append_nil] at h; exact h) False.elim)))
      ⟨hg', hsame, hm.df.trans H.on.df⟩)
  · -- `fp + ptr ≥ MAX_CELLS`: `ExecError::new`, the error exit 9593.
    obtain ⟨hm, hc, hpc⟩ := hl
    have hge : maxCells ≤ c.fp + ptr := by
      have : (SBool.cmp .ult .W64 cellS (.lit 268435456)).eval (E0 k c ptr nf) = false := hc.1
      have e : (SBool.cmp .ult .W64 cellS (.lit 268435456)).eval (E0 k c ptr nf) =
          decide (c.fp + ptr < 268435456) := by
        show CmpOp.apply .ult .W64 (cellS.eval (E0 k c ptr nf)) (BitVec.ofNat 64 268435456) = _
        rw [cellS_eval (env := E0 k c ptr nf) hg.fp hg.ptr hfp hpt, FrameAddress.ult_ofNat (by omega) (by decide)]
      rw [e] at this
      unfold maxCells
      simpa using this
    exact (err1_at hp hE H hm hpc).monoR fun _ h ↦
      h.elim (fun ⟨h1, h2⟩ ↦ .inr (.inl ⟨h1, hge, h2⟩)) (.inr ∘ .inr ∘ .inr)

end

end ProverX64V3Clmul.Execute.SegWalk.Alloc
