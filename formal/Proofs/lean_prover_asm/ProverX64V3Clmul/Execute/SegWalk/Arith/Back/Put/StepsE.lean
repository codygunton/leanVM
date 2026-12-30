module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Put.Glue
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Put.Cert
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Put.Eval

/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `back`'s `put`: `ensure`

`entry_ens`: from the entry to `ens`, `used` stored (`ensure(t)`), lane 2 at `208(%rsp)`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Put

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH)
open ProverX64V3Clmul.Execute.SegWalk.Arith.Put (PCtx PPre pctx Gh Stepped WP s0 base_rs
  regions_rs cut_word cut_rsp lim0_in lim1_in frame_not_foot stepped_write)
open ProverX64V3Clmul.Execute.SegWalk.Arith.Put (own_false own_true1 own_true2 setSlot_g
  setSlot_ownR s1_slot s1_seg_own put_s3 wordAt_of_bytes toBitVec_eq_ofNat word_eq load_word
  cellAt_written linked_eval events_block stepped_withQ stepped_same blocks_out out_pgt
  stepped_setSlot)

public section

variable [Host] {ρ : RunCfg} {k : Nat} {X : PCtx}

/-- **`ensure(t)`**: from the entry to `ens`, `used` stored. -/
theorem entry_ens (hR : ρ.Ok) (hI : HIn ρ (pctx X)) (hp : Placed code k) (H : PPre X) (htLt : X.t < 2 ^ 32) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k X.m 8 (Out (pctx X)) (Hn X) entry (BE X) g st) :
    Eventually ρ.tr (AtB k X ens (BN X)) st := by
  obtain ⟨hg, hdf, hst⟩ := hA.p
  refine At2.walkE hR hp hA (Arith.Put.cut0 hR hI rfl hA.p.1 _) wE ⟨trivial, trivial⟩ ⟨fun st' hl ↦ ?_, trivial⟩
  obtain ⟨hm, -, hpc⟩ := hl
  have hreg : (entry.envAt k g st.data).regions = [(X.c.R - 8#64, 2808), (X.c.sa, 272)] := by
    rw [regions_rs (k := k) (B := entry) (rest := []) rfl, hg.base, hg.sa]; rfl
  have hv : GOk (σE wE.S0) [] (entry.envAt k g st.data) (gOf (σE wE.S0) (entry.envAt k g st.data)) :=
    fun _ _ ↦ rfl
  have hg' : Gh X (gOf (σE wE.S0) (entry.envAt k g st.data)) :=
    Gh.of_gok hg hv (keys_ok (ks := [47, 49]) (by rw [ok_E_σ]; rfl) (by decide))
  have hB0 := hA.next (B := ens) (P' := fun _ _ ↦ True) (H' := Hn X) hm hpc ok_EN.1
    (fresh2_none (by decide)) (fun q hq ↦ by cases hq)
    (bounds_ok H.mid.align (by
      rw [(base_rs (k := k) (B := ens) (rest := []) rfl).1]; exact hg'.base))
    (hcov_of (B := ens) (rest := []) rfl hg hv hA.wf ok_EN.2 fun q hq ↦ .inl hq) trivial
  have hu : X.s.seg.used < 2 ^ 64 := FrameAddress.wordAt_lt H.on.held.full.seg.used
  have hσ : ∀ j, gOf (σE wE.S0) (entry.envAt k g st.data) j =
      (sv [(47, usedB), (49, tLo)] j).eval (entry.envAt k g st.data) := fun j ↦ by
    show (sv (σE wE.S0) j).eval _ = _
    rw [ok_E_σ]
  -- The ghosts the walk read: `t`, `used`.
  have h47 : (ens.envAt k (gOf (σE wE.S0) (entry.envAt k g st.data)) st'.data).vars 47 =
      BitVec.ofNat 64 (max X.s.seg.used (X.t + 1)) := by
    show gOf _ _ 47 = _
    rw [hσ]
    exact usedB_eval hg.t hg.used htLt hu
  have h49 : gOf (σE wE.S0) (entry.envAt k g st.data) 49 = BitVec.ofNat 64 X.t := by
    rw [hσ]
    exact tLo_eval hg.t htLt
  have hused : WordAt st'.data.dmem (X.c.sa + 248#64) 8 (max X.s.seg.used (X.t + 1)) := by
    have hmem : (⟨1, 248, 8, .var 47⟩ : Write) ∈ ens.words := by simp [ens, mkCut, usedW]
    have hx : ((Sym.var 47).eval (ens.envAt k (gOf (σE wE.S0) (entry.envAt k g st.data))
        st'.data)).toNat = max X.s.seg.used (X.t + 1) := by
      rw [Sym.eval, h47]; exact FrameAddress.toNat_ofNat_lt (by omega)
    have := cut_word hB0 hmem hx (by show _ < 2 ^ (8 * 8); omega)
    rwa [(base_rs (k := k) (B := ens) (rest := []) rfl).2, hg'.sa] at this
  -- The walk wrote `used` and lane 2.
  have hW := hm.sameOutside_within hA.wf (FrameAddress.edgeOk2_lim ok_EN.1)
  have hY : ∀ p, (∃ q ∈ limE, ∃ b sz, (entry.envAt k g st.data).regions[q.1]? = some (b, sz) ∧
      b.toNat + q.2.1 ≤ p.toNat ∧ p.toNat < b.toNat + q.2.2) →
      ((InRange (X.c.sa + 248#64) 8 p ∧ InRange X.c.sa segBytes p) ∨
        InRange (frameReg X.c.R).1 (frameReg X.c.R).2 p) ∧
        (InRange (frameReg X.c.R).1 (frameReg X.c.R).2 p → WP X bFr p) := by
    rintro p ⟨q, hq, b, sz, hb, h1, h2⟩
    rw [hreg] at hb
    simp only [limE, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;>
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at hb <;> obtain ⟨rfl, rfl⟩ := hb <;> dsimp only at h1 h2
    · obtain ⟨hr, hf⟩ := lim0_in H (lo := 216) (hi := 224) (by decide) (by decide) h1 h2
      exact ⟨.inr hf, fun _ ↦ .inr (.inr ⟨(208, 8), by simp [bFr], hr⟩)⟩
    · obtain ⟨hr, hs⟩ := lim1_in H (lo := 248) (hi := 256) (by decide) h1 h2
      refine ⟨.inl ⟨hr, hs⟩, fun hf ↦ absurd hs ?_⟩
      exact ProverX64V3Clmul.KeccakGkr.not_inRange_of_apart' H.frame.noWrap
        (H.on.held.disj.1 _ List.mem_cons_self) (H.frame.seg _ List.mem_cons_self) hf
  have hstep : Stepped X bFr (s0 X) (fun _ ↦ gOf (σE wE.S0) (entry.envAt k g st.data) 49 =
      BitVec.ofNat 64 X.t) st'.data := by
    refine stepped_write H hst (cut_rsp (B := entry) (rest := []) rfl rfl hA hg) (hm.kept_ro hA.wf)
      hW (fun p hp ↦ ?_) (fun σ2 h2 tb2 hs _ ↦ ⟨?_, h49⟩) rfl rfl
    · obtain ⟨h1, h2⟩ := hY p hp
      exact ⟨h1.imp_left (·.2), h2⟩
    · refine hs.held.ensure (hm.kept_ro hA.wf) (fun p hf hn ↦ hW p fun hy ↦ ?_) hused
      rcases (hY p hy).1 with h | h
      · exact hn h.1
      · exact frame_not_foot H hs h hf
  exact .done _ ⟨_, Arith.Put.at2_withP hB0 ⟨hg', hm.df.trans hdf, hstep⟩⟩

end

end ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Put
