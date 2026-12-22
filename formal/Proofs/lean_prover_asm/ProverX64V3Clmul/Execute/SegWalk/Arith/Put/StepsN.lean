module

public import ProverX64V3Clmul.Execute.SegWalk.Arith.Put.Glue
public import ProverX64V3Clmul.Execute.SegWalk.Arith.Put.Eval


/-!
# `walk::<Segment>`'s `Xor`/`Mul` handler (x86-64), `put`: from the entry to the slot's cell
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Arith.Put

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH)

public section

variable [Host] {k : Nat} {X : PCtx}

/-- **`ensure(c)`**: from the entry to `ens`, `used` stored. -/
theorem entry_ens (hp : Placed code k) (H : PPre X) (ht : X.t = X.ac) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.m 8 (Out (pctx X)) NoH entry (PE X) g st) :
    Eventually (step1 Host.exe) (AtP k X ens (PN X)) st := by
  obtain ⟨hg, hdf, hst⟩ := hA.p
  refine hA.walk hp wE ⟨trivial, trivial⟩ ⟨fun st' hl ↦ ?_, trivial⟩
  obtain ⟨hm, -, hpc⟩ := hl
  have hreg : (entry.envAt k g st.data).regions = [(X.c.R - 8#64, 2808), (X.c.sa, 272)] := by
    rw [regions_rs (k := k) (B := entry) (rest := []) rfl, hg.base, hg.sa]; rfl
  have hg' : Gh X (gOf (σE wE.S0) (entry.envAt k g st.data)) :=
    hg.over (lookup_none (ks := [47]) rfl (by simp [keptGh]))
  have hB0 := hA.next (B := ens) (P' := fun _ _ ↦ True) (H' := NoH) hm hpc ok_EN.1
    (fresh2_none (by decide)) (fun q hq ↦ by cases hq)
    (bounds_ok H.mid.align (by
      rw [(base_rs (k := k) (B := ens) (rest := []) rfl).1]; exact hg'.base))
    (fun a ha ↦ .inl (covered_all (σ := σE wE.S0) (ex := []) (fun _ _ ↦ rfl) ok_EN.2
      (ha.elim id False.elim))) trivial
  -- The ghosts the walk read: `c`, `used`.
  have hac : X.t < 2 ^ 28 := ht ▸ H.mid.acLt
  have hu : X.s.seg.used < 2 ^ 64 := FrameAddress.wordAt_lt H.on.held.full.seg.used
  have h47 : (ens.envAt k (gOf (σE wE.S0) (entry.envAt k g st.data)) st'.data).vars 47 =
      BitVec.ofNat 64 (max X.s.seg.used (X.t + 1)) := by
    show (sv (σE wE.S0) 47).eval (entry.envAt k g st.data) = _
    rw [ok_E_used]
    exact usedSym_eval hg.t hg.used (by omega) hu
  have hused : WordAt st'.data.dmem (X.c.sa + 248#64) 8 (max X.s.seg.used (X.t + 1)) := by
    have hmem : (⟨1, 248, 8, .var 47⟩ : Write) ∈ ens.words := by simp [ens, mkCut, usedW]
    have hx : ((Sym.var 47).eval (ens.envAt k (gOf (σE wE.S0) (entry.envAt k g st.data))
        st'.data)).toNat = max X.s.seg.used (X.t + 1) := by
      rw [Sym.eval, h47]; exact FrameAddress.toNat_ofNat_lt (by omega)
    have := cut_word hB0 hmem hx (by show _ < 2 ^ (8 * 8); omega)
    rwa [(base_rs (k := k) (B := ens) (rest := []) rfl).2, hg'.sa] at this
  -- The walk wrote `used` and the value's copies.
  have hW := hm.sameOutside_within hA.wf (FrameAddress.edgeOk2_lim ok_EN.1)
  have hY : ∀ p, (∃ q ∈ limE, ∃ b sz, (entry.envAt k g st.data).regions[q.1]? = some (b, sz) ∧
      b.toNat + q.2.1 ≤ p.toNat ∧ p.toNat < b.toNat + q.2.2) →
      ((InRange (X.c.sa + 248#64) 8 p ∧ InRange X.c.sa segBytes p) ∨
        InRange (frameReg X.c.R).1 (frameReg X.c.R).2 p) ∧
        (InRange (frameReg X.c.R).1 (frameReg X.c.R).2 p → WP X putFr p) := by
    rintro p ⟨q, hq, b, sz, hb, h1, h2⟩
    rw [hreg] at hb
    simp only [limE, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;>
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at hb <;> obtain ⟨rfl, rfl⟩ := hb <;> dsimp only at h1 h2
    · obtain ⟨hr, hf⟩ := lim0_in H (lo := 40) (hi := 56) (by decide) (by decide) h1 h2
      exact ⟨.inr hf, fun _ ↦ .inr (.inr ⟨(32, 16), by simp [putFr], hr⟩)⟩
    · obtain ⟨hr, hf⟩ := lim0_in H (lo := 2056) (hi := 2080) (by decide) (by decide) h1 h2
      exact ⟨.inr hf, fun _ ↦ .inr (.inr ⟨(2048, 24), by simp [putFr], hr⟩)⟩
    · obtain ⟨hr, hs⟩ := lim1_in H (lo := 248) (hi := 256) (by decide) h1 h2
      refine ⟨.inl ⟨hr, hs⟩, fun hf ↦ absurd hs ?_⟩
      exact ProverX64V3Clmul.KeccakGkr.not_inRange_of_apart' H.frame.noWrap
        (H.on.held.disj.1 _ List.mem_cons_self) (H.frame.seg _ List.mem_cons_self) hf
  have hstep : Stepped X putFr (s0 X) (fun _ ↦ True) st'.data := by
    refine stepped_write H hst (cut_rsp (B := entry) (rest := []) rfl rfl hA hg) (hm.kept_ro hA.wf) hW
      (fun p hp ↦ ?_) (fun σ2 h2 tb2 hs _ ↦ ⟨?_, trivial⟩) rfl rfl
    · obtain ⟨h1, h2⟩ := hY p hp
      exact ⟨h1.imp_left (·.2), h2⟩
    · refine hs.held.ensure (hm.kept_ro hA.wf) (fun p hf hn ↦ hW p fun hy ↦ ?_) hused
      rcases (hY p hy).1 with h | h
      · exact hn h.1
      · exact frame_not_foot H hs h hf
  exact .done _ ⟨_, at2_withP hB0 ⟨hg', hm.df.trans hdf, hstep⟩⟩

/-- **The own test and the slot**: from `ens`, an own cell's page slot (`pgSlot`), any other's
cell through `Segment::over` (`cell`), or a stop entry (the page table's bound, `over`). -/
theorem ens_next (hp : Placed code k) (hO : OverSpec X.c.rt X.c.S) (H : PPre X)
    (ht : X.t = X.ac)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.m 8 (Out (pctx X)) NoH ens (PN X) g st) :
    Eventually (step1 Host.exe)
      (fun st' ↦ AtP k X pgSlot (PP X) st' ∨ AtP k X cell (PC X) st' ∨ AtStop st') st := by
  sorry

/-- **An own cell's place**: from the page's slot, the cell in its page. -/
theorem pgSlot_cell (hp : Placed code k) (H : PPre X) (ht : X.t = X.ac) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.m 8 (Out (pctx X)) NoH pgSlot (PP X) g st) :
    Eventually (step1 Host.exe) (AtP k X cell (PC X)) st := by
  sorry

end

end ProverX64V3Clmul.Execute.SegWalk.Arith.Put
