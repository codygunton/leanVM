module

public import ProverAsm.Contract.Commit.MerklePublishPre

/-!
# The Merkle sink's job with the flags' publication apart: `ReadySteps`

The run invariant `MQP` is `MQ` with `RepP` for `Rep`, and the claims' steps are `pSteps`.

- `mqP_next`: each step from `MQP` keeps the sink's invariant and leaves every other task where it was.
- `pubReadySteps`: `ReadySteps` for the enriched job on a window, with the job's readiness, invariant and `pSteps`. A
  block that waits stays ready when another claim allocates the flags, as well as when it begins its own block.
-/

namespace ProverAsm.Contract.Commit.Merkle

open NativeRustcX64 LeanVM.Parameters LeanVM.Semantics ProverAsm.Runtime ProverAsm.Runtime.MerkleInst
  ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Model.Merkle
  ProverAsm.Model.Merkle.Builder

@[expose] public section

open Classical

/-- **The run invariant of a window's dispatch, the flags' publication apart**: `MQ` with `RepP`. -/
def MQP (cx : Ctx) (p base units : BitVec 64) (uptr : Nat → BitVec 64) (N cut : Nat) (lh : LeafHasher)
    (tabs : List (BitVec 64 × List UInt8)) (Arena Free : BitVec 64 → Prop) (first0 wt : Nat)
    (s : DataMem × (Claim → MLoc)) : Prop :=
  MerkleInv p base units uptr N cut lh tabs Arena Free s.1 ∧
    ∃ d0 x, RepP cx p base uptr N cut d0 Arena Free first0 s x ∧
      (∀ t, t / wt ≠ first0 / wt → AtStart (x.2 t) ∨ x.2 t = .done) ∧ HoldOne s.2

section
variable {cx : Ctx} {p base units : BitVec 64} {uptr : Nat → BitVec 64} {N cut : Nat} {lh : LeafHasher}
  {tabs : List (BitVec 64 × List UInt8)} {Arena Free : BitVec 64 → Prop} {a : BitVec 64} {d0 : DataMem}
  {first : Nat}

/-! ## The steps -/

/-- A step of `pSteps` is the allocation or the claim's step, of one of the claim's blocks. -/
theorem mem_pSteps {c : Claim} {fa : DataMem → BitVec 64} {f : DataMem × MLoc → DataMem × MLoc}
    (h : f ∈ pSteps cx p base uptr N cut Arena fa first c) :
    ∃ t ∈ Ctx.claimBlocks first c, f = pstep cx p Arena fa t ∨ f = cstep cx p base uptr N cut Arena fa c t := by
  obtain ⟨i, hi, h⟩ := List.mem_flatMap.mp h
  refine ⟨first + i, List.mem_map.mpr ⟨i, hi, rfl⟩, ?_⟩
  rcases List.mem_cons.mp h with h | h
  · exact .inl h
  · exact .inr (List.eq_of_mem_replicate h)

/-- The allocation does not change the claims' states. -/
theorem pstep_snd (fa : DataMem → BitVec 64) (c : Claim) (t : Nat) (m : DataMem × (Claim → MLoc)) :
    (liftStep c (pstep cx p Arena fa t) m).2 = m.2 := by
  have e : (pstep cx p Arena fa t (m.1, m.2 c)).2 = m.2 c := by unfold pstep; split <;> rfl
  simp only [liftStep, e]
  exact funext fun c' ↦ by by_cases e : c' = c <;> simp [e]

/-- The allocation keeps memory mapped, and writes only the header words and the `G0` bytes at `a`. -/
theorem pstep_foot (t : Nat) (s : DataMem × MLoc) :
    Kept s.1 (pstep cx p Arena (fun _ ↦ a) t s).1 ∧ ∀ q, ¬ HdrW p q → ¬ InRange a cx.G0 q →
      (pstep cx p Arena (fun _ ↦ a) t s).1.get? q = s.1.get? q := by
  unfold pstep
  split
  · dsimp only
    unfold preClaim
    split
    · exact ⟨kept_refl _, fun _ _ _ ↦ rfl⟩
    · refine ⟨fun q h ↦ ?_, fun q h1 h2 ↦ ?_⟩
      · rw [initFlags_get]
        repeat' split
        all_goals first | rfl | exact h
      · have h4 : ¬ (q - (p + BitVec.ofNat 64 mbOnce)).toNat < 4 := fun h ↦ h1 (.inr (inRange_once_F h))
        have h8 : ¬ (q - (p + BitVec.ofNat 64 mbFlagsLen)).toNat < 8 := fun h ↦
          h1 (.inr (inRange_mono h (by decide)))
        have hP : ¬ (q - (p + BitVec.ofNat 64 mbFlagsPtr)).toNat < 8 := fun h ↦ h1 (.inl h)
        have hG : ¬ (q - a).toNat < cx.G0 := h2
        rw [initFlags_get, ite_eq_right h4, ite_eq_right h8, ite_eq_right hP, ite_eq_right hG]
  · exact ⟨kept_refl _, fun _ _ _ ↦ rfl⟩

/-- A step of a task past the tree's blocks changes nothing, whatever memory represents the claims' states. -/
theorem cstep_out (fa : DataMem → BitVec 64) (c : Claim) {t : Nat} (ht : cx.G0 ≤ t)
    {m : DataMem × (Claim → MLoc)} {x : MerkleConf} (h : RepP cx p base uptr N cut d0 Arena Free first m x) :
    liftStep c (cstep cx p base uptr N cut Arena fa c t) m = m ∧ cx.advStep t x = x := by
  obtain ⟨hloc, B0, C, B, φ, hrun⟩ := repP_run h
  have hd : x.2 t = .done := hrun.outside t ht
  refine ⟨liftStep_self ?_, Ctx.advStep_done hd⟩
  unfold cstep; dsimp only
  cases hc : m.2 c t with
  | none => dsimp only; exact ite_eq_left (.inl ht)
  | some pc =>
    obtain ⟨-, hx, -⟩ := hloc.1 c t pc hc
    obtain rfl : pc = .done := hx.symm.trans hd
    simp only [memStep]
    rw [← hc, setAt_self]

/-- **A claim's step is represented**, the other tasks where they were, each task held by one claim at most. -/
theorem step_repP (hL : Layout p base uptr N cut Arena Free) (hF : ∀ q, InBuilder base uptr N cut q → ¬ Free q)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, Arena (a + BitVec.ofNat 64 i)) {c : Claim} {t : Nat}
    (ht : t ∈ Ctx.claimBlocks first c) {s : DataMem × (Claim → MLoc)} {x : MerkleConf}
    (hR : RepP cx p base uptr N cut d0 Arena Free first s x) (h1 : HoldOne s.2) :
    ∃ x', RepP cx p base uptr N cut d0 Arena Free first
        (liftStep c (cstep cx p base uptr N cut Arena (fun _ ↦ a) c t) s) x' ∧
      HoldOne (liftStep c (cstep cx p base uptr N cut Arena (fun _ ↦ a) c t) s).2 ∧ ∀ β, β ≠ t → x'.2 β = x.2 β := by
  by_cases hG : cx.G0 ≤ t
  · have e := (cstep_out (fun _ ↦ a) c hG hR).1
    exact ⟨x, by rw [e]; exact hR, by rw [e]; exact h1, fun _ _ ↦ rfl⟩
  rcases hR with hR | hR
  · obtain ⟨x', hR', h1', hx⟩ := step_rep hL hfa ht hR h1
    exact ⟨x', .inl hR', h1', hx⟩
  · have hlt : t < cx.G0 := Nat.lt_of_not_le hG
    refine ⟨_, .inl (pub_cstep hL hF ht hlt hR), fun c1 c2 t1 hh1 hh2 ↦ ?_, fun _ hβ ↦ Ctx.advStep_other x hβ⟩
    by_cases e : t1 = t
    · subst e
      have hc : ∀ c', held ((liftStep c (cstep cx p base uptr N cut Arena (fun _ ↦ a) c t1) s).2 c') t1 →
          c' = c := fun c' h ↦ Classical.byContradiction fun hne ↦ by
          simp only [liftStep, hne, ↓reduceIte, held, pub_free hL hR c' hlt] at h
          cases h
      rw [hc c1 hh1, hc c2 hh2]
    · have hk : ∀ c', held ((liftStep c (cstep cx p base uptr N cut Arena (fun _ ↦ a) c t) s).2 c') t1 →
          held (s.2 c') t1 := fun c' h ↦ by
        unfold held at h ⊢
        simp only [liftStep] at h
        split at h
        · rename_i e'; subst e'; rwa [cstep_snd_ne c' e] at h
        · exact h
      exact h1 c1 c2 t1 (hk c1 hh1) (hk c2 hh2)

/-- **A step of the window's claims from the run invariant**: the sink's invariant after it, and the tasks but the
step's where they were. -/
theorem mqP_next (hL : Layout p base uptr N cut Arena Free) (hF : ∀ q, InBuilder base uptr N cut q → ¬ Free q)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, Arena (a + BitVec.ofNat 64 i)) {first0 wt : Nat} {c : Claim}
    {f : DataMem × MLoc → DataMem × MLoc} (hf : f ∈ pSteps cx p base uptr N cut Arena (fun _ ↦ a) first0 c)
    {s : DataMem × (Claim → MLoc)} (hQ : MQP cx p base units uptr N cut lh tabs Arena Free first0 wt s) :
    MerkleInv p base units uptr N cut lh tabs Arena Free (liftStep c f s).1 ∧
      ∃ t ∈ Ctx.claimBlocks first0 c, ∃ d0 x x', RepP cx p base uptr N cut d0 Arena Free first0 s x ∧
        (∀ t, t / wt ≠ first0 / wt → AtStart (x.2 t) ∨ x.2 t = .done) ∧
        RepP cx p base uptr N cut d0 Arena Free first0 (liftStep c f s) x' ∧ HoldOne (liftStep c f s).2 ∧
        ∀ β, β ≠ t → x'.2 β = x.2 β := by
  obtain ⟨hi, d0, x, hR, hout, h1⟩ := hQ
  have hA : ∀ q, MerkleRead p units N tabs q → ¬ Arena q := fun q hq ↦ (hi.1 q (merkleRead_own hq)).1
  obtain ⟨t, ht, rfl | rfl⟩ := mem_pSteps hf
  · refine ⟨?_, t, ht, d0, x, x, hR, hout, ?_, by rw [pstep_snd]; exact h1, fun _ _ ↦ rfl⟩
    · obtain ⟨hk, hs⟩ := pstep_foot (cx := cx) (p := p) (Arena := Arena) (a := a) t (s.1, s.2 c)
      exact inv_of_read hi hk fun q hq ↦ hs q (merkleRead_not_hdrW hi hq) fun h ↦
        hA q hq (by rw [eq_add_of_inRange h]; exact hfa.2 _ h)
    · rcases hR with hR | hR
      · rcases rep_pstep hfa c t hR with h | h
        · exact .inr h.2.2.2
        · rw [h.2]; exact .inl hR
      · rw [pub_pstep hL _ c t hR]; exact .inr hR
  · obtain ⟨x', hR', h1', hx⟩ := step_repP hL hF hfa ht hR h1
    refine ⟨?_, t, ht, d0, x, x', hR, hout, hR', h1', hx⟩
    refine inv_of_read hi (cstep_kept cx p base uptr N cut Arena (fun _ ↦ a) c t (s.1, s.2 c)) fun q hq ↦
      (cstep_foot hL hfa.2 c t (s.1, s.2 c)).1 q (merkleRead_not_hdrW hi hq) (merkleRead_not_inBuilder hi hq)
        fun hB ↦ ?_
    rcases cstep_flagsBlk hL hfa.2 c t (s.1, s.2 c) hB with hB | ⟨i, hi', rfl⟩
    · exact hA q hq (by rw [eq_add_of_inRange hB.2]; exact (len_of_onceP hL hR hB.1).1.2 _ hB.2)
    · exact hA _ hq (hfa.2 i hi')

/-! ## The window -/

/-- **The window's readiness is a quiet start**, as `quiet_of_window`. -/
theorem quiet_of_windowP (hL : Layout p base uptr N cut Arena Free) {eff : Nat → List K → DataMem → DataMem}
    {aT : TransformArgs} {first0 wt : Nat} {blk blkR : Nat → List K}
    (hfirst : aT.firstRow = first0 * 2 ^ cx.sh.b) (hwt : aT.windowRows / 2 ^ cx.sh.b = wt) (hw0 : 0 < wt)
    (hw : wt ∣ first0) {d : DataMem}
    (h : (merkleJob p base units uptr N cut lh tabs Arena Free eff
      (MerklePreP cx p base uptr N cut Arena Free wt blk)).Ready aT.firstRow aT.windowRows cx.sh.b blkR d) :
    ∃ d0 x, RepP cx p base uptr N cut d0 Arena Free 0 (d, canonLs x.2) x ∧ Quiet x.2 := by
  dsimp only [SinkJob.Ready, merkleJob] at h
  obtain ⟨-, -, hpre⟩ := h
  rw [hwt] at hpre
  obtain ⟨-, d0, x, hR, -, hout⟩ := hpre 0 hw0
  rw [row_div hfirst 0, Nat.add_zero] at hout
  refine ⟨d0, x, hR, fun t ↦ ?_⟩
  by_cases ht : t / wt = first0 / wt
  · obtain ⟨h1, h2⟩ := window_of_div hw0 hw ht
    obtain ⟨-, d1, y, hRy, hy, -⟩ := hpre (t - first0) (by omega)
    rw [row_div hfirst, Nat.add_sub_cancel' h1] at hy
    exact .inl ((atStart_detP hL hRy hR (lt_of_atStartP hRy hy)).mp hy)
  · exact hout t ht

/-- **The run invariant holds at the window's start**, every claim at its first state. -/
theorem mqP_of_window (hL : Layout p base uptr N cut Arena Free) {eff : Nat → List K → DataMem → DataMem}
    {aT : TransformArgs} {first0 wt : Nat} {blk blkR : Nat → List K}
    (hfirst : aT.firstRow = first0 * 2 ^ cx.sh.b) (hwt : aT.windowRows / 2 ^ cx.sh.b = wt) (hw0 : 0 < wt)
    (hw : wt ∣ first0) {d : DataMem}
    (h : (merkleJob p base units uptr N cut lh tabs Arena Free eff
      (MerklePreP cx p base uptr N cut Arena Free wt blk)).Ready aT.firstRow aT.windowRows cx.sh.b blkR d) :
    MQP cx p base units uptr N cut lh tabs Arena Free first0 wt (d, l0) := by
  have hi : MerkleInv p base units uptr N cut lh tabs Arena Free d := by
    dsimp only [SinkJob.Ready, merkleJob] at h; exact h.1
  obtain ⟨d0, x, hR, hq⟩ := quiet_of_windowP hL hfirst hwt hw0 hw h
  exact ⟨hi, d0, x, repP_l0 hR hq first0, fun t _ ↦ hq t, fun c _ t h ↦ absurd h (held_l0 c t)⟩

/-- **`ReadySteps` for the enriched job**, on the window of `wt` blocks from task `first0`: the run invariant `MQP`
holds at the window's start, gives the sink's invariant, is kept by each step of `pSteps`, and each step keeps the
readiness of a claim on a range apart. -/
theorem pubReadySteps (hL : Layout p base uptr N cut Arena Free) (hF : ∀ q, InBuilder base uptr N cut q → ¬ Free q)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, Arena (a + BitVec.ofNat 64 i)) (hN : N = 2 ^ cx.sh.h)
    {eff : Nat → List K → DataMem → DataMem} {aT : TransformArgs} {first0 wt : Nat} {blk blkR : Nat → List K}
    (hfirst : aT.firstRow = first0 * 2 ^ cx.sh.b) (hwt : aT.windowRows / 2 ^ cx.sh.b = wt) (hw0 : 0 < wt)
    (hw : wt ∣ first0) :
    ReadySteps ((merkleJob p base units uptr N cut lh tabs Arena Free eff
      (MerklePreP cx p base uptr N cut Arena Free wt blk)).Ready aT.firstRow aT.windowRows cx.sh.b blkR)
      (MerkleInv p base units uptr N cut lh tabs Arena Free) l0
      (aT.claimReady (merkleJob p base units uptr N cut lh tabs Arena Free eff
      (MerklePreP cx p base uptr N cut Arena Free wt blk)) cx.sh.b)
      (pSteps cx p base uptr N cut Arena (fun _ ↦ a) first0) wt := by
  have hin : ∀ {c : Claim} {t : Nat}, c.stop ≤ wt → t ∈ Ctx.claimBlocks first0 c → t / wt = first0 / wt :=
    fun hc ht ↦ by
      obtain ⟨i, -, hi2, rfl⟩ := mem_claimBlocks ht
      exact div_window hw0 hw (by omega) (by omega)
  refine ⟨MQP cx p base units uptr N cut lh tabs Arena Free first0 wt,
    fun d hd ↦ mqP_of_window hL hfirst hwt hw0 hw hd, fun _ h ↦ h.1,
    fun c hc f hf s hQ ↦ ?_, fun c c' hc hc' hap f hf s hQ hr ↦ ?_⟩
  · obtain ⟨hi', t, ht, d0, x, x', -, hout, hR', h1', hx⟩ := mqP_next hL hF hfa hf hQ
    refine ⟨hi', d0, x', hR', fun t' ht' ↦ ?_, h1'⟩
    rw [hx t' fun e ↦ ht' (by rw [e]; exact hin hc ht)]
    exact hout t' ht'
  · obtain ⟨hi', t, ht, d0, x, x', hR, hout, hR', -, hx⟩ := mqP_next hL hF hfa hf hQ
    have htw := hin hc' ht
    obtain ⟨j', hj1, hj2, rfl⟩ := mem_claimBlocks ht
    have hi := hQ.1
    generalize liftStep c' f s = s' at hi' hR' ⊢
    obtain ⟨d, ls⟩ := s
    obtain ⟨d', ls'⟩ := s'
    dsimp only [TransformArgs.claimReady, merkleJob] at hr hi hi' ⊢
    intro i h1 h2
    obtain ⟨-, hfit, hxs, d1, y, hRy, hy, -⟩ := hr i h1 h2
    rw [row_div hfirst] at hy
    have hne : first0 + i ≠ first0 + j' := by unfold RangesApart at hap; omega
    have hx2 : AtStart (x'.2 (first0 + i)) := by
      rw [hx _ hne]; exact (atStart_detP hL hRy hR (lt_of_atStartP hRy hy)).mp hy
    have hlv := (inv_leaves hi').trans hN
    refine ⟨fun hd ↦ ?_, ?_, hxs, d0, x', repP_canon hR', by rw [row_div hfirst]; exact hx2, fun t' ht' ↦ ?_⟩
    · have := ((merkleDoneP_iff_at hL hR' hlv _).mp hd).2
      rw [row_div hfirst] at this
      exact this hx2
    · obtain ⟨a1, a2, a3, -, a5⟩ := (hfit : MerkleFits p cx.sh.b _ _ d)
      refine ⟨?_, a2, ?_, fun ho ↦ ?_, ?_⟩
      · rw [inv_rows hi']; rwa [inv_rows hi] at a1
      · rw [inv_leaves hi']; rwa [inv_leaves hi] at a3
      · have hlen : flagsLen p d' = cx.G0 := (len_of_onceP hL hR' ho).2
        rw [hlen, hlv, ← G0_mul cx, Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
      · rw [inv_cut hi']; rwa [inv_cut hi] at a5
    · have hwi : (first0 + i) / wt = first0 / wt := div_window hw0 hw (by omega) (by omega)
      rw [row_div hfirst, hwi] at ht'
      rw [hx t' fun e ↦ ht' (by rw [e]; exact htw)]
      exact hout t' ht'

end

end

#guard_axioms mqP_next
#guard_axioms pubReadySteps

end ProverAsm.Contract.Commit.Merkle
