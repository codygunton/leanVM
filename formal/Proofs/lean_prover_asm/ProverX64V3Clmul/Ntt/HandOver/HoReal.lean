module

public import ProverX64V3Clmul.Ntt.HandOver.HoTrampM
public import ProverAsm.Runtime.Placed
public import ProverAsm.Runtime.Late

/-!
# The hand-over's end in the real memory

The machine of a dispatch starts from the entry's memory with the claims' stacks at any legal place (`Placed`), and its END
speaks of that memory. `RunReal` is the same end in the real one, when the site's wait is over: without the placed stacks,
with the pool's counts (`EndMem`), and after whatever the pool's threads did (`Late`). It names no place, as the contract's
post must hold for all of them.

- `RtStep.late`: the runtime's step survives a late start;
- `HoEnd.real`: from the machine's END to `RunReal`, for a linearizable sink.
-/

namespace ProverX64V3Clmul.Ntt.HandOver.TrampH

open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters ProverAsm.Runtime
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit.TransformJobs
open ProverX64V3Clmul.Runtime.HandEnv ProverAsm.Runtime.EnvV2

@[expose] public section

section
variable [Host] {D : Disp}

/-- A live block has a first byte. -/
theorem live_self {rt : Runtime} {σ : RtState} {d : DataMem} (h : RtAt rt σ d) {b : BitVec 64 × Nat} (hb : b ∈ σ.live) :
    InRange b.1 b.2 b.1 := by
  have := (h.2.1.2.2 b hb).2.2.2.2.1
  simp [InRange]
  omega

/-- A live block's bytes are none of the runtime's. -/
theorem live_not_own {rt : Runtime} {σ : RtState} {d : DataMem} (h : RtAt rt σ d) {b : BitVec 64 × Nat} (hb : b ∈ σ.live)
    {q : BitVec 64} (hq : InRange b.1 b.2 q) : ¬ σ.own q := by
  have := h.2.1.1 b hb (q - b.1).toNat hq
  rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this

omit [Host] in
/-- A byte from which no block can come is data memory. -/
theorem mapped_of_not_rtMem {q : BitVec 64} {σ : RtState} {T : Nat} {lines : Nat → BitVec 64 × Nat} {d : DataMem}
    (h : ¬ RtMem σ T lines d q) : (d.get? q).isSome := by
  cases e : (d.get? q).isSome with
  | true => rfl
  | false => exact absurd (.inr (.inl (by rw [← Option.not_isSome, e]; rfl))) h

/-- **The runtime's step survives a late start.** -/
theorem _root_.ProverAsm.Runtime.RtStep.late (E : EntryAt D) {σ₁ σ₂ : RtState} {lines' : Nat → BitVec 64 × Nat}
    {d d' : DataMem}
    (hs : RtStep D.rt D.T D.tbs D.off D.σ D.lines σ₁ lines' D.m { D.m with dmem := d })
    (hk : KeptOff (RtMem D.σ D.T D.lines D.m.dmem) D.m.dmem d) (hl : Late D.rt D.T D.wp D.tbs σ₁ d σ₂ d') :
    RtStep D.rt D.T D.tbs D.off D.σ D.lines σ₂ lines' D.m { D.m with dmem := d' } := by
  obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := hs
  have un : ∀ q, (d.get? q).isNone → RtMem D.σ D.T D.lines D.m.dmem q := fun q hq ↦
    Classical.byContradiction fun hr ↦ not_isSome hq (hk q hr (mapped_of_not_rtMem hr))
  exact ⟨hl.rt, hl.tls r1 r2 fun q hq i hi ↦ (E.late ((lateFree_congr r7).1 hq)).2.2 i hi, r3,
    fun b hb hn ↦ hl.live ▸ r4 b hb hn, fun q hq ↦ (hl.own q hq).elim (r5 q) (un q),
    fun b hb hn ↦ r6 b (hl.live ▸ hb) hn, ⟨hl.threads.1.trans r7.1, hl.threads.2.trans r7.2⟩⟩

/-- **What a dispatch with a heap `H` and claims' effects `eff` leaves in the real memory `d`**, from the entry `D.m`: the claims
of a tiling, in some order and up to `Same`, but for `drain`'s stack, the pool's counter and counts, the scratches' cells, what
the pool's threads write (`LateFree`) and the memory that blocks come from, without the new blocks; the runtime's step; the
heap live, and where its blocks come from; the hole; the workers that started. -/
def RunReal (D : Disp) (eff : Claim → DataMem → DataMem) (Same : DataMem → DataMem → Prop)
    (H : DataMem → List (BitVec 64 × Nat)) (γ : Ghost) (d : DataMem) : Prop :=
  ∃ (cs π : List Claim) (e : DataMem) (lines' : Nat → BitVec 64 × Nat),
    Tiles D.T D.first D.job.tasks cs ∧ π.Perm cs ∧ Same e (runClaims eff π D.m.dmem) ∧
    SameOutside e d (fun q ↦ scratch D.m (D.S + drainFrame) q ∨ InRange (reg D.m .rdi + BitVec.ofNat 64 poolCounter) 8 q ∨
      Counts (reg D.m .rdi) q ∨ Cells D q ∨ LateFree D.σ D.wp D.T D.tbs q ∨
      (RtMem D.σ D.T D.lines D.m.dmem q ∧ ¬ NewLive D.σ γ.rt D.T D.lines lines' q)) ∧
    RtStep D.rt D.T D.tbs D.off D.σ D.lines γ.rt lines' D.m { D.m with dmem := d } ∧
    JobHeap γ.rt D.T D.tbs D.off lines' H d ∧
    (∀ b ∈ H d, b ∈ H D.m.dmem ∨ b ∉ D.σ.live ∨
      ∃ w < D.T, b = lineBlock (D.lines w) ∧ ∀ k < D.T, b ≠ lineBlock (lines' k)) ∧
    HoleKept D.m { D.m with dmem := d } ∧ KeptOff (RtMem D.σ D.T D.lines D.m.dmem) D.m.dmem d ∧
    Woken D.T D.wp D.σ.thr D.m.dmem d

/-- What the pool's threads write is of the bytes that no claim may touch, or a worker's number. -/
theorem lateFree_barred (E : EntryAt D) {q : BitVec 64} (h : LateFree D.σ D.wp D.T D.tbs q) : D.Barred q ∨ D.Id q := by
  rcases h with (h | ⟨i, -, hi, h⟩) | ⟨i, h0, hi, h⟩
  · exact .inl (.inl (.inr (.inr (.inr (.inr ⟨E.there.two, h⟩)))))
  · exact .inr (.inr ⟨E.idsOk, i, hi, by rw [E.idAt]; exact h⟩)
  · refine .inl (.inl (.inr (.inl ⟨E.there.two, .inr (.inl ?_)⟩)))
    have := (E.rt.2.1.2.2 _ E.there.live.2.1).2.1
    unfold NoWrap workerBytes at this
    unfold InRange workerBytes at *
    bv_omega

/-- **The hand-over's end in the real memory**, from the machine's END `HoPost` with every worker at rest: `d` is the memory when
the site's wait is over, `d'` the same after the pool's threads' late starts. The sink's steps are linearizable; `htr` takes a run
of the claims from the machine's start memory to the entry's, which differ on the placed stacks alone; `harr` says that no run
changes the workers' array. -/
theorem HoEnd.real {y : HoArgs} {R Place : BitVec 64 → Prop} {Loc : Type}
    {steps : Claim → List (DataMem × Loc → DataMem × Loc)} {l0 : Claim → Loc} {eff : Claim → DataMem → DataMem}
    {Pre : DataMem → Prop} {γ : Ghost} {M d d' : DataMem} {σ' : RtState} {j : Nat} (E : EntryAt D)
    (P : ProverAsm.Runtime.Placed D.S D.T D.stk D.σ D.m D.mem) (En : HEntry D y.J y.H R Place)
    (hsh : ∀ q, JobByte y.J y.H D.mem q → ¬ D.Barred q)
    (hlin : Linearizable Pre y.j.Same steps l0 eff D.T) (hpre : Pre D.mem)
    (htrans : ∀ a b c, y.j.Same a b → y.j.Same b c → y.j.Same a c)
    (htr : ∀ cs π, Tiles D.T D.first D.job.tasks cs → π.Perm cs → ∀ e₀, y.j.Same e₀ (runClaims eff π D.mem) →
      ∃ e, y.j.Same e (runClaims eff π D.m.dmem) ∧ SameOutside e e₀ fun q ↦ D.mem.get? q ≠ D.m.dmem.get? q)
    (harr : ∀ π e₀, y.j.Same e₀ (runClaims eff π D.mem) → ∀ q, InRange D.wp (workerBytes * D.T) q →
      e₀.get? q = D.mem.get? q)
    (h : HoPost D y steps l0 γ M) (hr : ∀ v < D.T, AtRest D.tbs D.off γ M v) (hd : EndMem D.S D.T D.stk D.m j M d)
    (hl : Late D.rt D.T D.wp D.tbs γ.rt d σ' d') : RunReal D eff y.j.Same y.H { γ with rt := σ' } d' := by
  obtain ⟨K, s, cs, ht, hran, hsi, hg, ⟨e₀, he₀, hso⟩, -, hH⟩ := h
  have E' := E.ok P
  obtain ⟨lines', htok, hstep, hnew, hhole, hkept⟩ := end_runtime (m := D.ent) E'.tls hsi hg hr
  obtain ⟨ι, hι, rfl⟩ := hran
  obtain ⟨π, hπ, hs⟩ := hlin.2 _ _ _ ht ι hι _ hpre
  replace he₀ := htrans _ _ _ he₀ hs
  obtain ⟨e, he, heo⟩ := htr cs π ht hπ e₀ he₀
  have hs₁ := hd.rtStep E P hstep
  have hk₁ : KeptOff (RtMem D.σ D.T D.lines D.m.dmem) D.m.dmem d := fun q hq hm ↦
    hd.mapped hm (hkept q (fun h' ↦ hq (P.rtMem h')) (P.mapped hm))
  have hs₂ := hs₁.late E hk₁ hl
  have thr := hs₁.2.2.2.2.2.2
  -- a byte that neither the wait's end nor a late start touches
  have keep : ∀ q, ¬ (∃ w < D.T, D.Stk w q) → ¬ Counts (reg D.m .rdi) q → (M.get? q).isSome → ¬ γ.rt.own q →
      ¬ LateFree D.σ D.wp D.T D.tbs q → d'.get? q = M.get? q := fun q h1 h2 hm ho hf ↦ by
    have e := hd.eq h1 h2
    refine (hl.same q fun h ↦ ?_).trans e
    rcases h with h | h | h
    · exact hf ((lateFree_congr thr).1 h)
    · exact ho h
    · exact not_isSome h (by rw [e]; exact hm)
  -- a block of the heap that was not in it, or was a line: its bytes come from the runtime's memory
  have src : ∀ b ∈ γ.rt.live, (b ∉ D.σ.live ∨ ∃ i < D.T, b = lineBlock (D.lines i)) → ∀ q, InRange b.1 b.2 q →
      RtMem D.σ D.T D.lines D.mem q := fun b hb ho q hq ↦ by
    rcases ho with ho | ⟨i, hi, rfl⟩
    · exact hstep.2.2.2.2.2.1 b hb ho q hq
    · exact .inr (.inr ⟨i, hi, hq⟩)
  have jobKeep : ∀ q, JobByte y.J y.H M q → d'.get? q = M.get? q := fun q hq ↦ by
    have key : ¬ D.Local q ∧ ¬ D.Barred q ∧ (M.get? q).isSome ∧ ¬ γ.rt.own q := by
      have old : JobByte y.J y.H D.mem q → ¬ RtMem D.σ D.T D.lines D.mem q →
          ¬ D.Local q ∧ ¬ D.Barred q ∧ (M.get? q).isSome ∧ ¬ γ.rt.own q := fun h1 h2 ↦
        ⟨En.job q h1, hsh q h1, hkept q h2 (mapped_of_not_rtMem h2), fun ho ↦ h2 (hstep.2.2.2.2.1 q ho)⟩
      rcases hq with hq | ⟨b, hb, hq⟩
      · exact old (.inl hq) fun h ↦ off_src (En.jrt q hq).1 (En.jrt q hq).2 (src_iff.2 h)
      · obtain ⟨l1, -, l3⟩ := hH b hb
        have hm : (M.get? q).isSome := live_mapped hg.1 l1 hq
        rcases l3 with l3 | l3
        · have hx := En.heap b l3
          exact old (.inr ⟨b, l3, hq⟩) fun h ↦ off_src (hx.2 q hq) (live_mapped E'.rt hx.1 hq) (src_iff.2 h)
        · have hx := src b l1 (l3.imp_right fun ⟨w, hw, h⟩ ↦ ⟨w, hw, (mem_lineTok.1 h).1⟩) q hq
          exact ⟨fun h ↦ E'.loc_src h (src_iff.2 hx), fun h ↦ (E'.bar q h).2.2.1 hx, hm, live_not_own hg.1 l1 hq⟩
    obtain ⟨h1, h2, h3, h4⟩ := key
    exact keep q (fun h ↦ h1 (.inl (.inl h))) (fun h ↦ h2 (.inl (.inl (counts_pool h)))) h3 h4 fun h ↦
      (lateFree_barred E h).elim h2 fun h ↦ h1 (.inr (.inl h))
  have eH : y.H d' = y.H M := (En.reads M d' fun p hp ↦ (jobKeep p hp).symm).symm
  have eH₀ : y.H D.mem = y.H D.m.dmem := En.reads _ _ fun p hp ↦ P.eq fun hs ↦ En.job p hp (.inl (.inl hs))
  have arr : ∀ q, InRange D.wp (workerBytes * D.T) q → d.get? q = D.m.dmem.get? q := fun q hq ↦ by
    obtain ⟨b1, -, b3, b4⟩ := E.bar q (.inl (.inr (.inl ⟨E.there.two, .inr (.inl hq)⟩)))
    have hns : ¬ ∃ w < D.T, D.Stk w q := P.off (mapped_of_not_rtMem b3) b1
    rw [hd.eq hns fun hc ↦ E.arr_pool hq (counts_pool hc), hso q ?_, harr π e₀ he₀ q hq, P.eq hns]
    rintro ((h' | h') | (h' | ⟨i, h0, hi, hw, h'⟩) | ⟨w, hw, h'⟩ | ⟨h', -⟩)
    · exact hns h'
    · exact b1 h'
    · exact E.arr_pool hq (ctr_pool h')
    · exact (E.prk h0 hi hw h').2.2.2 hq
    · exact b4 w hw h'
    · exact b3 (P.rtMem h')
  refine ⟨cs, π, e, lines', ht, hπ, he, fun q hq ↦ ?_, hs₂, fun b hb ↦ ?_, fun b hb ↦ ?_, fun q hq hn ↦ hl.hole q hq ?_,
    fun q hr hm ↦ hl.kept q (hk₁ q hr hm), ?_⟩
  · simp only [not_or, not_and, Classical.not_not] at hq
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hq
    -- a byte of a new block
    have nl : NewLive D.σ σ' D.T D.lines lines' q → RtMem D.σ D.T D.lines D.mem q ∧ (M.get? q).isSome ∧ ¬ γ.rt.own q ∧
        InWords K q := fun ⟨b, hb, ho, hn, hin⟩ ↦ by
      have hb' : b ∈ γ.rt.live := hl.live ▸ hb
      exact ⟨src b hb' ho q hin, live_mapped hg.1 hb' hin, live_not_own hg.1 hb' hin, b,
        (hnew b hb' ho).resolve_right fun ⟨i, hi, e⟩ ↦ hn i hi e, hin⟩
    have hns : ¬ ∃ w < D.T, D.Stk w q := fun hs ↦ (P.stk hs).2.elim h1 fun h' ↦
      E'.loc_src (.inl (.inl hs)) (src_iff.2 (nl (h6 (.inr (.inl h'.1)))).1)
    have hmo : (M.get? q).isSome ∧ ¬ γ.rt.own q := by
      by_cases hr : RtMem D.σ D.T D.lines D.m.dmem q
      · exact ⟨(nl (h6 hr)).2.1, (nl (h6 hr)).2.2.1⟩
      · exact ⟨hkept q (fun h ↦ hr (P.rtMem h)) (P.mapped (mapped_of_not_rtMem hr)),
          fun ho ↦ hr (P.rtMem (hstep.2.2.2.2.1 q ho))⟩
    rw [keep q hns h3 hmo.1 hmo.2 h5, hso q ?_]
    · exact heo q fun hne ↦ hne (P.eq hns)
    · rintro ((h' | h') | (h' | ⟨i, h0, hi, hw, h'⟩) | h' | ⟨h', hk⟩)
      · exact hns h'
      · exact h1 h'
      · exact h2 h'
      · exact h5 (E.prk h0 hi hw h').2.2.1
      · exact h4 h'
      · exact hk (nl (h6 (P.rtMem h'))).2.2.2
  · rw [eH] at hb
    obtain ⟨l1, l2, -⟩ := hH b hb
    have hlv : b ∈ σ'.live := hl.live ▸ l1
    refine ⟨hlv, fun p hp ↦ ⟨live_not_own hl.rt hlv hp, fun l hl' i hi hin ↦ ?_, fun w hw h4 ↦ ?_⟩⟩
    · have e : gotAddr l + BitVec.ofNat 64 i = p := by
        unfold InRange at hin
        bv_omega
      exact hl.rt.2.2.2.1 b hlv l hl' i hi (e ▸ hp)
    · rcases h4 with h4 | h4
      · exact (hs₂.2.1 w hw).2.2.2.2.2.2 p (.inl h4) b hlv hp
      · have hb' : lineBlock (lines' w) ∈ γ.tok w := by rw [htok w hw]; exact mem_lineTok.2 ⟨rfl, line_pos h4⟩
        exact l2 w hw (live_eq hg l1 (hg.2.1 w hw _ hb') hp h4 ▸ hb')
  · rw [eH] at hb
    obtain ⟨l1, l2, l3⟩ := hH b hb
    refine l3.imp (fun h ↦ eH₀ ▸ h) (Or.imp_right fun ⟨w, hw, h⟩ ↦ ⟨w, hw, (mem_lineTok.1 h).1, fun k hk e ↦ l2 k hk ?_⟩)
    rw [htok k hk]
    exact mem_lineTok.2 ⟨e, line_pos (q := b.1) (e ▸ live_self hg.1 l1)⟩
  · by_cases hs : ∃ w < D.T, D.Stk w q
    · rw [← Option.not_isSome, hd.1 q hs, Option.not_isSome]
      exact hn
    · have hc : ¬ Counts (reg D.m .rdi) q := fun hc ↦ (E.bar q (.inl (.inl (counts_pool hc)))).2.2.1 (.inr (.inl hn))
      rw [hd.eq hs hc]
      exact hhole q hq (by show (D.mem.get? q).isNone; rw [P.eq hs]; exact hn)
  · refine Woken.congr (e := D.m.dmem) (fun i hi k hk ↦ arr _ ?_) (thr.2 ▸ hl.woken)
    have := (E.rt.2.1.2.2 _ E.there.live.2.1).2.2.2.1
    unfold workerBytes at *
    simp only at this
    unfold InRange
    rw [show ∀ a b : BitVec 64, a + b - a = b from fun a b ↦ by bv_omega, BitVec.toNat_ofNat]
    have := Nat.mul_le_mul_left 24 (Nat.succ_le_of_lt hi)
    omega

end

end

#guard_axioms RtStep.late
#guard_axioms HoEnd.real

end ProverX64V3Clmul.Ntt.HandOver.TrampH
