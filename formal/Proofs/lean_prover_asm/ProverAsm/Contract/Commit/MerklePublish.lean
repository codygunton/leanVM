module

public import ProverAsm.Contract.Commit.MerklePre

/-!
# The flags' publication, a step of its own before the claim

`cstep` takes the flags' allocation and the block's claim as one step. The machine ends `Once::call` between them. This
module states the allocation alone (`pstep`) and the memory after it (`Pub`: the flags allocated and clear, no block
begun, which `Rep` excludes). Only the job with the publication apart (`MerklePublishPre`) uses them.

- `cstep_pstep`: `pstep` and then `cstep` is `cstep`, on any memory; `pSteps_run`: so is a claim's whole run with a
  `pstep` before each task's steps.
- `cstep_fa`: with the flags allocated, `cstep` does not depend on the address given for them.
- `pub_facts`: what `Pub` says of memory and of the tasks. `pub_of_same`: the site's renaming keeps it.
- `rep_pstep`: from `Rep`, `pstep` gives `Pub` of the same configuration if it allocates, else changes nothing.
  `pub_pstep`: from `Pub` it changes nothing.
- `pub_cstep`: from `Pub`, a claim's step of one of the tree's blocks gives `Rep` of the model's step.
  `pub_cstep_out`: a step past the tree's blocks changes nothing, nor does the model's.

The premises are the builder's layout (`Layout`), the builder off `Free`, and the flags' address: `G0` bytes of `Arena`
that do not wrap around. Not here: the run invariant, the claims' readiness, the interleavings and the machine's code.
-/

namespace ProverAsm.Contract.Commit.Merkle

open NativeRustcX64 LeanVM.Parameters LeanVM.Semantics ProverAsm.Runtime ProverAsm.Runtime.MerkleInst
  ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Model.Merkle
  ProverAsm.Model.Merkle.Builder

@[expose] public section

open Classical

/-- **The flags' allocation alone**, before the claim of task `t`: nothing when the claim holds `t`, when it skips `t`
(`Skip`) or when the flags are allocated (`preClaim`). The claims' state does not change. -/
noncomputable def pstep (cx : Ctx) (p : BitVec 64) (Arena : BitVec 64 → Prop) (fa : DataMem → BitVec 64) (t : Nat)
    (s : DataMem × MLoc) : DataMem × MLoc :=
  if s.2 t = none ∧ ¬ Skip cx p Arena s.1 t then (preClaim cx p fa s.1, s.2) else s

/-- A claim's steps with a `pstep` before each task's `131`. -/
noncomputable def pSteps (cx : Ctx) (p base : BitVec 64) (uptr : Nat → BitVec 64) (N cut : Nat)
    (Arena : BitVec 64 → Prop) (fa : DataMem → BitVec 64) (first : Nat) (c : Claim) :
    List (DataMem × MLoc → DataMem × MLoc) :=
  (claimTasks c).flatMap fun i ↦
    pstep cx p Arena fa (first + i) :: List.replicate 131 (cstep cx p base uptr N cut Arena fa c (first + i))

/-- **The flags allocated and no block begun**: memory that is, up to the site's renaming, the flags' allocation (at
some `a'`) on memory `D` that represents `x` with no flags allocated. -/
def Pub (cx : Ctx) (p base : BitVec 64) (uptr : Nat → BitVec 64) (N cut : Nat) (d0 : DataMem)
    (Arena Free : BitVec 64 → Prop) (first : Nat) (m : DataMem × (Claim → MLoc)) (x : MerkleConf) : Prop :=
  ∃ (D : DataMem) (a' : BitVec 64), (NoWrap a' cx.G0 ∧ ∀ i < cx.G0, Arena (a' + BitVec.ofNat 64 i)) ∧
    ¬ OnceDone p D ∧ Rep cx p base uptr N cut d0 Arena Free first (D, m.2) x ∧
    MerkleSame p Arena Free (initFlags cx p (fun _ ↦ a') D) m.1

section
variable {cx : Ctx} {p base : BitVec 64} {uptr : Nat → BitVec 64} {N cut : Nat} {d0 : DataMem}
  {Arena Free : BitVec 64 → Prop} {a : BitVec 64} {first : Nat}

/-! ## The allocation and then the claim -/

/-- The allocated flags are `G0` bytes of `Arena`. -/
theorem init_good (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, Arena (a + BitVec.ofNat 64 i)) (d : DataMem) :
    FlagsIn p Arena (initFlags cx p (fun _ ↦ a) d) ∧ flagsLen p (initFlags cx p (fun _ ↦ a) d) = cx.G0 := by
  refine ⟨?_, initFlags_len d⟩
  rw [FlagsIn, initFlags_ptr, initFlags_len]; exact hfa

/-- Each allocated flag is clear. -/
theorem init_flag (hL : Layout p base uptr N cut Arena Free) (ha : ∀ i < cx.G0, Arena (a + BitVec.ofNat 64 i))
    (d : DataMem) {i : Nat} (hi : i < cx.G0) :
    (initFlags cx p (fun _ ↦ a) d).get? (a + BitVec.ofNat 64 i) = some 0 := by
  rw [initFlags_get, ite_eq_right (arena_not_hdr hL (ha i hi) (by decide)),
    ite_eq_right (arena_not_hdr hL (ha i hi) (by decide)), ite_eq_right (arena_not_hdr hL (ha i hi) (by decide)),
    ite_eq_left (by rw [off_sub _ (Nat.lt_of_lt_of_le hi (Nat.le_trans (G0_le cx) (by decide)))]; exact hi)]

/-- After the allocation, no block of the tree is skipped. -/
theorem init_not_skip (hL : Layout p base uptr N cut Arena Free)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, Arena (a + BitVec.ofNat 64 i)) (d : DataMem) {t : Nat} (ht : t < cx.G0) :
    ¬ Skip cx p Arena (initFlags cx p (fun _ ↦ a) d) t := by
  rintro (h | ⟨-, h | h⟩)
  · omega
  · apply h
    unfold flagByte
    rw [initFlags_ptr, init_flag hL hfa.2 d ht]; rfl
  · exact h (init_good hfa d)

/-- **The allocation and then the claim's step is the claim's step**, on any memory and claim's state. -/
theorem cstep_pstep (hL : Layout p base uptr N cut Arena Free)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, Arena (a + BitVec.ofNat 64 i)) (c : Claim) (t : Nat)
    (s : DataMem × MLoc) :
    cstep cx p base uptr N cut Arena (fun _ ↦ a) c t (pstep cx p Arena (fun _ ↦ a) t s) =
      cstep cx p base uptr N cut Arena (fun _ ↦ a) c t s := by
  obtain ⟨d, l⟩ := s
  unfold pstep
  split
  · rename_i h
    obtain ⟨hl, hs⟩ := h
    dsimp only at hl hs ⊢
    unfold preClaim
    split
    · rfl
    · rename_i ho
      have ht : t < cx.G0 := Nat.lt_of_not_le fun h ↦ hs (.inl h)
      have e : claimMem cx p (fun _ ↦ a) (initFlags cx p (fun _ ↦ a) d) t = claimMem cx p (fun _ ↦ a) d t := by
        unfold claimMem; rw [ite_eq_left (initFlags_once d), ite_eq_right ho]
      simp only [cstep, hl]
      rw [ite_eq_right (init_not_skip hL hfa d ht), ite_eq_right hs, e]
  · rfl

/-- With the flags allocated, a claim's step does not depend on the address given for them. -/
theorem cstep_fa {d : DataMem} (ho : OnceDone p d) (fa fa' : DataMem → BitVec 64) (c : Claim) (t : Nat) (l : MLoc) :
    cstep cx p base uptr N cut Arena fa c t (d, l) = cstep cx p base uptr N cut Arena fa' c t (d, l) := by
  have e : claimMem cx p fa d t = claimMem cx p fa' d t := by
    unfold claimMem; rw [ite_eq_left ho, ite_eq_left ho]
  simp only [cstep, e]

/-- **A claim's run with the allocations apart is its run**, on any memory and claim's state. -/
theorem pSteps_run (hL : Layout p base uptr N cut Arena Free)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, Arena (a + BitVec.ofNat 64 i)) (c : Claim) (s : DataMem × MLoc) :
    runSteps (pSteps cx p base uptr N cut Arena (fun _ ↦ a) first c) s =
      runSteps (Ctx.mStepsL (cstep cx p base uptr N cut Arena (fun _ ↦ a)) first c) s := by
  have hn : ∀ (f g : DataMem × MLoc → DataMem × MLoc) (n : Nat) {s : DataMem × MLoc}, f (g s) = f s →
      runSteps (g :: List.replicate (n + 1) f) s = runSteps (List.replicate (n + 1) f) s := fun f g n s h ↦ by
    simp only [List.replicate_succ, runSteps, h]
  simp only [pSteps, Ctx.mStepsL, claimLabels, List.map_flatMap, List.map_replicate]
  induction claimTasks c generalizing s with
  | nil => rfl
  | cons i l ih =>
    simp only [List.flatMap_cons, runSteps_append]
    rw [ih]
    exact congrArg _ (hn _ _ 130 (cstep_pstep hL hfa c (first + i) s))

/-! ## The published state -/

/-- **What `Pub` says**: the flags are allocated, `G0` bytes of `Arena`, each clear, and every block of the tree is at
its first step. -/
theorem pub_facts (hL : Layout p base uptr N cut Arena Free) {m : DataMem × (Claim → MLoc)} {x : MerkleConf}
    (h : Pub cx p base uptr N cut d0 Arena Free first m x) :
    OnceDone p m.1 ∧ flagsLen p m.1 = cx.G0 ∧ FlagsIn p Arena m.1 ∧
      (∀ i < cx.G0, m.1.get? (flagsPtr p m.1 + BitVec.ofNat 64 i) = some 0) ∧ ∀ t < cx.G0, AtStart (x.2 t) := by
  obtain ⟨D, a', ha, ho, hR, hS⟩ := h
  have hon := initFlags_once (cx := cx) (p := p) (fa := fun _ ↦ a') D
  obtain ⟨hin, hlen⟩ := init_good (p := p) ha D
  refine ⟨hS.once_iff.mp hon, by rw [← hS.len_eq]; exact hlen, (hS.flagsIn hon).mp hin, fun i hi ↦ ?_, fun t ht ↦ ?_⟩
  · rw [← hS.flags hon i (by rw [hlen]; exact hi), initFlags_ptr]; exact init_flag hL ha.2 D hi
  · exact Classical.byContradiction fun hs ↦ ho ((onceDone_iff hL.hdr hR).mpr ⟨t, ht, hs⟩)

/-- **The site's renaming keeps `Pub`.** -/
theorem pub_of_same {d d' : DataMem} {ls : Claim → MLoc} {x : MerkleConf} (hS : MerkleSame p Arena Free d d')
    (h : Pub cx p base uptr N cut d0 Arena Free first (d, ls) x) :
    Pub cx p base uptr N cut d0 Arena Free first (d', ls) x := by
  obtain ⟨D, a', ha, ho, hR, hS'⟩ := h
  exact ⟨D, a', ha, ho, hR, hS'.trans hS⟩

/-- A step that changes nothing of its claim's view changes nothing. -/
theorem liftStep_self {c : Claim} {f : DataMem × MLoc → DataMem × MLoc} {m : DataMem × (Claim → MLoc)}
    (h : f (m.1, m.2 c) = (m.1, m.2 c)) : liftStep c f m = m := by
  simp only [liftStep, h]
  exact Prod.ext rfl (funext fun c' ↦ by by_cases e : c' = c <;> simp [e])

/-- **From a representation, the allocation publishes or changes nothing**: `Pub` of the same configuration when the
flags are not allocated, the block is the tree's and the claim does not hold it. -/
theorem rep_pstep (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, Arena (a + BitVec.ofNat 64 i)) (c : Claim) (t : Nat)
    {m : DataMem × (Claim → MLoc)} {x : MerkleConf} (hR : Rep cx p base uptr N cut d0 Arena Free first m x) :
    (¬ OnceDone p m.1 ∧ t < cx.G0 ∧ m.2 c t = none ∧ Pub cx p base uptr N cut d0 Arena Free first
        (liftStep c (pstep cx p Arena (fun _ ↦ a) t) m) x) ∨
      ((OnceDone p m.1 ∨ cx.G0 ≤ t ∨ m.2 c t ≠ none) ∧ liftStep c (pstep cx p Arena (fun _ ↦ a) t) m = m) := by
  by_cases ho : OnceDone p m.1
  · refine .inr ⟨.inl ho, liftStep_self ?_⟩
    unfold pstep preClaim; dsimp only; rw [ite_eq_left ho, ite_self]
  by_cases ht : cx.G0 ≤ t
  · refine .inr ⟨.inr (.inl ht), liftStep_self ?_⟩
    unfold pstep; exact ite_eq_right fun h ↦ h.2 (.inl ht)
  by_cases hl : m.2 c t = none
  · refine .inl ⟨ho, by omega, hl, ?_⟩
    have hs : ¬ Skip cx p Arena m.1 t := fun h ↦ h.elim ht fun h ↦ ho h.1
    have e : pstep cx p Arena (fun _ ↦ a) t (m.1, m.2 c) = (initFlags cx p (fun _ ↦ a) m.1, m.2 c) := by
      unfold pstep preClaim; rw [ite_eq_left ⟨hl, hs⟩]; dsimp only; rw [ite_eq_right ho]
    have e' : liftStep c (pstep cx p Arena (fun _ ↦ a) t) m = (initFlags cx p (fun _ ↦ a) m.1, m.2) := by
      simp only [liftStep, e]
      exact Prod.ext rfl (funext fun c' ↦ by by_cases e : c' = c <;> simp [e])
    rw [e']
    exact ⟨m.1, a, hfa, ho, hR, MerkleSame.refl _⟩
  · refine .inr ⟨.inr (.inr hl), liftStep_self ?_⟩
    unfold pstep; exact ite_eq_right fun h ↦ hl h.1

/-- **Once published, the allocation changes nothing**, by any claim, for any task. -/
theorem pub_pstep (hL : Layout p base uptr N cut Arena Free) (fa : DataMem → BitVec 64) (c : Claim) (t : Nat)
    {m : DataMem × (Claim → MLoc)} {x : MerkleConf} (h : Pub cx p base uptr N cut d0 Arena Free first m x) :
    liftStep c (pstep cx p Arena fa t) m = m := by
  refine liftStep_self ?_
  unfold pstep preClaim; dsimp only; rw [ite_eq_left (pub_facts hL h).1, ite_self]

/-- While published, no claim holds a block of the tree. -/
theorem pub_free (hL : Layout p base uptr N cut Arena Free) {m : DataMem × (Claim → MLoc)} {x : MerkleConf}
    (h : Pub cx p base uptr N cut d0 Arena Free first m x) (c : Claim) {t : Nat} (ht : t < cx.G0) :
    m.2 c t = none := by
  have hs := (pub_facts hL h).2.2.2.2 t ht
  obtain ⟨D, a', -, -, hR, -⟩ := h
  cases hc : m.2 c t with
  | none => rfl
  | some pc =>
    obtain ⟨-, hx, hn⟩ := hR.2.2.2.2.1.1 c t pc hc
    exact absurd (hx ▸ hs) hn

/-- **The claim consumes the published state**: from `Pub`, a claim's step of one of its blocks, one of the tree's,
represents the model's step of it. Its own address `a` for the flags is not read. -/
theorem pub_cstep (hL : Layout p base uptr N cut Arena Free) (hF : ∀ q, InBuilder base uptr N cut q → ¬ Free q)
    {c : Claim} {t : Nat} (hc : t ∈ Ctx.claimBlocks first c) (ht : t < cx.G0) {m : DataMem × (Claim → MLoc)}
    {x : MerkleConf} (h : Pub cx p base uptr N cut d0 Arena Free first m x) :
    Rep cx p base uptr N cut d0 Arena Free first
      (liftStep c (cstep cx p base uptr N cut Arena (fun _ ↦ a) c t) m) (cx.advStep t x) := by
  have hfree := fun c' ↦ pub_free hL h c' ht
  have ho := (pub_facts hL h).1
  obtain ⟨d, ls⟩ := m
  obtain ⟨D, a', ha, hoD, hR, hS⟩ := h
  dsimp only at hfree ho hR hS
  -- the step on `D`, which allocates the flags at `a'`, represents the model's
  have hR' := simulates (d0 := d0) (first := first) hL (fa := fun _ ↦ a') (fun _ ↦ ha) c t hc D ls x hR
    fun c' _ hh ↦ by simp [held, hfree c'] at hh
  -- it is the step on the allocated flags
  have hs : ¬ Skip cx p Arena D t := fun h ↦ h.elim (Nat.not_le.mpr ht) fun h ↦ hoD h.1
  have e1 : cstep cx p base uptr N cut Arena (fun _ ↦ a') c t (initFlags cx p (fun _ ↦ a') D, ls c) =
      cstep cx p base uptr N cut Arena (fun _ ↦ a') c t (D, ls c) := by
    rw [← cstep_pstep hL ha c t (D, ls c)]
    unfold pstep preClaim; rw [ite_eq_left ⟨hfree c, hs⟩]; dsimp only; rw [ite_eq_right hoD]
  -- and that is, up to the renaming, the step on `d`
  obtain ⟨e2, hS', -⟩ := cstep_same hL hF ha c t (ls c) hS fun _ ↦ init_good ha D
  rw [e1] at e2 hS'
  simp only [liftStep] at hR' ⊢
  rw [cstep_fa ho (fun _ ↦ a) (fun _ ↦ a') c t (ls c), ← e2]
  exact rep_of_same hL hF hS' hR'

/-- **Past the tree's blocks nothing changes**: from `Pub`, neither the claim's step nor the model's. -/
theorem pub_cstep_out (fa : DataMem → BitVec 64) (c : Claim) {t : Nat} (ht : cx.G0 ≤ t)
    {m : DataMem × (Claim → MLoc)} {x : MerkleConf} (h : Pub cx p base uptr N cut d0 Arena Free first m x) :
    liftStep c (cstep cx p base uptr N cut Arena fa c t) m = m ∧ cx.advStep t x = x := by
  obtain ⟨D, a', -, -, hR, -⟩ := h
  have hd : x.2 t = .done := by
    obtain ⟨-, -, -, -, -, B0, C, B, φ, hrun⟩ := hR
    exact hrun.outside t ht
  refine ⟨liftStep_self ?_, Ctx.advStep_done hd⟩
  unfold cstep; dsimp only
  cases hc : m.2 c t with
  | none => dsimp only; exact ite_eq_left (.inl ht)
  | some pc =>
    obtain ⟨-, hx, -⟩ := hR.2.2.2.2.1.1 c t pc hc
    obtain rfl : pc = .done := hx.symm.trans hd
    simp only [memStep]
    rw [← hc, setAt_self]

end

end

#guard_axioms cstep_pstep
#guard_axioms pSteps_run
#guard_axioms pub_facts
#guard_axioms rep_pstep
#guard_axioms pub_cstep
#guard_axioms pub_cstep_out

end ProverAsm.Contract.Commit.Merkle
