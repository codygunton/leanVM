module

public import ProverAsm.Contract.Commit.MerklePublish
public import ProverAsm.Contract.Commit.MerkleComposes

/-!
# The Merkle sink's job with the flags' publication apart: its precondition

The enriched job is `merkleJob` with the same effect (`merkleEff`), invariant and `MerkleSame`, and the precondition
`MerklePreP`: `MerklePre` with `RepP` (`Rep`, or `Pub`: the flags allocated and no block begun) for `Rep`. `MerklePre`
and its users do not change.

- `atStart_detP`, `merkleDoneP_iff_at`, `len_of_onceP`: memory fixes the blocks begun, as for `Rep`.
- `pub_eff`: from `Pub`, a call's effect represents the model's absorb of its block.
- `merklePreP_same`, `merklePreP_congr`: the renaming keeps `MerklePreP`, and it reads only the job's bytes.
- `merkleJobP_steps`, `merkleP_composes`: the enriched job meets `SinkJob.Steps` and `SinkJob.Composes`.
-/

namespace ProverAsm.Contract.Commit.Merkle

open NativeRustcX64 LeanVM.Parameters LeanVM.Semantics ProverAsm.Runtime ProverAsm.Runtime.MerkleInst
  ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Model.Merkle
  ProverAsm.Model.Merkle.Builder

@[expose] public section

open Classical

/-- **A run's memory, the flags' publication apart**: it represents `x`, or the flags are allocated and no block of
the tree is begun. -/
def RepP (cx : Ctx) (p base : BitVec 64) (uptr : Nat → BitVec 64) (N cut : Nat) (d0 : DataMem)
    (Arena Free : BitVec 64 → Prop) (first : Nat) (m : DataMem × (Claim → MLoc)) (x : MerkleConf) : Prop :=
  Rep cx p base uptr N cut d0 Arena Free first m x ∨ Pub cx p base uptr N cut d0 Arena Free first m x

/-- **The enriched job's per-call precondition**: `MerklePre` with `RepP`. -/
def MerklePreP (cx : Ctx) (p base : BitVec 64) (uptr : Nat → BitVec 64) (N cut : Nat)
    (Arena Free : BitVec 64 → Prop) (wt : Nat) (blk : Nat → List K) (f : Nat) (xs : List K)
    (d : DataMem) : Prop :=
  xs = blk f ∧ ∃ d0 x, RepP cx p base uptr N cut d0 Arena Free 0 (d, canonLs x.2) x ∧
    AtStart (x.2 (f / 2 ^ cx.sh.b)) ∧
    ∀ t, t / wt ≠ f / 2 ^ cx.sh.b / wt → AtStart (x.2 t) ∨ x.2 t = .done

section
variable {cx : Ctx} {p base units : BitVec 64} {uptr : Nat → BitVec 64} {N cut : Nat} {lh : LeafHasher}
  {tabs : List (BitVec 64 × List UInt8)} {Arena Free : BitVec 64 → Prop} {a : BitVec 64} {d0 : DataMem}
  {first : Nat}

/-! ## What either representation fixes -/

/-- The tasks' places and the claims' states, and a run that reaches them. -/
theorem repP_run {m : DataMem × (Claim → MLoc)} {x : MerkleConf}
    (h : RepP cx p base uptr N cut d0 Arena Free first m x) :
    MerkleInst.Loc first m.2 x.2 ∧ ∃ B0 C B φ, cx.Run x B0 C B φ :=
  h.elim (fun h ↦ h.2.2.2.2) fun ⟨_, _, _, _, hR, _⟩ ↦ hR.2.2.2.2

/-- The claims' states with every task at its first step or done may be the claims' first ones. -/
theorem repP_l0 {d : DataMem} {ls : Claim → MLoc} {x : MerkleConf}
    (h : RepP cx p base uptr N cut d0 Arena Free first (d, ls) x) (hq : Quiet x.2) (first' : Nat) :
    RepP cx p base uptr N cut d0 Arena Free first' (d, l0) x := by
  rcases h with ⟨h1, h2, h3, h4, -, h6⟩ | ⟨D, a', ha, ho, ⟨h1, h2, h3, h4, -, h6⟩, hS⟩
  · exact .inl ⟨h1, h2, h3, h4, loc_l0 hq, h6⟩
  · exact .inr ⟨D, a', ha, ho, ⟨h1, h2, h3, h4, loc_l0 hq, h6⟩, hS⟩

/-- The claims' states may be the canonical ones. -/
theorem repP_canon {d : DataMem} {ls : Claim → MLoc} {x : MerkleConf}
    (h : RepP cx p base uptr N cut d0 Arena Free first (d, ls) x) :
    RepP cx p base uptr N cut d0 Arena Free 0 (d, canonLs x.2) x := by
  rcases h with h | ⟨D, a', ha, ho, hR, hS⟩
  · exact .inl (rep_canon h)
  · exact .inr ⟨D, a', ha, ho, rep_canon hR, hS⟩

/-- A task at its first step is one of the tree's. -/
theorem lt_of_atStartP {m : DataMem × (Claim → MLoc)} {x : MerkleConf}
    (h : RepP cx p base uptr N cut d0 Arena Free first m x) {t : Nat} (ht : AtStart (x.2 t)) : t < cx.G0 :=
  h.elim (fun h ↦ lt_of_atStart (d := m.1) (ls := m.2) h ht) fun ⟨_, _, _, _, hR, _⟩ ↦ lt_of_atStart hR ht

/-- The flags, once allocated, are `G0` bytes of `Arena`. -/
theorem len_of_onceP (hL : Layout p base uptr N cut Arena Free) {m : DataMem × (Claim → MLoc)} {x : MerkleConf}
    (h : RepP cx p base uptr N cut d0 Arena Free first m x) (ho : OnceDone p m.1) :
    FlagsIn p Arena m.1 ∧ flagsLen p m.1 = cx.G0 := by
  rcases h with h | h
  · exact ⟨⟨(h.2.2.2.1 ho).1, (h.2.2.2.1 ho).2.1⟩, (len_word hL.hdr h ((onceDone_iff hL.hdr h).mp ho)).2⟩
  · exact ⟨(pub_facts hL h).2.2.1, (pub_facts hL h).2.1⟩

/-- **A flag allocated reads whether its block is begun.** -/
theorem flag_of_onceP (hL : Layout p base uptr N cut Arena Free) {m : DataMem × (Claim → MLoc)} {x : MerkleConf}
    (h : RepP cx p base uptr N cut d0 Arena Free first m x) (ho : OnceDone p m.1) {t : Nat} (ht : t < cx.G0) :
    m.1.get? (flagsPtr p m.1 + BitVec.ofNat 64 t) = OutFlags x.2 t := by
  have hl := (len_of_onceP hL h ho).2
  rcases h with h | h
  · exact (h.2.2.2.1 ho).2.2 t (by rw [hl]; exact ht)
  · obtain ⟨-, -, -, hf, hs⟩ := pub_facts hL h
    rw [hf t ht]; simp [OutFlags, hs t ht]

/-- With no flags allocated, every block of the tree is at its first step. -/
theorem atStart_of_cold (hL : Layout p base uptr N cut Arena Free) {m : DataMem × (Claim → MLoc)} {x : MerkleConf}
    (h : RepP cx p base uptr N cut d0 Arena Free first m x) (ho : ¬ OnceDone p m.1) {t : Nat} (ht : t < cx.G0) :
    AtStart (x.2 t) :=
  h.elim (fun h ↦ Classical.byContradiction fun hs ↦ ho ((onceDone_iff hL.hdr h).mpr ⟨t, ht, hs⟩))
    fun h ↦ absurd (pub_facts hL h).1 ho

/-- **Memory fixes which blocks are at their first step.** -/
theorem atStart_detP (hL : Layout p base uptr N cut Arena Free) {first' : Nat} {d0' d : DataMem}
    {ls ls' : Claim → MLoc} {x x' : MerkleConf} (h : RepP cx p base uptr N cut d0 Arena Free first (d, ls) x)
    (h' : RepP cx p base uptr N cut d0' Arena Free first' (d, ls') x') {t : Nat} (ht : t < cx.G0) :
    AtStart (x.2 t) ↔ AtStart (x'.2 t) := by
  by_cases ho : OnceDone p d
  · have e := (flag_of_onceP hL h ho ht).symm.trans (flag_of_onceP hL h' ho ht)
    simp only [OutFlags, Option.some.injEq] at e
    by_cases h1 : AtStart (x.2 t) <;> by_cases h2 : AtStart (x'.2 t) <;> simp_all
  · exact iff_of_true (atStart_of_cold hL h ho ht) (atStart_of_cold hL h' ho ht)

/-- **A block is done exactly when its task is past its first step.** -/
theorem merkleDoneP_iff_at (hL : Layout p base uptr N cut Arena Free) {m : DataMem × (Claim → MLoc)} {x : MerkleConf}
    (h : RepP cx p base uptr N cut d0 Arena Free first m x) (hlv : mbLeaves p m.1 = 2 ^ cx.sh.h) (g : Nat) :
    MerkleDone p m.1 g ↔ g / 2 ^ cx.sh.b < cx.G0 ∧ ¬ AtStart (x.2 (g / 2 ^ cx.sh.b)) := by
  rcases h with h | h
  · exact merkleDone_iff_at (d := m.1) (ls := m.2) hL h hlv g
  · obtain ⟨-, hl, -, hf, hs⟩ := pub_facts hL h
    refine iff_of_false (fun ⟨_, h2, h3⟩ ↦ h3 ?_) fun h' ↦ h'.2 (hs _ h'.1)
    rw [hf _ (by rw [← hl]; exact h2)]; rfl

/-- **The site's renaming keeps either representation.** -/
theorem repP_of_same (hL : Layout p base uptr N cut Arena Free) (hF : ∀ q, InBuilder base uptr N cut q → ¬ Free q)
    {ls : Claim → MLoc} {x : MerkleConf} {d d' : DataMem} (hS : MerkleSame p Arena Free d d')
    (h : RepP cx p base uptr N cut d0 Arena Free first (d, ls) x) :
    RepP cx p base uptr N cut d0 Arena Free first (d', ls) x :=
  h.imp (rep_of_same hL hF hS) (pub_of_same hS)

/-- One memory has not both: `Rep` with the flags allocated has a block begun. -/
theorem rep_not_pub (hL : Layout p base uptr N cut Arena Free) {first' : Nat} {d0' d : DataMem} {ls ls' : Claim → MLoc}
    {x x' : MerkleConf} (h : Rep cx p base uptr N cut d0 Arena Free first (d, ls) x)
    (h' : Pub cx p base uptr N cut d0' Arena Free first' (d, ls') x') : False := by
  obtain ⟨t, ht, hs⟩ := (onceDone_iff hL.hdr h).mp (pub_facts hL h').1
  exact hs ((atStart_detP hL (.inl h) (.inr h') ht).mpr ((pub_facts hL h').2.2.2.2 t ht))

/-! ## A call from the published state -/

/-- **A claim's step keeps the flags allocated.** -/
theorem cstep_once (hL : Layout p base uptr N cut Arena Free) (fa : DataMem → BitVec 64) (c : Claim) (t : Nat)
    (s : DataMem × MLoc) (ho : OnceDone p s.1) :
    OnceDone p (cstep cx p base uptr N cut Arena fa c t s).1 := by
  unfold cstep
  split
  · exact (hdr_words (cx := cx) (Arena := Arena) (memStep_hdr hL _ _)).1.mpr ho
  · split
    · exact ho
    · rename_i hs
      have ht : t < cx.G0 := Nat.lt_of_not_le fun h ↦ hs (.inl h)
      have hg : FlagsIn p Arena s.1 ∧ flagsLen p s.1 = cx.G0 :=
        Classical.byContradiction fun h ↦ hs (.inr ⟨ho, .inr h⟩)
      refine (hdr_words (cx := cx) (Arena := Arena) (memStep_hdr hL _ _)).1.mpr ?_
      unfold claimMem
      rw [ite_eq_left ho]
      exact (hdr_words (cx := cx) (Arena := Arena) fun i hi ↦
        setFlag_hdr hL (hg.1.2 t (by rw [hg.2]; exact ht)) hi).1.mpr ho

/-- With the flags allocated, a claim's steps do not depend on the address given for them. -/
theorem steps_fa (hL : Layout p base uptr N cut Arena Free) (fa fa' : DataMem → BitVec 64) (c : Claim) :
    ∀ (ts : List Nat) (s : DataMem × MLoc), OnceDone p s.1 →
      runSteps (ts.map (cstep cx p base uptr N cut Arena fa c)) s =
        runSteps (ts.map (cstep cx p base uptr N cut Arena fa' c)) s := by
  intro ts
  induction ts with
  | nil => intro s _; simp only [List.map_nil]
  | cons t ts ih =>
    rintro ⟨d, l⟩ ho
    have h := cstep_once (cx := cx) hL fa' c t (d, l) ho
    simp only [List.map_cons, runSteps, cstep_fa ho fa fa' c t l]
    generalize cstep cx p base uptr N cut Arena fa' c t (d, l) = s at h ⊢
    exact ih s h

/-- **From `Pub`, the call's effect on a block represents the model's absorb of it.** The address `a` is not read. -/
theorem pub_eff (hL : Layout p base uptr N cut Arena Free) (hF : ∀ q, InBuilder base uptr N cut q → ¬ Free q)
    {d : DataMem} {x : MerkleConf} (h : Pub cx p base uptr N cut d0 Arena Free 0 (d, canonLs x.2) x) {β : Nat}
    (hβ : AtStart (x.2 β)) :
    Rep cx p base uptr N cut d0 Arena Free 0
      ((runSteps (Ctx.mStepsL (cstep cx p base uptr N cut Arena (fun _ ↦ a)) 0 (blockClaim β))
        (d, l0 (blockClaim β))).1, canonLs (fun t ↦ if t ∈ [β] then .done else x.2 t))
      (absorbAll cx.π cx.sh.b cx.rows [β] x.1, fun t ↦ if t ∈ [β] then .done else x.2 t) := by
  have hon := (pub_facts hL h).1
  obtain ⟨D, a', ha, ho, hR, hS⟩ := h
  have hlt := lt_of_atStart hR hβ
  have e1 : (runSteps (Ctx.mStepsL (cstep cx p base uptr N cut Arena (fun _ ↦ a')) 0 (blockClaim β))
      (initFlags cx p (fun _ ↦ a') D, l0 (blockClaim β))).1 =
      (runSteps (Ctx.mStepsL (cstep cx p base uptr N cut Arena (fun _ ↦ a')) 0 (blockClaim β))
        (D, l0 (blockClaim β))).1 := by
    obtain ⟨L, hs⟩ : ∃ L, pSteps cx p base uptr N cut Arena (fun _ ↦ a') 0 (blockClaim β) =
        pstep cx p Arena (fun _ ↦ a') (0 + β) :: L := ⟨_, by
      unfold pSteps claimTasks blockClaim; rw [Nat.add_sub_cancel_left]; rfl⟩
    have hk : ¬ Skip cx p Arena D β := fun h ↦ h.elim (Nat.not_le.mpr hlt) fun h ↦ ho h.1
    have hp : pstep cx p Arena (fun _ ↦ a') β (D, l0 (blockClaim β)) =
        (initFlags cx p (fun _ ↦ a') D, l0 (blockClaim β)) := by
      unfold pstep preClaim; rw [ite_eq_left ⟨rfl, hk⟩]; dsimp only; rw [ite_eq_right ho]
    have hp' : pstep cx p Arena (fun _ ↦ a') β (initFlags cx p (fun _ ↦ a') D, l0 (blockClaim β)) =
        (initFlags cx p (fun _ ↦ a') D, l0 (blockClaim β)) := by
      unfold pstep preClaim; dsimp only; rw [ite_eq_left (initFlags_once D), ite_self]
    rw [← pSteps_run hL ha, ← pSteps_run hL ha, hs, Nat.zero_add]
    simp only [runSteps, hp, hp']
  have hS' := eff_same hL hF ha 0 (blockClaim β) hS
  rw [e1] at hS'
  have e2 := congrArg Prod.fst
    (steps_fa (cx := cx) hL (fun _ ↦ a) (fun _ ↦ a') (blockClaim β) (claimLabels 0 (blockClaim β))
      (d, l0 (blockClaim β)) hon)
  exact rep_of_same hL hF (hS'.trans (by rw [Ctx.mStepsL, Ctx.mStepsL, e2]; exact MerkleSame.refl _))
    (eff_rep hL ha hR hβ)

/-- Memory whose flags, once allocated, are in `Arena`: a claim's effect keeps the sink's invariant. -/
theorem eff_inv_in (hL : Layout p base uptr N cut Arena Free)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, Arena (a + BitVec.ofNat 64 i)) (c : Claim)
    {d : DataMem} (hin : OnceDone p d → FlagsIn p Arena d)
    (hi : MerkleInv p base units uptr N cut lh tabs Arena Free d) :
    MerkleInv p base units uptr N cut lh tabs Arena Free
      (runSteps (Ctx.mStepsL (cstep cx p base uptr N cut Arena (fun _ ↦ a)) first c) (d, l0 c)).1 := by
  refine merkle_invFrameB hi (eff_kept cx p base uptr N cut Arena (fun _ ↦ a) first c d) fun q hq ↦
    eff_footB hL hfa.2 first c d q fun h ↦ hq ?_
  rcases h with h | h | h
  · exact .inl ⟨c, .inl h⟩
  · exact .inl ⟨c, .inr h⟩
  · refine .inr ⟨h, ?_⟩
    rcases eff_flagsBlk_cases hL hfa.2 first c d h with hB | ⟨i, hi', rfl⟩
    · rw [eq_add_of_inRange hB.2]; exact (hin hB.1).2 _ hB.2
    · exact hfa.2 i hi'

/-! ## The precondition -/

/-- `MerklePreP` is `MerklePre`, or `MerklePre` of memory with no flags allocated that the allocation takes to `d`. -/
theorem merklePreP_iff {wt : Nat} {blk : Nat → List K} {f : Nat} {xs : List K} {d : DataMem} :
    MerklePreP cx p base uptr N cut Arena Free wt blk f xs d ↔
      MerklePre cx p base uptr N cut Arena Free wt blk f xs d ∨
        ∃ (D : DataMem) (a' : BitVec 64), (NoWrap a' cx.G0 ∧ ∀ i < cx.G0, Arena (a' + BitVec.ofNat 64 i)) ∧
          ¬ OnceDone p D ∧ MerklePre cx p base uptr N cut Arena Free wt blk f xs D ∧
            MerkleSame p Arena Free (initFlags cx p (fun _ ↦ a') D) d := by
  constructor
  · rintro ⟨hxs, d0, x, hR | ⟨D, a', ha, ho, hR, hS⟩, h1, h2⟩
    · exact .inl ⟨hxs, d0, x, hR, h1, h2⟩
    · exact .inr ⟨D, a', ha, ho, ⟨hxs, d0, x, hR, h1, h2⟩, hS⟩
  · rintro (⟨hxs, d0, x, hR, h1, h2⟩ | ⟨D, a', ha, ho, ⟨hxs, d0, x, hR, h1, h2⟩, hS⟩)
    · exact ⟨hxs, d0, x, .inl hR, h1, h2⟩
    · exact ⟨hxs, d0, x, .inr ⟨D, a', ha, ho, hR, hS⟩, h1, h2⟩

/-- **The site's renaming keeps the enriched precondition.** -/
theorem merklePreP_same (hL : Layout p base uptr N cut Arena Free) (hF : ∀ q, InBuilder base uptr N cut q → ¬ Free q)
    {wt : Nat} {blk : Nat → List K} {f : Nat} {xs : List K} {d d' : DataMem} (h : MerkleSame p Arena Free d d')
    (hp : MerklePreP cx p base uptr N cut Arena Free wt blk f xs d) :
    MerklePreP cx p base uptr N cut Arena Free wt blk f xs d' := by
  obtain ⟨hxs, d0, x, hR, h1, h2⟩ := hp
  exact ⟨hxs, d0, x, repP_of_same hL hF h hR, h1, h2⟩

/-- The flags of memory the precondition holds of are in `Arena`. -/
theorem flagsIn_of_preP (hL : Layout p base uptr N cut Arena Free) {wt : Nat} {blk : Nat → List K} {f : Nat}
    {xs : List K} {d : DataMem} (h : MerklePreP cx p base uptr N cut Arena Free wt blk f xs d) (ho : OnceDone p d) :
    FlagsIn p Arena d := by
  obtain ⟨-, d0, x, hR, -⟩ := h
  exact (len_of_onceP hL hR ho).1

/-- **The enriched precondition reads only the sink's bytes and the flags' block.** -/
theorem merklePreP_congr (hL : Layout p base uptr N cut Arena Free) {wt : Nat} {blk : Nat → List K} {f : Nat}
    {xs : List K} {d d' : DataMem}
    (h : ∀ q, merkleJ p base units uptr N cut tabs q ∨ FlagsBlk p d q → d.get? q = d'.get? q)
    (hp : MerklePreP cx p base uptr N cut Arena Free wt blk f xs d) :
    MerklePreP cx p base uptr N cut Arena Free wt blk f xs d' := by
  rcases merklePreP_iff.mp hp with hp | ⟨D, a', ha, ho, hp, hS⟩
  · exact merklePreP_iff.mpr (.inl (merklePre_congr h hp))
  -- `D`, with `d'`'s bytes off the sink's
  let S : BitVec 64 → Prop := fun q ↦ ¬ merkleJ p base units uptr N cut tabs q
  have hD : ∀ q, merkleJ p base units uptr N cut tabs q → (patch D d' S).get? q = D.get? q := fun q hq ↦ by
    rw [get?_patch, ite_eq_right (show ¬ S q from not_not_intro hq)]
  have hD' : ∀ q, ¬ merkleJ p base units uptr N cut tabs q → (patch D d' S).get? q = d'.get? q := fun q hq ↦ by
    rw [get?_patch, ite_eq_left (show S q from hq)]
  have hJ : ∀ i < mbBytes, merkleJ p base units uptr N cut tabs (p + BitVec.ofNat 64 i) :=
    fun i hi ↦ merkleJ_hdr ⟨i, hi, rfl⟩
  have hi : ∀ q, (patch D d' S).get? q = D.get? q →
      (initFlags cx p (fun _ ↦ a') (patch D d' S)).get? q = (initFlags cx p (fun _ ↦ a') D).get? q := fun q hq ↦ by
    rw [initFlags_get, initFlags_get, hq]
  have hh : ∀ i < mbBytes, d'.get? (p + BitVec.ofNat 64 i) = d.get? (p + BitVec.ofNat 64 i) :=
    fun i hi ↦ (h _ (.inl (hJ i hi))).symm
  obtain ⟨o1, p1, l1, f1, -⟩ := hdr_words (cx := cx) (Arena := Arena) hh
  have hon := initFlags_once (cx := cx) (p := p) (fa := fun _ ↦ a') D
  obtain ⟨hin, hlen⟩ := init_good (p := p) ha D
  refine merklePreP_iff.mpr (.inr ⟨patch D d' S, a', ha, fun h' ↦ ho ?_, ?_, ?_⟩)
  · exact (hdr_words (cx := cx) (Arena := Arena) fun i hi ↦ hD _ (hJ i hi)).1.mp h'
  · exact merklePre_congr (fun q hq ↦ (hD q (hq.elim id fun hb ↦ absurd hb.1 ho)).symm) hp
  · refine ⟨fun q h1 h2 h3 ↦ ?_, fun i hi' hn ↦ ?_, fun i hi' ↦ ?_, fun _ i hi' ↦ ?_, fun _ ↦ ?_⟩
    · by_cases hq : merkleJ p base units uptr N cut tabs q
      · rw [hi q (hD q hq), hS.outside q h1 h2 h3]; exact h q (.inl hq)
      · rw [← hD' q hq, initFlags_get]
        have h3' : ¬ (q - (p + BitVec.ofNat 64 mbFlagsPtr)).toNat < 8 := h3
        have h4 : ¬ (q - (p + BitVec.ofNat 64 mbOnce)).toNat < 4 := fun h ↦ hq (.inr (.inr (inRange_once_F h)))
        have h8 : ¬ (q - (p + BitVec.ofNat 64 mbFlagsLen)).toNat < 8 := fun h ↦
          hq (.inr (.inr (inRange_mono h (by decide))))
        rw [ite_eq_right h4, ite_eq_right h8, ite_eq_right h3',
          ite_eq_right fun hr ↦ h1 (by rw [eq_add_of_inRange hr]; exact ha.2 _ hr)]
    · rw [hi _ (hD _ (hJ i hi')), hS.header i hi' hn]; exact (hh i hi').symm
    · have hb : mbFlagsPtr + i < mbBytes := by unfold mbFlagsPtr mbBytes; omega
      rw [hi _ (hD _ (hJ _ hb)), hS.ptrMapped i hi', hh _ hb]
    · rw [initFlags_len] at hi'
      have ho' := hS.once_iff.mp hon
      have hl : flagsLen p d = cx.G0 := hS.len_eq.symm.trans hlen
      rw [initFlags_ptr, init_flag hL ha.2 _ hi', p1, ← h _ (.inr ⟨ho', inRange_add (by rw [hl]; exact hi')⟩),
        ← hS.flags hon i (by rw [hlen]; exact hi'), initFlags_ptr, init_flag hL ha.2 _ hi']
    · exact iff_of_true (init_good ha _).1 (f1.mpr ((hS.flagsIn hon).mp hin))

/-! ## The job -/

/-- **The enriched job meets `SinkJob.Steps`.** From `Rep` it is `merkleJob_steps`. From `Pub`, the call is the first
of its dispatch to begin a block: no block is done before, only its own after. -/
theorem merkleJobP_steps {wt : Nat} {blk : Nat → List K} (hL : Layout p base uptr N cut Arena Free)
    (hF : ∀ q, InBuilder base uptr N cut q → ¬ Free q)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, Arena (a + BitVec.ofNat 64 i))
    (hN : N = 2 ^ cx.sh.h) (hFR : ∀ q, MerkleInst.F p q → ¬ MerkleRead p units N tabs q)
    (hlen : ∀ f, 8 * (blk f).length = 2 ^ cx.sh.b * lh.rowBytes) (hrb : 0 < lh.rowBytes) :
    (merkleJob p base units uptr N cut lh tabs Arena Free (merkleEff cx p base uptr N cut Arena a)
      (MerklePreP cx p base uptr N cut Arena Free wt blk)).Steps := by
  intro k f xs d hdvk hI hP hND hFit
  dsimp only [merkleJob] at hI hP hND hFit ⊢
  obtain ⟨hxs, d0, x, hR | hR, hβ, hout⟩ := hP
  · -- `Rep`: the job with `MerklePre`; every `MerklePreP` of `d` is one
    obtain ⟨h1, h2, h3⟩ := merkleJob_steps (lh := lh) (tabs := tabs) hL hfa hN hFR hlen hrb k f xs d hdvk hI
      ⟨hxs, d0, x, hR, hβ, hout⟩ hND hFit
    refine ⟨h1, h2, fun g ys hg hne ↦ ⟨(h3 g ys hg hne).1, (h3 g ys hg hne).2.1, fun hp ↦ ?_⟩⟩
    obtain ⟨hys, d1, y, hRy, hy⟩ := hp
    have hRy' := hRy.resolve_right fun h ↦ rep_not_pub hL hR h
    exact merklePreP_iff.mpr (.inl ((h3 g ys hg hne).2.2 ⟨hys, d1, y, hRy', hy⟩))
  subst hxs
  have hFit' : MerkleFits p k f (blk f).length d := hFit
  have hk : k = cx.sh.b := by
    have h1 := hFit'.1
    rw [hlen, inv_rows hI] at h1
    exact (Nat.pow_right_injective (le_refl 2) (Nat.eq_of_mul_eq_mul_right hrb h1)).symm
  subst hk
  have hlv : ∀ d, MerkleInv p base units uptr N cut lh tabs Arena Free d → mbLeaves p d = 2 ^ cx.sh.h :=
    fun _ h ↦ (inv_leaves h).trans hN
  have hR' := pub_eff (a := a) hL hF hR hβ
  have hI' : MerkleInv p base units uptr N cut lh tabs Arena Free
      (merkleEff cx p base uptr N cut Arena a f (blk f) d) :=
    eff_inv_in hL hfa _ (fun _ ↦ (pub_facts hL hR).2.2.1) hI
  have hdone := merkleDoneP_iff_at hL (.inr hR) (hlv d hI)
  have hdone' := merkleDone_iff_at hL hR' (hlv _ hI')
  have hne' : ∀ g, 2 ^ cx.sh.b ∣ g → g ≠ f → g / 2 ^ cx.sh.b ≠ f / 2 ^ cx.sh.b := fun g hg hne e ↦
    hne (by rw [← Nat.div_mul_cancel hg, e, Nat.div_mul_cancel hdvk])
  refine ⟨hI', fun g hg ↦ ?_, fun g ys hdg hne ↦ ⟨fun hnd hg' ↦ ?_, fun n hfg ↦ ?_, fun hpg ↦ ?_⟩⟩
  · obtain ⟨h1, h2⟩ := (hdone g).mp hg
    exact absurd ((pub_facts hL hR).2.2.2.2 _ h1) h2
  · obtain ⟨h1, h2⟩ := (hdone' g).mp hg'
    simp only [List.mem_singleton, hne' g hdg hne, ↓reduceIte] at h2
    exact hnd ((hdone g).mpr ⟨h1, h2⟩)
  · obtain ⟨a1, a2, a3, -, a5⟩ := (hfg : MerkleFits p cx.sh.b g n d)
    refine ⟨?_, a2, ?_, fun ho ↦ ?_, ?_⟩
    · rw [inv_rows hI']; rwa [inv_rows hI] at a1
    · rw [hlv _ hI']; rwa [hlv d hI] at a3
    · have hl : flagsLen p (merkleEff cx p base uptr N cut Arena a f (blk f) d) = cx.G0 :=
        (len_of_onceP hL (.inl hR') ho).2
      rw [hl, hlv _ hI', ← G0_mul cx, Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
    · rw [inv_cut hI']; rwa [inv_cut hI] at a5
  · obtain ⟨hys, d1, y, hRy, hγ, houty⟩ := hpg
    have hRy' := pub_eff (a := a) hL hF (hRy.resolve_left fun h ↦ rep_not_pub hL h hR)
      ((atStart_detP hL (.inr hR) hRy (lt_of_atStartP (.inr hR) hβ)).mp hβ)
    refine ⟨hys, d1, _, .inl hRy', ?_, fun t ht ↦ ?_⟩
    · simp only [List.mem_singleton, hne' g hdg hne, ↓reduceIte]; exact hγ
    · simp only [List.mem_singleton]
      split
      · exact .inr rfl
      · exact houty t ht

/-- **The enriched job composes**, as `merkle_composes`: only what concerns the precondition differs. -/
theorem merkleP_composes (hL : Layout p base uptr N cut Arena Free) (hF : ∀ q, InBuilder base uptr N cut q → ¬ Free q)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, Arena (a + BitVec.ofNat 64 i)) (wt : Nat) (blk : Nat → List K) :
    (merkleJob p base units uptr N cut lh tabs Arena Free (merkleEff cx p base uptr N cut Arena a)
      (MerklePreP cx p base uptr N cut Arena Free wt blk)).Composes
      (merkleJ p base units uptr N cut tabs) (merkleHeap p) := by
  have h := merkle_composes (units := units) (lh := lh) (tabs := tabs) hL hF hfa wt blk
  exact {
    refl := h.refl
    symm := h.symm
    writes := h.writes
    heap := h.heap
    mapped := h.mapped
    inv := h.inv
    invSame := h.invSame
    notDone := h.notDone
    notDoneSame := h.notDoneSame
    fits := h.fits
    fitsSame := h.fitsSame
    pre := fun _ _ h f xs hp ↦ merklePreP_congr hL (fun q hq ↦ h q (hq.imp id heapAt_merkleHeap.mpr)) hp
    preSame := fun _ _ h f xs hp ↦ merklePreP_same hL hF h hp
    step := fun G Fr f xs m e m' hp hG hFr h1 h2 ↦
      merkle_step hL hF hfa (J := merkleJ p base units uptr N cut tabs) (fun q hq ↦ merkleJ_hdr hq)
        (fun q hq ↦ merkleJ_builder hq) G Fr 0 (blockClaim (f / 2 ^ cx.sh.b)) m e m' (flagsIn_of_preP hL hp)
        (fun q hg ↦ ⟨(hG q hg).1, fun hb ↦ (hG q hg).2 (heapAt_merkleHeap.mpr hb)⟩)
        (fun q hf ↦ ⟨(hFr q hf).1, fun hb ↦ (hFr q hf).2 (heapAt_merkleHeap.mpr hb)⟩) h1 h2 }

end

end

#guard_axioms pub_eff
#guard_axioms merklePreP_same
#guard_axioms merklePreP_congr
#guard_axioms merkleJobP_steps
#guard_axioms merkleP_composes

end ProverAsm.Contract.Commit.Merkle
