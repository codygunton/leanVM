module

public import ProverAsm.Contract.Commit.MerklePublishReady

/-!
# The Merkle sink's job with the flags' publication apart: `Linearizable`

The steps of `pSteps` carry a label: the task, and whether the step is the allocation. An interleaving of the workers'
steps of `pSteps`, its allocations erased, is an interleaving of the workers' steps of the model (`erase_interleaving`).

- `simP`: under `RepP`, an allocation leaves the model's configuration, a claim's step makes the model's step.
- `simP_run`: so an interleaving ends in memory that represents the model's run of the erased labels, and the flags are
  allocated exactly if they were before or some step was on one of the tree's blocks. The last part holds only of runs
  from `RepP`.
- `sameP`: two memories of one configuration, the flags allocated in both or in neither, are `MerkleSame`. The
  configuration alone does not fix it: `Rep` and `Pub` share configurations.
- `pubLinearizable`: `Linearizable` for the enriched job on a window, up to `MerkleSame`, its effect the job's.
-/

namespace ProverAsm.Contract.Commit.Merkle

open NativeRustcX64 LeanVM.Parameters LeanVM.Semantics ProverAsm.Runtime ProverAsm.Runtime.MerkleInst
  ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Model.Merkle
  ProverAsm.Model.Merkle.Builder

@[expose] public section

open Classical

/-! ## Labels -/

/-- An interleaving's elements that `f` maps, mapped, are an interleaving of the lists' ones. -/
theorem interleaving_filterMap {α β : Type} {f : α → Option β} {ls : List (List α)} {ι : List α}
    (h : Interleaving ls ι) : Interleaving (ls.map (List.filterMap f)) (ι.filterMap f) := by
  induction h with
  | nil hall =>
    refine .nil fun l hl ↦ ?_
    obtain ⟨l', hl', rfl⟩ := List.mem_map.mp hl
    rw [hall l' hl']; rfl
  | @step ls ι i x rest hi _ ih =>
    have hg : (ls.map (List.filterMap f))[i]? = some ((x :: rest).filterMap f) := by
      rw [List.getElem?_map, hi]; rfl
    rw [List.map_set] at ih
    cases hx : f x with
    | some y =>
      rw [List.filterMap_cons_some hx] at hg ⊢
      exact .step i hg ih
    | none =>
      rw [List.filterMap_cons_none hx] at hg ⊢
      obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.mp hg
      rwa [← hget, List.set_getElem_self] at ih

/-- A claim's labels: for each of its tasks, the allocation (`true`) and `131` steps (`false`). -/
def pLabels (first : Nat) (c : Claim) : List (Nat × Bool) :=
  (claimTasks c).flatMap fun i ↦ (first + i, true) :: List.replicate 131 (first + i, false)

/-- The labels without the allocations. -/
def eraseP (ℓ : List (Nat × Bool)) : List Nat := ℓ.filterMap fun b ↦ if b.2 then none else some b.1

/-- **A claim's labels without the allocations are the model's.** -/
theorem eraseP_pLabels (first : Nat) (c : Claim) : eraseP (pLabels first c) = claimLabels first c := by
  have hn : ∀ (t n : Nat), eraseP (List.replicate n (t, false)) = List.replicate n t := fun t n ↦ by
    induction n with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ, List.replicate_succ, ← ih]; rfl
  unfold pLabels claimLabels
  induction claimTasks c with
  | nil => rfl
  | cons i l ih =>
    rw [List.flatMap_cons, List.flatMap_cons, ← ih, ← hn (first + i) 131]
    simp only [eraseP, List.filterMap_append]
    rfl

/-- The step of a label. -/
noncomputable def pStepOf (cx : Ctx) (p base : BitVec 64) (uptr : Nat → BitVec 64) (N cut : Nat)
    (Arena : BitVec 64 → Prop) (fa : DataMem → BitVec 64) (c : Claim) (b : Nat × Bool) :
    DataMem × MLoc → DataMem × MLoc :=
  if b.2 then pstep cx p Arena fa b.1 else cstep cx p base uptr N cut Arena fa c b.1

/-- A claim's labels, each with its claim. -/
def pPairs (first : Nat) (c : Claim) : List (Claim × (Nat × Bool)) := (pLabels first c).map (c, ·)

/-- **An interleaving of the workers' labels, the allocations erased, is one of the model's workers' labels.** -/
theorem erase_interleaving {first T : Nat} {cs : List Claim} {ι : List (Claim × (Nat × Bool))}
    (h : Interleaving ((List.range T).map fun w ↦ (cs.filter (·.worker == w)).flatMap (pPairs first)) ι) :
    Interleaving ((List.range T).map fun w ↦ (cs.filter (·.worker == w)).flatMap (claimLabels first))
      (eraseP (ι.map Prod.snd)) := by
  have h' := interleaving_filterMap (f := fun b : Nat × Bool ↦ if b.2 then none else some b.1)
    (Interleaving.map_of (f := Prod.snd) h)
  have e : ∀ l : List Claim, ((l.flatMap (pPairs first)).map Prod.snd).filterMap
      (fun b : Nat × Bool ↦ if b.2 then none else some b.1) = l.flatMap (claimLabels first) := fun l ↦ by
    induction l with
    | nil => rfl
    | cons c l ih =>
      rw [List.flatMap_cons, List.flatMap_cons, List.map_append, List.filterMap_append, ih, ← eraseP_pLabels]
      simp [pPairs, eraseP, Function.comp_def]
  simp only [List.map_map, Function.comp_def, e] at h'
  exact h'

/-- The workers' labels, interleaved, are a permutation of the claims'. -/
theorem pPairs_perm {first T c n : Nat} {cs : List Claim} (ht : Tiles T c n cs) {ι : List (Claim × (Nat × Bool))}
    (h : Interleaving ((List.range T).map fun w ↦ (cs.filter (·.worker == w)).flatMap (pPairs first)) ι) :
    ι.Perm (cs.flatMap (pPairs first)) := by
  refine h.perm.trans ?_
  show ((List.range T).flatMap fun w ↦ (cs.filter (·.worker == w)).flatMap (pPairs first)).Perm _
  rw [← List.flatMap_assoc]
  refine ((workers_perm cs T).flatMap_right _).trans ?_
  rw [List.filter_eq_self.mpr fun k hk ↦ by simpa using ht.worker_lt k hk]

/-- A claim's label is of one of its blocks. -/
theorem mem_pPairs {first : Nat} {c : Claim} {b : Claim × (Nat × Bool)} (h : b ∈ pPairs first c) :
    b.1 = c ∧ b.2.1 ∈ Ctx.claimBlocks first c := by
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp h
  obtain ⟨i, hi, hb⟩ := List.mem_flatMap.mp hb
  refine ⟨rfl, List.mem_map.mpr ⟨i, hi, ?_⟩⟩
  rcases List.mem_cons.mp hb with rfl | hb
  · rfl
  · rw [List.eq_of_mem_replicate hb]

section
variable {cx : Ctx} {p base units : BitVec 64} {uptr : Nat → BitVec 64} {N cut : Nat} {lh : LeafHasher}
  {tabs : List (BitVec 64 × List UInt8)} {Arena Free : BitVec 64 → Prop} {a : BitVec 64} {d0 : DataMem}
  {first : Nat}

/-- A claim's steps are its labels'. -/
theorem pSteps_eq (fa : DataMem → BitVec 64) (c : Claim) :
    pSteps cx p base uptr N cut Arena fa first c =
      (pLabels first c).map (pStepOf cx p base uptr N cut Arena fa c) := by
  simp [pSteps, pLabels, pStepOf, List.map_flatMap]

/-! ## The simulation -/

/-- **One step under `RepP`**, of claim `c` on its block, held by no other claim: the allocation leaves the model's
configuration, the claim's step makes the model's. The flags are then allocated exactly if they were or the block is
one of the tree's. -/
theorem simP (hL : Layout p base uptr N cut Arena Free) (hF : ∀ q, InBuilder base uptr N cut q → ¬ Free q)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, Arena (a + BitVec.ofNat 64 i)) {c : Claim} {b : Nat × Bool}
    (hb : b.1 ∈ Ctx.claimBlocks first c) {m : DataMem × (Claim → MLoc)} {x : MerkleConf}
    (hR : RepP cx p base uptr N cut d0 Arena Free first m x) (hfree : ∀ c', c' ≠ c → ¬ held (m.2 c') b.1) :
    RepP cx p base uptr N cut d0 Arena Free first
        (liftStep c (pStepOf cx p base uptr N cut Arena (fun _ ↦ a) c b) m) (if b.2 then x else cx.advStep b.1 x) ∧
      (OnceDone p (liftStep c (pStepOf cx p base uptr N cut Arena (fun _ ↦ a) c b) m).1 ↔
        OnceDone p m.1 ∨ b.1 < cx.G0) := by
  obtain ⟨t, b⟩ := b
  dsimp only at hb hfree ⊢
  -- with the flags not allocated, no claim holds a block of the tree
  have hcold : ¬ OnceDone p m.1 → t < cx.G0 → m.2 c t = none := fun ho ht ↦ by
    cases hc : m.2 c t with
    | none => rfl
    | some pc =>
      obtain ⟨-, hx, hn⟩ := (repP_run hR).1.1 c t pc hc
      exact absurd (hx ▸ atStart_of_cold hL hR ho ht) hn
  cases b with
  | true =>
    simp only [pStepOf, ↓reduceIte]
    rcases hR with hR | hR
    · rcases rep_pstep hfa c t hR with ⟨-, ht, -, h⟩ | ⟨h, e⟩
      · exact ⟨.inr h, iff_of_true (pub_facts hL h).1 (.inr ht)⟩
      · rw [e]
        refine ⟨.inl hR, .inl, fun h' ↦ h'.elim id fun ht ↦ Classical.byContradiction fun ho ↦ ?_⟩
        rcases h with h | h | h
        · exact ho h
        · omega
        · exact h (hcold ho ht)
    · rw [pub_pstep hL _ c t hR]
      exact ⟨.inr hR, iff_of_true (pub_facts hL hR).1 (.inl (pub_facts hL hR).1)⟩
  | false =>
    simp only [pStepOf, Bool.false_eq_true, ↓reduceIte]
    by_cases hG : cx.G0 ≤ t
    · obtain ⟨e, e'⟩ := cstep_out (fun _ ↦ a) c hG hR
      rw [e, e']
      exact ⟨hR, .inl, fun h ↦ h.elim id fun h ↦ by omega⟩
    have ht : t < cx.G0 := Nat.lt_of_not_le hG
    refine ⟨?_, iff_of_true ?_ (.inr ht)⟩
    · rcases hR with hR | hR
      · exact .inl (simulates hL (fun _ ↦ hfa) c t hb m.1 m.2 x hR hfree)
      · exact .inl (pub_cstep hL hF hb ht hR)
    · show OnceDone p (cstep cx p base uptr N cut Arena (fun _ ↦ a) c t (m.1, m.2 c)).1
      by_cases ho : OnceDone p m.1
      · exact cstep_once hL _ c t _ ho
      · have hs : ¬ Skip cx p Arena m.1 t := fun h ↦ h.elim hG fun h ↦ ho h.1
        rw [← cstep_pstep hL hfa c t (m.1, m.2 c)]
        refine cstep_once hL _ c t _ ?_
        unfold pstep preClaim
        rw [ite_eq_left ⟨hcold ho ht, hs⟩]; dsimp only; rw [ite_eq_right ho]
        exact initFlags_once _

/-- **The steps of claims whose blocks are apart, from `RepP`**: memory represents the model's run of the labels
without the allocations, and the flags are allocated exactly if they were or a step was on one of the tree's blocks. -/
theorem simP_run (hL : Layout p base uptr N cut Arena Free) (hF : ∀ q, InBuilder base uptr N cut q → ¬ Free q)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, Arena (a + BitVec.ofNat 64 i)) {cs : List Claim}
    (hap : Ctx.BlocksApart first cs) :
    ∀ (ℓ : List (Claim × (Nat × Bool))) (m : DataMem × (Claim → MLoc)) (x : MerkleConf),
      (∀ b ∈ ℓ, b.1 ∈ cs ∧ b.2.1 ∈ Ctx.claimBlocks first b.1) →
      RepP cx p base uptr N cut d0 Arena Free first m x →
      (∀ c', c' ∉ cs → ∀ c ∈ cs, ∀ t ∈ Ctx.claimBlocks first c, ¬ held (m.2 c') t) →
      RepP cx p base uptr N cut d0 Arena Free first
          (runSteps (ℓ.map fun b ↦ liftStep b.1 (pStepOf cx p base uptr N cut Arena (fun _ ↦ a) b.1 b.2)) m)
          (cx.runLabels (eraseP (ℓ.map Prod.snd)) x) ∧
        (OnceDone p
            (runSteps (ℓ.map fun b ↦ liftStep b.1 (pStepOf cx p base uptr N cut Arena (fun _ ↦ a) b.1 b.2)) m).1 ↔
          OnceDone p m.1 ∨ ∃ b ∈ ℓ, b.2.1 < cx.G0)
  | [], _, _, _, h, _ => ⟨h, by simp [runSteps]⟩
  | b :: ℓ, m, x, hℓ, h, hout => by
    obtain ⟨hc, ht⟩ := hℓ b List.mem_cons_self
    have hfree : ∀ c', c' ≠ b.1 → ¬ held (m.2 c') b.2.1 := fun c' hne hh ↦ by
      obtain ⟨pc, hpc⟩ := Option.isSome_iff_exists.mp hh
      by_cases hc' : c' ∈ cs
      · exact hap c' hc' b.1 hc hne b.2.1 ((repP_run h).1.1 c' b.2.1 pc hpc).1 ht
      · exact hout c' hc' b.1 hc b.2.1 ht hh
    obtain ⟨h1, h2⟩ := simP hL hF hfa ht h hfree
    obtain ⟨h3, h4⟩ := simP_run hL hF hfa hap ℓ _ _ (fun b hb ↦ hℓ b (List.mem_cons_of_mem _ hb)) h1
      fun c' hc' c hcs t htc hh ↦ by
        have hne : c' ≠ b.1 := fun e ↦ hc' (e ▸ hc)
        simp only [liftStep, hne, ↓reduceIte] at hh
        exact hout c' hc' c hcs t htc hh
    refine ⟨?_, ?_⟩
    · have e : cx.runLabels (eraseP ((b :: ℓ).map Prod.snd)) x =
          cx.runLabels (eraseP (ℓ.map Prod.snd)) (if b.2.2 then x else cx.advStep b.2.1 x) := by
        obtain ⟨c, t, b⟩ := b
        cases b <;> rfl
      rw [e]; exact h3
    · refine h4.trans ?_
      rw [h2]
      simp only [List.mem_cons, exists_eq_or_imp, or_assoc]

/-! ## The end -/

/-- The flags' allocation at two addresses of `Arena` is one renaming. -/
theorem initFlags_two (hL : Layout p base uptr N cut Arena Free) {a' : BitVec 64}
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, Arena (a + BitVec.ofNat 64 i))
    (hfa' : NoWrap a' cx.G0 ∧ ∀ i < cx.G0, Arena (a' + BitVec.ofNat 64 i)) (d : DataMem) :
    MerkleSame p Arena Free (initFlags cx p (fun _ ↦ a) d) (initFlags cx p (fun _ ↦ a') d) := by
  have hoff : ∀ {b q : BitVec 64}, (∀ i < cx.G0, Arena (b + BitVec.ofNat 64 i)) → ¬ Arena q →
      ¬ (q - b).toNat < cx.G0 := fun hb hq h ↦ hq (by rw [eq_add_of_inRange h]; exact hb _ h)
  refine ⟨fun q h1 _ h3 ↦ ?_, fun i hi hn ↦ ?_, fun i hi ↦ ?_, fun _ i hi ↦ ?_, fun _ ↦ ?_⟩
  · have h3' : ¬ (q - (p + BitVec.ofNat 64 mbFlagsPtr)).toNat < 8 := h3
    simp only [initFlags_get, h3', hoff hfa.2 h1, hoff hfa'.2 h1, ↓reduceIte]
  · have h1 : ¬ Arena (p + BitVec.ofNat 64 i) := (hL.hdr i hi).2.1
    have h3' : ¬ (p + BitVec.ofNat 64 i - (p + BitVec.ofNat 64 mbFlagsPtr)).toNat < 8 := fun h ↦
      hn ((ptrWord_hdr p hi).mp h)
    simp only [initFlags_get, h3', hoff hfa.2 h1, hoff hfa'.2 h1, ↓reduceIte]
  · rw [initFlags_ptr_mapped d hi, initFlags_ptr_mapped d hi]
  · rw [initFlags_len] at hi
    rw [initFlags_ptr, initFlags_ptr, init_flag hL hfa.2 d hi, init_flag hL hfa'.2 d hi]
  · exact iff_of_true (init_good hfa d).1 (init_good hfa' d).1

/-- **Memories of one configuration with the flags allocated in both or in neither are `MerkleSame`.** -/
theorem sameP (hL : Layout p base uptr N cut Arena Free) {d d' : DataMem} {ls ls' : Claim → MLoc} {x : MerkleConf}
    (h : RepP cx p base uptr N cut d0 Arena Free first (d, ls) x)
    (h' : RepP cx p base uptr N cut d0 Arena Free first (d', ls') x) (ho : OnceDone p d ↔ OnceDone p d') :
    MerkleSame p Arena Free d d' := by
  have hH : ∀ i < mbBytes, ¬ Arena (p + BitVec.ofNat 64 i) ∧ ¬ Free (p + BitVec.ofNat 64 i) :=
    fun i hi ↦ (hL.hdr i hi).2
  -- `Rep` with the flags allocated has a block begun, `Pub` none
  have hno : ∀ {d d' : DataMem} {ls ls' : Claim → MLoc}, Rep cx p base uptr N cut d0 Arena Free first (d, ls) x →
      Pub cx p base uptr N cut d0 Arena Free first (d', ls') x → ¬ OnceDone p d := fun hR hP hd ↦ by
    obtain ⟨t, ht, hs⟩ := (onceDone_iff hL.hdr hR).mp hd
    exact hs ((pub_facts hL hP).2.2.2.2 t ht)
  rcases h with h | h <;> rcases h' with h' | h'
  · exact merkleSame_of_rep hH ⟨ls, ls', x, h, h'⟩
  · exact absurd (ho.mpr (pub_facts hL h').1) (hno h h')
  · exact absurd (ho.mp (pub_facts hL h).1) (hno h' h)
  · obtain ⟨D, b, hb, -, hR, hS⟩ := h
    obtain ⟨D', b', hb', -, hR', hS'⟩ := h'
    exact hS.symm.trans ((initFlags_same hL hb (merkleSame_of_rep hH ⟨ls, ls', x, hR, hR'⟩)).trans
      ((initFlags_two hL hb hb' D').trans hS'))

/-- **`Linearizable` for the enriched job** on the window from task `first0`: the claims' steps are `pSteps`, their
effect is the job's block effect, and each interleaving from a ready window ends, up to `MerkleSame`, where the claims
run whole in index order end. -/
theorem pubLinearizable (hL : Layout p base uptr N cut Arena Free) (hF : ∀ q, InBuilder base uptr N cut q → ¬ Free q)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, Arena (a + BitVec.ofNat 64 i)) {aT : TransformArgs} {first0 wt : Nat}
    {blk blkR : Nat → List K} (hfirst : aT.firstRow = first0 * 2 ^ cx.sh.b)
    (hwt : aT.windowRows / 2 ^ cx.sh.b = wt) (hw0 : 0 < wt) (hw : wt ∣ first0) (T : Nat) :
    Linearizable ((merkleJob p base units uptr N cut lh tabs Arena Free (merkleEff cx p base uptr N cut Arena a)
      (MerklePreP cx p base uptr N cut Arena Free wt blk)).Ready aT.firstRow aT.windowRows cx.sh.b blkR)
      (MerkleSame p Arena Free) (pSteps cx p base uptr N cut Arena (fun _ ↦ a) first0) l0
      (claimEff (aT.blockEff (merkleJob p base units uptr N cut lh tabs Arena Free 
        (merkleEff cx p base uptr N cut Arena a)
        (MerklePreP cx p base uptr N cut Arena Free wt blk)) cx.sh.b)) T := by
  have hEff : ∀ c d, (runSteps (pSteps cx p base uptr N cut Arena (fun _ ↦ a) first0 c) (d, l0 c)).1 =
      claimEff (aT.blockEff (merkleJob p base units uptr N cut lh tabs Arena Free 
        (merkleEff cx p base uptr N cut Arena a)
        (MerklePreP cx p base uptr N cut Arena Free wt blk)) cx.sh.b) c d := fun c d ↦ by
    rw [pSteps_run hL hfa c]
    exact (claimEff_eq (units := units) (lh := lh) (tabs := tabs) (Free := Free) (wt := wt) (blk := blk) aT hfirst
      c d).symm
  refine ⟨hEff, fun c n cs ht ι hι d hd ↦ ⟨cs, List.Perm.refl cs, ?_⟩⟩
  obtain ⟨d0, x, hR0, hq⟩ := quiet_of_windowP hL hfirst hwt hw0 hw hd
  have hR := repP_l0 hR0 hq first0
  have hpre : cx.Pre x := by
    obtain ⟨-, B0, C, B, φ, hrun⟩ := repP_run hR
    exact pre_of_quiet hrun hq
  let F : Claim × (Nat × Bool) → DataMem × (Claim → MLoc) → DataMem × (Claim → MLoc) :=
    fun b ↦ liftStep b.1 (pStepOf cx p base uptr N cut Arena (fun _ ↦ a) b.1 b.2)
  have hF' : ∀ c, (pSteps cx p base uptr N cut Arena (fun _ ↦ a) first0 c).map (liftStep c) =
      (pPairs first0 c).map F := fun c ↦ by
    rw [pSteps_eq]; simp [pPairs, F, Function.comp_def]
  -- the interleaving's labels
  have hws : workerSteps (pSteps cx p base uptr N cut Arena (fun _ ↦ a) first0) T cs =
      ((List.range T).map fun w ↦ (cs.filter (·.worker == w)).flatMap (pPairs first0)).map (List.map F) := by
    simp only [workerSteps, List.map_map, Function.comp_def, List.map_flatMap, hF']
  rw [hws] at hι
  obtain ⟨ι', hι', rfl⟩ := Interleaving.of_map _ hι
  have hp := pPairs_perm ht hι'
  have hmem : ∀ b ∈ cs.flatMap (pPairs first0), b.1 ∈ cs ∧ b.2.1 ∈ Ctx.claimBlocks first0 b.1 := fun b hb ↦ by
    obtain ⟨c', hc', hb⟩ := List.mem_flatMap.mp hb
    obtain ⟨rfl, hb⟩ := mem_pPairs hb
    exact ⟨hc', hb⟩
  have hap := Ctx.blocksApart_of_tiles ht first0
  have hout : ∀ c', c' ∉ cs → ∀ c ∈ cs, ∀ t ∈ Ctx.claimBlocks first0 c, ¬ held ((d, l0).2 c') t :=
    fun c' _ _ _ t _ ↦ held_l0 c' t
  obtain ⟨h1, o1⟩ := simP_run hL hF hfa hap ι' (d, l0) x (fun b hb ↦ hmem b (hp.mem_iff.mp hb)) hR hout
  -- the claims run whole, in index order
  have hseq : runClaims (claimEff (aT.blockEff (merkleJob p base units uptr N cut lh tabs Arena Free 
        (merkleEff cx p base uptr N cut Arena a)
        (MerklePreP cx p base uptr N cut Arena Free wt blk)) cx.sh.b)) cs d =
      (runSteps ((cs.flatMap (pPairs first0)).map F) (d, l0)).1 := by
    rw [← runSteps_flatMap hEff cs d l0 ht.nodup fun _ _ ↦ rfl, List.map_flatMap]
    simp only [hF']
  obtain ⟨h2, o2⟩ := simP_run hL hF hfa hap (cs.flatMap (pPairs first0)) (d, l0) x hmem hR hout
  have hs2 : eraseP ((cs.flatMap (pPairs first0)).map Prod.snd) = cs.flatMap (claimLabels first0) := by
    clear hmem hseq h2 o2 hp h1 o1 hap hout hι hι' hws ht
    induction cs with
    | nil => rfl
    | cons c l ih =>
      rw [List.flatMap_cons, List.flatMap_cons, ← ih, ← eraseP_pLabels]
      simp [pPairs, eraseP, Function.comp_def]
  -- without the allocations the two are permutations of the model's labels
  have hpe := Ctx.labels_interleaving_perm ht (erase_interleaving hι')
  rw [Ctx.runLabels_perm_conf hpre hpe fun t ↦ by rw [hpe.count_eq]; exact Ctx.tiling_count ht t] at h1
  rw [hs2] at h2
  rw [hseq]
  refine sameP hL h1 h2 (o1.trans (Iff.trans ?_ o2.symm))
  exact or_congr Iff.rfl ⟨fun ⟨b, hb, h⟩ ↦ ⟨b, hp.mem_iff.mp hb, h⟩, fun ⟨b, hb, h⟩ ↦ ⟨b, hp.mem_iff.mpr hb, h⟩⟩

end

end

#guard_axioms erase_interleaving
#guard_axioms simP_run
#guard_axioms sameP
#guard_axioms pubLinearizable

end ProverAsm.Contract.Commit.Merkle
