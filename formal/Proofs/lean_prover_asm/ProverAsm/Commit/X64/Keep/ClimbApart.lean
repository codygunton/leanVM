module

public import ProverAsm.Commit.X64.Keep.ClimbNodes
public import ProverAsm.Contract.Commit.MerklePublishPre
public import ProverAsm.Runtime.MerkleInst.Complete
import ProverAsm.Heavy

/-!
# The climbs of two concurrent claims are apart

A fact of the model, at one state. Each claim is at a place of one of its tasks. A task that is claimed climbs its
block's nodes at the cut next (stage `0`), and a task at a node climbs its group next. The nodes of these two climbs are
apart, for two concurrent claims (`claims_apart`). The run's invariant (`Ctx.Run`, `Ctx.Inv`) gives it.

- `InGroup`: node `i` of level `j` is of group `g` of stage `s`, or an ancestor of it up to the level where the group
  arrives. `climbSet_group`: the nodes of a climb are these.
- `OpenGroup`: the group has not arrived, and at a stage after the first each group of its unit has arrived.
  - A task at a node holds its group (`held_of_node`), and a group that is held is available (`Inv.rng`).
  - The group of a task that is claimed is not begun (`claimed_of_run`), so it has not arrived (`Inv.rng`).
- `openGroup_apart`: two different open groups have no node in common.
  - Two groups of one stage are apart at each level, since they are aligned.
  - The levels of two stages meet only if the stages follow one another, and only at the level where the first arrives.
    A group there is the union of the arrived groups of its unit (`Ctx.avail`), and an open group has not arrived.

The three cases of two claims are: two blocks that are claimed (stage `0` twice), a climb against a block that is
claimed, and two climbs. The proof is the same for them, and only the reason that the two groups are different is not
(`taskNd_apart`).
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Runtime ProverAsm.Runtime.MerkleInst ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.Merkle ProverAsm.Model.Merkle

@[expose] public section

/-! ## Two open groups -/

/-- **Node `i` of level `j` is of the climb of group `g` of stage `s`**: a node of the group, or an ancestor of one up
to the level where the group arrives, or the root for a group that is a whole level. -/
def InGroup (sh : Shape) (s g j i : Nat) : Prop :=
  sh.L s ≤ j ∧ j ≤ sh.L s + sh.bandH s ∧ i / 2 ^ (sh.K s - (j - sh.L s)) = g

/-- **Group `g` of stage `s` is open**: it has not arrived, and at a stage after the first each group of its unit has
arrived. -/
def OpenGroup (cx : Ctx) (B : Nat → Bool) (φ : Nat → Nat → GS) (s g : Nat) : Prop :=
  cx.sh.IsStage s ∧ φ s g ≠ .arr ∧ (s ≠ 0 → cx.avail B φ s g)

section
variable {cx : Ctx} {B : Nat → Bool} {φ : Nat → Nat → GS} {s g s' g' j i : Nat}

/-- An open group has no node in common with an open group of a later stage. -/
theorem openGroup_apart_lt (h : OpenGroup cx B φ s g) (h' : OpenGroup cx B φ s' g') (hlt : s < s')
    (h1 : InGroup cx.sh s g j i) (h2 : InGroup cx.sh s' g' j i) : False := by
  obtain ⟨hs, hna, -⟩ := h
  obtain ⟨hs', -, hav⟩ := h'
  obtain ⟨-, hj2, hi⟩ := h1
  obtain ⟨hj3, -, hi'⟩ := h2
  have ht : ¬ cx.sh.Top s := hs' s hlt
  rw [Shape.bandH_not_top ht] at hj2
  have hL1 : cx.sh.L (s + 1) = cx.sh.L s + cx.sh.H s := Shape.L_succ s
  have hmono : cx.sh.L (s + 1) ≤ cx.sh.L s' := Shape.L_mono hlt
  -- the stages follow one another
  have e : s' = s + 1 := by
    refine Nat.le_antisymm (Nat.le_of_not_lt fun hlt2 ↦ ?_) hlt
    have hs1 : cx.sh.IsStage (s + 1) := fun t ht ↦ hs' t (Nat.lt_trans ht hlt2)
    have hp : 1 ≤ cx.sh.H (s + 1) := Shape.H_pos hs1 (hs' (s + 1) hlt2)
    have h3 : cx.sh.L (s + 1 + 1) ≤ cx.sh.L s' := Shape.L_mono hlt2
    have h4 : cx.sh.L (s + 1 + 1) = cx.sh.L (s + 1) + cx.sh.H (s + 1) := Shape.L_succ (s + 1)
    omega
  subst e
  have hK : cx.sh.K s - cx.sh.H s ≤ cx.sh.K (s + 1) := (Shape.K_succ_ge hs ht).1
  have d1 : cx.sh.K s - (j - cx.sh.L s) = cx.sh.K s - cx.sh.H s := by omega
  have d2 : cx.sh.K (s + 1) - (j - cx.sh.L (s + 1)) = cx.sh.K (s + 1) := by omega
  rw [d1] at hi
  rw [d2] at hi'
  -- the first group is one of the second's unit
  have hg : g / cx.sh.R s = g' := by
    rw [← hi, ← hi']
    unfold Shape.R
    rw [Nat.div_div_eq_div_mul, ← Nat.pow_add, Nat.add_sub_cancel' hK]
  have hav' : ∀ r < cx.sh.R s, φ s (g' * cx.sh.R s + r) = .arr := hav (Nat.succ_ne_zero s)
  have h3 := hav' (g % cx.sh.R s) (Nat.mod_lt _ (Shape.R_pos s))
  rw [← hg, Nat.div_add_mod'] at h3
  exact hna h3

/-- **Two different open groups have no node in common.** -/
theorem openGroup_apart (h : OpenGroup cx B φ s g) (h' : OpenGroup cx B φ s' g') (hne : ¬ (s = s' ∧ g = g'))
    (h1 : InGroup cx.sh s g j i) (h2 : InGroup cx.sh s' g' j i) : False := by
  rcases Nat.lt_trichotomy s s' with hl | rfl | hl
  · exact openGroup_apart_lt h h' hl h1 h2
  · exact hne ⟨rfl, h1.2.2.symm.trans h2.2.2⟩
  · exact openGroup_apart_lt h' h hl h2 h1

end

/-! ## The nodes of a task's next climb -/

/-- **The nodes of the next climb of task `t` at the place `pc`**, in the tree of `N` leaves with its nodes at `np`: the
block's for a task that is claimed, the group's for a task at a node, none at another place. -/
def taskNd (cx : Ctx) (np : BitVec 64) (N cut t : Nat) (pc : Option AbsorbPc) (q : BitVec 64) : Prop :=
  (∃ f rows, pc = some (.claimed f rows) ∧
      climbSet np N cut cut ((t * 2 ^ cx.sh.b) >>> cut) (2 ^ cx.sh.b >>> cut) q) ∨
    ∃ f lv F n, pc = some (.node f lv F n) ∧ climbSet np N cut lv F n q

/-- Each of these bytes is a node's of the tree. -/
theorem taskNd_node {cx : Ctx} {np : BitVec 64} {N cut t : Nat} {pc : Option AbsorbPc} {q : BitVec 64}
    (h : taskNd cx np N cut t pc q) : ∃ j i, InTree N cut j i ∧ InRange (nodeAddr np N cut j i) 32 q := by
  rcases h with ⟨_, _, -, j, i, hin, -, -, hr⟩ | ⟨_, _, _, _, -, j, i, hin, -, -, hr⟩ <;> exact ⟨j, i, hin, hr⟩

section
variable {cx : Ctx} {np : BitVec 64} {q : BitVec 64}

/-- **The nodes of the climb of a stage's group** (`climbSet`) are the group's (`InGroup`), for batches of four. -/
theorem climbSet_group (hl : cx.sh.lanes = 4) {s g : Nat} (hs : cx.sh.IsStage s)
    (hq : climbSet np (2 ^ cx.sh.h) cx.sh.c (cx.sh.L s) (g * 2 ^ cx.sh.K s) (2 ^ cx.sh.K s) q) :
    ∃ j i, InTree (2 ^ cx.sh.h) cx.sh.c j i ∧ InGroup cx.sh s g j i ∧
      InRange (nodeAddr np (2 ^ cx.sh.h) cx.sh.c j i) 32 q := by
  obtain ⟨j, i, hin, ⟨hj1, hj2⟩, ⟨hi1, hi2⟩, hr⟩ := hq
  have hb : (if 2 ^ cx.sh.K s = 2 ^ cx.sh.h >>> cx.sh.L s then Nat.log2 (2 ^ cx.sh.K s)
      else Builder.climbHeight 4 (2 ^ cx.sh.K s)) = cx.sh.bandH s := by
    by_cases ht : cx.sh.Top s
    · rw [ite_eq_left ((Ctx.top_iff hs).mpr ht), Nat.log2_two_pow, Shape.bandH_top ht]
    · rw [ite_eq_right fun h ↦ ht ((Ctx.top_iff hs).mp h), Shape.bandH_not_top ht]
      unfold Shape.H
      rw [hl]
  rw [hb] at hj2
  have hd1 : j - cx.sh.L s ≤ cx.sh.bandH s := by omega
  have hd : j - cx.sh.L s ≤ cx.sh.K s := Nat.le_trans hd1 (Ctx.bandH_le (cx := cx) s)
  refine ⟨j, i, hin, ⟨hj1, hj2, ?_⟩, hr⟩
  have e1 : (g * 2 ^ cx.sh.K s) >>> (j - cx.sh.L s) = g * 2 ^ (cx.sh.K s - (j - cx.sh.L s)) := by
    rw [Nat.shiftRight_eq_div_pow, pow_mul_div_pow hd]
  have e2 : (2 ^ cx.sh.K s) >>> (j - cx.sh.L s) = 2 ^ (cx.sh.K s - (j - cx.sh.L s)) := by
    rw [Nat.shiftRight_eq_div_pow, Nat.pow_div hd (by decide)]
  rw [e1] at hi1 hi2
  rw [e2] at hi2
  exact Nat.div_eq_of_lt_le hi1 (by rw [Nat.succ_mul]; exact hi2)

variable {x : MerkleConf} {B0 : Nat → Bool} {C : Nat → Nat} {B : Nat → Bool} {φ : Nat → Nat → GS}

/-- **The next climb of a task is of an open group**: the task holds the group, or the group is the task's block, not
begun. -/
theorem taskNd_group (hl : cx.sh.lanes = 4) (hR : cx.Run x B0 C B φ) {t : Nat} {pc : Option AbsorbPc}
    (hx : ∀ pc', pc = some pc' → x.2 t = pc') (hq : taskNd cx np (2 ^ cx.sh.h) cx.sh.c t pc q) :
    ∃ s g, OpenGroup cx B φ s g ∧ (φ s g = .held t ∨ (s = 0 ∧ g = t ∧ B t = false)) ∧
      ∃ j i, InTree (2 ^ cx.sh.h) cx.sh.c j i ∧ InGroup cx.sh s g j i ∧
        InRange (nodeAddr np (2 ^ cx.sh.h) cx.sh.c j i) 32 q := by
  rcases hq with ⟨f, rows, hpc, hq⟩ | ⟨f, lv, F, n, hpc, hq⟩
  · -- the block is not begun
    obtain ⟨-, hB, -, -⟩ := claimed_of_run hR (hx _ hpc)
    have hna : φ 0 t ≠ .arr := fun h ↦ by
      have h1 : B t = true := (hR.inv.rng 0 t (by rw [h]; exact GS.noConfusion)).2.2
      rw [hB] at h1
      cases h1
    have e1 : (t * 2 ^ cx.sh.b) >>> cx.sh.c = t * 2 ^ cx.sh.K 0 := by
      rw [Nat.shiftRight_eq_div_pow, pow_mul_div_pow cx.sh.c_le_b, Shape.K_zero]
    have e2 : (2 ^ cx.sh.b) >>> cx.sh.c = 2 ^ cx.sh.K 0 := by
      rw [Nat.shiftRight_eq_div_pow, Nat.pow_div cx.sh.c_le_b (by decide), Shape.K_zero]
    rw [e1, e2] at hq
    have hq : climbSet np (2 ^ cx.sh.h) cx.sh.c (cx.sh.L 0) (t * 2 ^ cx.sh.K 0) (2 ^ cx.sh.K 0) q := hq
    exact ⟨0, t, ⟨Shape.isStage_zero, hna, fun h ↦ absurd rfl h⟩, Or.inr ⟨rfl, rfl, hB⟩,
      climbSet_group hl Shape.isStage_zero hq⟩
  · -- the task holds the group
    obtain ⟨s, g, hh, -, rfl, rfl, rfl⟩ := held_of_node hR (hx _ hpc)
    obtain ⟨hs, -, ha⟩ := hR.inv.rng s g (by rw [hh]; exact GS.noConfusion)
    exact ⟨s, g, ⟨hs, by rw [hh]; exact GS.noConfusion, fun _ ↦ ha⟩, Or.inl hh, climbSet_group hl hs hq⟩

/-- **The next climbs of two tasks have no byte in common**, in one configuration of a run. -/
theorem taskNd_apart {p : BitVec 64} {uptr : Nat → BitVec 64} {Arena Free : BitVec 64 → Prop}
    (hL : Layout p np uptr (2 ^ cx.sh.h) cx.sh.c Arena Free) (hl : cx.sh.lanes = 4) (hR : cx.Run x B0 C B φ)
    {t t' : Nat} (hne : t ≠ t') {pc pc' : Option AbsorbPc} (hx : ∀ pc₁, pc = some pc₁ → x.2 t = pc₁)
    (hx' : ∀ pc₁, pc' = some pc₁ → x.2 t' = pc₁) (h1 : taskNd cx np (2 ^ cx.sh.h) cx.sh.c t pc q)
    (h2 : taskNd cx np (2 ^ cx.sh.h) cx.sh.c t' pc' q) : False := by
  obtain ⟨s, g, ho, hown, j, i, hin, hg, hr⟩ := taskNd_group hl hR hx h1
  obtain ⟨s', g', ho', hown', j', i', hin', hg', hr'⟩ := taskNd_group hl hR hx' h2
  -- the two nodes are one
  have hji : (j, i) = (j', i') := Classical.byContradiction fun hn ↦ by
    refine hL.node_apart j i j' i' hin hin' hn _ hr ?_
    rwa [← ProverAsm.Runtime.eq_add_of_inRange hr]
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hji
  -- a group that is held is begun
  have hbeg : ∀ {β τ : Nat}, φ 0 β = .held τ → B β = true := fun {β τ} h ↦
    (hR.inv.rng 0 β (by rw [h]; exact GS.noConfusion)).2.2
  refine openGroup_apart ho ho' (fun ⟨es, eg⟩ ↦ ?_) hg hg'
  subst es
  subst eg
  rcases hown with hh | ⟨e0, e1, hB⟩
  · rcases hown' with hh' | ⟨e0, e1, hB⟩
    · exact hne (GS.held.inj (hh.symm.trans hh'))
    · subst e0
      subst e1
      rw [hbeg hh] at hB
      cases hB
  · rcases hown' with hh' | ⟨-, e2, -⟩
    · subst e0
      subst e1
      rw [hbeg hh'] at hB
      cases hB
    · exact hne (e1.symm.trans e2)

/-- **The next climbs of two concurrent claims have no byte in common**, at one state `s` of the model, for a task of
each. -/
theorem claims_apart {p : BitVec 64} {uptr : Nat → BitVec 64} {N cut : Nat} {d0 : DataMem}
    {Arena Free : BitVec 64 → Prop} {first : Nat} {s : DataMem × (Claim → MLoc)}
    (hL : Layout p np uptr N cut Arena Free) (hN : N = 2 ^ cx.sh.h) (hc : cut = cx.sh.c) (hl : cx.sh.lanes = 4)
    (hR : RepP cx p np uptr N cut d0 Arena Free first s x) {c c' : Claim} (hcc : Concurrent c c') {t t' : Nat}
    (h1 : taskNd cx np N cut t (s.2 c t) q) (h2 : taskNd cx np N cut t' (s.2 c' t') q) : False := by
  subst hN
  subst hc
  obtain ⟨hloc, B0, C, B, φ, hrun⟩ := repP_run hR
  have hsome : ∀ {τ : Nat} {pc : Option AbsorbPc}, taskNd cx np (2 ^ cx.sh.h) cx.sh.c τ pc q →
      ∃ pc₁, pc = some pc₁ := fun h ↦ by
    rcases h with ⟨_, _, e, -⟩ | ⟨_, _, _, _, e, -⟩ <;> exact ⟨_, e⟩
  obtain ⟨pc, e⟩ := hsome h1
  obtain ⟨pc', e'⟩ := hsome h2
  -- the tasks are of ranges that are apart
  have hne : t ≠ t' := by
    obtain ⟨k, hk, ht⟩ := List.mem_map.mp (hloc.1 c t _ e).1
    obtain ⟨k', hk', ht'⟩ := List.mem_map.mp (hloc.1 c' t' _ e').1
    have ht : first + k = t := ht
    have ht' : first + k' = t' := ht'
    have hk := List.mem_range'_1.mp hk
    have hk' := List.mem_range'_1.mp hk'
    have h3 := hcc.2
    omega
  exact taskNd_apart hL hl hrun hne (fun _ h ↦ (hloc.1 c t _ h).2.1) (fun _ h ↦ (hloc.1 c' t' _ h).2.1) h1 h2

end

end

#guard_axioms openGroup_apart
#guard_axioms climbSet_group
#guard_axioms taskNd_group
#guard_axioms taskNd_apart
#guard_axioms claims_apart

end ProverAsm.Commit.X64.Keep
