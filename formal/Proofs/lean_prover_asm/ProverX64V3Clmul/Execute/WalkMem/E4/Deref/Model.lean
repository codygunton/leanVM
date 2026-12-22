module

public import ProverAsm.Model.Execute.Ops
public import ProverX64V3Clmul.Execute.WalkMem.E3.Set.Model
public import ProverAsm.Model.Segments.SerialInv
public import ProverAsm.Model.Execute.Emit

/-!
# The model's `Deref` step

`runOp`'s `Op::Deref { o1, o2, o3, mode }` (`ProverAsm.Model.Execute.runOp_deref`) in the order the
handler takes its checks:

- `a1 = fp + o1` against `MAX_CELLS` (`runOp_deref_oom`), then `read(a1)` and `p`'s upper limbs
  (`runOp_deref_wild`), else `runOp_deref_ok`;
- `a2` (`derefA2`): the pointer's log below `MAX_CELLS` plus `o2` in range (`derefA2_hit`), else the
  product `p · g^o2`'s log (`derefA2_far`, `derefA2_miss`), `WildPointer` without one
  (`gLogOr_some`, `gLogOr_none`);
- `a3 = fp + o3` (`cellAt_of_lt`, `cellAt_of_ge`), the mode's write (`derefMode`), the bumps of `a2`
  and `a3` (`derefBumps`);
- the counts (`runOp_deref_counts`): every count at most the highest, which rises by at most `3`
  (the read and the two bumps); the run's pc one more, the rest of the run and the Keccak states kept.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E4.Deref

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover
open ProverAsm.Model.Execute
open ProverX64V3Clmul.Execute.WalkMem.E3.Set (cellAt_of_lt cellAt_of_ge)

@[expose] public section

variable {T : Type} [GPowTable T]

/-- The bumps of `a2`, then `a3`: the machine after them. -/
def derefBumps (m : Mem T) (a2 a3 : Nat) : Mem T := ((m.bump a2).2.bump a3).2

/-- **`a1` out of range**: `OutOfMemory`. -/
theorem runOp_deref_oom (plan : Plan) (ks : Array KeccakState) (x : Mem T) (r : Run)
    (o1 o2 o3 : Nat) (mode : DerefMode) (h : maxCells ≤ r.fp + o1) :
    runOp plan ks x r (.deref o1 o2 o3 mode) = .error .outOfMemory := by
  rw [runOp_deref, cellAt_of_ge h]
  rfl

/-- **`p` not a base field element** (its upper limbs nonzero): `WildPointer`. -/
theorem runOp_deref_wild (plan : Plan) (ks : Array KeccakState) (x : Mem T) (r : Run)
    (o1 o2 o3 : Nat) (mode : DerefMode) (h : r.fp + o1 < maxCells)
    (hp : asBase (x.read (r.fp + o1)).1 = none) :
    runOp plan ks x r (.deref o1 o2 o3 mode) = .error (.wildPointer (x.read (r.fp + o1)).1) := by
  rw [runOp_deref, cellAt_of_lt h]
  simp only [bind, Except.bind, hp]
  rfl

/-- **`Deref`'s step**, `a1` in range and `p` a base field element `pAddr`: `a2`, `a3`, the mode's
write, the bumps, the pc one more. -/
theorem runOp_deref_ok (plan : Plan) (ks : Array KeccakState) (x : Mem T) (r : Run)
    (o1 o2 o3 : Nat) (mode : DerefMode) (h : r.fp + o1 < maxCells) {pAddr : K}
    (hp : asBase (x.read (r.fp + o1)).1 = some pAddr) :
    runOp plan ks x r (.deref o1 o2 o3 mode) =
      (derefA2 (x.read (r.fp + o1)).2.2 (x.read (r.fp + o1)).1 pAddr o2).bind fun q ↦
        (cellAt r.fp o3).bind fun a3 ↦
          (derefMode q.2 r q.1 a3 mode).map fun m ↦
            (derefBumps m q.1 a3, { r with pc := r.pc + 1 }, ks) := by
  rw [runOp_deref, cellAt_of_lt h]
  simp only [bind, Except.bind, hp, pure, Except.pure, derefBumps]
  rcases derefA2 (x.read (r.fp + o1)).2.2 (x.read (r.fp + o1)).1 pAddr o2 with _ | ⟨a2, m⟩
  · rfl
  · dsimp only
    rcases cellAt r.fp o3 with _ | a3
    · rfl
    · dsimp only
      rcases derefMode m r a2 a3 mode with _ | m' <;> rfl

/-! ## `a2` -/

/-- **The pointer's log in range**: `b + o2`. -/
theorem derefA2_hit {m m' : Mem T} {p : E} {pAddr : K} {o2 b : Nat}
    (h : m.gLogBelow pAddr maxCells = (some b, m')) (hb : b + o2 < maxCells) :
    derefA2 m p pAddr o2 = .ok (b + o2, m') := by
  simp only [derefA2, h, hb, ↓reduceIte]
  rfl

/-- **The pointer's log, `b + o2` out of range**: the product's log. -/
theorem derefA2_far {m m' : Mem T} {p : E} {pAddr : K} {o2 b : Nat}
    (h : m.gLogBelow pAddr maxCells = (some b, m')) (hb : maxCells ≤ b + o2) :
    derefA2 m p pAddr o2 = m'.gLogOr (pAddr * g ^ o2) maxCells (.wildPointer p) := by
  simp only [derefA2, h, show ¬ b + o2 < maxCells by omega, ↓reduceIte]

/-- **No log of the pointer**: the product's log. -/
theorem derefA2_miss {m m' : Mem T} {p : E} {pAddr : K} {o2 : Nat}
    (h : m.gLogBelow pAddr maxCells = (none, m')) :
    derefA2 m p pAddr o2 = m'.gLogOr (pAddr * g ^ o2) maxCells (.wildPointer p) := by
  simp only [derefA2, h]

/-- `g_log_below` found `k`. -/
theorem gLogOr_some {m m' : Mem T} {x : K} {bound k : Nat} {f : Fault}
    (h : m.gLogBelow x bound = (some k, m')) : m.gLogOr x bound f = .ok (k, m') := by
  simp only [Mem.gLogOr, h]
  rfl

/-- `g_log_below` found none: the fault. -/
theorem gLogOr_none {m m' : Mem T} {x : K} {bound : Nat} {f : Fault}
    (h : m.gLogBelow x bound = (none, m')) : m.gLogOr x bound f = .error f := by
  simp only [Mem.gLogOr, h]
  rfl

/-- **The row's second cell is `a2`**: `derefTarget` (the trace's) is the `a2` `derefA2` gives. -/
theorem derefTarget_eq {x m' : Mem T} {a1 o2 a2 : Nat} {pAddr : K}
    (hp : asBase (x.read a1).1 = some pAddr)
    (h : derefA2 (x.read a1).2.2 (x.read a1).1 pAddr o2 = .ok (a2, m')) :
    derefTarget x a1 o2 = a2 := by
  unfold derefTarget derefFrom
  simp only [hp]
  unfold derefA2 at h
  split at h
  · rename_i b m1 heq
    simp only [heq]
    split at h
    · rename_i hb
      simp only [hb, ↓reduceIte]
      exact (Prod.mk.inj (Except.ok.inj h)).1
    · rename_i hb
      simp only [hb, ↓reduceIte]
      unfold Mem.gLogOr at h
      split at h
      · rename_i k m2 heq2
        rw [heq2]
        exact (Prod.mk.inj (Except.ok.inj h)).1
      · exact absurd h (by simp)
  · rename_i m1 heq
    simp only [heq]
    unfold Mem.gLogOr at h
    split at h
    · rename_i k m2 heq2
      rw [heq2]
      exact (Prod.mk.inj (Except.ok.inj h)).1
    · exact absurd h (by simp)

/-! ## The counts -/

open ProverAsm.Model.Execute.Mem (CountsLe SameCounts)

theorem sameCounts_gLogBelow (m : Mem T) (x : K) (b : Nat) : SameCounts m (m.gLogBelow x b).2 :=
  SameCounts.refl m

theorem sameCounts_gLogOr {m m' : Mem T} {x : K} {b k : Nat} {f : Fault}
    (h : m.gLogOr x b f = .ok (k, m')) : SameCounts m m' := by
  unfold Mem.gLogOr at h
  split at h
  · rename_i heq
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
    have := congrArg Prod.snd heq
    simp only at this
    rw [← this]
    exact sameCounts_gLogBelow m x b
  · exact absurd h (by simp)

theorem sameCounts_derefA2 {m m' : Mem T} {p : E} {pAddr : K} {o2 a2 : Nat}
    (h : derefA2 m p pAddr o2 = .ok (a2, m')) : SameCounts m m' := by
  unfold derefA2 at h
  split at h
  · rename_i b m1 heq
    have h1 : SameCounts m m1 := by
      have := congrArg Prod.snd heq
      simp only at this
      rw [← this]
      exact sameCounts_gLogBelow m pAddr maxCells
    split at h
    · obtain ⟨-, rfl⟩ := Prod.mk.inj (Except.ok.inj h)
      exact h1
    · exact h1.trans (sameCounts_gLogOr h)
  · rename_i m1 heq
    have h1 : SameCounts m m1 := by
      have := congrArg Prod.snd heq
      simp only at this
      rw [← this]
      exact sameCounts_gLogBelow m pAddr maxCells
    exact h1.trans (sameCounts_gLogOr h)

omit [GPowTable T] in
theorem sameCounts_derefCell {m m' : Mem T} {a2 a3 : Nat} (h : m.derefCell a2 a3 = .ok m') :
    SameCounts m m' := by
  unfold Mem.derefCell at h
  split at h
  · exact Mem.sameCounts_put h
  · split at h
    · exact Mem.sameCounts_put h
    · cases h
      exact (Mem.sameCounts_linkTo m a2 a3).trans (Mem.sameCounts_linkTo _ a3 a2)

theorem sameCounts_derefMode {m m' : Mem T} {r : Run} {a2 a3 : Nat} {mode : DerefMode}
    (h : derefMode m r a2 a3 mode = .ok m') : SameCounts m m' := by
  cases mode
  · exact sameCounts_derefCell h
  · exact (SameCounts.refl m).trans (Mem.sameCounts_put (m := m.gNote (r.pc + 2)) h)
  · exact (SameCounts.refl m).trans (Mem.sameCounts_put (m := m.gNote r.fp) h)

omit [GPowTable T] in
theorem read_counts_le {m : Mem T} (h : m.CountsLe) (c : Nat) :
    (m.read c).2.2.counts ≤ m.counts + 1 := by
  rw [Mem.read_counts]
  have := h c
  omega

omit [GPowTable T] in
theorem bump_counts_le {m : Mem T} (h : m.CountsLe) (c : Nat) :
    (m.bump c).2.counts ≤ m.counts + 1 := by
  rw [Mem.bump_counts]
  have := h c
  omega

/-- **The counts after the mode's write**: from a machine with every count at most the highest, the
read of `a1`, `a2` and the mode's write keep that and raise the highest by at most `1`. -/
theorem mode_counts {x mA mM : Mem T} {r : Run} {a1 o2 a2 a3 : Nat} {pAddr : K}
    {mode : DerefMode} (hle : x.CountsLe)
    (hq : derefA2 (x.read a1).2.2 (x.read a1).1 pAddr o2 = .ok (a2, mA))
    (hm : derefMode mA r a2 a3 mode = .ok mM) : mM.CountsLe ∧ mM.counts ≤ x.counts + 1 := by
  have h2 : SameCounts (x.read a1).2.2 mM := (sameCounts_derefA2 hq).trans (sameCounts_derefMode hm)
  refine ⟨h2.countsLe (hle.read a1), ?_⟩
  rw [h2.2]
  exact read_counts_le hle a1

/-- **`Deref`'s step and the counts**: a step from a machine with every count at most the highest
keeps that, raises the highest by at most `3`, advances the pc and keeps the rest of the run and the
Keccak states. -/
theorem runOp_deref_counts {plan : Plan} {ks ks' : Array KeccakState} {x x' : Mem T} {r r' : Run}
    {o1 o2 o3 : Nat} {mode : DerefMode} (hle : x.CountsLe)
    (h : runOp plan ks x r (.deref o1 o2 o3 mode) = .ok (x', r', ks')) :
    x'.CountsLe ∧ x'.counts ≤ x.counts + 3 ∧ r' = { r with pc := r.pc + 1 } ∧ ks' = ks := by
  by_cases h1 : r.fp + o1 < maxCells
  swap
  · rw [runOp_deref_oom plan ks x r o1 o2 o3 mode (by omega)] at h
    exact absurd h (by simp)
  cases hp : asBase (x.read (r.fp + o1)).1 with
  | none =>
    rw [runOp_deref_wild plan ks x r o1 o2 o3 mode h1 hp] at h
    exact absurd h (by simp)
  | some pAddr =>
    rw [runOp_deref_ok plan ks x r o1 o2 o3 mode h1 hp] at h
    set m1 := (x.read (r.fp + o1)).2.2 with hm1
    have hle1 : m1.CountsLe := hle.read _
    have hc1 : m1.counts ≤ x.counts + 1 := read_counts_le hle _
    rcases hq : derefA2 m1 (x.read (r.fp + o1)).1 pAddr o2 with f | ⟨a2, m2⟩
    · rw [hq] at h
      exact absurd h (by simp [Except.bind])
    rw [hq] at h
    have h2 : SameCounts m1 m2 := sameCounts_derefA2 hq
    rcases ha3 : cellAt r.fp o3 with f | a3
    · rw [ha3] at h
      exact absurd h (by simp [Except.bind])
    rw [ha3] at h
    simp only [Except.bind, Except.map] at h
    rcases hmd : derefMode m2 r a2 a3 mode with f | m3
    · simp only [hmd] at h
      exact absurd h (by simp)
    simp only [hmd, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    have h3 : SameCounts m2 m3 := sameCounts_derefMode hmd
    have hle3 : m3.CountsLe := h3.countsLe (h2.countsLe hle1)
    have hle4 : (m3.bump a2).2.CountsLe := hle3.bump a2
    refine ⟨hle4.bump a3, ?_, rfl, rfl⟩
    have e3 : m3.counts = m1.counts := h3.2.trans h2.2
    have := bump_counts_le hle3 a2
    have := bump_counts_le hle4 a3
    unfold derefBumps
    omega

end

end ProverX64V3Clmul.Execute.WalkMem.E4.Deref
