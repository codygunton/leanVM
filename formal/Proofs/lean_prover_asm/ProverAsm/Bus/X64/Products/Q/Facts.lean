module

public import ProverAsm.Bus.X64.Products.RL.Facts
public import ProverAsm.Bus.X64.Products.Q.Cuts
public import ProverAsm.Bus.X64.Products.Ghosts

/-!
# `gkr::prove_products_with`: what `Q`'s cuts carry of the trees' states

`QTrees`: the three trees' `QuaternaryLayerState`s (their copies at `1808 + 104 t`, from `mc` on)
live: each tree's values (ghosts `218 + 3 t`, `219 + 3 t`: capacity and pointer, 24 bytes a value)
and its coarsened runs (`680 + 3 t`, `681 + 3 t`, 16 bytes a run); the groups are empty (capacity
`0`, the cut's word); each tree's values' length (`220 + 3 t`) no more than their capacity.

`treesLive_exit`, `valsFit_exit`: `QTrees` at the exit's leaf gives `RL`'s `TreesLive` at `rl`, and the
values within their capacity, under an edge whose ghosts `1700 + 10 t + i` are the words of `stOffs`
as the exit cut states them.
-/

namespace ProverAsm.Bus.X64.Products.Q

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Statement ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64

@[expose] public section

/-- **The trees' states live** at a cut of `Q` from `mc` on: tree `t`'s values and coarsened runs
(`RL.VecLive`), and its values' length (ghost `220 + 3 t`) no more than their capacity. -/
def QTrees (bk : BitVec 64 × Nat → Prop) (σ : RtState) (g : Nat → BitVec 64) : Prop :=
  ∀ t : Fin 3, RL.VecLive bk σ 24 (g (218 + 3 * t.val)) (g (219 + 3 * t.val)) ∧
    RL.VecLive bk σ 16 (g (680 + 3 * t.val)) (g (681 + 3 * t.val)) ∧
    (g (220 + 3 * t.val)).toNat ≤ (g (218 + 3 * t.val)).toNat

/-- **`QTrees` across a change of the runtime's live blocks** that keeps those `bk` allows. -/
theorem QTrees.keep {bk : BitVec 64 × Nat → Prop} {σ σ' : RtState} {g : Nat → BitVec 64}
    (h : QTrees bk σ g) (hl : ∀ b ∈ σ.live, bk b → b ∈ σ'.live) : QTrees bk σ' g := fun t =>
  let ⟨hv, hr, hn⟩ := h t
  ⟨hv.keep fun h0 hb => hl _ hb (hv.resolve_left h0).2,
    hr.keep fun h0 hb => hl _ hb (hr.resolve_left h0).2, hn⟩

/-- **`QTrees` under ghosts `g'`** that keep the trees' states' (218 to 226, 680 to 688). -/
theorem QTrees.carry {bk : BitVec 64 × Nat → Prop} {σ : RtState} {g g' : Nat → BitVec 64}
    (h : QTrees bk σ g) (hg : ∀ j, (218 ≤ j ∧ j < 227) ∨ (680 ≤ j ∧ j < 689) → g' j = g j) :
    QTrees bk σ g' := fun t => by
  have ht := t.isLt
  rw [hg (218 + 3 * t.val) (.inl ⟨by omega, by omega⟩), hg (219 + 3 * t.val) (.inl ⟨by omega, by omega⟩),
    hg (220 + 3 * t.val) (.inl ⟨by omega, by omega⟩), hg (680 + 3 * t.val) (.inr ⟨by omega, by omega⟩),
    hg (681 + 3 * t.val) (.inr ⟨by omega, by omega⟩)]
  exact h t

/-- The exit edge's ghosts of the trees' states: `1700 + 10 t + i` the cut's word at
`1808 + 104 t + stOffs[i]` (the values' capacity, pointer and length, the runs' capacity and pointer,
the groups' capacity `0` and dangling pointer `64`). -/
def ExitTrees (σ : List (Nat × Sym)) : Prop :=
  ∀ t : Fin 3, sv σ (1700 + 10 * t.val) = .var (218 + 3 * t.val) ∧
    sv σ (1701 + 10 * t.val) = .var (219 + 3 * t.val) ∧ sv σ (1702 + 10 * t.val) = .var (220 + 3 * t.val) ∧
    sv σ (1703 + 10 * t.val) = .var (680 + 3 * t.val) ∧
    sv σ (1704 + 10 * t.val) = .var (681 + 3 * t.val) ∧ sv σ (1707 + 10 * t.val) = .lit 0 ∧
    sv σ (1708 + 10 * t.val) = .lit 64

/-- The exit edge's ghosts (`Q/Walks/S`'s `okS8_0`): the round (RBX), and tree `t`'s state's words at
`1808 + 104 t + stOffs[i]` as the exit cut `fin 5157` states them. -/
def gsS8 : List (Nat × Src) :=
  (280, .reg .rbx) :: (List.range 3).flatMap fun t =>
    [(1700 + 10 * t, .lit (.var (218 + 3 * t))), (1701 + 10 * t, .lit (.var (219 + 3 * t))),
      (1702 + 10 * t, .lit (.var (220 + 3 * t))), (1703 + 10 * t, .lit (.var (680 + 3 * t))),
      (1704 + 10 * t, .lit (.var (681 + 3 * t))), (1705 + 10 * t, .lit (.var (682 + 3 * t))),
      (1706 + 10 * t, .lit width), (1707 + 10 * t, .lit (.lit 0)), (1708 + 10 * t, .lit (.lit 64))]

theorem exitTrees_gsS8 (S : SState) : ExitTrees (srcσ S gsS8) := by
  intro t
  fin_cases t <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **`TreesLive` at `rl`**: `QTrees` at the exit's leaf (its ghosts the environment's, its blocks
`bk`'s) and the exit edge's ghosts the trees' words (`ExitTrees`). -/
theorem treesLive_exit [Kraken.Labels] {bk : BitVec 64 × Nat → Prop} {σr : RtState} {env : Env}
    {σ : List (Nat × Sym)} (hσ : ExitTrees σ) (h : QTrees bk σr env.vars) :
    RL.TreesLive bk σr (gOf σ env) := fun t => by
  obtain ⟨e0, e1, -, e3, e4, e7, e8⟩ := hσ t
  obtain ⟨hv, hr, -⟩ := h t
  have hs : ∀ i, RL.stG (gOf σ env) t i = (sv σ (1700 + 10 * t.val + i)).eval env := fun _ => rfl
  refine ⟨?_, ?_, .inl ?_⟩
  · rw [hs, hs, show 1700 + 10 * t.val + 1 = 1701 + 10 * t.val by omega, e1, Nat.add_zero, e0]
    exact hv
  · rw [hs, hs, show 1700 + 10 * t.val + 3 = 1703 + 10 * t.val by omega,
      show 1700 + 10 * t.val + 4 = 1704 + 10 * t.val by omega, e3, e4]
    exact hr
  · rw [hs, show 1700 + 10 * t.val + 7 = 1707 + 10 * t.val by omega, e7]
    rfl

/-- **The values within their capacity at `rl`** (part b's `ValsFit`): `QTrees` at the exit's leaf and
the exit edge's ghosts the trees' words (`ExitTrees`). -/
theorem valsFit_exit [Kraken.Labels] {bk : BitVec 64 × Nat → Prop} {σr : RtState} {env : Env}
    {σ : List (Nat × Sym)} (hσ : ExitTrees σ) (h : QTrees bk σr env.vars) :
    ∀ t < 3, (RL.stG (gOf σ env) t 2).toNat ≤ (RL.stG (gOf σ env) t 0).toNat := fun t ht => by
  have e0 : sv σ (1700 + 10 * t) = .var (218 + 3 * t) := (hσ ⟨t, ht⟩).1
  have e2 : sv σ (1702 + 10 * t) = .var (220 + 3 * t) := (hσ ⟨t, ht⟩).2.2.1
  have h2 : (env.vars (220 + 3 * t)).toNat ≤ (env.vars (218 + 3 * t)).toNat := (h ⟨t, ht⟩).2.2
  show ((sv σ (1700 + 10 * t + 2)).eval env).toNat ≤ ((sv σ (1700 + 10 * t + 0)).eval env).toNat
  rw [show 1700 + 10 * t + 2 = 1702 + 10 * t by omega, Nat.add_zero, e0, e2]
  exact h2

end

end ProverAsm.Bus.X64.Products.Q
