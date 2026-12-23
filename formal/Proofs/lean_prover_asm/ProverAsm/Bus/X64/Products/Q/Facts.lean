module

public import ProverAsm.Bus.X64.Products.RL.Facts
public import ProverAsm.Bus.X64.Products.Q.Cuts
public import ProverAsm.Bus.X64.Products.Ghosts

/-!
# `gkr::prove_products_with`: what `Q`'s cuts carry of the trees' states

`QTrees`: the three trees' `QuaternaryLayerState`s (their copies at `1808 + 104 t`, from `mc` on)
live: each tree's values (ghosts `218 + 3 t`, `219 + 3 t`: capacity and pointer, 24 bytes a value)
and its coarsened runs (`680 + 3 t`, `681 + 3 t`, 16 bytes a run); the groups are empty (capacity
`0`, the cut's word).

`treesLive_exit`: `QTrees` at the exit's leaf gives `RL`'s `TreesLive` at `rl`, under an edge whose
ghosts `1700 + 10 t + i` are the words of `stOffs` as the exit cut states them.
-/

namespace ProverAsm.Bus.X64.Products.Q

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Statement ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64

@[expose] public section

/-- **The trees' states live** at a cut of `Q` from `mc` on: tree `t`'s values and coarsened runs
(`RL.VecLive`). -/
def QTrees (σ0 : RtState) (m0 : MachineData) (a : ProductsArgs) (σ : RtState) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  ∀ t : Fin 3, RL.VecLive σ0 m0 a σ d 24 (g (218 + 3 * t.val)) (g (219 + 3 * t.val)) ∧
    RL.VecLive σ0 m0 a σ d 16 (g (680 + 3 * t.val)) (g (681 + 3 * t.val))

/-- The exit edge's ghosts of the trees' states: `1700 + 10 t + i` the cut's word at
`1808 + 104 t + stOffs[i]` (the values' capacity and pointer, the runs' capacity and pointer, the
groups' capacity `0` and dangling pointer `64`). -/
def ExitTrees (σ : List (Nat × Sym)) : Prop :=
  ∀ t : Fin 3, sv σ (1700 + 10 * t.val) = .var (218 + 3 * t.val) ∧
    sv σ (1701 + 10 * t.val) = .var (219 + 3 * t.val) ∧ sv σ (1703 + 10 * t.val) = .var (680 + 3 * t.val) ∧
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
  fin_cases t <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **`TreesLive` at `rl`**: `QTrees` at the exit's leaf (its ghosts the environment's) and the exit
edge's ghosts the trees' words (`ExitTrees`). -/
theorem treesLive_exit [Kraken.Labels] {σ0 : RtState} {m0 : MachineData} {a : ProductsArgs} {σr : RtState}
    {env : Env} {d : MachineData} {σ : List (Nat × Sym)} (hσ : ExitTrees σ)
    (h : QTrees σ0 m0 a σr env.vars d) : RL.TreesLive σ0 m0 a σr (gOf σ env) d := fun t => by
  obtain ⟨e0, e1, e3, e4, e7, e8⟩ := hσ t
  obtain ⟨hv, hr⟩ := h t
  have hs : ∀ i, RL.stG (gOf σ env) t i = (sv σ (1700 + 10 * t.val + i)).eval env := fun _ => rfl
  refine ⟨?_, ?_, .inl ?_⟩
  · rw [hs, hs, show 1700 + 10 * t.val + 1 = 1701 + 10 * t.val by omega, e1, Nat.add_zero, e0]
    exact hv
  · rw [hs, hs, show 1700 + 10 * t.val + 3 = 1703 + 10 * t.val by omega,
      show 1700 + 10 * t.val + 4 = 1704 + 10 * t.val by omega, e3, e4]
    exact hr
  · rw [hs, show 1700 + 10 * t.val + 7 = 1707 + 10 * t.val by omega, e7]
    rfl

end

end ProverAsm.Bus.X64.Products.Q
