module

public import ProverAsm.Bus.X64.VFold.FzState
public import ProverAsm.Bus.X64.VFold.FkNet
public meta import ProverAsm.Bus.X64.VFold.FzState

/-!
# `vertical::fold`'s task: the fold kernel: what its walks start from

The definitions and facts of `Fk` that do not mention its walks, so that the modules after it need
not wait for them.
-/

namespace ProverAsm.Bus.X64.VFold

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Runtime.X64 ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64.Products
open ProverAsm.Bus.X64.Products.Closure
open ProverAsm.Model.Gkr ProverAsm.Contract.Bus.Callees ProverAsm.Commit.X64
open ProverAsm.Bus.X64.ProductsInto.Kernel (lwk load_of_byteOf)
open ProverAsm.Field.Lanes (tab0 tab1)
open ProverX64V3Clmul.Bus.FoldClosure4

set_option Elab.async false

@[expose] public section

/-- Group `n` of tree `t` folded by `r`: its input groups `2 n` and `2 n + 1`. -/
def vFold (inputs : Fin 3 → Vertical.Input) (r : E) (t n : Nat) : Vertical.Group :=
  Vertical.foldPairs ((vIn inputs t).get (2 * n)) ((vIn inputs t).get (2 * n + 1)) (Vertical.splat r)

/-- The pairs folded (`fk`): `Ph`, the folded group's words (ghosts 200 to 391, `outW`'s layout)
the task's group `g` (ghost 31) folded. -/
structure Pfk [Host] (S : Nat) (inputs : Fin 3 → Vertical.Input) (r : E) (dst : Fin 3 → BitVec 64)
    (i : Nat) (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop
    extends Ph S inputs dst i m0 g d where
  grp : groupOf (stG g 200) = vFold inputs r (task inputs i).1 (g 31).toNat

end

public section

theorem vFold_eq {inputs : Fin 3 → Vertical.Input} {r : E} {t : Nat} (ht : t < 3) (n : Nat) :
    vFold inputs r t n = Vertical.foldGroup inputs (Vertical.splat r) ⟨t, ht⟩ n := by
  simp [vFold, Vertical.foldGroup, vIn, ht]

/-- `.LCPI400_1`'s bytes: the reduction's nibbles twice, words `tab0`, `tab1`, `tab0`, `tab1`. -/
theorem tbl_bytes : ∀ i < 4, ∀ t < 8, (reduceNibbles ++ reduceNibbles)[8 * i + t]? =
    some (Sym.byteOf (BitVec.ofNat 64 (if i % 2 = 0 then tab0 else tab1)) t) := by
  decide

section
variable [Host] {rt : Runtime} {S : Nat} {inputs : Fin 3 → Vertical.Input} {r : E} {eq : SplitEq}
  {dst : Fin 3 → BitVec 64} {i : Nat} {inp : BitVec 64 → Prop} {m0 : MachineData} {k : Nat}
variable {C : WConf} [WIn C (TaskW S (outs inputs dst i m0) m0)]

/-- The challenge at the entry: an `F192x8` of `r` at the environment's word 5. -/
theorem chal_x8 (hpre : VFoldPre rt S inputs r eq dst i inp m0) : X8At m0.dmem (envW m0 5) (fun _ => r) := by
  obtain ⟨tv, e, n, o, i', x, q, tp, -, -, -, -, -, h5, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, hx8, -⟩ := env_m0 hpre
  rw [show envW m0 5 = x by rw [envW, word_of_usizeAt h5, BitVec.ofNat_toNat, BitVec.setWidth_eq]]
  exact hx8

/-- **The challenge's ghosts**: ghost `60 + 12 h + 4 m + i` is limb `m` of `r`. -/
theorem chOk_of (hpre : VFoldPre rt S inputs r eq dst i inp m0) {env : Env} {g : Nat → BitVec 64}
    (hv : env.vars = g) (hch : ∀ q < 24, g (60 + q) = word m0.dmem (envW m0 5 + BitVec.ofNat 64 (8 * q))) :
    ChOk env r := by
  intro l hl m hm
  obtain ⟨hx0, hx1⟩ := chal_x8 hpre
  have half : ∀ (a : BitVec 64) (h : Nat), (h = 0 → a = envW m0 5) → (h = 1 → a = envW m0 5 + BitVec.ofNat 64 96) →
      h < 2 → X4At m0.dmem a (fun _ => r) →
      ∀ i < 4, g (60 + 12 * h + 4 * m + i) = lwk m r := by
    intro a h ha0 ha1 hh hx i hi
    obtain ⟨w, hw, hlw⟩ := words_of_x4At hx
    rw [show 60 + 12 * h + 4 * m + i = 60 + (12 * h + 4 * m + i) by omega, hch _ (by omega),
      show lwk m r = lwk (⟨m, hm⟩ : Fin 3).val (laneOf w ⟨i, hi⟩) by rw [hlw],
      ProverAsm.Bus.X64.VFold.lwk_laneOf]
    refine word_of_bytes fun t ht => ?_
    have e : envW m0 5 + BitVec.ofNat 64 (8 * (12 * h + 4 * m + i)) + BitVec.ofNat 64 t =
        a + BitVec.ofNat 64 (32 * m + 8 * i + t) := by
      rcases Nat.lt_or_ge h 1 with h0 | h1
      · rw [ha0 (by omega), addr_add]; congr 2; omega
      · rw [ha1 (by omega), addr_add, addr_add]; congr 2; omega
    rw [e]
    exact hw ⟨m, hm⟩ ⟨i, hi⟩ t ht
  show env.vars (60 + 12 * (l / 4) + 4 * m + l % 4) = _
  rw [hv]
  rcases Nat.lt_or_ge l 4 with h4 | h4
  · rw [show l / 4 = 0 by omega]
    exact half _ 0 (fun _ => rfl) (fun h => absurd h (by omega)) (by omega) hx0 _ (by omega)
  · rw [show l / 4 = 1 by omega]
    exact half (off (envW m0 5) 96) 1 (fun h => absurd h (by omega)) (fun _ => rfl) (by omega) hx1 _ (by omega)

end

end

end ProverAsm.Bus.X64.VFold
