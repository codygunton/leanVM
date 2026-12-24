module

public import ProverAsm.Bus.X64.Products.Q.Kit
public import ProverAsm.Bus.X64.Products.RL.Facts
public import ProverAsm.Bus.X64.Products.CH.Cuts
public import ProverAsm.Bus.X64.Products.R.Loop

/-!
# `gkr::prove_products_with`: what `CH` takes from `Q` at `ch`

`Q` (through `RL`) runs a quaternary layer's sumcheck and stops at `ch` (`.LBB384_335`, directive
2689). `CH` takes there `Q.QAt … (afterRounds a n s r) sp bytes sp (ChX … n s r) ch g st`: `PQ` with
what remains of `productsA` after the layer's sumcheck (`afterRounds`: the trees' children sent, the
two challenges drawn, the walk on from `n - 2` levels) and `CH`'s own facts (`ChX`):

- the layer (ghost 201) `n`, `layer - 2` at `2584(%rsp)`;
- the walk's point `s.point` in its `Vec` at `488(%rsp)` (capacity, pointer, length; `PointAt`);
- the sumcheck's point `r.1` in its `Vec` at `2184(%rsp)` (`PointAt`);
- tree `t`'s `QuaternaryLayerState` at `1808 + 104 t`: its values (`+0`, four, the folded layer
  `r.2`'s tree `t`), its spare groups (`+24`, 1536 bytes a group), groups (`+48`) and runs (`+72`,
  16 bytes a run), each `Vec`'s block live, one `RL.Blk` allows (`RL.VecLive`), as `CH` frees them.
-/

namespace ProverAsm.Bus.X64.Products.R

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Statement ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64
open LeanVM.Parameters LeanVM.Prover LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-- The folded layer's tree `t` (`gkrFold`'s tables). -/
def foldT (f : GkrFold) : Fin 3 → Array E
  | 0 => f.t₀
  | 1 => f.t₁
  | 2 => f.t₂

/-- **What remains of `productsA` after a quaternary layer's sumcheck**, `n` levels above the leaves,
the sumcheck's point and folded layers `r` (`gkrStepA`'s tail at two levels): the three trees'
children sent, two challenges `y` drawn, the walk on from `n - 2` at the values there and the point
`y ++ r.1`. -/
def afterRounds (a : ProductsArgs) (n : Nat) (r : List E × GkrFold) : Script (List E × List E) :=
  ((Script.sendList r.2.t₀.toList).bind fun _ ↦ (Script.sendList r.2.t₁.toList).bind fun _ ↦
    (Script.sendList r.2.t₂.toList).bind fun _ ↦ (Script.sampleN 2).bind fun y ↦
      .ret (⟨[multilinearEval r.2.t₀.toList y, multilinearEval r.2.t₁.toList y,
        multilinearEval r.2.t₂.toList y], y ++ r.1⟩ : GkrState)).bind fun s ↦ fromLayer a (n - 2) s

/-- A `Vec`'s capacity, pointer and length (`cap`, `p`, `len`) at `o` in the local area at `l`. -/
def VecWords (d : DataMem) (l : BitVec 64) (o : Nat) (cap p : BitVec 64) (len : Nat) : Prop :=
  UsizeAt d (off l o) cap.toNat ∧ UsizeAt d (off l (o + 8)) p.toNat ∧ UsizeAt d (off l (o + 16)) len

/-- **`CH`'s own facts at `ch`**, a layer `n` levels above the leaves, the walk at `s`, the sumcheck
done at `r`: the layer (ghost 201) and `n - 2` at 2584; the walk's point at 488 and the sumcheck's at
2184, each a point's `Vec` (`PointAt`), the one at 2184 with a nonzero 8-aligned pointer; each tree's
state at `1808 + 104 t`: its four children (the folded layer's tree `t`) and its other `Vec`s' blocks
live. -/
def ChX [Kraken.Labels] (S : Nat) (σ0 : RtState) (m0 : MachineData) (T : Nat) (pool wp cell : BitVec 64)
    (sc : Scratches) (a : ProductsArgs) (n : Nat) (s : GkrState) (r : List E × GkrFold) (σ : RtState)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  (g 201).toNat = n ∧ UsizeAt d.dmem (off (g 24) 2584) (n - 2) ∧
    (∃ cap p, VecWords d.dmem (g 24) 488 cap p s.point.length ∧ PointAt S σ0 m0 T sc a cap p s.point σ g d) ∧
    (∃ cap p, VecWords d.dmem (g 24) 2184 cap p r.1.length ∧ PointAt S σ0 m0 T sc a cap p r.1 σ g d ∧
      p ≠ 0 ∧ p.toNat % 8 = 0) ∧
    ∀ t : Fin 3,
      (∃ cap p, VecWords d.dmem (g 24) (1808 + 104 * t.val) cap p 4 ∧ (foldT r.2 t).size = 4 ∧
        EsAt d.dmem p (foldT r.2 t).toList ∧ RL.VecLive (RL.Blk σ0 m0 T pool wp cell sc a) σ 24 cap p) ∧
      ∀ q ∈ [(24, 1536), (48, 1536), (72, 16)], ∃ cap p : BitVec 64,
        UsizeAt d.dmem (off (g 24) (1808 + 104 * t.val + q.1)) cap.toNat ∧
        UsizeAt d.dmem (off (g 24) (1808 + 104 * t.val + q.1 + 8)) p.toNat ∧
        RL.VecLive (RL.Blk σ0 m0 T pool wp cell sc a) σ q.2 cap p

/-- **At `ch`**, `Q`'s exit as `CH` takes it: `PQ` (`Q.QAt`) with `afterRounds` left, the
`ProverState` holding the sponge `sp`, and `ChX`. -/
abbrev ChAt [Host] (k : Nat) (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (T : Nat)
    (pool wp cell dtpoff : BitVec 64) (sc : Scratches) (a : ProductsArgs) (n : Nat) (s : GkrState)
    (r : List E × GkrFold) (sp : Sponge) (bytes : List UInt8) (g : Nat → BitVec 64) (st : MachineState) : Prop :=
  Q.QAt k rt S σ0 m0 T pool wp cell dtpoff sc a (afterRounds a n r) sp bytes sp
    (ChX S σ0 m0 T pool wp cell sc a n s r) ch g st

end

end ProverAsm.Bus.X64.Products.R
