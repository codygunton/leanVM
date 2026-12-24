module

public import ProverAsm.Bus.X64.Products.CH.Facts
public import ProverAsm.Bus.X64.Products.Q.Inv

/-!
# `gkr::prove_products_with`: `CH` on `R`'s facts

`CH` dispatches nothing, so from `ch` on its cuts carry `R.PR` (the pool ready now) with the layers'
contents stored below `layer - 2` (`LayersUpTo (some (layer - 2))`, the level `QuaternaryLayerState::new`
took and those above it spent), the live blocks off the entry's stack (`LiveOff`) among its own facts.

- `LayersBut.below`: `Q`'s layers' contents at the layer `L` are those below `L - 2`;
- `PQ.toPR`: `Q`'s facts are `R`'s, the layers below `layer - 2`, `LiveOff` and `X` the own facts.
-/

namespace ProverAsm.Bus.X64.Products.R

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Statement ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64
open LeanVM.Parameters LeanVM.Prover LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-- **`Q`'s layers' contents at the layer `L`** (`2 ≤ L ≤ D`) are those below `L - 2`. -/
theorem _root_.ProverAsm.Bus.X64.Products.Q.LayersBut.below {L D : Nat} {P : Array E} {ls : List (Array E)}
    (h : Q.LayersBut L D P ls) (hL : 2 ≤ L ∧ L ≤ D) : LayersBelow (L - 2) D P ls :=
  ⟨h.1, fun j hj hl hk => h.2 j hj (by omega) (hl.imp_left fun h => by omega) hk⟩

/-- **`Q`'s facts are `R`'s**, the layers' contents below `layer - 2`, the live blocks off the entry's
stack and `X` the own facts. -/
theorem _root_.ProverAsm.Bus.X64.Products.Q.PQ.toPR [Kraken.Labels] {rt : Runtime} {S : Nat} {σ0 : RtState}
    {m0 : MachineData} {T : Nat} {pool wp cell dtpoff : BitVec 64} {sc : Scratches} {a : ProductsArgs}
    {k : Script (List E × List E)} {sp : Sponge} {bytes : List UInt8} {held : Sponge}
    {X : RtState → (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {d : MachineData}
    (h : Q.PQ rt S σ0 m0 T pool wp cell dtpoff sc a k sp bytes held X g d) :
    PR rt S σ0 m0 T pool wp cell dtpoff sc a k sp bytes held g d (fun σ g d => X σ g d ∧ Q.LiveOff m0 S σ)
      (some ((g 201).toNat - 2)) :=
  let ⟨σ, hrt, hlive, hlo, hpool, hcl, hps, hly, hx⟩ := h.rt
  ⟨h.base, h.D, h.D64, h.task, h.ones, h.rest, h.proofApart, h.callApart, σ, hrt, hlive, hpool, hcl, hps,
    fun t => let ⟨ls, hls, hb⟩ := hly t; ⟨ls, hls, hb.below ⟨h.layer.1, h.layer.2.1⟩⟩, hx, hlo⟩

end

end ProverAsm.Bus.X64.Products.R
