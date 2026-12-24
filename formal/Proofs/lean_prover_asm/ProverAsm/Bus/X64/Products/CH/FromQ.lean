module

public import ProverAsm.Bus.X64.Products.CH.Entry

/-!
# `gkr::prove_products_with`: `CH`'s entry from `Q`'s walk at `ch`

`chAt_of_qAt`: `Q`'s state at its cut `ch` (`Q.QAt`, its own facts `X` there, with `afterRounds` left
and the `ProverState` holding the sponge) is `CH`'s entry (`ChAt`) when `X` gives `ChX`. `PQP.mapX`:
`PQP` for weaker own facts.
-/

namespace ProverAsm.Bus.X64.Products.R

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Statement ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64
open LeanVM.Parameters LeanVM.Prover LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-- **`PQP` for weaker own facts**: `X` gives `X'` at each state. -/
theorem _root_.ProverAsm.Bus.X64.Products.Q.PQP.mapX [Kraken.Labels] {Pl : RtState → DataMem → Prop}
    {rt : Runtime} {S : Nat} {σ0 : RtState} {m0 : MachineData} {T : Nat} {dtpoff : BitVec 64} {sc : Scratches}
    {a : ProductsArgs} {k : Script (List E × List E)} {sp : Sponge} {bytes : List UInt8} {held : Sponge}
    {X X' : RtState → (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {d : MachineData}
    (h : Q.PQP Pl rt S σ0 m0 T dtpoff sc a k sp bytes held X g d) (hX : ∀ σ, X σ g d → X' σ g d) :
    Q.PQP Pl rt S σ0 m0 T dtpoff sc a k sp bytes held X' g d :=
  { h with rt := let ⟨σ, h1, h2, h3, h4, h5, h6, h7, hx⟩ := h.rt; ⟨σ, h1, h2, h3, h4, h5, h6, h7, hX σ hx⟩ }

/-- **`CH`'s entry from `Q` at `ch`**: `Q.QAt` at `ch` with `afterRounds` left, the `ProverState`
holding the sponge, and own facts `X` that give `ChX`. -/
theorem chAt_of_qAt [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {m0 : MachineData} {T : Nat}
    {pool wp cell dtpoff : BitVec 64} {sc : Scratches} {a : ProductsArgs} {n : Nat} {s : GkrState}
    {r : List E × GkrFold} {sp : Sponge} {bytes : List UInt8} {g : Nat → BitVec 64} {st : MachineState}
    {X : RtState → (Nat → BitVec 64) → MachineData → Prop}
    (hA : Q.QAt k rt S σ0 m0 T pool wp cell dtpoff sc a (afterRounds a n r) sp bytes sp X ch g st)
    (hX : ∀ σ g d, X σ g d → ChX S σ0 m0 T sc a n s r σ g d) :
    ChAt k rt S σ0 m0 T pool wp cell dtpoff sc a n s r sp bytes g st :=
  { hA with p := ⟨hA.p.1, hA.p.2.mapX fun σ hx => hX σ g _ hx⟩ }

end

end ProverAsm.Bus.X64.Products.R
