module

public import ProverAsm.Bus.X64.Products.RL.B.Edge
public import ProverAsm.Bus.X64.Products.Stops

/-!
# `RL`'s scalar message (part b): the leaves at no cut

A leaf of a `walkOk` walk at no cut is at a panic (`panics`, calls of stop entries or the heads of
their blocks, all `Products.panicSites`) or at a `coarsen`'s capacity overflow (`ovfs`), RSP the
local area's base (`walkOk_stop`). From a panic the run reaches a stop (`leaf_panic`).
-/

namespace ProverAsm.Bus.X64.Products.RL.B

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Statement ProverAsm.Statement.Bus.X64
open ProverX64V3Clmul.Bus.GkrProveProductsWith (code)

@[expose] public section

theorem panics_sites : ∀ d ∈ panics, d ∈ panicSites := by decide

section
variable [Host] {k t : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat}
  {pool wp cell tlsIndex dtpoff : BitVec 64} {sc : Scratches} {a : ProductsArgs} {m0 : MachineData}

/-- **A leaf at a panic**: the leaf of a `walkOk` walk from a standard cut at no cut nor overflow
reaches a stop. -/
theorem leaf_panic (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0) (hS : 3200 ≤ S)
    {A : Cut2} (hAs : Std A) {Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st st' : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 a) (Hp S σ0 T pool wp sc a m0) A (fun g d => Base m0 g d ∧ Q g d) g st)
    {Bs : List Cut2} {lv : List Leaf} (hw : walkOk t A Bs (some lv) = true) {l : Leaf} (hl : l ∈ lv)
    {n : Nat} (hs : l.stop = .at n) (hB : Bs.find? (·.i == n) = none) (hn : n ∉ ovfs)
    (hm : Match (A.envAt k g st.data) l.S st'.data) (hpc : st'.pc = Host.addrOf (k + n)) :
    Eventually (step1 Host.exe) AtStop st' := by
  obtain ⟨hd, hrsp⟩ := walkOk_stop hw hl hs hB
  exact panic_leaf hp hpre hS hAs hA hm hrsp (panics_sites n (hd.resolve_right hn)) hpc

end

end

end ProverAsm.Bus.X64.Products.RL.B
