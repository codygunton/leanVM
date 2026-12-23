module

public import ProverAsm.Bus.X64.Products.RL.CD.WalksC

/-!
# `gkr::prove_products_with`: `RL`'s part c, its steps

From part c's entry `c0` to the counts halved (`h721`): `cd_walk` over `WalksC`'s `wc0`, `PR`
carried with the `SplitEq`'s tables live (`XC`).
-/

namespace ProverAsm.Bus.X64.Products.RL.CD

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Statement ProverAsm.Statement.Bus.X64
open ProverX64V3Clmul.Bus.GkrProveProductsWith

set_option Elab.async false

@[expose] public section

/-- Part c's own facts: the `SplitEq`'s tables live. -/
def XC (σ0 : RtState) (m0 : MachineData) (a : ProductsArgs) (σ : RtState) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  SplitEqLive σ0 m0 a σ g d

theorem xc_carry {σ0 : RtState} {m0 : MachineData} {a : ProductsArgs} {σ : RtState} {g g' : Nat → BitVec 64}
    {d d' : MachineData} (hg : ∀ j, keepB j = true → g' j = g j) (hk : Kept d.dmem d'.dmem)
    (h : XC σ0 m0 a σ g d) : XC σ0 m0 a σ g' d' :=
  SplitEqLive.carry h (fun j h1 h2 => hg j (by
    simp only [keepB, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]; omega)) hk

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat}
  {pool wp cell tlsIndex dtpoff : BitVec 64} {sc : Scratches} {a : ProductsArgs} {m0 : MachineData}

/-- **`c0 → h721`**. -/
theorem c0_h721 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0)
    (hS : 3200 ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 a) (Hp S σ0 T pool wp sc a m0) c0
      (fun g d => Base m0 g d ∧ PR rt σ0 m0 T pool wp cell dtpoff sc a (XC σ0 m0 a) g d) g st) :
    Eventually (step1 Host.exe)
      (fun s => CDAt k rt S σ0 T pool wp cell dtpoff sc a m0 h721 (XC σ0 m0 a) s ∨ AtStop s) st :=
  (cd_walk_to hp hpre hS c0_plain (Ts := tsc0) (X' := fun _ => XC σ0 m0 a)
    (fun U hU => by simp only [tsc0, List.mem_singleton] at hU; subst hU; exact h721_plain) (by decide) hA wc0
    (wc0 ▸ okc0) (fun _ _ _ _ _ hg hk hx => xc_carry hg hk hx)).mono fun s h =>
    h.imp_left fun ⟨U, hU, h⟩ => by simp only [tsc0, List.mem_singleton] at hU; subst hU; exact h

end

end

end ProverAsm.Bus.X64.Products.RL.CD
