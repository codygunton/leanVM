module

public import ProverAsm.Bus.X64.Products.RL.CD.WalksC

/-!
# `gkr::prove_products_with`: `RL`'s part c, its steps

From part c's entry `c0` to the counts halved (`h721`), and from `h721` and the allocations (`pm0`,
`pm1`, `pm2`) to the next `free`, tree or part d: `cd_walk_to` over `WalksC`'s walks, `PR` carried
with the `SplitEq`'s tables live (`XC`).
-/

namespace ProverAsm.Bus.X64.Products.RL.CD

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Statement ProverAsm.Statement.Bus.X64
open ProverX64V3Clmul.Bus.GkrProveProductsWith

set_option Elab.async false

@[expose] public section

/-- Part c's own facts: the `SplitEq`'s tables live. -/
def XC (bk : BitVec 64 × Nat → Prop) (σ : RtState) (g : Nat → BitVec 64) (_d : MachineData) : Prop :=
  SplitEqLive bk σ g ∧ TreesLive bk σ g

theorem xc_carry {bk : BitVec 64 × Nat → Prop} {σ : RtState} {g g' : Nat → BitVec 64} {d d' : MachineData}
    (hg : ∀ j, rlKeep j = true → g' j = g j) (h : XC bk σ g d) : XC bk σ g' d' :=
  ⟨h.1.carry (fun j h1 h2 => hg j (by
    simp only [rlKeep, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]; omega)),
   h.2.carry (fun j h1 h2 => hg j (by
    simp only [rlKeep, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]; omega))⟩

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat}
  {pool wp cell tlsIndex dtpoff : BitVec 64} {sc : Scratches} {a : ProductsArgs} {m0 : MachineData}

/-- **`c0 → h721`**. -/
theorem c0_h721 (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0)
    (hS : 3200 ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) c0
      (fun g d => Base m0 g d ∧ PR rt σ0 m0 T pool wp cell dtpoff sc a (XC (Blk σ0 m0 T pool wp cell sc a)) g d) g st) :
    Eventually (step1 Host.exe)
      (fun s => CDAt k rt S σ0 T pool wp cell dtpoff sc a m0 h721 (XC (Blk σ0 m0 T pool wp cell sc a)) s ∨ AtStop s) st :=
  (cd_walk_to hp hpre hS c0_plain (Ts := tsc0) (X' := fun _ => XC (Blk σ0 m0 T pool wp cell sc a))
    (fun U hU => by simp only [tsc0, List.mem_singleton] at hU; subst hU; exact h721_plain) (by decide) hA wc0
    (wc0 ▸ okc0) (fun _ _ _ _ _ hg _ hx => xc_carry hg hx)).mono fun s h =>
    h.imp_left fun ⟨U, hU, h⟩ => by simp only [tsc0, List.mem_singleton] at hU; subst hU; exact h

/-- **From `h721`**: the old blocks' `free`s or the next tree, or part d. -/
theorem h721_next (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0)
    (hS : 3200 ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) h721
      (fun g d => Base m0 g d ∧ PR rt σ0 m0 T pool wp cell dtpoff sc a (XC (Blk σ0 m0 T pool wp cell sc a)) g d) g st) :
    Eventually (step1 Host.exe) (fun s =>
      (∃ U ∈ tsh721, CDAt k rt S σ0 T pool wp cell dtpoff sc a m0 U.c (XC (Blk σ0 m0 T pool wp cell sc a)) s) ∨ AtStop s) st :=
  cd_walk_to hp hpre hS h721_plain (X' := fun _ => XC (Blk σ0 m0 T pool wp cell sc a))
    (by
      simp only [tsh721, List.forall_mem_cons]
      exact ⟨cf0_plain, fr0_plain, cf1_plain, fr1_plain, cf2_plain, fr2_plain, d0_plain,
        fun _ h => absurd h List.not_mem_nil⟩)
    (by decide) hA wh721 (wh721 ▸ okh721) (fun _ _ _ _ _ hg _ hx => xc_carry hg hx)

/-- **From `pm0`**: tree 1's old block's `free` or its allocation, tree 2's, or part d. -/
theorem pm0_next (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0)
    (hS : 3200 ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) pm0
      (fun g d => Base m0 g d ∧ PR rt σ0 m0 T pool wp cell dtpoff sc a (XC (Blk σ0 m0 T pool wp cell sc a)) g d) g st) :
    Eventually (step1 Host.exe) (fun s =>
      (∃ U ∈ tspm0, CDAt k rt S σ0 T pool wp cell dtpoff sc a m0 U.c (XC (Blk σ0 m0 T pool wp cell sc a)) s) ∨ AtStop s) st :=
  cd_walk_to hp hpre hS pm0_plain (X' := fun _ => XC (Blk σ0 m0 T pool wp cell sc a))
    (by
      simp only [tspm0, List.forall_mem_cons]
      exact ⟨cf1_plain, fr1_plain, cf2_plain, fr2_plain, d0_plain, fun _ h => absurd h List.not_mem_nil⟩)
    (by decide) hA wpm0 (wpm0 ▸ okpm0) (fun _ _ _ _ _ hg _ hx => xc_carry hg hx)

/-- **From `pm1`**: tree 2's old block's `free` or its allocation, or part d. -/
theorem pm1_next (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0)
    (hS : 3200 ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) pm1
      (fun g d => Base m0 g d ∧ PR rt σ0 m0 T pool wp cell dtpoff sc a (XC (Blk σ0 m0 T pool wp cell sc a)) g d) g st) :
    Eventually (step1 Host.exe) (fun s =>
      (∃ U ∈ tspm1, CDAt k rt S σ0 T pool wp cell dtpoff sc a m0 U.c (XC (Blk σ0 m0 T pool wp cell sc a)) s) ∨ AtStop s) st :=
  cd_walk_to hp hpre hS pm1_plain (X' := fun _ => XC (Blk σ0 m0 T pool wp cell sc a))
    (by
      simp only [tspm1, List.forall_mem_cons]
      exact ⟨cf2_plain, fr2_plain, d0_plain, fun _ h => absurd h List.not_mem_nil⟩)
    (by decide) hA wpm1 (wpm1 ▸ okpm1) (fun _ _ _ _ _ hg _ hx => xc_carry hg hx)

/-- **From `pm2`**: part d. -/
theorem pm2_next (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0)
    (hS : 3200 ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) pm2
      (fun g d => Base m0 g d ∧ PR rt σ0 m0 T pool wp cell dtpoff sc a (XC (Blk σ0 m0 T pool wp cell sc a)) g d) g st) :
    Eventually (step1 Host.exe) (fun s =>
      (∃ U ∈ tspm2, CDAt k rt S σ0 T pool wp cell dtpoff sc a m0 U.c (XC (Blk σ0 m0 T pool wp cell sc a)) s) ∨ AtStop s) st :=
  cd_walk_to hp hpre hS pm2_plain (X' := fun _ => XC (Blk σ0 m0 T pool wp cell sc a))
    (by
      simp only [tspm2, List.forall_mem_cons]
      exact ⟨d0_plain, fun _ h => absurd h List.not_mem_nil⟩)
    (by decide) hA wpm2 (wpm2 ▸ okpm2) (fun _ _ _ _ _ hg _ hx => xc_carry hg hx)

end

end

end ProverAsm.Bus.X64.Products.RL.CD
