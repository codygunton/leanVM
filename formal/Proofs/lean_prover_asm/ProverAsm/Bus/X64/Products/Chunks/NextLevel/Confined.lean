module

public import ProverAsm.Bus.X64.Products.Chunks.NextLevel.Spec
public import ProverAsm.Bus.X64.Products.Chunks.Runs
import ProverAsm.Heavy

/-!
# `next_level`'s job, confined

`nextLevel_runIn`: the trampoline with `products_into` and its kernel placed meets `NextLevelRunIn`, for the stacks of `nextLevelJob_spec`.
-/

namespace ProverAsm.Bus.X64.Products.NextLevelTramp

open NativeRustcX64 LeanVM.Parameters ProverX64V3Clmul.Pool
open ProverX64V3Clmul.Bus.NextLevelClosure0Closure0
open ProverAsm.Runtime ProverAsm.Runtime.X64 ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Model.Gkr

/-- A claim's run that bounds its writes alone. No block is its own. -/
def claimW [Host] (rt : Runtime) (Wr : BitVec 64 → Prop) : RunCfg where
  tr := (WConf.claim rt Wr).tr
  rt := rt.loose
  Rd := fun _ _ ↦ True
  Wr := fun _ ↦ Wr
  Frozen := fun _ _ ↦ True
  RB := fun _ ↦ True
  WB := Wr
  Stk := Wr
  Stp := fun _ ↦ False

public section

variable [Host] {rt : Runtime} {Wr : BitVec 64 → Prop}

private theorem claimW_acc : (claimW rt Wr).Acc :=
  ⟨fun _ _ h ↦ Eventually.of_imp (WConf.claim rt Wr).lift h, fun _ _ h ↦ ⟨trivial, h⟩, fun _ _ _ _ _ _ ↦ ⟨trivial, fun h ↦ absurd trivial h⟩,
    fun _ _ _ _ _ _ ↦ trivial⟩

/-- **`products_into` in a claim.** -/
theorem productsIntoW_claim {k kk S : Nat} (hp : Placed ProverX64V3Clmul.Bus.GkrProductsInto.code k)
    (hpk : Placed ProverX64V3Clmul.Bus.ProductsIntoClosure0.code kk) (hS : rt.budget + 3704 ≤ S) (hS4 : 4096 ≤ S) :
    ProductsIntoW (.claim rt Wr) rt.loose S := fun cur m ⟨hpre, hW⟩ ↦
  ProductsInto.products_into_fn (ρ := claimW rt Wr) (Sm := rt.budget) claimW_acc hp hpk
    (fun m ⟨⟨h1, _, h2⟩, h3⟩ ↦ memcpyW_claim (Nat.le_refl _) m ⟨h1, fun q hq ↦ hq.elim (h2 q) (h3 q)⟩) hS hS4 cur m
    ⟨hpre, fun q hq ↦ hW q (.inl hq), fun _ _ _ ↦ trivial,
      fun _ i hi ↦ ⟨trivial, hW _ (.inr ⟨_, List.mem_singleton_self _, ProverX64V3Clmul.Runtime.inRange_add (by
        have := hpre.2.2.2.2.2.2.2.2.2.2.2; omega) hi⟩)⟩, fun _ _ _ ↦ trivial, fun _ _ _ ↦ trivial⟩

/-- **`next_level`'s job, confined.** -/
theorem nextLevel_runIn {k kpi kk S Spi : Nat} {cell : BitVec 64} (hp : Placed code k)
    (hpp : Placed ProverX64V3Clmul.Bus.GkrProductsInto.code kpi) (hpk : Placed ProverX64V3Clmul.Bus.ProductsIntoClosure0.code kk)
    (hb : rt.budget + 3704 ≤ Spi) (hSk : 4096 ≤ Spi) (hSpi : Spi + 12376 ≤ S) : NextLevelRunIn rt S cell := by
  intro y vt a h cp cur inputs hch hnwh hinro hw hd8 hl4 hcur
  refine .of_claim (vals := vals cur y) (fits hl4) fun Wr cl m hlt hle _ H ↦ ?_
  have hx : Hyp rt.loose S Spi rt.budget y a h cp cur inputs cl m :=
    { st := H.st, al := H.al, hSpi := hSpi, hSm := by omega, rdi := H.rdi, rsi := H.rsi, rdx := H.rdx, lt := hlt, le := hle, inv := H.inv, J := H.J
      df := H.df, chain := hch, nwh := hnwh, w512 := hw, dst8 := hd8, len4 := hl4, cur63 := hcur, ro := H.ro, reads := H.reads, ap := H.ap
      inro := hinro, got := H.got, gotSep := H.gotSep, gotOff := H.gotOff, data := fun _ _ hf ↦ absurd hf (Runtime.loose_fixes m.dmem) }
  rw [show Kraken.label! (trampoline 5) = Host.addrOf (k + b0Offset) from hp.label entry_at]
  exact claim_run (C := .claim rt Wr) hp (productsIntoW_claim hpp hpk hb hSk) (memcpyW_claim (Nat.le_refl _)) hx

end

#guard_axioms nextLevel_runIn

end ProverAsm.Bus.X64.Products.NextLevelTramp
