module

public import ProverAsm.Bus.X64.ProductsInto.Facts
public import ProverAsm.Bus.X64.ProductsInto.Cuts
public import ProverAsm.Runtime.RegsIn
public import ProverX64V3Clmul.Runtime.Ghost.Acc
public import ProverX64V3Clmul.Runtime.Ghost.Fns

/-!
# `gkr::products_into`: its bytes in a run

- `PiIn`: the function's bytes are the run's: it writes the output and its stack, and reads the input and the two tables besides. `memcpy`'s GOT slot is read in
  every run (`RunCfg.Acc.got`).
- `base_in`: then the regions of every cut from `f` on are the run's, given those after the common ones.
- `VerticalProductsFn`: the kernel's contract in a run.
-/

namespace ProverAsm.Bus.X64.ProductsInto

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64

@[expose] public section

/-- **The function's bytes are the run's.** -/
structure PiIn [Kraken.Labels] (E : RunCfg) (S : Nat) (cur : List LeanVM.Parameters.E) (m0 : MachineData) : Prop where
  stk : E.OnStk S m0
  inp : ∀ d, ∀ i < 24 * cur.length, E.Rd d (reg m0 .rdi + BitVec.ofNat 64 i)
  out : ∀ d, ∀ i < 24 * (cur.length / 4), E.Rd d (reg m0 .rdx + BitVec.ofNat 64 i) ∧ E.Wr d (reg m0 .rdx + BitVec.ofNat 64 i)
  tbl : ∀ d, ∀ i < 32, E.Rd d (tblAddr + BitVec.ofNat 64 i)
  ktbl : ∀ d, ∀ i < 32, E.Rd d (ktblAddr + BitVec.ofNat 64 i)

/-- **The kernel's contract in the run `E`.** -/
def VerticalProductsFn [Host] (E : RunCfg) (Sk : Nat) : Prop :=
  ∀ a b c d, SpecR E.tr (Kraken.label! kernelLabel) (fun m ↦ KPre Sk a b c d m ∧ KIn m (E.Rd m.dmem) (E.Wr m.dmem)) (KPost Sk a b c d)

end

public section

variable [Host] {E : RunCfg} {rt : Runtime} {S : Nat} {cur : List LeanVM.Parameters.E} {m0 : MachineData}

/-- The GOT slot's base ghost, at a cut that places it. -/
theorem g18_of {k : Nat} {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} {Out' : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    {fsz : Nat} (hA : At2 k m0 fsz Out' H c P g st) (hc : c.rs.take 5 = baseRs)
    (hlab : c.S.labels.lookup (gotLabel "memcpy") = some 1) : g 18 = gotAddr "memcpy" := by
  obtain ⟨-, h1, -, -, -⟩ := regions_base (k := k) hc g st.data
  rw [← Env.base_eq h1]
  exact hA.m.labels _ _ hlab

/-- The function's stack is the run's. -/
theorem stk_in (hE : E.Acc) (hpre : ProductsIntoPre rt S cur m0) (hI : PiIn E S cur m0) (d : DataMem) {b : BitVec 64} {n : Nat}
    (h1 : (rspOf m0).toNat - S ≤ b.toNat) (h2 : b.toNat + n ≤ (rspOf m0).toNat + 8) :
    ∀ i < n, E.Rd d (b + BitVec.ofNat 64 i) ∧ E.Wr d (b + BitVec.ofNat 64 i) := fun i hi ↦ by
  have hs := stack_facts hpre
  refine hE.stk d _ (hI.stk _ ?_)
  unfold scratchRet
  rw [inRange_iff (by rw [rsp_sub_toNat hpre le_rfl]; omega), rsp_sub_toNat hpre le_rfl, toNat_add_ofNat _ _ (by omega)]
  omega

/-- **The regions of a cut from `f` on are the run's**, given its regions after the common ones. -/
theorem base_in (hE : E.Acc) (hpre : ProductsIntoPre rt S cur m0) (hS : 3704 ≤ S) (hI : PiIn E S cur m0) {k : Nat} {c : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out S m0) (Hout cur m0) c P g st) (hB : Base S cur m0 g st.data) {rs : List (Nat × Nat)} (hc : c.rs = baseRs ++ rs)
    (h1 : 1 ∈ c.ro) (h2 : 2 ∈ c.ro) (hlab : c.S.labels.lookup (gotLabel "memcpy") = some 1)
    (hlab2 : c.S.labels.lookup ".LCPI308_0" = some 2) {d : DataMem} (hx : RegsIn (E.Rd d) (E.Wr d) c.ro 5 (rs.map fun p ↦ (g p.1, p.2))) :
    c.In (E.Rd d) (E.Wr d) g := by
  have hc5 : c.rs.take 5 = baseRs := by rw [hc]; rfl
  have hsf := stack_facts hpre
  have h48 := rsp_sub_toNat hpre (n := 48) (by omega)
  have h17 : g 17 = rspOf m0 - BitVec.ofNat 64 48 := hA.fixed.base_eq
  obtain ⟨hr1, hr2, hr3⟩ := loc_range hpre hS hB.loc
  have l8 : (g 20 - BitVec.ofNat 64 8).toNat = (g 20).toNat - 8 := ProverAsm.Commit.X64.toNat_sub_ofNat (by omega)
  have hreg : c.regions g = (g 17, 56) :: (g 18, 8) :: (g 19, 32) :: (g 20, 3584) :: (g 21, 8) :: rs.map fun p ↦ (g p.1, p.2) := by
    unfold Cut.regions
    rw [hc]
    rfl
  have h0 : RegsIn (E.Rd d) (E.Wr d) c.ro 0 (c.regions g) := by
    rw [hreg]
    refine ⟨rwIn (stk_in hE hpre hI d (by rw [h17, h48]; omega) (by rw [h17, h48]; omega)), roIn h1 fun i hi ↦ ?_, roIn h2 fun i hi ↦ ?_,
      rwIn (stk_in hE hpre hI d (b := g 20) (by omega) (by omega)), rwIn (stk_in hE hpre hI d (by rw [hB.ret, l8]; omega) (by rw [hB.ret, l8]; omega)), hx⟩
    · rw [g18_of hA hc5 hlab]
      exact hE.got d _ (by decide) (by decide) _ (inRange_at _ hi)
    · rw [g19_of hA hc5 hlab2]
      exact hI.tbl d i hi
  intro r b n hb i hi
  have := h0.get r b n hb i hi
  rwa [Nat.zero_add] at this

end

end ProverAsm.Bus.X64.ProductsInto
