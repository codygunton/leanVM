module

public import ProverAsm.Layout.FillJob.Tramp.ArithJob
public import ProverAsm.Layout.FillJob.Tramp.SetJob
public import ProverAsm.Layout.FillJob.Tramp.DerefJob
public import ProverAsm.Layout.FillJob.Tramp.JumpJob
public import ProverAsm.Layout.FillJob.Keccak.Job
public import ProverAsm.Layout.FillJob.Admissible
import ProverAsm.Heavy

/-!
# The fills' trampolines meet `FillJobSpec`

`fillJobSpec_of`: the five `FillCtx::runs` trampolines, each placed in the code, meet the pool's contract on every
job of their table's fill (`FillJobSpec`), under the block closures' contracts (`ArithBlockSpec`, `SetBlockSpec`,
`DerefBlockSpec`, `JumpBlockSpec`, `KeccakBlockSpec`) and `memcpy`'s, all with `Sb` bytes of stack, `2 Sb + 51600 ≤ S`
(`KECCAK`'s frame is the largest), and `FillFreshPre`. `fillJob_admissible_of`: so each table's fill's job meets the
premises of `DrainSpecLinearizable` (`fillJob_admissible`).

OPEN until union 8: `FillFreshPre` (the memory the runtime could hand out at a claim's start is `Fresh`), the one
hypothesis the trampolines' `FillSpecIn` has beyond `FillJobSpec`'s pre. It is the `RtFreshAt Fresh σ T lines m.dmem`
clause `FillJobSpec`'s pre gains at union 8 (lane A); then it is that clause and goes.
-/

namespace ProverAsm.Contract.Layout

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Build.X64 ProverAsm.Statement.Commit.X64
open ProverAsm.Model.Witness.Tables (TableKind)

public section

section
variable [Host] {kA kS kD kJ kK : Nat}

-- JOIN: RtFreshAt (union 8): `FillJobSpec`'s pre gains this clause, which then discharges `FillFreshPre`.
/-- **OPEN HYPOTHESIS (until union 8): the memory the runtime could hand out at a fill's claim's start is `Fresh`**
(`RtMem σ T lines m.dmem`, the `Fresh` of `FillJobSpec`'s `FillInv` and `FillSame`), on every state meeting
`FillJobSpec`'s pre. The trampolines' `FillSpecIn` (the pool's `JobSpecIn`) takes it, for the claim's new `TABLES`
buffers (`gPow_fresh_of_claim`); `FillJobSpec` does not yet supply it. -/
@[expose] def FillFreshPre (rt : Runtime) (S off : Nat) (cell : BitVec 64) : Prop :=
  ∀ v kind, (v, kind) ∈ tableKinds → ∀ T tbs y vt a Fresh d0 Ready c,
    ClaimOf T (fillJob kind y.data vt a.height).tasks c → ∀ σ lines m,
    ClaimPre S (fillJob kind y.data vt a.height) cell (FillInv kind y a Fresh d0) (FillJ kind y a) Ready c m ∧
      HeapPre S σ T tbs off lines gPowBlocks m ∧ RtAt rt σ m.dmem ∧ TlsScratch σ T tbs off lines m.dmem ∧
      (∀ p, FillJ kind y a p ∨ scratchRet m S p → OffRt σ T tbs off lines p) →
    ∀ p, RtMem σ T lines m.dmem p → Fresh p

/-- **The fills' trampolines meet `FillJobSpec`**, under `FillFreshPre` (open until union 8). -/
theorem fillJobSpec_of (hpA : Placed ProverX64V3Clmul.Witness.Closure0Closure24.code kA)
    (hpS : Placed ProverX64V3Clmul.Witness.Closure0Closure22.code kS)
    (hpD : Placed ProverX64V3Clmul.Witness.Closure0Closure23.code kD)
    (hpJ : Placed ProverX64V3Clmul.Witness.Closure2Closure2.code kJ)
    (hpK : Placed ProverX64V3Clmul.Witness.Closure0Closure2.code kK) {rt : Runtime} {S Sb off : Nat}
    {cell : BitVec 64} (hA : FillJobArith.ArithBlockSpec rt Sb) (hSt : FillJobSet.SetBlockSpec rt Sb)
    (hD : FillJobDeref.DerefBlockSpec rt Sb) (hJ : FillJobJump.JumpBlockSpec rt Sb)
    (hK : FillJobKeccak.KeccakBlockSpec rt Sb) (hmc : MemcpySpec Sb) (hS : 2 * Sb + 51600 ≤ S)
    (hnewF : FillFreshPre rt S off cell) :
    FillJobSpec rt S off cell := by
  intro v kind hk T tbs y vt a Fresh d0 Ready c hc σ lines m hm
  -- the trampoline's contract (`FillSpecIn`), by the table
  have hin : FillSpecIn rt S T tbs off (fillJob kind y.data vt a.height) cell (FillInv kind y a Fresh d0)
      (FillJ kind y a) Ready (fillEff kind a) (FillSame kind y a Fresh d0) gPowBlocks Fresh := by
    have hkind : kind ∈ ProverAsm.Model.Witness.Tables.tables := (List.of_mem_zip hk).2
    simp only [ProverAsm.Model.Witness.Tables.tables, List.mem_cons, List.not_mem_nil, or_false] at hkind
    rcases hkind with rfl | rfl | rfl | rfl | rfl | rfl
    · exact FillTramp.Arith.arith_jobSpec hpA hA hmc (by show 4240 + Sb + Sb + 16 ≤ S; omega) true T tbs y vt a Fresh
        d0 Ready
    · exact FillTramp.Arith.arith_jobSpec hpA hA hmc (by show 4240 + Sb + Sb + 16 ≤ S; omega) false T tbs y vt a Fresh
        d0 Ready
    · exact FillTramp.Set.set_jobSpec hpS hSt hmc (by show 2384 + Sb + Sb + 16 ≤ S; omega) T tbs y vt a Fresh d0 Ready
    · exact FillTramp.Deref.deref_jobSpec hpD hD hmc (by show 4224 + Sb + Sb + 16 ≤ S; omega) T tbs y vt a Fresh d0
        Ready
    · exact FillTramp.Jump.jump_jobSpec hpJ hJ hmc (by show 3984 + Sb + Sb + 16 ≤ S; omega) T tbs y vt a Fresh d0 Ready
    · exact FillJobKeccak.keccak_jobSpec hpK hK hmc (by omega) T tbs y vt a Fresh d0 Ready
  -- `FillSpecIn`'s pre is `FillJobSpec`'s with `FillFreshPre`; its post is `FillJobSpec`'s with `HeapOld`
  exact (hin c hc σ lines m ⟨hm, hnewF v kind hk T tbs y vt a Fresh d0 Ready c hc σ lines m hm⟩).mono fun _ h ↦
    h.imp_left fun ⟨hpc, hsp, σ', lines', h1, h2, h3, _, h5, h6⟩ ↦ ⟨hpc, hsp, σ', lines', h1, h2, h3, h5, h6⟩

/-- **The fills' jobs meet `DrainSpecLinearizable`'s premises**, under the block closures' and `memcpy`'s contracts
and `FillFreshPre` (open until union 8): `fillJob_admissible` with `fillJobSpec_of`. -/
theorem fillJob_admissible_of (hpA : Placed ProverX64V3Clmul.Witness.Closure0Closure24.code kA)
    (hpS : Placed ProverX64V3Clmul.Witness.Closure0Closure22.code kS)
    (hpD : Placed ProverX64V3Clmul.Witness.Closure0Closure23.code kD)
    (hpJ : Placed ProverX64V3Clmul.Witness.Closure2Closure2.code kJ)
    (hpK : Placed ProverX64V3Clmul.Witness.Closure0Closure2.code kK) {rt : Runtime} {S Sb off : Nat}
    {cell : BitVec 64} (hA : FillJobArith.ArithBlockSpec rt Sb) (hSt : FillJobSet.SetBlockSpec rt Sb)
    (hD : FillJobDeref.DerefBlockSpec rt Sb) (hJ : FillJobJump.JumpBlockSpec rt Sb)
    (hK : FillJobKeccak.KeccakBlockSpec rt Sb) (hmc : MemcpySpec Sb) (hS : 2 * Sb + 51600 ≤ S)
    (hnewF : FillFreshPre rt S off cell) {v : TableVtable} {kind : TableKind} (hk : (v, kind) ∈ tableKinds) (T : Nat)
    (tbs : Nat → BitVec 64) (y : FillEnv) (vt : BitVec 64) (a : FillArgs) (Fresh : BitVec 64 → Prop) (d0 : DataMem)
    (hl : FillLayout kind a)
    (hT56 : RegionsApart (fillWindows kind a) [(addrOf gPowTablesLabel, 56)])
    (hcell : ∀ i < 8, ¬ InRegions (fillWindows kind a) (cell + BitVec.ofNat 64 i))
    (halign : (addrOf gPowTablesLabel).toNat % 8 = 0) :
    let job := fillJob kind y.data vt a.height
    let Inv := FillInv kind y a Fresh d0
    let Same := FillSame kind y a Fresh d0
    let Ready : Claim → DataMem → Prop := fun _ _ ↦ True
    let Free : BitVec 64 → Prop := fun _ ↦ False
    ∃ (B : DataMem → BitVec 64 → Prop) (P : BitVec 64 → Prop) (W R : Claim → BitVec 64 → Prop)
      (L : List (BitVec 64)) (Loc : Type) (steps : Claim → List (DataMem × Loc → DataMem × Loc))
      (l0 : Claim → Loc) (Pre : DataMem → Prop),
      UpToBlocks (fillEff kind a) Same B P ∧
        JobSpec rt S T tbs off job cell Inv (FillJ kind y a) Ready (fillEff kind a) Same gPowBlocks ∧
        HeapReads (FillJ kind y a) gPowBlocks ∧ Confined (fillEff kind a) W R cell ∧ InvFrame Inv W ∧
        ReadySteps Ready steps ∧ InvSame Same Inv ∧ ReadySame Same Ready ∧
        FreeFrame (fillEff kind a) Inv Ready Free ∧ (∀ w ∈ L, w.toNat % 8 = 0) ∧
        Linearizable Pre Same steps l0 (fillEff kind a) T ∧ ∀ d, Pre d :=
  fillJob_admissible (fillJobSpec_of hpA hpS hpD hpJ hpK hA hSt hD hJ hK hmc hS hnewF) hk T tbs y vt a Fresh d0 hl
    hT56 hcell halign

end

#guard_axioms fillJobSpec_of
#guard_axioms fillJob_admissible_of

end

end ProverAsm.Contract.Layout
