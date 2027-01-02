module

public import ProverX64V3Clmul.Whir.LigeroOpen.Walk
public import ProverX64V3Clmul.Whir.Open.GrowVecs.Spec
public import ProverX64V3Clmul.Whir.JoinBytes.Contract
public import ProverAsm.Commit.X64.Rows.SelectedTarget
import ProverAsm.Commit.X64.Rows.SelectedBody
import ProverX64V3Clmul.Whir.Open.GrowStd.Spec
import ProverX64V3Clmul.Whir.Open.Groups.Spec
import ProverX64V3Clmul.Whir.Open.Positions.Spec
import ProverX64V3Clmul.Whir.JoinBytes.Spec
import ProverX64V3Clmul.Hints.ReservePcs
import ProverX64V3Clmul.Execute.SegRun.Top.Merge.MergePlaced
import ProverAsm.Commit.X64.LeafHash.Outer
import ProverAsm.Keccak.X64.HashMany.Spec
import ProverAsm.Runtime.X64.RustRealloc
import ProverAsm.Runtime.Mono
import ProverAsm.Heavy

/-!
# What `LigeroWitness::open` calls, from the placed code

`Callees`: the contracts that the proof of `open` takes of its callees besides `rows`. `callees_of`: they hold where the prover's functions are placed and the runtime meets its contracts; only the contract of `ipnsort<usize>` stays a premise.
-/

namespace ProverX64V3Clmul.Whir.LigeroOpen

open NativeRustcX64 ProverAsm.Runtime
open ProverX64V3Clmul.Whir.Open (GroupPositionsSpec GroupsSpec)
open ProverX64V3Clmul.Whir.Open.GrowVecs (GrowVecsSpec)
open ProverX64V3Clmul.Whir.JoinBytes (JoinSpec)
open ProverAsm.Statement.Keccak (leafHashStack)
open Deployment.C4.Target (placed_at)
open Deployment.C4.Target (CodeAndRuntime)

set_option Elab.async false

@[expose] public section

/-- **The callees of `open` besides `rows`**, for a call with `S` bytes of stack: `Sr` bytes are enough for each callee but the sort (`Ss`) and the hash functions (whose own callees need `Sk`). -/
structure Callees [Host] (rt : Runtime) (S Sr Ss Sk : Nat) : Prop where
  lib : Lib rt (S - 288) Sr Ss Sk
  positions : GroupPositionsSpec rt Sr
  free : FreeSpec rt Sr
  grow : GrowVecsSpec rt Sr
  join : ∃ kj, JoinSpec kj rt Sr
  room : Sr + 944 ≤ S

end

public section

/-- **The callees meet their contracts**, where the code is placed. -/
theorem callees_of [Host] {rt : Runtime} {S S0 Sw Sr Ss o : Nat} {tb cell : BitVec 64} (hC : CodeAndRuntime rt S0 Sw tb cell o) (hsort : Sorts.UsizeSpec rt Ss) (h0 : S0 ≤ Ss) (h1 : Ss + 192 ≤ Sr) (h2 : S0 + 384 ≤ Sr)
    (hS : Sr + 944 ≤ S) (hS0 : leafHashStack S0 + 944 ≤ S) : Callees rt S Sr Ss S0 := by
  have hl := hC.code.list
  obtain ⟨-, -, hcpy, -, hms, -, hmal, -, hre, hpm, hfree, -⟩ := id hC.contracts.1
  have hL : ProverX64V3Clmul.Execute.LibSpecs rt S0 := .of_contracts hC.contracts
  obtain ⟨_, p1⟩ := placed_at hl 1 (b := 1) (F := ProverX64V3Clmul.Commit.CutTreeGroups.code) rfl rfl
  obtain ⟨_, p2⟩ := placed_at hl 1 (b := 0) (F := ProverX64V3Clmul.Commit.CutTreeGroupPositions.code) rfl rfl
  obtain ⟨_, p3⟩ := placed_at hl 1 (b := 2) (F := ProverX64V3Clmul.Commit.LeafHasherHash.code) rfl rfl
  obtain ⟨_, p4⟩ := placed_at hl 4 (b := 45) (F := ProverX64V3Clmul.Isa.RustcRustRealloc.code) rfl rfl
  obtain ⟨_, p5⟩ := placed_at hl 5 (b := 2) (F := ProverX64V3Clmul.Keccak.LanesHashManyFromStateUninit.code) rfl rfl
  obtain ⟨_, p6⟩ := placed_at hl 5 (b := 0) (F := ProverX64V3Clmul.Keccak.Keccak256KeccakF.code) rfl rfl
  obtain ⟨_, p7⟩ := placed_at hl 10 (b := 16) (F := ProverX64V3Clmul.Runtime.FinishGrowStd.code) rfl rfl
  obtain ⟨kj, p8⟩ := placed_at hl 11 (b := 40) (F := ProverX64V3Clmul.Std.SpecFromIterNestedFromIter.code) rfl rfl
  obtain ⟨_, p9⟩ := placed_at hl 11 (b := 1) (F := ProverX64V3Clmul.Std.AllocGlobal2.code) rfl rfl
  obtain ⟨_, p10⟩ := placed_at hl 11 (b := 31) (F := ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code) rfl rfl
  obtain ⟨_, p11⟩ := hC.code.more _ (List.mem_of_getElem? (i := 16) (a := (ProverX64V3Clmul.Runtime.VecVecU8GrowOne.entryLabel, ProverX64V3Clmul.Runtime.VecVecU8GrowOne.code)) rfl)
  have hmany := ProverAsm.Keccak.X64.HashMany.hash_many_spec_placed p5 p6 hcpy
  have hg : GroupsSpec rt (Ss + 64) := ProverX64V3Clmul.Whir.Open.Groups.groups_spec p1 (hmal.up h0) hsort (Nat.le_refl _)
  have hg' : GroupsSpec rt Sr := ProverX64V3Clmul.Whir.Open.Groups.groups_spec p1 (hmal.up (S' := Ss) h0) hsort (by omega)
  exact
    { lib :=
        { malloc := hmal.up (by omega)
          memcpy := hcpy.up (by omega)
          realloc := ProverAsm.Runtime.X64.RustRealloc.rust_realloc_spec p4 (hre.up (by omega)) hpm hcpy hfree (by omega)
          groups := hg'
          sort := hsort
          leaf := ProverAsm.Commit.X64.LeafHash.leaf_hash_correct p3 ⟨hmany, hms, hcpy⟩
          many := hmany
          room := by omega
          roomS := by omega
          roomK := by omega }
      positions := ProverX64V3Clmul.Whir.Open.Positions.positions_spec p2 hg hmal hfree (ProverX64V3Clmul.Hints.reserve_pcs_few p9 p10 hL (Nat.le_refl _) (by decide) (by decide) (by decide) (by decide)) (by omega) (by omega) (by omega) (by omega)
      free := hfree.up (by omega)
      grow := ProverX64V3Clmul.Whir.Open.GrowVecs.grow_vecs_spec p11 (ProverX64V3Clmul.Whir.Open.GrowStd.fin_spec p7 hmal hre (Nat.le_refl _)) (by omega)
      join := ⟨kj, ProverX64V3Clmul.Whir.JoinBytes.join_spec p8 (hmal.up (by omega)) (hfree.up (by omega)) (ProverX64V3Clmul.Hints.reserve_pcs_few p9 p10 hL (Nat.le_refl _) (by decide) (by decide) (by decide) (by decide)) (by omega)⟩
      room := hS }

end

#guard_axioms callees_of

end ProverX64V3Clmul.Whir.LigeroOpen
