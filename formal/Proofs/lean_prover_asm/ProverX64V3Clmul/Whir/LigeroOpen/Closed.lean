module

public import ProverX64V3Clmul.Whir.LigeroOpen.Spec
import ProverX64V3Clmul.Whir.LigeroOpen.Start27
import ProverX64V3Clmul.Whir.LigeroOpen.RowsStep
import ProverAsm.Bus.X64.Sort.IpnU.Closed
import ProverAsm.Heavy

/-!
# `LigeroWitness::open` meets its contract, from the placed code

`starts`: the way from the entry to the return of `rows`. `ligero_open_spec`: where the prover's functions are placed and the runtime meets its contracts, with `S0` bytes of stack for the C library, `LigeroOpenSpec` holds for `S0 + 51696` bytes of stack or more. The sort of the queries' groups takes `50560` of them.
-/

namespace ProverX64V3Clmul.Whir.LigeroOpen

open NativeRustcX64 ProverAsm.Runtime
open ProverX64V3Clmul.Whir.LigeroWitnessOpen (code)
open ProverX64V3Clmul.Whir.Open (GroupPositionsSpec LigeroOpenSpec)
open ProverAsm.Statement.Keccak (leafHashStack hashManyStack)
open Deployment.C4.Target (placed_at CodeAndRuntime RowsCalls)

set_option Elab.async false

public section

section
variable [Host] {rt : Runtime} {S S0 Sw Sr o : Nat} {cell tb : BitVec 64}

/-- **From the entry to the return of `rows`.** -/
theorem starts {k : Nat} (hp : Placed code k) (hC : RowsCalls rt S0 Sw tb cell o) (hgs : GroupPositionsSpec rt Sr) (hSw : S0 + 2192 ≤ Sw) (h0 : S0 + 3560 ≤ Sr) (hS : Sr + 944 ≤ S) : Starts k rt S cell tb o := by
  intro σ T pool wp sc a m ht ho hO
  obtain ⟨_, hr⟩ := placed_at hC.code.list 7 (b := 0) (F := ProverX64V3Clmul.Ntt.AdditiveNttF64Rows.code) rfl rfl
  subst ht ho
  refine (after_rows hO hp hC.code.list hr hC.contracts hC.bcmp hC.cxa hgs hS h0 hSw hS).mono fun st h ↦ ?_
  rcases h with ⟨σ2, lines2, m2, pb, pc, rb, rc, A⟩ | h
  · obtain ⟨x, v, g, h⟩ := start27 hO hO.high (by omega) A.kept A.dmem A.df A.next
      { rsp := A.rsp
        r15 := A.r15
        r14 := by rw [A.r14, ← hO.rcx, BitVec.ofNat_toNat, BitVec.setWidth_eq]
        r13 := A.r13
        rbp := A.rbp
        words := by rw [A.dmem]; exact A.words
        blk := by rw [A.dmem]; exact A.blk }
    exact .inl ⟨σ2, lines2, m2, x, v, g, h⟩
  · exact .inr h

/-- **`ipnsort<usize>` meets its contract**, where the code is placed. -/
theorem sort_of (hC : CodeAndRuntime rt S0 Sw tb cell o) : Sorts.UsizeSpec rt (S0 + 50560) := fun σ xs ↦
  (ProverAsm.Bus.X64.Sort.IpnU.ipnsort_closed
    ⟨placed_at hC.code.list 11 (b := 44) rfl rfl, placed_at hC.code.list 11 (b := 47) rfl rfl, placed_at hC.code.list 11 (b := 46) rfl rfl, placed_at hC.code.list 11 (b := 45) rfl rfl⟩
    hC.contracts.1.2.2.1 (Nat.le_refl _) σ xs).spec

/-- **`LigeroWitness::open` meets its contract**: it returns with the opened rows and the canonical opening of the tree, or the process ends for want of memory. -/
theorem ligero_open_spec (hC : RowsCalls rt S0 Sw tb cell o) (hSw : S0 + 2192 ≤ Sw) (hS : S0 + 51696 ≤ S) : LigeroOpenSpec rt S cell tb o := by
  obtain ⟨_, hp⟩ := placed_at hC.code.list 14 (b := 34) (F := code) rfl rfl
  have hc : Callees rt S (S0 + 50752) (S0 + 50560) S0 := callees_of hC.toCodeAndRuntime (sort_of hC.toCodeAndRuntime) (by omega) (by omega) (by omega) (by omega) (by unfold leafHashStack hashManyStack ProverAsm.Statement.Keccak.keccakFStack; omega)
  exact spec_of_starts hp hc (starts hp hC hc.positions hSw (by omega) (by omega))

end

end

#guard_axioms ligero_open_spec

end ProverX64V3Clmul.Whir.LigeroOpen
