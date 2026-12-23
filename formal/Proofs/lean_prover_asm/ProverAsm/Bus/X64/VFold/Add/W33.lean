module

public import ProverAsm.Bus.X64.VFold.Add.DefsC
public meta import ProverAsm.Bus.X64.VFold.Add.DefsC
public import ProverAsm.Bus.X64.VFold.Add.Step
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.Bus.FoldClosure4

/-! # `vertical::fold`'s task: the `add_message` block's walk 33, from `c32` to `ms`

The second half's products, and accumulator 3's of both halves (`formulaB`), added and stored at
3232 (ghosts 100 to 147); the folded group's vectors spilled where the streamed stores read them
(`stW`); region 15 the output group's 1536 bytes (`dstG`, ghost 50). -/

namespace ProverAsm.Bus.X64.VFold.Add

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.Products.Closure
open ProverAsm.Bus.X64.Products.VMessage (At arith formulaB)
open ProverX64V3Clmul.Bus.FoldClosure4 (code jumpTargets)

set_option Elab.async false

sym_walk w33 := run code jumpTargets [ms.i] c32.i c32.S

public section

/-- The edge to `ms`: the cut's new ghosts from 100, region 15's base the output group. -/
@[expose] def σ33 : List (Nat × Sym) := σAt w33.S0 ms 100 ++ [(50, dstG)]

theorem edge33 : edgeOkF 50 σ33 c32 ms 15 w33.S0 dirtyB = true := by decide +kernel

theorem facts33_0 : factsOk Rz σ33 F32 ((accFacts.drop 0).take 1) (mulSumSpec Rz formulaB) = true := by
  decide +kernel

theorem facts33_1 : factsOk Rz σ33 F32 ((accFacts.drop 1).take 1) (mulSumSpec Rz formulaB) = true := by
  decide +kernel

theorem facts33_2 : factsOk Rz σ33 F32 ((accFacts.drop 2).take 1) (mulSumSpec Rz formulaB) = true := by
  decide +kernel

theorem facts33_3 : factsOk Rz σ33 F32 ((accFacts.drop 3).take 1) (mulSumSpec Rz formulaB) = true := by
  decide +kernel

theorem facts33_4 : factsOk Rz σ33 F32 ((accFacts.drop 4).take 1) (mulSumSpec Rz formulaB) = true := by
  decide +kernel

theorem facts33_5 : factsOk Rz σ33 F32 ((accFacts.drop 5).take 1) (mulSumSpec Rz formulaB) = true := by
  decide +kernel

theorem facts33_6 : factsOk Rz σ33 F32 ((accFacts.drop 6).take 1) (mulSumSpec Rz formulaB) = true := by
  decide +kernel

theorem facts33_7 : factsOk Rz σ33 F32 ((accFacts.drop 7).take 1) (mulSumSpec Rz formulaB) = true := by
  decide +kernel

theorem facts33_8 : factsOk Rz σ33 F32 ((accFacts.drop 8).take 1) (mulSumSpec Rz formulaB) = true := by
  decide +kernel

theorem facts33_9 : factsOk Rz σ33 F32 ((accFacts.drop 9).take 1) (mulSumSpec Rz formulaB) = true := by
  decide +kernel

theorem facts33_10 : factsOk Rz σ33 F32 ((accFacts.drop 10).take 1) (mulSumSpec Rz formulaB) = true := by
  decide +kernel

theorem facts33_11 : factsOk Rz σ33 F32 ((accFacts.drop 11).take 1) (mulSumSpec Rz formulaB) = true := by
  decide +kernel

theorem facts33_12 : factsOk Rz σ33 F32 ((accFacts.drop 12).take 1) (mulSumSpec Rz formulaB) = true := by
  decide +kernel

theorem facts33_13 : factsOk Rz σ33 F32 ((accFacts.drop 13).take 1) (mulSumSpec Rz formulaB) = true := by
  decide +kernel

theorem facts33_14 : factsOk Rz σ33 F32 ((accFacts.drop 14).take 1) (mulSumSpec Rz formulaB) = true := by
  decide +kernel

theorem facts33_15 : factsOk Rz σ33 F32 ((accFacts.drop 15).take 1) (mulSumSpec Rz formulaB) = true := by
  decide +kernel

theorem facts33_16 : factsOk Rz σ33 F32 ((accFacts.drop 16).take 1) (mulSumSpec Rz formulaB) = true := by
  decide +kernel

theorem facts33_17 : factsOk Rz σ33 F32 ((accFacts.drop 17).take 1) (mulSumSpec Rz formulaB) = true := by
  decide +kernel

theorem facts33_18 : factsOk Rz σ33 F32 ((accFacts.drop 18).take 1) (mulSumSpec Rz formulaB) = true := by
  decide +kernel

theorem facts33_19 : factsOk Rz σ33 F32 ((accFacts.drop 19).take 1) (mulSumSpec Rz formulaB) = true := by
  decide +kernel

theorem facts33_20 : factsOk Rz σ33 F32 ((accFacts.drop 20).take 1) (mulSumSpec Rz formulaB) = true := by
  decide +kernel

theorem facts33_21 : factsOk Rz σ33 F32 ((accFacts.drop 21).take 1) (mulSumSpec Rz formulaB) = true := by
  decide +kernel

theorem facts33_22 : factsOk Rz σ33 F32 ((accFacts.drop 22).take 1) (mulSumSpec Rz formulaB) = true := by
  decide +kernel

theorem facts33_23 : factsOk Rz σ33 F32 ((accFacts.drop 23).take 1) (mulSumSpec Rz formulaB) = true := by
  decide +kernel

theorem facts33_24 : factsOk Rz σ33 F32 ((accFacts.drop 24).take 1) (mulSumSpec Rz formulaB) = true := by
  decide +kernel

theorem facts33_25 : factsOk Rz σ33 F32 ((accFacts.drop 25).take 1) (mulSumSpec Rz formulaB) = true := by
  decide +kernel

theorem facts33_26 : factsOk Rz σ33 F32 ((accFacts.drop 26).take 1) (mulSumSpec Rz formulaB) = true := by
  decide +kernel

theorem facts33_27 : factsOk Rz σ33 F32 ((accFacts.drop 27).take 1) (mulSumSpec Rz formulaB) = true := by
  decide +kernel

theorem facts33_28 : factsOk Rz σ33 F32 ((accFacts.drop 28).take 1) (mulSumSpec Rz formulaB) = true := by
  decide +kernel

theorem facts33_29 : factsOk Rz σ33 F32 ((accFacts.drop 29).take 1) (mulSumSpec Rz formulaB) = true := by
  decide +kernel

theorem facts33_30 : factsOk Rz σ33 F32 ((accFacts.drop 30).take 1) (mulSumSpec Rz formulaB) = true := by
  decide +kernel

theorem facts33_31 : factsOk Rz σ33 F32 ((accFacts.drop 31).take 1) (mulSumSpec Rz formulaB) = true := by
  decide +kernel

theorem facts33_32 : factsOk Rz σ33 F32 ((accFacts.drop 32).take 1) (mulSumSpec Rz formulaB) = true := by
  decide +kernel

theorem facts33_33 : factsOk Rz σ33 F32 ((accFacts.drop 33).take 1) (mulSumSpec Rz formulaB) = true := by
  decide +kernel

theorem facts33_34 : factsOk Rz σ33 F32 ((accFacts.drop 34).take 1) (mulSumSpec Rz formulaB) = true := by
  decide +kernel

theorem facts33_35 : factsOk Rz σ33 F32 ((accFacts.drop 35).take 1) (mulSumSpec Rz formulaB) = true := by
  decide +kernel

theorem facts33_36 : factsOk Rz σ33 F32 ((accFacts.drop 36).take 1) (mulSumSpec Rz formulaB) = true := by
  decide +kernel

theorem facts33_37 : factsOk Rz σ33 F32 ((accFacts.drop 37).take 1) (mulSumSpec Rz formulaB) = true := by
  decide +kernel

theorem facts33_38 : factsOk Rz σ33 F32 ((accFacts.drop 38).take 1) (mulSumSpec Rz formulaB) = true := by
  decide +kernel

theorem facts33_39 : factsOk Rz σ33 F32 ((accFacts.drop 39).take 1) (mulSumSpec Rz formulaB) = true := by
  decide +kernel

theorem facts33_40 : factsOk Rz σ33 F32 ((accFacts.drop 40).take 1) (mulSumSpec Rz formulaB) = true := by
  decide +kernel

theorem facts33_41 : factsOk Rz σ33 F32 ((accFacts.drop 41).take 1) (mulSumSpec Rz formulaB) = true := by
  decide +kernel

theorem facts33_42 : factsOk Rz σ33 F32 ((accFacts.drop 42).take 1) (mulSumSpec Rz formulaB) = true := by
  decide +kernel

theorem facts33_43 : factsOk Rz σ33 F32 ((accFacts.drop 43).take 1) (mulSumSpec Rz formulaB) = true := by
  decide +kernel

theorem facts33_44 : factsOk Rz σ33 F32 ((accFacts.drop 44).take 1) (mulSumSpec Rz formulaB) = true := by
  decide +kernel

theorem facts33_45 : factsOk Rz σ33 F32 ((accFacts.drop 45).take 1) (mulSumSpec Rz formulaB) = true := by
  decide +kernel

theorem facts33_46 : factsOk Rz σ33 F32 ((accFacts.drop 46).take 1) (mulSumSpec Rz formulaB) = true := by
  decide +kernel

theorem facts33_47 : factsOk Rz σ33 F32 ((accFacts.drop 47).take 1) (mulSumSpec Rz formulaB) = true := by
  decide +kernel

theorem facts33_end : factsOk Rz σ33 F32 (accFacts.drop 48) (mulSumSpec Rz formulaB) = true := by decide +kernel

/-- The facts, checked in parts (one accumulator word each). -/
theorem facts33 : factsOk Rz σ33 F32 accFacts (mulSumSpec Rz formulaB) = true := by
  have h := (factsOk_drop 0 1 facts33_0 (factsOk_drop 1 1 facts33_1 (factsOk_drop 2 1 facts33_2 (factsOk_drop 3 1 facts33_3 (factsOk_drop 4 1 facts33_4 (factsOk_drop 5 1 facts33_5 (factsOk_drop 6 1 facts33_6 (factsOk_drop 7 1 facts33_7 (factsOk_drop 8 1 facts33_8 (factsOk_drop 9 1 facts33_9 (factsOk_drop 10 1 facts33_10 (factsOk_drop 11 1 facts33_11 (factsOk_drop 12 1 facts33_12 (factsOk_drop 13 1 facts33_13 (factsOk_drop 14 1 facts33_14 (factsOk_drop 15 1 facts33_15 (factsOk_drop 16 1 facts33_16 (factsOk_drop 17 1 facts33_17 (factsOk_drop 18 1 facts33_18 (factsOk_drop 19 1 facts33_19 (factsOk_drop 20 1 facts33_20 (factsOk_drop 21 1 facts33_21 (factsOk_drop 22 1 facts33_22 (factsOk_drop 23 1 facts33_23 (factsOk_drop 24 1 facts33_24 (factsOk_drop 25 1 facts33_25 (factsOk_drop 26 1 facts33_26 (factsOk_drop 27 1 facts33_27 (factsOk_drop 28 1 facts33_28 (factsOk_drop 29 1 facts33_29 (factsOk_drop 30 1 facts33_30 (factsOk_drop 31 1 facts33_31 (factsOk_drop 32 1 facts33_32 (factsOk_drop 33 1 facts33_33 (factsOk_drop 34 1 facts33_34 (factsOk_drop 35 1 facts33_35 (factsOk_drop 36 1 facts33_36 (factsOk_drop 37 1 facts33_37 (factsOk_drop 38 1 facts33_38 (factsOk_drop 39 1 facts33_39 (factsOk_drop 40 1 facts33_40 (factsOk_drop 41 1 facts33_41 (factsOk_drop 42 1 facts33_42 (factsOk_drop 43 1 facts33_43 (factsOk_drop 44 1 facts33_44 (factsOk_drop 45 1 facts33_45 (factsOk_drop 46 1 facts33_46 (factsOk_drop 47 1 facts33_47 facts33_end))))))))))))))))))))))))))))))))))))))))))))))))
  rwa [List.drop_zero] at h

theorem new33 : accNew σ33 accFacts = true := by decide +kernel

/-- The message's total (ghosts 148 to 159) and the folded group (200 to 391) kept. -/
theorem kept33 : ((List.range 12).map (148 + ·) ++ (List.range 192).map (200 + ·)).all
    (fun j => match σ33.lookup j with
      | none => true
      | some (.var j') => j' == j
      | some _ => false) = true := by decide +kernel

/-- Ghost 50's term. -/
theorem σ33_50 : σ33.lookup 50 = some dstG := by decide +kernel

/-- The ghosts below 100 but 50 kept. -/
theorem σ33_low {j : Nat} (hj : j < 100) (h50 : j ≠ 50) : σ33.lookup j = none := by
  have hk : ∀ q ∈ σAt w33.S0 ms 100, 100 ≤ q.1 := σAt_keys
  unfold σ33
  rw [List.lookup_append, lookup_none_of_keys hk hj]
  simp [List.lookup, show (j == 50) = false from beq_false_of_ne h50]

end

end ProverAsm.Bus.X64.VFold.Add
