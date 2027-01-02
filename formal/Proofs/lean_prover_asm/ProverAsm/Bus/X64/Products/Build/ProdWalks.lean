module

public import ProverAsm.Bus.X64.Products.Build.Arith
public import ProverAsm.Bus.X64.Products.Build.Wants
public import ProverAsm.Bus.X64.Products.Closure.KitAbs
public import Elf.X64.Sym.WalkCmd
public import ProverAsm.Heavy
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Products.Build.Arith
public meta import Bridge.ProverX64V3Clmul.Code.Bus.GkrProveProductsWith

/-!
# A tree's levels: the walks of the two products in the code itself

For each step between two templates of `Build/Arith.lean`, the leaf, that it is at the next template (`chainOk`), and the facts of its ghosts.
-/

namespace ProverAsm.Bus.X64.Products.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.Products.Kit ProverAsm.Bus.X64.Products.Closure
open ProverX64V3Clmul.Bus.GkrProveProductsWith (code jumpTargets)

set_option Elab.async false

sym_walk a1 := run code jumpTargets [r913.i] rowS.i rowS.S

sym_walk a2 := run code jumpTargets [r934.i] r913.i r913.S

sym_walk a3 := run code jumpTargets [r944.i] r934.i r934.S

sym_walk a4 := run code jumpTargets [r967.i] r944.i r944.S

sym_walk a5 := run code jumpTargets [r989.i] r967.i r967.S

sym_walk b1 := run code jumpTargets [o1146.i] rootS.i rootS.S

sym_walk b2 := run code jumpTargets [o1171.i] o1146.i o1146.S

sym_walk b3 := run code jumpTargets [o1181.i] o1171.i o1171.S

public section

theorem a1_ok : chainOk (σAt a1.S0 r913 100) rowS r913 a1.S0 [] [] = true := by decide +kernel

theorem a1_facts : factsOk A0 (σAt a1.S0 r913 100) Frow F913 (fun _ _ _ ↦ []) = true := by decide +kernel

theorem a1_fix : fixOk (σAt a1.S0 r913 100) = true := by decide +kernel

theorem a2_ok : chainOk (σAt a2.S0 r934 120) r913 r934 a2.S0 [] [] = true := by decide +kernel

theorem a2_facts : factsOk A0 (σAt a2.S0 r934 120) F913 F934 (fun _ _ _ ↦ []) = true := by decide +kernel

theorem a2_fix : fixOk (σAt a2.S0 r934 120) = true := by decide +kernel

theorem a3_ok : chainOk (σAt a3.S0 r944 140) r934 r944 a3.S0 [] [] = true := by decide +kernel

theorem a3_facts : factsOk A0 (σAt a3.S0 r944 140) F934 F944 (fun _ _ _ ↦ []) = true := by decide +kernel

theorem a3_fix : fixOk (σAt a3.S0 r944 140) = true := by decide +kernel

theorem a4_ok : chainOk (σAt a4.S0 r967 160) r944 r967 a4.S0 [] [] = true := by decide +kernel

theorem a4_facts : factsOk A0 (σAt a4.S0 r967 160) F944 F967 (fun _ _ _ ↦ []) = true := by decide +kernel

theorem a4_fix : fixOk (σAt a4.S0 r967 160) = true := by decide +kernel

theorem a5_ok : chainOk (σAt a5.S0 r989 180) r967 r989 a5.S0 [] [] = true := by decide +kernel

theorem a5_facts : factsOk A0 (σAt a5.S0 r989 180) F967 F989 (fun _ _ _ ↦ []) = true := by decide +kernel

theorem a5_fix : fixOk (σAt a5.S0 r989 180) = true := by decide +kernel

theorem b1_ok : chainOk (σAt b1.S0 o1146 100) rootS o1146 b1.S0 [] [] = true := by decide +kernel

theorem b1_facts : factsOk A0 (σAt b1.S0 o1146 100) Froot F1146 (fun _ _ _ ↦ []) = true := by decide +kernel

theorem b1_fix : fixOk (σAt b1.S0 o1146 100) = true := by decide +kernel

theorem b2_ok : chainOk (σAt b2.S0 o1171 120) o1146 o1171 b2.S0 [] [] = true := by decide +kernel

theorem b2_facts : factsOk A0 (σAt b2.S0 o1171 120) F1146 F1171 (fun _ _ _ ↦ []) = true := by decide +kernel

theorem b2_fix : fixOk (σAt b2.S0 o1171 120) = true := by decide +kernel

theorem b3_ok : chainOk (σAt b3.S0 o1181 140) o1171 o1181 b3.S0 [] [] = true := by decide +kernel

theorem b3_facts : factsOk A0 (σAt b3.S0 o1181 140) F1171 F1181 (fun _ _ _ ↦ []) = true := by decide +kernel

theorem b3_fix : fixOk (σAt b3.S0 o1181 140) = true := by decide +kernel

theorem a5_red : ((σAt a5.S0 r989 180).lookup 182).any (redJ 163 164) = true := by decide +kernel

theorem b2_red : ((σAt b2.S0 o1171 120).lookup 120).any (redJ 100 101) = true := by decide +kernel

theorem storeR_ok : walkOk code jumpTargets [992] storeR wStoreR = true ∧ staysB wrC wStoreR = true := by decide +kernel

theorem storeO_ok : walkOk code jumpTargets [1183] storeO wStoreO = true ∧ staysB wrC wStoreO = true := by decide +kernel

end

end ProverAsm.Bus.X64.Products.Build
