module

public import ProverAsm.Bus.X64.Products.LayerVecs.Cuts
public import Elf.X64.Sym.WalkCmd
public import ProverAsm.Commit.X64.Finish.Kit
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Products.LayerVecs.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Field.Gf264x3F192Vec3

/-!
# `drop_glue::<[Vec<Vec<F192>>; 3]>`'s walks

One walk from each cut (`Cuts.lean`), the entry's included.
-/

namespace ProverAsm.Bus.X64.Products.LayerVecs

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Field.Gf264x3F192Vec3

set_option Elab.async false

@[expose] public section

sym_walk wE := run code (jumpTable code) cuts cE.i cE.S
sym_walk wT1 := run code (jumpTable code) cuts (cT 1).i (cT 1).S
sym_walk wT2 := run code (jumpTable code) cuts (cT 2).i (cT 2).S
sym_walk wH0 := run code (jumpTable code) cuts (cH 0).i (cH 0).S
sym_walk wH1 := run code (jumpTable code) cuts (cH 1).i (cH 1).S
sym_walk wH2 := run code (jumpTable code) cuts (cH 2).i (cH 2).S
sym_walk wC0 := run code (jumpTable code) cuts (cC 0).i (cC 0).S
sym_walk wC1 := run code (jumpTable code) cuts (cC 1).i (cC 1).S
sym_walk wC2 := run code (jumpTable code) cuts (cC 2).i (cC 2).S
sym_walk wO0 := run code (jumpTable code) cuts (cO 0).i (cO 0).S
sym_walk wO1 := run code (jumpTable code) cuts (cO 1).i (cO 1).S
sym_walk wO2 := run code (jumpTable code) cuts (cO 2).i (cO 2).S

/-! ## The edges' checks -/

theorem wE_ok : edgeOk2 (σS 1) cE (cH 0) 3 wE.S1 [(0, 0, 48)] = true ∧
    edgeOk2 (σSO 0) cE (cO 0) 3 wE.S0 [(0, 0, 48)] = true := by decide +kernel

theorem wT1_ok : edgeOk2 (σS 3) (cT 1) (cH 1) 4 wT1.S1 [] = true ∧
    edgeOk2 (σSO 1) (cT 1) (cO 1) 4 wT1.S0 [] = true := by decide +kernel

theorem wT2_ok : edgeOk2 (σS 3) (cT 2) (cH 2) 4 wT2.S1 [] = true ∧
    edgeOk2 (σSO 2) (cT 2) (cO 2) 4 wT2.S0 [] = true := by decide +kernel

theorem wH0_ok : edgeOk2 (σO 0) (cH 0) (cO 0) 3 wH0.S0 [] = true ∧
    edgeOk2 (σN 0) (cH 0) (cH 0) 3 wH0.S0 [] = true ∧
    callOk2 [] [] [] (cH 0) (cC 0) 4 wH0.S1 [(0, 0, 48)] [] [] = true := by decide +kernel

theorem wH1_ok : edgeOk2 (σO 1) (cH 1) (cO 1) 4 wH1.S0 [] = true ∧
    edgeOk2 (σN 1) (cH 1) (cH 1) 4 wH1.S0 [] = true ∧
    callOk2 [] [] [] (cH 1) (cC 1) 5 wH1.S1 [(0, 0, 48)] [] [] = true := by decide +kernel

theorem wH2_ok : edgeOk2 (σO 2) (cH 2) (cO 2) 4 wH2.S0 [] = true ∧
    edgeOk2 (σN 2) (cH 2) (cH 2) 4 wH2.S0 [] = true ∧
    callOk2 [] [] [] (cH 2) (cC 2) 5 wH2.S1 [(0, 0, 48)] [] [] = true := by decide +kernel

theorem wC0_ok : edgeOk2 (σO 0) (cC 0) (cO 0) 3 wC0.S0 [] = true ∧
    edgeOk2 (σN 0) (cC 0) (cH 0) 3 wC0.S0 [] = true := by decide +kernel

theorem wC1_ok : edgeOk2 (σO 1) (cC 1) (cO 1) 4 wC1.S0 [] = true ∧
    edgeOk2 (σN 1) (cC 1) (cH 1) 4 wC1.S0 [] = true := by decide +kernel

theorem wC2_ok : edgeOk2 (σO 2) (cC 2) (cO 2) 4 wC2.S0 [] = true ∧
    edgeOk2 (σN 2) (cC 2) (cH 2) 4 wC2.S0 [] = true := by decide +kernel

theorem wO0_ok : edgeOk2 σT (cO 0) (cT 1) 4 wO0.S0 [] = true ∧
    callOk2 σT [] [] (cO 0) (cT 1) 4 wO0.S1 [(0, 0, 48)] [] [] = true := by decide +kernel

theorem wO1_ok : edgeOk2 σT (cO 1) (cT 2) 4 wO1.S0 [] = true ∧
    callOk2 σT [] [] (cO 1) (cT 2) 4 wO1.S1 [(0, 0, 48)] [] [] = true := by decide +kernel

theorem wO2_ok : exitOk 48 (cO 2).toCut wO2.S0 (.var 16) [] = true ∧
    ProverAsm.Commit.X64.Finish.tailOk 48 (cO 2).toCut wO2.S1 [] = true := by decide +kernel

/-! ## The walks, by tree -/

/-- The test `x = 0` of a word `x`. -/
abbrev z0 (x : Sym) : SBool := .cmp .eq .W64 x (.lit 0)

/-- The entry's walk: tree 0's length tested. -/
theorem wE_gen : ∃ S0 S1 : SState,
    run code (jumpTable code) cuts cE.i cE.S = some
      [⟨[(z0 (.bin .and .W64 (.load 1 16 8) (.load 1 16 8)), true)], S0, .at (cO 0).i⟩,
        ⟨[(z0 (.bin .and .W64 (.load 1 16 8) (.load 1 16 8)), false)], S1, .at (cH 0).i⟩] ∧
    edgeOk2 (σSO 0) cE (cO 0) 3 S0 [(0, 0, 48)] = true ∧ edgeOk2 (σS 1) cE (cH 0) 3 S1 [(0, 0, 48)] = true ∧
    writesWithin S0 [(0, 0, 48)] = true ∧ writesWithin S1 [(0, 0, 48)] = true ∧
    (cE.dirty ++ [(0, 0, 48)]).all (covered (σSO 0) [] cE (cO 0)) = true ∧
    (cE.dirty ++ [(0, 0, 48)]).all (covered (σS 1) [] cE (cH 0)) = true :=
  ⟨_, _, wE, wE_ok.2, wE_ok.1, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- Tree `t`'s start, `t = 1, 2`: its length tested. -/
theorem wT_gen {t : Nat} (h1 : 1 ≤ t) (ht : t < 3) : ∃ S0 S1 : SState,
    run code (jumpTable code) cuts (cT t).i (cT t).S = some
      [⟨[(z0 (.bin .and .W64 (.load 3 16 8) (.load 3 16 8)), true)], S0, .at (cO t).i⟩,
        ⟨[(z0 (.bin .and .W64 (.load 3 16 8) (.load 3 16 8)), false)], S1, .at (cH t).i⟩] ∧
    edgeOk2 (σSO t) (cT t) (cO t) 4 S0 [] = true ∧ edgeOk2 (σS 3) (cT t) (cH t) 4 S1 [] = true ∧
    writesWithin S0 [] = true ∧ writesWithin S1 [] = true ∧
    ((cT t).dirty ++ []).all (covered (σSO t) [] (cT t) (cO t)) = true ∧
    ((cT t).dirty ++ []).all (covered (σS 3) [] (cT t) (cH t)) = true := by
  match t, h1, ht with
  | 1, _, _ => exact ⟨_, _, wT1, wT1_ok.2, wT1_ok.1, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel⟩
  | 2, _, _ => exact ⟨_, _, wT2, wT2_ok.2, wT2_ok.1, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel⟩

/-- The inner loop's head: the last header with no capacity to the outer test, the next one, or
`free` of the inner buffer. -/
theorem wH_gen {t : Nat} (ht : t < 3) : ∃ S0 S1 : SState,
    run code (jumpTable code) cuts (cH t).i (cH t).S = some
      [⟨[(z0 (.bin .sub .W64 (.var 21) (.lit 1)), true), (z0 (.load (ir t) 0 8), true)], S0, .at (cO t).i⟩,
        ⟨[(z0 (.bin .sub .W64 (.var 21) (.lit 1)), false), (z0 (.load (ir t) 0 8), true)], S0, .at (cH t).i⟩,
        ⟨[(z0 (.load (ir t) 0 8), false)], S1, .call "free" (cC t).i⟩] ∧
    edgeOk2 (σO t) (cH t) (cO t) (baseRs t).length S0 [] = true ∧
    edgeOk2 (σN t) (cH t) (cH t) (baseRs t).length S0 [] = true ∧
    callOk2 [] [] [] (cH t) (cC t) (baseRs t).length.succ S1 [(0, 0, 48)] [] [] = true ∧
    writesWithin S0 [] = true ∧ writesWithin S1 [(0, 0, 48)] = true ∧
    S1.reg .rdi = some (.load (ir t) 8 8) ∧ S1.reg .rsp = some (.ptr 0 0) ∧
    ((cH t).dirty ++ []).all (covered (σO t) [] (cH t) (cO t)) = true ∧
    ((cH t).dirty ++ []).all (covered (σN t) [] (cH t) (cH t)) = true ∧
    ((cH t).dirty ++ [(0, 0, 48)] ++ []).all (covered [] (exOf [] []) (cH t) (cC t)) = true := by
  match t, ht with
  | 0, _ => exact ⟨_, _, wH0, wH0_ok.1, wH0_ok.2.1, wH0_ok.2.2, by decide +kernel, by decide +kernel, rfl, rfl,
      by decide +kernel, by decide +kernel, by decide +kernel⟩
  | 1, _ => exact ⟨_, _, wH1, wH1_ok.1, wH1_ok.2.1, wH1_ok.2.2, by decide +kernel, by decide +kernel, rfl, rfl,
      by decide +kernel, by decide +kernel, by decide +kernel⟩
  | 2, _ => exact ⟨_, _, wH2, wH2_ok.1, wH2_ok.2.1, wH2_ok.2.2, by decide +kernel, by decide +kernel, rfl, rfl,
      by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- After `free` of an inner buffer: the outer test or the next header. -/
theorem wC_gen {t : Nat} (ht : t < 3) : ∃ S0 : SState,
    run code (jumpTable code) cuts (cC t).i (cC t).S = some
      [⟨[(z0 (.bin .sub .W64 (.var 21) (.lit 1)), true)], S0, .at (cO t).i⟩,
        ⟨[(z0 (.bin .sub .W64 (.var 21) (.lit 1)), false)], S0, .at (cH t).i⟩] ∧
    edgeOk2 (σO t) (cC t) (cO t) (baseRs t).length S0 [] = true ∧
    edgeOk2 (σN t) (cC t) (cH t) (baseRs t).length S0 [] = true ∧ writesWithin S0 [] = true ∧
    ((cC t).dirty ++ []).all (covered (σO t) [] (cC t) (cO t)) = true ∧
    ((cC t).dirty ++ []).all (covered (σN t) [] (cC t) (cH t)) = true := by
  match t, ht with
  | 0, _ => exact ⟨_, wC0, wC0_ok.1, wC0_ok.2, by decide +kernel, by decide +kernel, by decide +kernel⟩
  | 1, _ => exact ⟨_, wC1, wC1_ok.1, wC1_ok.2, by decide +kernel, by decide +kernel, by decide +kernel⟩
  | 2, _ => exact ⟨_, wC2, wC2_ok.1, wC2_ok.2, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- The outer test of tree `t < 2`: the next tree's start, after `free` of the outer buffer when it
has a capacity. -/
theorem wO_gen {t : Nat} (ht : t < 2) : ∃ S0 S1 : SState,
    run code (jumpTable code) cuts (cO t).i (cO t).S = some
      [⟨[(z0 (.load (hr t) 0 8), true)], S0, .at (cT (t + 1)).i⟩,
        ⟨[(z0 (.load (hr t) 0 8), false)], S1, .call "free" (cT (t + 1)).i⟩] ∧
    edgeOk2 σT (cO t) (cT (t + 1)) 4 S0 [] = true ∧
    callOk2 σT [] [] (cO t) (cT (t + 1)) 4 S1 [(0, 0, 48)] [] [] = true ∧
    writesWithin S0 [] = true ∧ writesWithin S1 [(0, 0, 48)] = true ∧
    S1.reg .rdi = some (.var 22) ∧ S1.reg .rsp = some (.ptr 0 0) ∧
    ((cO t).dirty ++ []).all (covered σT [] (cO t) (cT (t + 1))) = true ∧
    ((cO t).dirty ++ [(0, 0, 48)] ++ []).all (covered σT (exOf [] []) (cO t) (cT (t + 1))) = true := by
  match t, ht with
  | 0, _ => exact ⟨_, _, wO0, wO0_ok.1, wO0_ok.2, by decide +kernel, by decide +kernel, rfl, rfl, by decide +kernel,
      by decide +kernel⟩
  | 1, _ => exact ⟨_, _, wO1, wO1_ok.1, wO1_ok.2, by decide +kernel, by decide +kernel, rfl, rfl, by decide +kernel,
      by decide +kernel⟩

/-- The last outer test: the return, or the tail call of `free` on the outer buffer. -/
theorem wO2_gen : ∃ S0 S1 : SState,
    run code (jumpTable code) cuts (cO 2).i (cO 2).S = some
      [⟨[(z0 (.load 3 0 8), true)], S0, .ret (.var 16)⟩, ⟨[(z0 (.load 3 0 8), false)], S1, .out "free"⟩] ∧
    exitOk 48 (cO 2).toCut S0 (.var 16) [] = true ∧ ProverAsm.Commit.X64.Finish.tailOk 48 (cO 2).toCut S1 [] = true ∧
    writesWithin S0 [] = true ∧ writesWithin S1 [] = true ∧ S1.reg .rdi = some (.var 22) :=
  ⟨_, _, wO2, wO2_ok.1, wO2_ok.2, by decide +kernel, by decide +kernel, rfl⟩

end

end ProverAsm.Bus.X64.Products.LayerVecs
