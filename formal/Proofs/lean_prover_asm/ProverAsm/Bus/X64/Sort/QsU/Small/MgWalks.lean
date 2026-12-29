module

public import ProverAsm.Bus.X64.Sort.QsU.Small.Cuts
public import ProverAsm.Bus.X64.Sort.QsL.Edges
public import ProverAsm.Commit.X64.Finish.Kit
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Sort.QsU.Small.Cuts

/-!
# `small_sort_network`'s merge: its walks and their checks

The walks of the merge's cuts (`m653`, `mg`, `od`), of `memcpy`'s call (`cpF`) and of the return (`cr`), and by the
kernel on their states: each edge (`edgeOk2`), the ghosts each edge
sets (`σOf`, as lists), the elements each leaf stores (`stMg`, `stOd`), the call (`callOk2`), the return (`exitOk`)
and the cuts `Qs.AtQ.shrink` and `Qs.AtQ.grow` take (`ShrinkOk`).
-/

namespace ProverAsm.Bus.X64.Sort.QsU.Small

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Std.UsizeLt4
open ProverAsm.Bus.X64.Sort.QsU (jt F)
open ProverAsm.Bus.X64.Sort.QsL (σOf limOf)

set_option Elab.async false

@[expose] public section

sym_walk wM653 := run code jt cutsN m653.i m653.S
sym_walk wMg := run code jt cutsN mg.i mg.S
sym_walk wOd := run code jt cutsN od.i od.S
sym_walk wCpF := run code jt cutsN cpF.i cpF.S
sym_walk wCr := run code jt cutsN cr.i cr.S

/-! ## The stores -/

/-- The fronts' compare: the right run's front below the left's. -/
abbrev cF : SBool := .cmp .ult .W64 (.load 3 0 8) (.load 2 0 8)

/-- The backs' compare: the right run's back below the left's. -/
abbrev cB : SBool := .cmp .ult .W64 (.load 5 0 8) (.load 4 0 8)

/-- The output's front: the fronts' smaller, the left one's on a tie. -/
abbrev vF : Sym := .ite cF (.load 3 0 8) (.load 2 0 8)

/-- The output's back: the backs' larger, the left one's on a tie. -/
abbrev vB : Sym := .ite (cB.not.and (SBool.cmp .eq .W64 (.load 5 0 8) (.load 4 0 8)).not) (.load 5 0 8) (.load 4 0 8)

/-- The odd element: the left run's front while it is not spent, else the right run's. -/
abbrev cO : SBool := .cmp .ult .W64 (.var 34) (.var 36)

abbrev vO : Sym := .ite cO (.load 2 0 8) (.load 3 0 8)

/-- A word `v` stored at region `r`. -/
def stW (Sy : SState) (r : Nat) (v : Sym) : Bool :=
  (List.range 8).all fun t => findWrite r (0 + t) Sy.mem == some (v, t)

/-- The loop's stores: the output's front (region 6) and back (region 7). -/
def stMg (Sy : SState) : Bool := stW Sy 6 vF && stW Sy 7 vB

theorem stW_spec {Sy : SState} {r : Nat} {v : Sym} (h : stW Sy r v = true) :
    ∀ t < 8, findWrite r (0 + t) Sy.mem = some (v, t) := fun t ht => by
  have := List.all_eq_true.mp h t (List.mem_range.mpr ht)
  exact beq_iff_eq.mp this

theorem stMg0 : stMg wMg.S0 = true := by decide +kernel
theorem stMg1 : stMg wMg.S1 = true := by decide +kernel
theorem stMg3 : stMg wMg.S3 = true := by decide +kernel
theorem stOd0 : stW wOd.S0 4 vO = true := by decide +kernel

/-! ## The ghosts the edges set -/

theorem σM653 : σOf mg wM653.S0 =
    [(20, .var 20), (21, .var 21), (26, .var 20), (27, .var 41), (28, .bin .add .W64 (.var 41)
      (.lit 18446744073709551608)),
      (29, .bin .add .W64 (.lit 18446744073709551608) (.bin .add .W64 (.var 20) (.bin .mul .W64 (.var 21) (.lit 8)))),
      (30, .ptr 0 (-256)), (32, .lit 0), (33, .un .neg .W64 (.var 40)),
      (31, .bin .add .W64 (.bin .add .W64 (.lit 64) (.bin .add .W64 (.ptr 0 (-328))
        (.bin .mul .W64 (.var 21) (.lit 8))))
        (.bin .mul .W64 (.lit 0) (.lit 8)))] := by decide +kernel

/-- A run's step from the front: `8` when the compare is `c`. -/
abbrev stepF (c : SBool) : Sym := .bin .mul .W64 (.bin .merge .W8 (.lit 0) (.ite c (.lit 1) (.lit 0))) (.lit 8)

theorem σMg : σOf mg wMg.S0 =
    [(20, .var 20), (21, .var 21), (26, .bin .add .W64 (.var 26) (stepF cF.not)),
      (27, .bin .add .W64 (.var 27) (stepF cF)),
      (28, .bin .add .W64 (.var 28) (.bin .mul .W64 (.bin .sub .W64 (.lit 0) (.ite cB (.lit 1) (.lit 0))) (.lit 8))),
      (29, .bin .add .W64 (.var 29)
        (.bin .mul .W64 (.bin .add .W64 (.lit 18446744073709551615) (.ite cB (.lit 1) (.lit 0))) (.lit 8))),
      (30, .bin .add .W64 (.lit 8) (.var 30)), (32, .bin .sub .W64 (.var 32) (.lit 1)), (33, .var 33),
      (31, .bin .add .W64 (.bin .add .W64 (.lit 64) (.bin .add .W64 (.ptr 0 (-328))
        (.bin .mul .W64 (.var 21) (.lit 8))))
        (.bin .mul .W64 (.bin .sub .W64 (.var 32) (.lit 1)) (.lit 8)))] := by decide +kernel

theorem σMgOd : σOf od wMg.S1 =
    [(20, .var 20), (21, .var 21), (34, .bin .add .W64 (.var 26) (stepF cF.not)),
      (35, .bin .add .W64 (.var 27) (stepF cF)),
      (36, .bin .add .W64 (.lit 8) (.bin .add .W64 (.var 28)
        (.bin .mul .W64 (.bin .sub .W64 (.lit 0) (.ite cB (.lit 1) (.lit 0))) (.lit 8)))),
      (37, .bin .add .W64 (.lit 8) (.bin .add .W64 (.var 29)
        (.bin .mul .W64 (.bin .add .W64 (.lit 18446744073709551615) (.ite cB (.lit 1) (.lit 0))) (.lit 8)))),
      (38, .bin .add .W64 (.lit 8) (.var 30))] := by decide +kernel

theorem σMgCp : σOf cp wMg.S3 = [(20, .var 20), (21, .var 21)] := by decide +kernel
theorem σOdCp : σOf cp wOd.S0 = [(20, .var 20), (21, .var 21)] := by decide +kernel

/-! ## The edges -/

theorem okM653Mg : edgeOk2 (σOf mg wM653.S0) m653 mg 2 wM653.S0 (limOf m653) = true := by decide +kernel
theorem okMgMg : edgeOk2 (σOf mg wMg.S0) mg mg 2 wMg.S0 (limOf mg) = true := by decide +kernel
theorem okMgOd : edgeOk2 (σOf od wMg.S1) mg od 2 wMg.S1 (limOf mg) = true := by decide +kernel
theorem okMgCp : edgeOk2 (σOf cp wMg.S3) mg cp 2 wMg.S3 (limOf mg) = true := by decide +kernel
theorem okOdCp : edgeOk2 (σOf cp wOd.S0) od cp 2 wOd.S0 (limOf od) = true := by decide +kernel
theorem regsCpF : wCpF.S0.reg .rdi = some (.var 20) ∧ wCpF.S0.reg .rsi = some (.ptr 0 80) ∧
    wCpF.S0.reg .rdx = some (.bin .shl .W64 (.var 21) (.lit 3)) ∧ wCpF.S0.reg .rsp = some (.ptr 0 0) := by
  decide +kernel
theorem wwCpF : writesWithin wCpF.S0 [(0, 0, 8)] = true := by decide +kernel
theorem okCpFCr : callOk2 (σOf cr wCpF.S0) [] [] cpF cr 2 wCpF.S0 (limOf cpF) [] [] = true := by decide +kernel
theorem okCrRet : exitOk F cr.toCut wCr.S0 (.var 16) (limOf cr) = true := by decide +kernel
theorem shrT653 : Qs.ShrinkOk t653 F dF = true := by decide +kernel
theorem shrCpF : Qs.ShrinkOk cpF F dF = true := by decide +kernel

end

end ProverAsm.Bus.X64.Sort.QsU.Small
