module

public import ProverAsm.Layout.X64.Build.Back.EndCuts
public import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution
import ProverAsm.Heavy
public meta import ProverAsm.Layout.X64.Build.Back.EndCuts

/-!
# The build's end (S6), 2581 to 2656 (x86-64): its walks

Each walk's leaves: the calls of `free` with their argument, the branches past a `free` with their condition, the
pages'
loop.
-/

namespace ProverAsm.Layout.X64.Build.Back

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Layout.X64.Build.T ProverAsm.Layout.X64.Build.Disp
open ProverX64V3Clmul.Prove.CpuProveExecution (code)

@[expose] public section

/-- A call of `free` that returns to `r`, its argument `x`. -/
def isFree (r : Nat) (x : Sym) (lf : Leaf) : Bool :=
  (lf.stop == .call "free" r || lf.stop == .callAt (.label "free") r) && lf.S.reg .rsp == some (.ptr 0 0) && lf.S.reg
      .rdi == some x

/-- Ghost `v` is zero. -/
def isZ (v : Nat) : SBool := .cmp .eq .W64 (.var v) (.lit 0)

/-- A `free` of `x` unless ghost `v` is zero, then the code at `r`. -/
def optFree (r v : Nat) (x : Sym) (lf : Leaf) : Bool :=
  (isFree r x lf && lf.conds.contains (isZ v, false)) || (lf.stop == .at r && lf.conds.contains (isZ v, true))

/-- The windows' `free`. -/
def chkW (t : Nat) (lf : Leaf) : Bool := oldTo 264 (c2581F t) tgtF lf && isFree 2586 (.var 173) lf

/-- The `Witness`, `g_powers`' buffer's `free`. -/
def chkG (lf : Leaf) : Bool := oldTo 264 c2586 tgtF lf && optFree 2624 26 (.var 22) lf

/-- The execution's `memcpy`. -/
def chkM (lf : Leaf) : Bool :=
  oldTo 271 c2624 tgtF lf && lf.stop == .call "memcpy" 2632 && lf.S.reg .rsp == some (.ptr 0 0) && lf.S.reg .rdi == some
      (.ptr 0 488) &&
    lf.S.reg .rsi == some (.ptr 1 0) && lf.S.reg .rdx == some (.lit 296) &&
        (σB { B := c2632, call := some "memcpy", resM := resEx, clim :=
      [(0, 488, 784)] } lf.S).lookup 271 == some (.load 1 288 8)

/-- To the pages' loop at the index `i` where the condition `e` holds, else the pages' `Vec`'s `free`. -/
def chkN (A : Cut2) (e : SBool × Bool) (i : Sym) (lf : Leaf) : Bool :=
  (lf.stop == .at 2639 && lf.conds.contains e && match tgtF 2639 with
    | some t => pB (σB t.e lf.S) [] A t.e.B == 23 && (σB t.e lf.S).all (fun q ↦ decide (272 ≤ q.1)) &&
        ((σB t.e lf.S).lookup 272).getD
      (.var 272) == i &&
        (σB t.e lf.S).lookup 273 == some (pgAt i)
    | none => false) ||
  (lf.conds.contains (e.1, !e.2) && oldTo 272 A tgtF lf && optFree 2650 264 (.var 265) lf)

/-- A page's `free`. -/
def chkI (lf : Leaf) : Bool :=
  oldTo 272 c2639 tgtF lf && isFree 2643 (.load 23 0 8) lf &&
    (σB { B := c2643, call := some "free" } lf.S).lookup 272 == some (.bin .add .W64 (.var 272) (.lit 1))

/-- The unconstrained reads' buffer's `free`. -/
def chkU (lf : Leaf) : Bool := oldTo 272 c2650 tgtF lf && optFree 2655 267 (.var 268) lf

/-- The stop. -/
def chkE (lf : Leaf) : Bool := oldTo 272 c2655 tgtF lf && lf.stop == .at 2656

/-- The pages' `Vec` is not empty. -/
def somePg : SBool × Bool := (.cmp .eq .W64 (.bin .and .W64 (.var 266) (.var 266)) (.lit 0), false)

/-- A page is left. -/
def morePg : SBool × Bool := (.not (.cmp .eq .W64 (.var 266) (.var 272)), true)

end

public section

theorem win_ok : ∀ t < 2, walkT (c2581F t) cutsF limF false tgtF (chkW t) 2581 (c2581F t).S = true := by heavy_decide
theorem gp_ok : walkT c2586 cutsF limF false tgtF chkG 2586 c2586.S = true := by heavy_decide
theorem mv_ok : walkT c2624 cutsF limF false tgtF chkM 2624 c2624.S = true := by heavy_decide
theorem pg0_ok : walkT c2632 cutsF limZ false tgtF (chkN c2632 somePg (.lit 0)) 2632 c2632.S = true := by heavy_decide
theorem pgi_ok : walkT c2639 cutsF limZ false tgtF chkI 2639 c2639.S = true := by heavy_decide
theorem pgn_ok : walkT c2643 cutsF limZ false tgtF (chkN c2643 morePg (.var 272)) 2643 c2643.S = true :=
    by heavy_decide
theorem ur_ok : walkT c2650 cutsF limZ false tgtF chkU 2650 c2650.S = true := by heavy_decide
theorem last_ok : walkT c2655 cutsF limZ false tgtF chkE 2655 c2655.S = true := by heavy_decide

end

end ProverAsm.Layout.X64.Build.Back
