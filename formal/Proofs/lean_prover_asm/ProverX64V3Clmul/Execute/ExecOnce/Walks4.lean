module

public import ProverX64V3Clmul.Execute.ExecOnce.Cuts4
public import ProverX64V3Clmul.Execute.ExecOnce.Walks0
public meta import ProverX64V3Clmul.Execute.ExecOnce.Cuts4
public meta import ProverX64V3Clmul.Execute.ExecOnce.Jt
public meta import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteExecuteOnce
public import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.Call2
public meta import Elf.X64.Sym.WalkCmd

/-!
# `execute_once` (x86-64): the walks past the dispatch to the parts' drop (`ExecOnce.Cuts4`)

Each walk's leaves in the walker's order (run P1t, `explore-execonce-p1t.txt`, every check below
evaluated `true` there; `sym_walk` names each distinct state once):

- `wk381` from `post`: `S0` to `al4`; `S1` the capacity overflow of `4 k`,
  `handle_error` (406) with RDI zero: no allocation failure, to be shown dead (`4 k ≤ 2^63 - 4`);
- `wk407` from `al4`: `S0` `k = 0`, to `p451`; `S1` `malloc(4 k)`;
- `wk414` from `hsRet`: `S0` null, `handle_error`; `S1` to `p451`;
- `wk451` from `p451`: `S0` no part, to `c893`; `S1` to `p470`;
- `wk470` from `p470`: `S0` `None`, to `c893`; `S1` to `lp79`;
- `wk492` from `lp79`: `S0` no names, to `c861`; `S1` `malloc(4 len)`;
- `wk893` from `c893`: `S0` none left, to `c925`; `S1` to `c910`;
- `wk910`, `wk916`, `wk922`: the drop's loop, its two `free`s through R13;
- `wk925` from `c925`: `S0` no buffer, to `c931`; `S1` its `free`.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.ExecuteExecuteOnce

set_option Elab.async false

sym_walk wk381 := run code jt cuts4 post.i post.S
sym_walk wk407 := run code jt cuts4 al4.i al4.S
sym_walk wk414 := run code jt cuts4 hsRet.i hsRet.S
sym_walk wk451 := run code jt cuts4 p451.i p451.S
sym_walk wk470 := run code jt cuts4 p470.i p470.S
sym_walk wk492 := run code jt cuts4 lp79.i lp79.S
sym_walk wk893 := run code jt cuts4 c893.i c893.S
sym_walk wk910 := run code jt cuts4 c910.i c910.S
sym_walk wk916 := run code jt cuts4 c916.i c916.S
sym_walk wk922 := run code jt cuts4 c922.i c922.S
sym_walk wk925 := run code jt cuts4 c925.i c925.S

public section

/-- Into the parts loop's first state: the empty `Vec`s and `stream_of`. -/
@[expose] def σ0 : List (Nat × Sym) :=
  [(56, .lit 0), (57, .lit 8), (58, .lit 0), (59, .lit 0), (60, .lit 8), (61, .lit 0),
    (62, .label anon14), (63, .lit 0), (64, .lit 0), (65, .lit 0), (66, .lit 0), (67, .lit 0),
    (69, .var 54), (70, .var 53)]

/-- Into `lp79` at the first part. -/
@[expose] def σ79 : List (Nat × Sym) :=
  σ0 ++ [(55, .var 48), (68, addc (.var 48) 56), (71, .load 12 0 8)]

/-- The part's fields at 492 (region 12) into ghosts, `printing` merged. -/
@[expose] def σPart : List (Nat × Sym) :=
  [(85, .load 12 16 8), (86, .load 12 8 8), (87, .load 12 24 8), (88, .load 12 32 8),
    (89, .load 12 40 8), (67, .bin .merge .W8 (.var 67) (.bin .or .W8 (.var 67) (.load 12 48 1)))]

/-- Into the drop's loop: R14 the part's `32`, RBX the parts left (`(end - it) / 56`). -/
@[expose] def σ910 : List (Nat × Sym) :=
  [(81, .bin .add .W64 (.lit 32) (.var 80)),
    (83, .bin .mulhi .W64 (.lit 2635249153387078803)
      (.bin .shr .W64 (.bin .sub .W64 (.bin .add .W64 (.var 48) (.bin .mul .W64 (.var 49) (.lit 56)))
        (.var 80)) (.lit 3))),
    (82, .var 80)]

/-- The drop's next part. -/
@[expose] def σNext : List (Nat × Sym) :=
  [(81, .bin .add .W64 (.lit 56) (.var 81)), (83, .bin .sub .W64 (.var 83) (.lit 1)),
    (82, addc (.var 82) 56)]

/-- `post`'s edges (`wk381`). -/
theorem ok_post :
    edgeOk2 [] post al4 12 wk381.S0 lim0 = true := by
  decide +kernel

/-- `al4`'s edges (`wk407`). -/
theorem ok_al4 :
    callOk2 [] [(.rax, 53)] [] al4 hsRet 12 wk407.S1 lim0 [] [] = true ∧
    edgeOk2 [(53, .lit 4), (54, .lit 0)] al4 p451 12 wk407.S0 lim0 = true := by
  decide +kernel

/-- `hsRet`'s edges (`wk414`). -/
theorem ok_hsRet :
    edgeOk2 [(54, .var 43)] hsRet p451 12 wk414.S1 lim0 = true := by
  decide +kernel

/-- `p451`'s edges (`wk451`). -/
theorem ok_p451 :
    edgeOk2 [] p451 p470 12 wk451.S1 lim0 = true ∧
    edgeOk2 (σ0 ++ [(80, .var 48)]) p451 c893 12 wk451.S0 lim0 = true := by
  decide +kernel

/-- `p470`'s edges (`wk470`). -/
theorem ok_p470 :
    edgeOk2 σ79 p470 lp79 13 wk470.S1 lim0 = true ∧
    edgeOk2 (σ0 ++ [(80, addc (.var 48) 56)]) p470 c893 12 wk470.S0 lim0 = true := by
  decide +kernel

/-- `lp79`'s edges (`wk492`). -/
theorem ok_lp79 :
    callOk2 σPart [(.rax, 72)] [] lp79 c514 12 wk492.S1 lim0 [] [] = true ∧
    edgeOk2 σPart lp79 c861 12 wk492.S0 lim0 = true := by
  decide +kernel

/-- `c893`'s edges (`wk893`). -/
theorem ok_c893 :
    edgeOk2 [] c893 c925 12 wk893.S0 lim0 = true ∧
    edgeOk2 σ910 c893 c910 12 wk893.S1 lim0 = true := by
  decide +kernel

/-- `c910`'s edges (`wk910`). -/
theorem ok_c910 :
    edgeOk2 [] c910 c916 13 wk910.S0 lim0 = true ∧
    callOk2 [] [] [] c910 c916 13 wk910.S1 lim0 [] [] = true := by
  decide +kernel

/-- `c916`'s edges (`wk916`). -/
theorem ok_c916 :
    edgeOk2 [] c916 c925 12 wk916.S0 lim0 = true ∧
    edgeOk2 σNext c916 c910 12 wk916.S1 lim0 = true ∧
    callOk2 [] [] [] c916 c922 13 wk916.S2 lim0 [] [] = true := by
  decide +kernel

/-- `c922`'s edges (`wk922`). -/
theorem ok_c922 :
    edgeOk2 [] c922 c925 12 wk922.S0 lim0 = true ∧
    edgeOk2 σNext c922 c910 12 wk922.S1 lim0 = true := by
  decide +kernel

/-- `c925`'s edges (`wk925`). -/
theorem ok_c925 :
    edgeOk2 [] c925 c931 12 wk925.S0 lim0 = true ∧
    callOk2 [] [] [] c925 c931 12 wk925.S1 lim0 [] [] = true := by
  decide +kernel

/-! ## The calls' arguments -/

/-- `al4`'s call (leaf 1). -/
theorem call_al4_1 :
    wk407.S1.reg .rsp = some (.ptr 0 0) ∧
    wk407.S1.reg .rdi = some k4S := by
  decide +kernel

/-- `lp79`'s call (leaf 1). -/
theorem call_lp79_1 :
    wk492.S1.reg .rsp = some (.ptr 0 0) ∧
    wk492.S1.reg .rdi = some (.bin .mul .W64 (.load 12 16 8) (.lit 4)) := by
  decide +kernel

/-- `c910`'s call (leaf 1). -/
theorem call_c910_1 :
    wk910.S1.reg .rsp = some (.ptr 0 0) ∧
    wk910.S1.reg .rdi = some (.load 12 8 8) := by
  decide +kernel

/-- `c916`'s call (leaf 2). -/
theorem call_c916_2 :
    wk916.S2.reg .rsp = some (.ptr 0 0) ∧
    wk916.S2.reg .rdi = some (.load 12 32 8) := by
  decide +kernel

/-- `c925`'s call (leaf 1). -/
theorem call_c925_1 :
    wk925.S1.reg .rsp = some (.ptr 0 0) ∧
    wk925.S1.reg .rdi = some (.var 48) := by
  decide +kernel

end

end ProverX64V3Clmul.Execute.ExecOnce
