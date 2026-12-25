module

public import ProverX64V3Clmul.Ntt.Gathered.ScrCuts
public import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Ntt.Gathered.ScrCuts
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.RunClosure0

/-!
# `GatheredPass::run`'s task closure: the walks of `with_scratch`

Each walk from a cut (`ScrCuts`) to the next, checked by the kernel, each leaf's edge to its cut
(`edgeOk2`, a call's `callOk2`) and its frame (`covered`), the registers at the calls and the writes a
proof reads. The leaves at stop entries (`1576`, `1583`, `1598`, `1601`) have no edge: no claim takes
them.
-/

namespace ProverX64V3Clmul.Ntt.Gathered

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Ntt.RunClosure0

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

@[expose] public section

/-- The ghosts an edge sets, by the cut it reaches: the jump table, the pass, the window at `13`. -/
def σ13 : List (Nat × Sym) := [(25, .var 20), (20, .load 1 0 8), (23, .load 1 8 8)]
/-- `basep`, the table, the scratch's words, at `20`. -/
def σ20 : List (Nat × Sym) :=
  [(24, .load 1 24 8), (26, .load 1 16 8), (27, .bin .add .W64 (.load 5 160 8) (.load 5 168 8))]
/-- The cell, at `21`. -/
def σ21 : List (Nat × Sym) := [(21, .bin .add .W64 (.var 22) dtpS)]
/-- The lines' words at `87`, the lines long enough. -/
def σ87 : List (Nat × Sym) := [(46, .bin .mul .W64 (.load 5 24 8) (.lit 8))]
/-- The lines' growth: the old length, the lines to add, the lines needed. -/
def σ1608 : List (Nat × Sym) :=
  [(40, .load 5 24 8), (41, .bin .sub .W64 needS (.load 5 24 8)), (48, needS)]
/-- And the length again, at `52`. -/
def σ52 : List (Nat × Sym) := σ1608 ++ [(43, .load 5 24 8)]
/-- The last new line and its index, one line to add. -/
def σ71 : List (Nat × Sym) :=
  [(44, .bin .add .W64 (.load 5 16 8) (.bin .shl .W64 (.var 43) (.lit 6))), (45, .var 43)]
/-- The last new line and its index, after `memset`. -/
def σ71' : List (Nat × Sym) :=
  [(44, .bin .add .W64 (.lit 18446744073709551552) (.bin .add .W64
      (.bin .shl .W64 (.bin .add .W64 (.var 43) (.var 41)) (.lit 6)) (.var 42))),
    (45, .bin .sub .W64 (.bin .add .W64 (.var 41) (.var 43)) (.lit 1))]
/-- The lines' words at `87`, the lines grown. -/
def σ87' : List (Nat × Sym) := [(46, .bin .shl .W64 (.bin .add .W64 (.var 45) (.lit 1)) (.lit 3))]
/-- The scratch taken: `scratch_len`, `stage_len`, the buffer, the scratch's address, the stream byte. -/
def σ102 : List (Nat × Sym) :=
  [(30, .bin .sub .W64 (.var 27) (.load 4 160 8)), (31, .load 4 160 8), (32, .load 5 16 8),
    (33, .bin .add .W64 (.load 5 16 8) (.bin .mul .W64 (.load 4 160 8) (.lit 8))),
    (34, .un .trunc .W8 (.un (.zext .W8) .W32 (.load 4 192 1)))]

sym_walk wEntry := run code jt scrCuts entry.i entry.S
theorem wEntry_0 :
    edgeOk2 σ13 entry c13 5 wEntry.S0 [(0, 112, 560)] = true := by
  decide +kernel
theorem wEntry_0_cov :
    (entry.dirty ++ [(0, 112, 560)]).all (covered σ13 [] entry c13) = true := by
  decide +kernel

sym_walk w13 := run code jt scrCuts c13.i c13.S
theorem w13_0 :
    callOk2 σ20 [(.rax, 22)] [] c13 c20 6 w13.S0 [(0, 48, 256)] [(0, 0, 48)] [] = true := by
  decide +kernel
theorem w13_0_cov :
    (c13.dirty ++ [(0, 48, 256)] ++ [(0, 0, 48)]).all (covered σ20 (exOf [(.rax, 22)] []) c13 c20) = true := by
  decide +kernel
/-- At `__tls_get_addr`'s call: `SCRATCH`'s `tls_index`. -/
theorem w13_0_regs : w13.S0.reg .rsp = some (.ptr 0 48) ∧
    w13.S0.reg .rdi = some (.label (scratchLbl ++ "@TLSLD")) := by
  decide +kernel

sym_walk w20 := run code jt scrCuts c20.i c20.S
theorem w20_0 :
    edgeOk2 σ21 c20 c21 6 w20.S0 [] = true := by
  decide +kernel
theorem w20_0_cov :
    (c20.dirty ++ []).all (covered σ21 [] c20 c21) = true := by
  decide +kernel

sym_walk w21 := run code jt scrCuts c21.i c21.S
theorem w21_1 :
    callOk2 [] [] [] c21 c1593 9 w21.S1 [(0, 48, 208)] [(0, 0, 48)] [] = true := by
  decide +kernel
theorem w21_1_cov :
    (c21.dirty ++ [(0, 48, 208)] ++ [(0, 0, 48)]).all (covered [] (exOf [] []) c21 c1593) = true := by
  decide +kernel
/-- At `register`'s call. -/
theorem w21_1_regs : w21.S1.reg .rsp = some (.ptr 0 48) := by
  decide +kernel
theorem w21_3 :
    edgeOk2 [] c21 c27 9 w21.S3 [(0, 200, 208)] = true := by
  decide +kernel
theorem w21_3_cov :
    (c21.dirty ++ [(0, 200, 208)]).all (covered [] [] c21 c27) = true := by
  decide +kernel

sym_walk w1593 := run code jt scrCuts c1593.i c1593.S
theorem w1593_0 :
    edgeOk2 [] c1593 c27 9 w1593.S0 [(5, 32, 33)] = true := by
  decide +kernel
theorem w1593_0_cov :
    (c1593.dirty ++ [(5, 32, 33)]).all (covered [] [] c1593 c27) = true := by
  decide +kernel
/-- The state byte's write: `0`, alive. -/
theorem w1593_state : findWrite 5 32 w1593.S0.mem = some (.lit 0, 0) := by
  decide +kernel

sym_walk w27 := run code jt scrCuts c27.i c27.S
theorem w27_0 :
    edgeOk2 σ87 c27 c87 9 w27.S0 [(0, 48, 224), (5, 0, 8)] = true := by
  decide +kernel
theorem w27_0_cov :
    (c27.dirty ++ [(0, 48, 224), (5, 0, 8)]).all (covered σ87 [] c27 c87) = true := by
  decide +kernel
theorem w27_2 :
    callOk2 σ1608 [] [] c27 c1608 9 w27.S2 [(0, 48, 224), (5, 0, 8)] [(0, 0, 48), (5, 8, 24)] [] = true := by
  decide +kernel
theorem w27_2_cov :
    (c27.dirty ++ [(0, 48, 224), (5, 0, 8)] ++ [(0, 0, 48), (5, 8, 24)]).all (covered σ1608 (exOf [] []) c27 c1608) =
    true := by
  decide +kernel
/-- At `do_reserve_and_handle`'s call: the cell's `RawVecInner`, the length, the lines to add, the alignment and
the size of a line. -/
theorem w27_2_regs : w27.S2.reg .rsp = some (.ptr 0 48) ∧
    w27.S2.reg .rdi = some (.bin .add .W64 (.var 21) (.lit 8)) ∧
    w27.S2.reg .rsi = some (.load 5 24 8) ∧
    w27.S2.reg .rdx = some (.bin .sub .W64 needS (.load 5 24 8)) ∧
    w27.S2.reg .rcx = some (.lit 64) ∧
    w27.S2.reg .r8 = some (.lit 64) := by
  decide +kernel
theorem w27_3 :
    edgeOk2 σ52 c27 c52 9 w27.S3 [(0, 48, 224), (5, 0, 8)] = true := by
  decide +kernel
theorem w27_3_cov :
    (c27.dirty ++ [(0, 48, 224), (5, 0, 8)]).all (covered σ52 [] c27 c52) = true := by
  decide +kernel
/-- The borrow flag's write: `-1`. -/
theorem w27_flag : (List.range 8).all (fun i ↦ findWrite 5 i w27.S0.mem == some (.lit m1, i) &&
    findWrite 5 i w27.S2.mem == some (.lit m1, i) && findWrite 5 i w27.S3.mem == some (.lit m1, i)) = true := by
  decide +kernel

sym_walk w1608 := run code jt scrCuts c1608.i c1608.S
theorem w1608_0 :
    edgeOk2 [(43, .load 5 24 8)] c1608 c52 9 w1608.S0 [] = true := by
  decide +kernel
theorem w1608_0_cov :
    (c1608.dirty ++ []).all (covered [(43, .load 5 24 8)] [] c1608 c52) = true := by
  decide +kernel

sym_walk w52 := run code jt scrCuts c52.i c52.S
theorem w52_0 :
    edgeOk2 σ71 c52 c71 9 w52.S0 [] = true := by
  decide +kernel
theorem w52_0_cov :
    (c52.dirty ++ []).all (covered σ71 [] c52 c71) = true := by
  decide +kernel
theorem w52_1 :
    callOk2 [(42, .load 5 16 8)] [] [] c52 c65 9 w52.S1 [(0, 48, 56)] [(0, 0, 48)] [] = true := by
  decide +kernel
theorem w52_1_cov :
    (c52.dirty ++ [(0, 48, 56)] ++ [(0, 0, 48)]).all (covered [(42, .load 5 16 8)] (exOf [] []) c52 c65) = true := by
  decide +kernel
/-- At `memset`'s call: the first new line, `0`, the bytes of the new lines but the last. -/
theorem w52_1_regs : w52.S1.reg .rsp = some (.ptr 0 48) ∧
    w52.S1.reg .rdi = some (.bin .add .W64 (.load 5 16 8) (.bin .shl .W64 (.var 43) (.lit 6))) ∧
    w52.S1.reg .rsi = some (.lit 0) ∧
    w52.S1.reg .rdx = some (.bin .shl .W64 (.bin .add .W64 (.un .not .W64 (.var 40)) (.var 48)) (.lit 6)) := by
  decide +kernel

sym_walk w65 := run code jt scrCuts c65.i c65.S
theorem w65_0 :
    edgeOk2 σ71' c65 c71 9 w65.S0 [] = true := by
  decide +kernel
theorem w65_0_cov :
    (c65.dirty ++ []).all (covered σ71' [] c65 c71) = true := by
  decide +kernel

sym_walk w71 := run code jt scrCuts c71.i c71.S
theorem w71_0 :
    edgeOk2 σ87' c71 c87 9 w71.S0 [(9, 0, 64), (5, 24, 32)] = true := by
  decide +kernel
theorem w71_0_cov :
    (c71.dirty ++ [(5, 24, 32)]).all (covered σ87' [] c71 c87) = true := by
  decide +kernel
/-- The length's write. -/
theorem w71_len : (List.range 8).all (fun i ↦ findWrite 5 (24 + i) w71.S0.mem ==
    some (.bin .add .W64 (.var 45) (.lit 1), i)) = true := by
  decide +kernel

sym_walk w87 := run code jt scrCuts c87.i c87.S
theorem w87_2 :
    edgeOk2 σ102 c87 c102 9 w87.S2 [(0, 71, 160)] = true := by
  decide +kernel
theorem w87_2_cov :
    (c87.dirty ++ [(0, 71, 160)]).all (covered σ102 [] c87 c102) = true := by
  decide +kernel

end

end ProverX64V3Clmul.Ntt.Gathered
