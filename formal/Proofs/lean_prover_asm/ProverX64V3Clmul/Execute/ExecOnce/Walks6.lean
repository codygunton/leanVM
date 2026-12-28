module

public import ProverX64V3Clmul.Execute.ExecOnce.Cuts6
public import ProverX64V3Clmul.Execute.ExecOnce.Walks0
public meta import ProverX64V3Clmul.Execute.ExecOnce.Cuts6
public meta import ProverX64V3Clmul.Execute.ExecOnce.Jt
public meta import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteExecuteOnce
public import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.Call2
public meta import Elf.X64.Sym.WalkCmd

/-!
# `execute_once` (x86-64): the walks of the marks and the assembly to 1192 (`ExecOnce.Cuts6`)

From `c931` (`ExecOnce.Cuts4`) and each cut of `ExecOnce.Cuts6` (run P1t, `explore-execonce-p1t.txt`,
every check below evaluated `true` there). The leaves not checked: the panics' blocks (3033, 3363,
3366, 3394), dead leaves; `m.put`'s conflict and spread blocks (3083, 3105, 3229, 3252), where this
range stops; `handle_error` (`calloc`'s null), an allocation failure's stop; `std::env::var`'s call
(1192, `call_c1153_0`), the range's end.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.ExecuteExecuteOnce

set_option Elab.async false

sym_walk wk931 := run code jt cuts4 c931.i c931.S
sym_walk wk954 := run code jt cuts4 c954.i c954.S
sym_walk wk974 := run code jt cuts4 c974.i c974.S
sym_walk wk980 := run code jt cuts4 c980.i c980.S
sym_walk wk987 := run code jt cuts4 c987.i c987.S
sym_walk wk993 := run code jt cuts4 c993.i c993.S
sym_walk wk1009 := run code jt cuts4 c1009.i c1009.S
sym_walk wk1026 := run code jt cuts4 c1026.i c1026.S
sym_walk wk1052 := run code jt cuts4 c1052.i c1052.S
sym_walk wk1070 := run code jt cuts4 c1070.i c1070.S
sym_walk wk1074 := run code jt cuts4 c1074.i c1074.S
sym_walk wk3218 := run code jt cuts4 c3218.i c3218.S
sym_walk wk1076 := run code jt cuts4 c1076.i c1076.S
sym_walk wk1081 := run code jt cuts4 c1081.i c1081.S
sym_walk wk1104 := run code jt cuts4 c1104.i c1104.S
sym_walk wk3219 := run code jt cuts4 c3219.i c3219.S
sym_walk wk3224 := run code jt cuts4 c3224.i c3224.S
sym_walk wk1110 := run code jt cuts4 c1110.i c1110.S
sym_walk wk1117 := run code jt cuts4 c1117.i c1117.S
sym_walk wk1137 := run code jt cuts4 c1137.i c1137.S
sym_walk wk1145 := run code jt cuts4 c1145.i c1145.S
sym_walk wk1153 := run code jt cuts4 c1153.i c1153.S

public section

/-- `c931`'s edges (`wk931`). -/
theorem ok_c931 :
    edgeOk2 [] c931 c993 12 wk931.S0 limP = true ∧
    edgeOk2 [(101, .var 34)] c931 c954 12 wk931.S1 limP = true := by
  decide +kernel

/-- `c954`'s edges (`wk954`). -/
theorem ok_c954 :
    edgeOk2 [] c954 c993 12 wk954.S2 limP = true ∧
    edgeOk2 [(101, .bin .add .W64 (.lit 32) (.var 101))] c954 c954 12 wk954.S2 limP = true ∧
    edgeOk2 [(102, .bin .add .W64 (.var 70) (.bin .mul .W64 (.load 12 16 8) (.lit 4))), (103, .lit 0), (104,
      .bin .shl .W64 (.load 12 8 8) (.lit 2)), (105, .bin .add .W64 (.bin .add .W64 (.var 70)
      (.bin .mul .W64 (.load 12 16 8) (.lit 4))) (.lit 0))] c954 c974 13 wk954.S3 limP = true := by
  decide +kernel

/-- `c974`'s edges (`wk974`). -/
theorem ok_c974 :
    edgeOk2 [] c974 c993 12 wk974.S0 limP = true ∧
    edgeOk2 [(101, .bin .add .W64 (.lit 32) (.var 101))] c974 c954 12 wk974.S0 limP = true ∧
    edgeOk2 [(103, .bin .add .W64 (.lit 4) (.var 103)), (105, .bin .add .W64 (.var 102) (.bin .add .W64 (.lit 4)
      (.var 103)))] c974 c974 13 wk974.S1 limP = true ∧
    edgeOk2 [(106, .load 13 0 4), (107, .bin .add .W64 (.var 60) (.bin .mul .W64 (.load 13 0 4) (.lit 8)))]
      c974 c980 13 wk974.S2 limP = true := by
  decide +kernel

/-- `c980`'s edges (`wk980`). -/
theorem ok_c980 :
    edgeOk2 [] c980 c993 12 wk980.S0 limP = true ∧
    edgeOk2 [(101, .bin .add .W64 (.lit 32) (.var 101))] c980 c954 12 wk980.S0 limP = true ∧
    edgeOk2 [(103, .bin .add .W64 (.lit 4) (.var 103)), (105, .bin .add .W64 (.var 102) (.bin .add .W64 (.lit 4)
      (.var 103)))] c980 c974 13 wk980.S1 limP = true ∧
    edgeOk2 [(109, .bin .add .W64 (.var 106) (.bin .mul .W64 (.var 106) (.lit 4))), (108, .bin .add .W64 (.var 57)
      (.bin .mul .W64 (.bin .add .W64 (.var 106) (.bin .mul .W64 (.var 106) (.lit 4))) (.lit 8)))]
      c980 c987 13 wk980.S3 limP = true := by
  decide +kernel

/-- `c987`'s edges (`wk987`). -/
theorem ok_c987 :
    edgeOk2 [] c987 c993 12 wk987.S0 limP = true ∧
    edgeOk2 [(101, .bin .add .W64 (.lit 32) (.var 101))] c987 c954 12 wk987.S0 limP = true ∧
    edgeOk2 [(103, .bin .add .W64 (.lit 4) (.var 103)), (105, .bin .add .W64 (.var 102) (.bin .add .W64 (.lit 4)
      (.var 103)))] c987 c974 13 wk987.S1 limP = true ∧
    edgeOk2 [] c987 c993 12 wk987.S0 limP = true ∧
    edgeOk2 [(101, .bin .add .W64 (.lit 32) (.var 101))] c987 c954 12 wk987.S0 limP = true ∧
    edgeOk2 [(103, .bin .add .W64 (.lit 4) (.var 103)), (105, .bin .add .W64 (.var 102) (.bin .add .W64 (.lit 4)
      (.var 103)))] c987 c974 13 wk987.S1 limP = true ∧
    edgeOk2 [] c987 c993 12 wk987.S2 limP = true ∧
    edgeOk2 [(101, .bin .add .W64 (.lit 32) (.var 101))] c987 c954 12 wk987.S2 limP = true := by
  decide +kernel

/-- `c993`'s edges (`wk993`). -/
theorem ok_c993 :
    edgeOk2 [] c993 c1009 12 wk993.S0 limP = true ∧
    callOk2 [] [] [] c993 c1009 12 wk993.S1 limP [] [] = true := by
  decide +kernel

/-- `c1009`'s edges (`wk1009`). -/
theorem ok_c1009 :
    edgeOk2 [] c1009 c1026 12 wk1009.S0 limP = true ∧
    edgeOk2 [] c1009 c1026 12 wk1009.S1 limP = true ∧
    callOk2 [] [] [] c1009 c1026 12 wk1009.S2 limP [] [] = true := by
  decide +kernel

/-- `c1026`'s edges (`wk1026`). -/
theorem ok_c1026 :
    callOk2 [] [] [] c1026 c1052 12 wk1026.S0 limP [] [] = true := by
  decide +kernel

/-- `c1052`'s edges (`wk1052`). -/
theorem ok_c1052 :
    callOk2 [] [] [] c1052 c1070 12 wk1052.S0 limP [] [] = true := by
  decide +kernel

/-- `c1070`'s edges (`wk1070`). -/
theorem ok_c1070 :
    callOk2 [] [] [(0, 1504, 170)] c1070 c1074 12 wk1070.S0 limP [] [] = true := by
  decide +kernel

/-- `c1074`'s edges (`wk1074`). -/
theorem ok_c1074 :
    callOk2 [] [] [(0, 1504, 170)] c1074 c3218 12 wk1074.S0 limP [] [] = true ∧
    edgeOk2 [] c1074 c1076 12 wk1074.S1 limP = true := by
  decide +kernel

/-- `c3218`'s edges (`wk3218`). -/
theorem ok_c3218 :
    edgeOk2 [] c3218 c1076 12 wk3218.S0 limP = true := by
  decide +kernel

/-- `c1076`'s edges (`wk1076`). -/
theorem ok_c1076 :
    edgeOk2 [(163, .load 12 0 8)] c1076 c1081 12 wk1076.S1 limP = true := by
  decide +kernel

/-- `c1081`'s edges (`wk1081`). -/
theorem ok_c1081 :
    edgeOk2 [] c1081 c1104 12 wk1081.S0 limP = true ∧
    edgeOk2 [] c1081 c1104 12 wk1081.S0 limP = true := by
  decide +kernel

/-- `c1104`'s edges (`wk1104`). -/
theorem ok_c1104 :
    edgeOk2 [(164, .load 3 24 8), (165, .load 3 32 8), (166, .load 3 40 8)] c1104 c3219 12 wk1104.S0 limP = true ∧
    edgeOk2 [(164, .load 3 24 8), (165, .load 3 32 8), (166, .load 3 40 8)] c1104 c1110 12 wk1104.S0 limP = true := by
  decide +kernel

/-- `c3219`'s edges (`wk3219`). -/
theorem ok_c3219 :
    callOk2 [] [] [(0, 1504, 170)] c3219 c3224 12 wk3219.S0 limP [] [] = true := by
  decide +kernel

/-- `c3224`'s edges (`wk3224`). -/
theorem ok_c3224 :
    edgeOk2 [] c3224 c1110 12 wk3224.S0 limP = true := by
  decide +kernel

/-- `c1110`'s edges (`wk1110`). -/
theorem ok_c1110 :
    edgeOk2 [(167, .load 12 0 8)] c1110 c1117 12 wk1110.S1 limP = true := by
  decide +kernel

/-- `c1117`'s edges (`wk1117`). -/
theorem ok_c1117 :
    edgeOk2 [] c1117 c1137 12 wk1117.S0 limP = true ∧
    edgeOk2 [] c1117 c1137 12 wk1117.S0 limP = true := by
  decide +kernel

/-- `c1137`'s edges (`wk1137`). -/
theorem ok_c1137 :
    edgeOk2 [(168, .lit 4)] c1137 c1153 12 wk1137.S0 limP = true ∧
    callOk2 [] [(.rax, 168)] [] c1137 c1145 12 wk1137.S1 limP [] [] = true := by
  decide +kernel

/-- `c1145`'s edges (`wk1145`). -/
theorem ok_c1145 :
    edgeOk2 [] c1145 c1153 12 wk1145.S0 limP = true := by
  decide +kernel

/-! ## The calls' arguments -/

/-- `c993`'s call (leaf 1). -/
theorem call_c993_1 :
    wk993.S1.reg .rsp = some (.ptr 0 0) ∧
    wk993.S1.reg .rdi = some (.var 60) := by
  decide +kernel

/-- `c1009`'s call (leaf 2). -/
theorem call_c1009_2 :
    wk1009.S2.reg .rsp = some (.ptr 0 0) ∧
    wk1009.S2.reg .rdi = some (.bin .add .W64 (.lit 18446744073709551584) (.bin .sub .W64 (.var 62)
      (.bin .and .W64 (.bin .add .W64 (.bin .mul .W64 (.var 63) (.lit 8)) (.bin .mul .W64 (.bin .mul .W64 (.var 63)
      (.lit 8)) (.lit 2))) (.lit 18446744073709551600)))) ∧
    wk1009.S2.reg .rcx = some (.bin .add .W64 (.bin .and .W64 (.bin .add .W64 (.bin .mul .W64 (.var 63) (.lit 8))
      (.bin .mul .W64 (.bin .mul .W64 (.var 63) (.lit 8)) (.lit 2))) (.lit 18446744073709551600)) (.var 63)) := by
  decide +kernel

/-- `c1026`'s call (leaf 0). -/
theorem call_c1026_0 :
    wk1026.S0.reg .rsp = some (.ptr 0 0) ∧
    wk1026.S0.reg .rdi = some (.ptr 0 (808)) ∧
    wk1026.S0.reg .rsi = some (.ite (.and (.not (.cmp .ult .W64 (.var 30) (.bin .add .W64 (.var 31) (.lit 2))))
      (.not (.cmp .eq .W64 (.var 30) (.bin .add .W64 (.var 31) (.lit 2))))) (.var 30) (.bin .add .W64 (.var 31)
      (.lit 2))) := by
  decide +kernel

/-- `c1052`'s call (leaf 0). -/
theorem call_c1052_0 :
    wk1052.S0.reg .rsp = some (.ptr 0 0) ∧
    wk1052.S0.reg .rdi = some (.ptr 0 (1544)) ∧
    wk1052.S0.reg .rsi = some (.ptr 0 (808)) ∧
    wk1052.S0.reg .rdx = some (.lit 648) := by
  decide +kernel

/-- `c1070`'s call (leaf 0). -/
theorem call_c1070_0 :
    wk1070.S0.reg .rsp = some (.ptr 0 0) ∧
    wk1070.S0.reg .rdi = some (.ptr 0 (1496)) ∧
    wk1070.S0.reg .rsi = some (.bin .sub .W64 (.var 36) (.lit 1)) := by
  decide +kernel

/-- `c1074`'s call (leaf 0). -/
theorem call_c1074_0 :
    wk1074.S0.reg .rsp = some (.ptr 0 0) ∧
    wk1074.S0.reg .rdi = some (.ptr 0 (1496)) ∧
    wk1074.S0.reg .rsi = some (.lit 0) := by
  decide +kernel

/-- `c3219`'s call (leaf 0). -/
theorem call_c3219_0 :
    wk3219.S0.reg .rsp = some (.ptr 0 0) ∧
    wk3219.S0.reg .rdi = some (.ptr 0 (1496)) ∧
    wk3219.S0.reg .rsi = some (.lit 1) := by
  decide +kernel

/-- `c1137`'s call (leaf 1). -/
theorem call_c1137_1 :
    wk1137.S1.reg .rsp = some (.ptr 0 0) ∧
    wk1137.S1.reg .rdi = some (.bin .mul .W64 (.var 31) (.lit 4)) ∧
    wk1137.S1.reg .rsi = some (.lit 1) := by
  decide +kernel

/-- `std::env::var("DBG_PROF")`'s call (1192): the result's place, the name and its length. -/
theorem call_c1153_0 :
    wk1153.S0.reg .rsp = some (.ptr 0 0) ∧ wk1153.S0.reg .rdi = some (.ptr 0 216) ∧
    wk1153.S0.reg .rsi = some (.label ".Lanon.fa7bb112913a791c48da4d7d7df50f96.456") ∧
    wk1153.S0.reg .rdx = some (.lit 8) := by
  decide +kernel

/-! ## The marks' loop: what its edges write

A list's mark is bytes 24 to 27 of its record (region 12); nothing else is written but the frame. -/

/-- 931's edges, the frame alone written. -/
theorem ok_c931F :
    edgeOk2 [] c931 c993 12 wk931.S0 lim0 = true ∧ edgeOk2 [(101, .var 34)] c931 c954 12 wk931.S1 lim0 = true := by
  decide +kernel

/-- 954's edges: the list's mark, or the frame alone. -/
theorem ok_c954F :
    edgeOk2 [] c954 c993 12 wk954.S2 (lim0 ++ [(12, 24, 28)]) = true ∧
    edgeOk2 [(101, .bin .add .W64 (.lit 32) (.var 101))] c954 c954 12 wk954.S2 (lim0 ++ [(12, 24, 28)]) = true ∧
    edgeOk2 [(102, .bin .add .W64 (.var 70) (.bin .mul .W64 (.load 12 16 8) (.lit 4))), (103, .lit 0),
      (104, .bin .shl .W64 (.load 12 8 8) (.lit 2)),
      (105, .bin .add .W64 (.bin .add .W64 (.var 70) (.bin .mul .W64 (.load 12 16 8) (.lit 4))) (.lit 0))]
      c954 c974 12 wk954.S3 lim0 = true := by
  decide +kernel

/-- 974's edges. -/
theorem ok_c974F :
    edgeOk2 [] c974 c993 12 wk974.S0 (lim0 ++ [(12, 24, 28)]) = true ∧
    edgeOk2 [(101, .bin .add .W64 (.lit 32) (.var 101))] c974 c954 12 wk974.S0 (lim0 ++ [(12, 24, 28)]) = true ∧
    edgeOk2 [(103, .bin .add .W64 (.lit 4) (.var 103)),
      (105, .bin .add .W64 (.var 102) (.bin .add .W64 (.lit 4) (.var 103)))]
      c974 c974 12 wk974.S1 lim0 = true ∧
    edgeOk2 [(106, .load 13 0 4), (107, .bin .add .W64 (.var 60) (.bin .mul .W64 (.load 13 0 4) (.lit 8)))]
      c974 c980 12 wk974.S2 lim0 = true := by
  decide +kernel

/-- 980's edges. -/
theorem ok_c980F :
    edgeOk2 [] c980 c993 12 wk980.S0 (lim0 ++ [(12, 24, 28)]) = true ∧
    edgeOk2 [(101, .bin .add .W64 (.lit 32) (.var 101))] c980 c954 12 wk980.S0 (lim0 ++ [(12, 24, 28)]) = true ∧
    edgeOk2 [(103, .bin .add .W64 (.lit 4) (.var 103)),
      (105, .bin .add .W64 (.var 102) (.bin .add .W64 (.lit 4) (.var 103)))]
      c980 c974 12 wk980.S1 lim0 = true ∧
    edgeOk2 [(109, .bin .add .W64 (.var 106) (.bin .mul .W64 (.var 106) (.lit 4))),
      (108, .bin .add .W64 (.var 57) (.bin .mul .W64 (.bin .add .W64 (.var 106) (.bin .mul .W64 (.var 106) (.lit 4)))
        (.lit 8)))] c980 c987 12 wk980.S3 lim0 = true := by
  decide +kernel

/-- 987's edges: no loop's stream (`S0`, `S1`), or the list's mark (`S2`). -/
theorem ok_c987F :
    edgeOk2 [] c987 c993 12 wk987.S0 (lim0 ++ [(12, 24, 28)]) = true ∧
    edgeOk2 [(101, .bin .add .W64 (.lit 32) (.var 101))] c987 c954 12 wk987.S0 (lim0 ++ [(12, 24, 28)]) = true ∧
    edgeOk2 [(103, .bin .add .W64 (.lit 4) (.var 103)),
      (105, .bin .add .W64 (.var 102) (.bin .add .W64 (.lit 4) (.var 103)))]
      c987 c974 12 wk987.S1 lim0 = true ∧
    edgeOk2 [] c987 c993 12 wk987.S2 (lim0 ++ [(12, 24, 28)]) = true ∧
    edgeOk2 [(101, .bin .add .W64 (.lit 32) (.var 101))] c987 c954 12 wk987.S2 (lim0 ++ [(12, 24, 28)]) = true := by
  decide +kernel

/-- The mark written: `u32::MAX`, or the stream's number. -/
theorem mark_memF :
    (∀ i < 4, findWrite 12 (24 + i) wk954.S2.mem = some (.lit 4294967295, i)) ∧
    (∀ i < 4, findWrite 12 (24 + i) wk974.S0.mem = some (.lit 4294967295, i)) ∧
    (∀ i < 4, findWrite 12 (24 + i) wk980.S0.mem = some (.lit 4294967295, i)) ∧
    (∀ i < 4, findWrite 12 (24 + i) wk987.S0.mem = some (.lit 4294967295, i)) ∧
    (∀ i < 4, findWrite 12 (24 + i) wk987.S2.mem = some (.un .trunc .W32 (.var 106), i)) := by
  decide +kernel

/-- 993's and 1009's leaves write the frame alone. -/
theorem w993 : writesWithin wk993.S0 lim0 = true ∧ writesWithin wk993.S1 lim0 = true ∧
    writesWithin wk1009.S2 lim0 = true := by
  decide +kernel

/-- 1009's edge without a table, the frame alone written. -/
theorem ok_c1009F : edgeOk2 [] c1009 c1026 12 wk1009.S0 lim0 = true := by
  decide +kernel

/-- `c1026`'s call with `GPow::new`'s result in the frame (808 to 1456); its leaf writes the frame alone. -/
theorem ok_c1026F :
    callOk2 [] [] [] c1026 c1052 12 wk1026.S0 lim0 [(0, 808, 1456)] [] = true ∧
    (c1026.dirty ++ lim0 ++ [(0, 808, 1456)]).all (covered [] (exOf [] []) c1026 c1052) = true := by
  decide +kernel

/-- `c1052`'s call with `memcpy`'s destination in the frame (1544 to 2192); its leaf writes the return address and
`Mem`'s other fields, none of them from 8 to 1496. -/
theorem ok_c1052F :
    callOk2 [] [] [] c1052 c1070 12 wk1052.S0 lim0 [(0, 1544, 2192)] [] = true ∧
    (c1052.dirty ++ lim0 ++ [(0, 1544, 2192)]).all (covered [] (exOf [] []) c1052 c1070) = true ∧
    writesWithin wk1052.S0 [(0, 0, 8), (0, 1496, 2904)] = true := by
  decide +kernel

end

end ProverX64V3Clmul.Execute.ExecOnce
