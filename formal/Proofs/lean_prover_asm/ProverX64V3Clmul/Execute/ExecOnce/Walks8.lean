module

public import ProverX64V3Clmul.Execute.ExecOnce.Cuts8
public import ProverX64V3Clmul.Execute.ExecOnce.Walks0
public meta import ProverX64V3Clmul.Execute.ExecOnce.Cuts8
public meta import ProverX64V3Clmul.Execute.ExecOnce.Jt
public meta import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteExecuteOnce
public import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.Call2
public meta import Elf.X64.Sym.WalkCmd

/-!
# `execute_once` (x86-64): the walks from `segments::run`'s call to the return (`ExecOnce.Cuts8`)

From `c1216` (`ExecOnce.Cuts7`) and each cut of `ExecOnce.Cuts8`. Each edge's `σ` is read off its
leaf (`σLeaf`): the loops' indices and maxima, the links' drop's iterators.

One leaf has no edge: `wv1320`'s leaf 2 (at 1346, the profile's report), under `profNone` false
(`cond_c1320`), dead since `segments::run` and `walk` leave `run.prof` `None`
(`ExecOnce.EnvStep`'s `SegRunPost.prof_none`, `WalkMemPost.prof_none`, `prof_ghost`, `dead_prof`).
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.ExecuteExecuteOnce

set_option Elab.async false

sym_walk wv1216 := run code jt cuts8 c1216.i c1216.S
sym_walk wv1241 := run code jt cuts8 c1241.i c1241.S
sym_walk wv1230 := run code jt cuts8 c1230.i c1230.S
sym_walk wv1250 := run code jt cuts8 c1250.i c1250.S
sym_walk wv1273 := run code jt cuts8 c1273.i c1273.S
sym_walk wv1279 := run code jt cuts8 c1279.i c1279.S
sym_walk wv1283 := run code jt cuts8 c1283.i c1283.S
sym_walk wv1287 := run code jt cuts8 c1287.i c1287.S
sym_walk wv1290 := run code jt cuts8 c1290.i c1290.S
sym_walk wv3005 := run code jt cuts8 c3005.i c3005.S
sym_walk wv3011 := run code jt cuts8 c3011.i c3011.S
sym_walk wv3017 := run code jt cuts8 c3017.i c3017.S
sym_walk wv1320 := run code jt cuts8 c1320.i c1320.S
sym_walk wv2767 := run code jt cuts8 c2767.i c2767.S
sym_walk wv2805 := run code jt cuts8 c2805.i c2805.S
sym_walk wv2813 := run code jt cuts8 c2813.i c2813.S
sym_walk wv2816 := run code jt cuts8 c2816.i c2816.S
sym_walk wv2818 := run code jt cuts8 c2818.i c2818.S
sym_walk wv2833 := run code jt cuts8 c2833.i c2833.S
sym_walk wv2838 := run code jt cuts8 c2838.i c2838.S
sym_walk wv2846 := run code jt cuts8 c2846.i c2846.S
sym_walk wv2854 := run code jt cuts8 c2854.i c2854.S
sym_walk wv2916 := run code jt cuts8 c2916.i c2916.S
sym_walk wv2922 := run code jt cuts8 c2922.i c2922.S
sym_walk wv2930 := run code jt cuts8 c2930.i c2930.S
sym_walk wv2940 := run code jt cuts8 c2940.i c2940.S
sym_walk wv2944 := run code jt cuts8 c2944.i c2944.S
sym_walk wv2956 := run code jt cuts8 c2956.i c2956.S
sym_walk wv2961 := run code jt cuts8 c2961.i c2961.S
sym_walk wv2962 := run code jt cuts8 c2962.i c2962.S
sym_walk wv2974 := run code jt cuts8 c2974.i c2974.S
sym_walk wv2980 := run code jt cuts8 c2980.i c2980.S
sym_walk wv2986 := run code jt cuts8 c2986.i c2986.S
sym_walk wv2992 := run code jt cuts8 c2992.i c2992.S
sym_walk wv2998 := run code jt cuts8 c2998.i c2998.S

public section

/-- `c1216`'s edges (`wv1216`). -/
theorem ok_c1216 :
    edgeOk2 [] c1216 c1241 12 wv1216.S0 limE = true ∧
    edgeOk2 [] c1216 c1241 12 wv1216.S1 limE = true ∧
    callOk2 [] [] segRes c1216 c1230 12 wv1216.S2 limE segClim [] = true := by
  decide +kernel

/-- `c1241`'s edges (`wv1241`). -/
theorem ok_c1241 :
    callOk2 [] [] segRes c1241 c1250 12 wv1241.S0 limE segClim [] = true := by
  decide +kernel

/-- `c1230`'s edges (`wv1230`). -/
theorem ok_c1230 :
    edgeOk2 [] c1230 c1273 12 wv1230.S0 limE = true ∧
    callOk2 [] [] [] c1230 c1273 12 wv1230.S1 limE [] [] = true ∧
    edgeOk2 [] c1230 c1320 12 wv1230.S2 limE = true ∧
    edgeOk2 [] c1230 c1273 12 wv1230.S3 limE = true ∧
    callOk2 [] [] [] c1230 c1273 12 wv1230.S4 limE [] [] = true := by
  decide +kernel

/-- `c1250`'s edges (`wv1250`). -/
theorem ok_c1250 :
    edgeOk2 [] c1250 c1320 12 wv1250.S0 limE = true ∧
    edgeOk2 [] c1250 c1273 12 wv1250.S1 limE = true ∧
    callOk2 [] [] [] c1250 c1273 12 wv1250.S2 limE [] [] = true := by
  decide +kernel

/-- `c1273`'s edges (`wv1273`). -/
theorem ok_c1273 :
    edgeOk2 [] c1273 c1279 12 wv1273.S0 limE = true ∧
    callOk2 [] [] [] c1273 c1279 12 wv1273.S1 limE [] [] = true := by
  decide +kernel

/-- `c1279`'s edges (`wv1279`). -/
theorem ok_c1279 :
    callOk2 [] [] [] c1279 c1283 12 wv1279.S0 limE [(0, 856, 1048)] [] = true := by
  decide +kernel

/-- `c1283`'s edges (`wv1283`). -/
theorem ok_c1283 :
    edgeOk2 [] c1283 c1287 12 wv1283.S0 limE = true ∧
    callOk2 [] [] [] c1283 c1287 12 wv1283.S1 limE [] [] = true := by
  decide +kernel

/-- `c1287`'s edges (`wv1287`). -/
theorem ok_c1287 :
    callOk2 [] [] [] c1287 c1290 12 wv1287.S0 limE [(0, 1496, 2264)] [] = true := by
  decide +kernel

/-- `c1290`'s edges (`wv1290`). -/
theorem ok_c1290 :
    edgeOk2 [] c1290 c3005 12 wv1290.S0 limE = true := by
  decide +kernel

/-- `c3005`'s edges (`wv3005`). -/
theorem ok_c3005 :
    edgeOk2 [] c3005 c3011 12 wv3005.S0 limE = true ∧
    callOk2 [] [] [] c3005 c3011 12 wv3005.S1 limE [] [] = true := by
  decide +kernel

/-- `c3011`'s edges (`wv3011`). -/
theorem ok_c3011 :
    edgeOk2 [] c3011 c3017 12 wv3011.S0 limE = true ∧
    callOk2 [] [] [] c3011 c3017 12 wv3011.S1 limE [] [] = true := by
  decide +kernel

/-- `c3017`'s edges (`wv3017`). -/
theorem ok_c3017 :
    edgeOk2 [] c3017 ret 10 wv3017.S0 limE = true ∧
    callOk2 [] [] [] c3017 ret 10 wv3017.S1 limE [] [] = true := by
  decide +kernel

/-- `c1320`'s edges (`wv1320`). -/
theorem ok_c1320 :
    edgeOk2 (σLeaf wv1320.S0 [(275, .rcx)]) c1320 c2854 12 wv1320.S0 limE = true ∧
    edgeOk2 [] c1320 c2767 12 wv1320.S1 limE = true := by
  decide +kernel

/-- `wv1320`'s leaf 2 is at the profile's report (1346), under `profNone` false. -/
theorem cond_c1320 :
    ((run code jt cuts8 c1320.i c1320.S).bind fun l => l[2]?).map (fun l => (l.conds, l.stop)) =
      some ([(profNone, false)], .at 1346) := by
  rw [wv1320]
  rfl

/-- `c2767`'s edges (`wv2767`). -/
theorem ok_c2767 :
    edgeOk2 (σLeaf wv2767.S0 [(275, .rcx)]) c2767 c2854 12 wv2767.S0 limE = true ∧
    edgeOk2 (σLeaf wv2767.S1 [(240, .rdx), (241, .rdi), (242, .rsi), (243, .rcx)]
        (lanes4G 244) [(260, winBase 243)])
      c2767 c2805 12 wv2767.S1 limE = true ∧
    edgeOk2 (σLeaf wv2767.S2 [(240, .rdx), (261, .rdi), (262, .rsi)]
        [(263, .mm0, 0), (264, .mm0, 1)] [(265, winBase 262)])
      c2767 c2833 12 wv2767.S2 limE = true ∧
    edgeOk2 (σLeaf wv2767.S3 [(240, .rdx), (266, .rsi), (267, .rcx)]
        [] [(268, winBase 266)])
      c2767 c2846 12 wv2767.S3 limE = true := by
  decide +kernel

/-- `c2805`'s edges (`wv2805`). -/
theorem ok_c2805 :
    edgeOk2 (σLeaf wv2805.S0 [(240, .rdx), (241, .rdi), (242, .rsi), (243, .rcx)]
        (lanes4G 244) [(260, winBase 243)])
      c2805 c2805 12 wv2805.S0 limE = true ∧
    edgeOk2 (σLeaf wv2805.S0 [(240, .rdx), (241, .rdi), (242, .rsi)]
        (lanes4G 244))
      c2805 c2813 12 wv2805.S0 limE = true := by
  decide +kernel

/-- `c2813`'s edges (`wv2813`). -/
theorem ok_c2813 :
    edgeOk2 (σLeaf wv2813.S0 []
        [(269, .mm0, 0), (270, .mm0, 1), (271, .mm0, 2), (272, .mm0, 3)])
      c2813 c2816 12 wv2813.S0 limE = true := by
  decide +kernel

/-- `c2816`'s edges (`wv2816`). -/
theorem ok_c2816 :
    edgeOk2 (σLeaf wv2816.S0 []
        [(273, .mm0, 0), (274, .mm0, 1)])
      c2816 c2818 12 wv2816.S0 limE = true := by
  decide +kernel

/-- `c2818`'s edges (`wv2818`). -/
theorem ok_c2818 :
    edgeOk2 (σLeaf wv2818.S0 [(275, .rcx)]) c2818 c2854 12 wv2818.S0 limE = true ∧
    edgeOk2 (σLeaf wv2818.S1 [(240, .rdx), (266, .rsi), (267, .rcx)]
        [] [(268, winBase 266)])
      c2818 c2846 12 wv2818.S1 limE = true ∧
    edgeOk2 (σLeaf wv2818.S2 [(240, .rdx), (261, .rdi), (262, .rsi)]
        [(263, .mm0, 0), (264, .mm0, 1)] [(265, winBase 262)])
      c2818 c2833 12 wv2818.S2 limE = true := by
  decide +kernel

/-- `c2833`'s edges (`wv2833`). -/
theorem ok_c2833 :
    edgeOk2 (σLeaf wv2833.S0 [(240, .rdx), (261, .rdi), (262, .rsi)]
        [(263, .mm0, 0), (264, .mm0, 1)] [(265, winBase 262)])
      c2833 c2833 12 wv2833.S0 limE = true ∧
    edgeOk2 (σLeaf wv2833.S0 [(261, .rdi)]
        [(263, .mm0, 0), (264, .mm0, 1)])
      c2833 c2838 12 wv2833.S0 limE = true := by
  decide +kernel

/-- `c2838`'s edges (`wv2838`). -/
theorem ok_c2838 :
    edgeOk2 (σLeaf wv2838.S0 [(275, .rcx)]) c2838 c2854 12 wv2838.S0 limE = true ∧
    edgeOk2 (σLeaf wv2838.S0 [(240, .rdx), (266, .rsi), (267, .rcx)]
        [] [(268, winBase 266)])
      c2838 c2846 12 wv2838.S0 limE = true := by
  decide +kernel

/-- `c2846`'s edges (`wv2846`). -/
theorem ok_c2846 :
    edgeOk2 (σLeaf wv2846.S0 [(240, .rdx), (266, .rsi), (267, .rcx)]
        [] [(268, winBase 266)])
      c2846 c2846 12 wv2846.S0 limE = true ∧
    edgeOk2 (σLeaf wv2846.S0 [(275, .rcx)]) c2846 c2854 12 wv2846.S0 limE = true := by
  decide +kernel

/-- `c2854`'s edges (`wv2854`). -/
theorem ok_c2854 :
    edgeOk2 [] c2854 c2916 12 wv2854.S0 limE = true ∧
    callOk2 [] [] [] c2854 c2916 12 wv2854.S1 limE [] [] = true := by
  decide +kernel

/-- `c2916`'s edges (`wv2916`). -/
theorem ok_c2916 :
    edgeOk2 [] c2916 c2922 12 wv2916.S0 limE = true ∧
    callOk2 [] [] [] c2916 c2922 12 wv2916.S1 limE [] [] = true := by
  decide +kernel

/-- `c2922`'s edges (`wv2922`). -/
theorem ok_c2922 :
    edgeOk2 [] c2922 c2974 12 wv2922.S0 limE = true ∧
    edgeOk2 [] c2922 c2962 12 wv2922.S1 limE = true ∧
    edgeOk2 [] c2922 c2930 12 wv2922.S2 limE = true := by
  decide +kernel

/-- `c2930`'s edges (`wv2930`). -/
theorem ok_c2930 :
    edgeOk2 (σLeaf wv2930.S0 [(233, .r14), (234, .r15), (235, .r12), (236, .rbp)] [] [])
      c2930 c2940 12 wv2930.S0 limE = true := by
  decide +kernel

/-- `c2940`'s edges (`wv2940`). -/
theorem ok_c2940 :
    edgeOk2 (σLeaf wv2940.S0 [(233, .r14), (234, .r15), (235, .r12), (236, .rbp), (237, .rax)]
        [] [(238, .bin .add .W64 (.var 237) (.lit 18446744073709551584))])
      c2940 c2956 12 wv2940.S0 limE = true ∧
    edgeOk2 (σLeaf wv2940.S1 [(233, .r14), (234, .r15), (235, .r12)] [] [])
      c2940 c2944 12 wv2940.S1 limE = true := by
  decide +kernel

/-- `c2944`'s edges (`wv2944`). -/
theorem ok_c2944 :
    edgeOk2 (σLeaf wv2944.S0 [(233, .r14), (234, .r15), (235, .r12)] [] [])
      c2944 c2944 12 wv2944.S0 limE = true ∧
    edgeOk2 (σLeaf wv2944.S1 [(233, .r14), (234, .r15), (235, .r12), (236, .rbp), (237, .rax)]
        [] [(238, .bin .add .W64 (.var 237) (.lit 18446744073709551584))])
      c2944 c2956 12 wv2944.S1 limE = true := by
  decide +kernel

/-- `c2956`'s edges (`wv2956`). -/
theorem ok_c2956 :
    edgeOk2 [] c2956 c2962 12 wv2956.S0 limE = true ∧
    edgeOk2 (σLeaf wv2956.S0 [(233, .r14), (234, .r15), (235, .r12), (236, .rbp)] [] [])
      c2956 c2940 12 wv2956.S0 limE = true ∧
    callOk2 (σLeaf wv2956.S1 [(233, .r14), (234, .r15), (235, .r12), (236, .rbp)]) [] []
      c2956 c2961 12 wv2956.S1 limE [] [] = true := by
  decide +kernel

/-- `c2961`'s edges (`wv2961`). -/
theorem ok_c2961 :
    edgeOk2 [] c2961 c2962 12 wv2961.S0 limE = true ∧
    edgeOk2 (σLeaf wv2961.S0 [(233, .r14), (234, .r15), (235, .r12), (236, .rbp)] [] [])
      c2961 c2940 12 wv2961.S0 limE = true := by
  decide +kernel

/-- `c2962`'s edges (`wv2962`). -/
theorem ok_c2962 :
    edgeOk2 [] c2962 c2974 12 wv2962.S0 limE = true ∧
    callOk2 [] [] [] c2962 c2974 12 wv2962.S1 limE [] [] = true := by
  decide +kernel

/-- `c2974`'s edges (`wv2974`). -/
theorem ok_c2974 :
    edgeOk2 [] c2974 c2980 12 wv2974.S0 limE = true ∧
    callOk2 [] [] [] c2974 c2980 12 wv2974.S1 limE [] [] = true := by
  decide +kernel

/-- `c2980`'s edges (`wv2980`). -/
theorem ok_c2980 :
    edgeOk2 [] c2980 c2986 12 wv2980.S0 limE = true ∧
    callOk2 [] [] [] c2980 c2986 12 wv2980.S1 limE [] [] = true := by
  decide +kernel

/-- `c2986`'s edges (`wv2986`). -/
theorem ok_c2986 :
    edgeOk2 [] c2986 c2992 12 wv2986.S0 limE = true ∧
    callOk2 [] [] [] c2986 c2992 12 wv2986.S1 limE [] [] = true := by
  decide +kernel

/-- `c2992`'s edges (`wv2992`). -/
theorem ok_c2992 :
    edgeOk2 [] c2992 c2998 12 wv2992.S0 limE = true ∧
    callOk2 [] [] [] c2992 c2998 12 wv2992.S1 limE [] [] = true := by
  decide +kernel

/-- `c2998`'s edges (`wv2998`). -/
theorem ok_c2998 :
    edgeOk2 [] c2998 c3005 12 wv2998.S0 limE = true ∧
    callOk2 [] [] [] c2998 c3005 12 wv2998.S1 limE [] [] = true := by
  decide +kernel

/-! ## The calls' arguments -/

/-- `c1216`'s call (leaf 2). -/
theorem call_c1216_2 :
    wv1216.S2.reg .rsp = some (.ptr 0 (0)) ∧
    wv1216.S2.reg .rdi = some (.ptr 0 (216)) ∧
    wv1216.S2.reg .rsi = some (.ptr 0 (600)) ∧
    wv1216.S2.reg .rdx = some (.ptr 0 (1496)) ∧
    wv1216.S2.reg .rcx = some (.ptr 0 (808)) ∧
    wv1216.S2.reg .r8 = some (.ptr 4 (0)) := by
  decide +kernel

/-- `c1241`'s call (leaf 0). -/
theorem call_c1241_0 :
    wv1241.S0.reg .rsp = some (.ptr 0 (0)) ∧
    wv1241.S0.reg .rdi = some (.ptr 0 (216)) ∧
    wv1241.S0.reg .rsi = some (.ptr 0 (600)) ∧
    wv1241.S0.reg .rdx = some (.ptr 0 (1496)) ∧
    wv1241.S0.reg .rcx = some (.ptr 0 (808)) ∧
    wv1241.S0.reg .r8 = some (.ptr 4 (0)) ∧
    wv1241.S0.reg .r9 = some (.ptr 0 (88)) := by
  decide +kernel

/-- `c1230`'s call (leaf 1). -/
theorem call_c1230_1 :
    wv1230.S1.reg .rsp = some (.ptr 0 (0)) ∧
    wv1230.S1.reg .rdi = some (.var 181) := by
  decide +kernel

/-- `c1230`'s call (leaf 4). -/
theorem call_c1230_4 :
    wv1230.S4.reg .rsp = some (.ptr 0 (0)) ∧
    wv1230.S4.reg .rdi = some (.var 181) := by
  decide +kernel

/-- `c1250`'s call (leaf 2). -/
theorem call_c1250_2 :
    wv1250.S2.reg .rsp = some (.ptr 0 (0)) ∧
    wv1250.S2.reg .rdi = some (.var 181) := by
  decide +kernel

/-- `c1273`'s call (leaf 1). -/
theorem call_c1273_1 :
    wv1273.S1.reg .rsp = some (.ptr 0 (0)) ∧
    wv1273.S1.reg .rdi = some (.var 183) := by
  decide +kernel

/-- `c1279`'s call (leaf 0). -/
theorem call_c1279_0 :
    wv1279.S0.reg .rsp = some (.ptr 0 (0)) ∧
    wv1279.S0.reg .rdi = some (.ptr 0 (856)) := by
  decide +kernel

/-- `c1283`'s call (leaf 1). -/
theorem call_c1283_1 :
    wv1283.S1.reg .rsp = some (.ptr 0 (0)) ∧
    wv1283.S1.reg .rdi = some (.var 186) := by
  decide +kernel

/-- `c1287`'s call (leaf 0). -/
theorem call_c1287_0 :
    wv1287.S0.reg .rsp = some (.ptr 0 (0)) ∧
    wv1287.S0.reg .rdi = some (.ptr 0 (1496)) := by
  decide +kernel

/-- `c3005`'s call (leaf 1). -/
theorem call_c3005_1 :
    wv3005.S1.reg .rsp = some (.ptr 0 (0)) ∧
    wv3005.S1.reg .rdi = some (.var 32) := by
  decide +kernel

/-- `c3011`'s call (leaf 1). -/
theorem call_c3011_1 :
    wv3011.S1.reg .rsp = some (.ptr 0 (0)) ∧
    wv3011.S1.reg .rdi = some (.var 34) := by
  decide +kernel

/-- `c3017`'s call (leaf 1). -/
theorem call_c3017_1 :
    wv3017.S1.reg .rsp = some (.ptr 0 (0)) ∧
    wv3017.S1.reg .rdi = some (.var 70) := by
  decide +kernel

/-- `c2854`'s call (leaf 1). -/
theorem call_c2854_1 :
    wv2854.S1.reg .rsp = some (.ptr 0 (0)) ∧
    wv2854.S1.reg .rdi = some (.var 186) := by
  decide +kernel

/-- `c2916`'s call (leaf 1). -/
theorem call_c2916_1 :
    wv2916.S1.reg .rsp = some (.ptr 0 (0)) ∧
    wv2916.S1.reg .rdi = some (.var 181) := by
  decide +kernel

/-- `c2956`'s call (leaf 2). -/
theorem call_c2956_2 :
    wv2956.S1.reg .rsp = some (.ptr 0 (0)) ∧
    wv2956.S1.reg .rdi = some (.load 12 16 8) := by
  decide +kernel

/-- `c2962`'s call (leaf 1). -/
theorem call_c2962_1 :
    wv2962.S1.reg .rsp = some (.ptr 0 (0)) ∧
    wv2962.S1.reg .rdi = some (.bin .add .W64 (.lit 18446744073709551584) (.bin .sub .W64 (.var 228) (.bin .shl .W64 (.var 229) (.lit 5)))) := by
  decide +kernel

/-- `c2974`'s call (leaf 1). -/
theorem call_c2974_1 :
    wv2974.S1.reg .rsp = some (.ptr 0 (0)) ∧
    wv2974.S1.reg .rdi = some (.var 219) := by
  decide +kernel

/-- `c2980`'s call (leaf 1). -/
theorem call_c2980_1 :
    wv2980.S1.reg .rsp = some (.ptr 0 (0)) ∧
    wv2980.S1.reg .rdi = some (.var 221) := by
  decide +kernel

/-- `c2986`'s call (leaf 1). -/
theorem call_c2986_1 :
    wv2986.S1.reg .rsp = some (.ptr 0 (0)) ∧
    wv2986.S1.reg .rdi = some (.var 223) := by
  decide +kernel

/-- `c2992`'s call (leaf 1). -/
theorem call_c2992_1 :
    wv2992.S1.reg .rsp = some (.ptr 0 (0)) ∧
    wv2992.S1.reg .rdi = some (.var 225) := by
  decide +kernel

/-- `c2998`'s call (leaf 1). -/
theorem call_c2998_1 :
    wv2998.S1.reg .rsp = some (.ptr 0 (0)) ∧
    wv2998.S1.reg .rdi = some (.var 227) := by
  decide +kernel

/-- **The drops' leaves write a return address only**, from `c1273` on the error and `Ok(None)` path and from
`c3005` on every path. -/
theorem lim_drops :
    writesWithin wv1273.S0 [(0, 0, 8)] = true ∧
    writesWithin wv1273.S1 [(0, 0, 8)] = true ∧
    writesWithin wv1279.S0 [(0, 0, 8)] = true ∧
    writesWithin wv1283.S0 [(0, 0, 8)] = true ∧
    writesWithin wv1283.S1 [(0, 0, 8)] = true ∧
    writesWithin wv1287.S0 [(0, 0, 8)] = true ∧
    writesWithin wv1290.S0 [(0, 0, 8)] = true ∧
    writesWithin wv3005.S0 [(0, 0, 8)] = true ∧
    writesWithin wv3005.S1 [(0, 0, 8)] = true ∧
    writesWithin wv3011.S0 [(0, 0, 8)] = true ∧
    writesWithin wv3011.S1 [(0, 0, 8)] = true ∧
    writesWithin wv3017.S0 [(0, 0, 8)] = true ∧
    writesWithin wv3017.S1 [(0, 0, 8)] = true := by
  decide +kernel

/-- **The leaves of `streams`' and `GPow`'s buffers' `free`s write a return address only** (the `Execution`'s
path, 2916, and 2974 to 2998). -/
theorem lim_gpow :
    writesWithin wv2916.S0 [(0, 0, 8)] = true ∧
    writesWithin wv2916.S1 [(0, 0, 8)] = true ∧
    writesWithin wv2974.S0 [(0, 0, 8)] = true ∧
    writesWithin wv2974.S1 [(0, 0, 8)] = true ∧
    writesWithin wv2980.S0 [(0, 0, 8)] = true ∧
    writesWithin wv2980.S1 [(0, 0, 8)] = true ∧
    writesWithin wv2986.S0 [(0, 0, 8)] = true ∧
    writesWithin wv2986.S1 [(0, 0, 8)] = true ∧
    writesWithin wv2992.S0 [(0, 0, 8)] = true ∧
    writesWithin wv2992.S1 [(0, 0, 8)] = true ∧
    writesWithin wv2998.S0 [(0, 0, 8)] = true ∧
    writesWithin wv2998.S1 [(0, 0, 8)] = true := by
  decide +kernel

end

end ProverX64V3Clmul.Execute.ExecOnce
