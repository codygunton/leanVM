module

public import ProverX64V3Clmul.Runtime.DispKit.Threads
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsRun

/-!
# `segments::run`'s segments' dispatch: the kit's site record (x86-64)

`dispatch` (`segments.rs:301`) inlines `parallel::map_collect(segments, …)` at directive `2006`
(`Launch`, part (c) of `segments::run`, `SegRun.Top.Cuts`): `IN_TASK` tested clear and set (its
address the frame's word at `64`), `TOPOLOGY`'s `Once` word, then with fewer than two threads the
segment worker (`ExecuteRunClosure0`) called at once on `[0, segments)` (`2019`, returning to `2023`);
else `POOL`'s test (`2024`), the dispatch lock (its address to the frame's word at `16`, the
"was panicking" flag `0` in R13), the job's words (the environment `R + 448`, the vtable
`.Lanon.fa7bb112913a791c48da4d7d7df50f96.13`, the task count the frame's word at `72`), the wake loop
(`3642`, R12 the counter, R14 the limit, R15 the workers, `syscall` through its GOT slot), `drain`'s
call (`2063`, returning to `2066`), the join (`CLOSED` in RDX from `2067`, the loop `2068`, its spin
`2078`, the release from `2083`), the clear (`2128`) and the end (`2131`, `Ran`). The head tests no task
count and the inline path no `n = 0`: the kit's `HeadCodeT` and `InlCodeT` (`DispKit.Threads`).

RBX, the outputs' bytes (`imulq $584`, directive 1984), is kept from the head to the end (`outRegs`):
the merge's setup reads it at `2131`.

The kit's frame is `segments::run`'s from `R - 16` (`R` its RSP in the body): `2464` bytes up to and
with the return address (`R + 2440`), so the code's `o(%rsp)` is the kit's offset `o + 16`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Launch

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.DispKit
open ProverX64V3Clmul.Runtime.WakeLoop (WakeRegs)

@[expose] public section

/-- The kit's frame: `2464` bytes from `R - 16`. -/
def kfsz : Nat := 2464

/-- The segment worker's job's vtable (`SegRun.segWorkerVt`). -/
def segVt : Label := ".Lanon.fa7bb112913a791c48da4d7d7df50f96.13"

/-- The segment worker, `map_collect`'s range closure (`ExecuteRunClosure0.entryLabel`): the inline
path's callee and the vtable's `call` slot. -/
def segTramp : Label :=
  "_RNCINvCsbEINLP2WzYj_8parallel8for_eachNCINvB4_11map_collectINtNtCskADBYZwJmSU_4core6option6OptionTNtNtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu7execute3RunNtNtB1C_8segments7SegmentINtNtCsgFX3jaOk65H_5alloc3vec3VecAyj19_EEENCNCNvB2z_8dispatchs0_00E0E0B1E_"

/-- **The segments' dispatch** (from directive `2006`): `IN_TASK`'s address the frame's word at
`64` (offset `80`), the task count at `72` (`88`), the job's environment `R + 448` (`464`), the
dispatch lock's address stored at `16` (`32`). -/
def segK : DispSite where
  head := 2006
  inl := 2019
  back := 2066
  tback := 2023
  clear := 2128
  done := 2131
  fsz := kfsz
  itS := .load 0 80 8
  nS := .load 0 88 8
  data := 464
  vt := segVt
  tramp := segTramp
  slots := [(32, 8, .lock)]
  hslots := []
  callRegs := [(.rbx, .kept .rbx)]
  outRegs := [(.rbx, .kept .rbx)]
  headRegs := []
  itO := 80

/-- The register the dispatch keeps, at the inline path and the pool: RBX, the outputs' bytes. -/
def kRs : List (Reg64 × Sym) := [(.rbx, .reg .rbx)]

/-- The wake loop's registers: the counter R12, the limit R14, the workers R15 (`syscall` through
its GOT slot; RBX, unused, as `sys`), RBX and RBP (the `Pool`) kept. -/
def segR : WakeRegs := ⟨.r12, .r14, .r15, .rbx, [.rbx, .rbp]⟩

/-- The jumps of directives `2006` to `2131` and of the wake loop (`3642` to `3669`), from
`jumpTable code`. -/
def jt : List (Nat × Nat) :=
  [(2008, 5037), (2013, 4377), (2018, 2024), (2023, 2128), (2027, 4380), (2035, 4383), (2039, 4390),
    (2044, 5043), (2058, 5064), (2062, 3642), (2072, 2068), (2077, 2083), (2082, 2078),
    (2088, 4398), (2092, 4405), (2097, 5054), (2103, 2108), (2107, 4432), (2112, 4412),
    (2114, 2120), (2119, 4438), (2125, 4422), (2127, 5081), (3646, 3651), (3650, 2063),
    (3654, 3647), (3657, 3647), (3662, 3647), (3669, 3647)]

/-- The slow paths the walks stop at, each refuted by the pool's state: `IN_TASK` set (`5037`),
`TOPOLOGY`'s and `POOL`'s setups (`4377`, `4380`), the dispatch lock contended (`4383`), a panic
(`4390`, `4405`, `4432`, `4438`), the dispatch lock poisoned (`5043`), no worker (`5064`), the panic
lock contended (`4398`) or poisoned (`5054`), a wake on either lock (`4412`, `4422`), a payload
(`5081`). -/
def stops : List Nat :=
  [5037, 4377, 4380, 4383, 4390, 5043, 5064, 4398, 4405, 5054, 4432, 4412, 4438, 4422, 5081]

/-- The walks' cuts: the inline path's head, `POOL`'s test, `drain`'s call, the `CLOSED` loop and its
spin, the release, the end, the wake loop's setup, head and parked worker; the slow paths. -/
def kCuts : List Nat := [2019, 2024, 2063, 2068, 2078, 2083, 2131, 3642, 3651, 3658] ++ stops

end

end ProverX64V3Clmul.Execute.SegRun.Launch
