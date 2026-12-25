module

public import ProverAsm.Layout.X64.Build.D4Cuts
public import ProverAsm.Layout.X64.Build.D4Inl
public import ProverAsm.Layout.X64.Build.DispGen
public import ProverX64V3Clmul.Runtime.WakeLoop
public import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.LinSound
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Layout.X64.Build.D4Inl
public meta import ProverAsm.Layout.X64.Build.DispGen
public meta import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution

/-!
# The memory image's dispatch (D4): the kit's site

D4's dispatch (directives 2174 to 2382) as lane B's kit's site (`DispSite`, `ProverX64V3Clmul.DispKit`): the head
at `IN_TASK`'s test (`cH4`, 2174, RSP 16 into the kit's frame, which runs from 16 bytes below the fragment's frame,
`bFsz` bytes); `IN_TASK`'s address in R14 at the head and on the inline path, in the frame word `128(%rsp)` (the
kit's `144`) on the pool's path; the task count `len >> 10` in RBX; the dispatch lock's address at `112(%rsp)` (the
kit's `128`), the poison flag at `160(%rsp)` (`176`); the job's environment at `1344(%rsp)` (`1360`). The inline path
(2331) calls the job's closure with no test of the count (`InlCodeN`, `Build.D4Inl`); the dispatch ends at S5's start
(2382) with R12, R14 and R15 the frame's words `72`, `128`, `80(%rsp)` (the kit's `88`, `144`, `96`) and R13 kept.

The walks and their checks: the head's (`d4H`), the wake loop's through `syscall`'s address in R15 (`d4W`), the
inline path's and the clear's (`d4I`), the pool path's (`d4D`, the kit's `DispCode`). The checks refute every stop
the dispatch's own code may reach: the kit's `lockBad` and `unlockBad` conditions name them, and the kit's steps
refute them from the pool's state (`lock_step`, `unlock_step`).
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.DispKit ProverX64V3Clmul.Runtime ProverX64V3Clmul.Runtime.WakeLoop
open ProverX64V3Clmul.Prove.CpuProveExecution

set_option Elab.async false

@[expose] public section

/-- The task count, `len >> 10` (the memory's length at `456(%rsp)`, the kit's `472`). -/
def tasksK4 : Sym := .bin .shr .W64 (.load 0 472 8) (.lit 10)

/-- **D4's dispatch site.** -/
def d4K : DispSite where
  head := 2174
  inl := 2331
  back := 2232
  tback := 2336
  clear := 2336
  done := 2382
  fsz := bFsz
  itS := .reg .r14
  nS := tasksK4
  data := 1360
  vt := memVt
  tramp := memClosure
  slots := [(128, 8, .lock), (176, 4, .zero)]
  hslots := []
  callRegs := [(.r13, .kept .r13)]
  outRegs := [(.r12, .word 88), (.r13, .kept .r13), (.r14, .word 144), (.r15, .word 96)]
  headRegs := [(.r12, .word 88), (.r14, .word 144)]
  itO := 144
  nC := .reg .rbx

/-- The head's registers at the inline path and the pool: the count, the output words' buffer, `&1264(%rsp)`,
`IN_TASK`'s address, the windows (reloaded). -/
def d4Rs : List (Reg64 × Sym) :=
  [(.rbx, tasksK4), (.r12, .reg .r12), (.r13, .reg .r13), (.r14, .reg .r14), (.r15, .load 0 96 8)]

/-- The wake loop's registers: the counter R12, the workers' bytes RBX, the workers R14, `syscall` R15, the `Pool`
RBP and `&1264(%rsp)` R13 kept. -/
def d4R : WakeRegs := ⟨.r12, .rbx, .r14, .r15, [.rbp, .r13]⟩

/-- The slow paths the dispatch's walks stop at, each its label's directive: `IN_TASK` set (6857), `TOPOLOGY` not
initialized (7127), `POOL` not initialized (7277), the dispatch lock contended (7280), a panic (7287, 7319, 7465,
7475), the dispatch lock poisoned (7294), no worker (7305), the panic lock contended (7312), the panic lock poisoned
(7325), the locks' release contended (7335, 7349). -/
def slow4 : List Nat := [6857, 7127, 7277, 7280, 7287, 7294, 7305, 7312, 7319, 7325, 7335, 7349, 7465, 7475]

/-- The walks' cuts: the site's, the slow paths and the stops. -/
abbrev kCuts (l : List Nat) : List Nat := l ++ slow4 ++ stopSites

/-- The cuts of the dispatch: the head's leaves (`POOL`'s test 2191, the inline path 2331), the wake loop's setup
(3437), head (3447) and parked worker (3454), `drain`'s call (2229), the join's `CLOSED` loop (2234), its `exited`
wait (2244), the release (2249), the end (2382). -/
abbrev pCuts4 : List Nat := kCuts [2191, 2331, 3437, 3447, 3454, 2229, 2234, 2244, 2249, 2382]

sym_walk kHead := run code jt pCuts4 2174 d4K.headS
sym_walk kLock := run code jt pCuts4 2191 (lockS bFsz)
sym_walk kSetup := run code jt pCuts4 3437 (wake0S .rbp)
sym_walk kWHead := run code jt pCuts4 3447 d4R.wakeS
sym_walk kWPark := run code jt pCuts4 3454 d4R.parkS
sym_walk kWBack := run code jt pCuts4 3465 (init [])
sym_walk kCall := run code jt pCuts4 2229 (callS bFsz)
sym_walk kJoin := run code jt pCuts4 2232 (joinS .rbp)
sym_walk kClose := run code jt pCuts4 2234 (joinS .rbp)
sym_walk kUn := run code jt pCuts4 2249 (unS bFsz 144 128 .rbp [] true)
sym_walk kInl := run code jt pCuts4 2331 (inlS bFsz)
sym_walk kClr := run code jt pCuts4 2336 (clrS d4K [.r14])

variable [Kraken.Labels]

/-- **The head's walk.** -/
def d4H : HeadCode code d4K d4Rs where
  jt := jt
  cuts := pCuts4
  sIT := 6857
  sTopo := 7127
  pool := 2191
  cN := .cmp .ult .W64 (.load 0 472 8) (.lit 2048)
  cT := .cmp .ult .W64 (.bin .add .W64 (.load 2 8 8) (.load 2 0 8)) (.lit 2)
  s0 := kHead.S0
  s1 := kHead.S1
  s2 := kHead.S2
  s3 := kHead.S3
  s4 := kHead.S3
  wH := kHead
  cN_eval := fun _ env n hn h ↦ by
    have h' : env.load 0 472 8 >>> 10 = BitVec.ofNat 64 n := by
      rw [← Lin.shr_apply _ (show 10 < 64 by decide)]
      exact h
    have ht := congrArg BitVec.toNat h'
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, Nat.shiftRight_eq_div_pow] at ht
    show CmpOp.apply .ult .W64 (env.load 0 472 8) (BitVec.ofNat 64 2048) = decide (n < 2)
    simp only [CmpOp.apply, low_W64, BitVec.ult, BitVec.toNat_ofNat, Width.bits]
    rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]
    omega
  cT_eval := fun env perf eff hp he ↦ by
    have hx : (Sym.bin .add .W64 (.load 2 8 8) (.load 2 0 8)).eval env =
        BitVec.ofNat 64 ((eff + perf) % 2 ^ 64) := by
      show BinOp.apply .add .W64 (env.load 2 8 8) (env.load 2 0 8) = _
      rw [he, hp, ProverX64V3Clmul.Trace.add_ofNat_apply]
      apply BitVec.eq_of_toNat_eq
      simp
    show CmpOp.apply .ult .W64 _ (BitVec.ofNat 64 2) = _
    rw [hx, ProverX64V3Clmul.Trace.ult_apply (Nat.mod_lt _ (by decide)) (by decide)]
  ok := by decide +kernel

/-- **The wake loop**, through `syscall`'s address in R15. -/
def d4W : WakeCode code d4R where
  jt := jt
  cuts := pCuts4
  head := 3447
  park := 3454
  back := 3465
  done := 2229
  h0 := kWHead.S0
  h1 := kWHead.S1
  h2 := kWHead.S2
  wH_eq := kWHead
  h0_S := by decide +kernel
  h1_S := by decide +kernel
  h2_S := by decide +kernel
  p0 := kWPark.S0
  p1 := kWPark.S1
  wP_eq := kWPark
  p0_S := by decide +kernel
  p1_S := by decide +kernel
  o0 := kWBack.S0
  wO_eq := kWBack
  o0_S := by decide +kernel
  saved := by decide

/-- A walk's leaves. -/
def lvOf4 : Option (List Leaf) → List Leaf
  | some l => l
  | none => []

/-- **The inline path and the clear**: the closure called directly, `IN_TASK`'s address in R14, the output words'
buffer R12, `&1264(%rsp)` R13 and the windows R15 kept. -/
def d4I : InlCodeN code d4K d4Rs where
  jt := jt
  cuts := pCuts4
  tr := [(.r12, .kept .r12), (.r13, .kept .r13), (.r14, .kept .r14), (.r14, .it), (.r15, .word 96)]
  itR := [.r14]
  lvI := lvOf4 (run code jt pCuts4 2331 (inlS bFsz))
  wI := kInl.trans (by rw [kInl]; rfl)
  okI := by rw [kInl]; decide +kernel
  lvT := lvOf4 (run code jt pCuts4 2336 (clrS d4K [.r14]))
  wT := kClr.trans (by rw [kClr]; rfl)
  okT := by rw [kClr]; decide +kernel
  okItR := by decide
  okRs := by decide
  okSv := by decide

/-- **D4's dispatch on the pool's path**: the lock from `POOL`'s test (`2191`) to the wake loop's setup (`3437`), the
`Pool` in RBP, the workers' bytes in RBX, `&1264(%rsp)` in R13 kept; `drain`'s call (`2229`, back at `2232`); the
join's `CLOSED` loop (`2234`) and the release (`2249`), the lock's address in the frame word at `128`. -/
def d4D : DispCode code d4K where
  rs := d4Rs
  H := d4H
  jt := jt
  cuts := pCuts4
  pR := .rbp
  lim := .rbx
  kr := [.r13]
  wake0 := 3437
  lvL := lvOf4 (run code jt pCuts4 2191 (lockS bFsz))
  wL := kLock.trans (by rw [kLock]; rfl)
  okL := by rw [kLock]; decide +kernel
  R := d4R
  Wk := .viaReg d4W
  lvS := lvOf4 (run code jt pCuts4 3437 (wake0S .rbp))
  wS := kSetup.trans (by rw [kSetup]; rfl)
  okS := by rw [kSetup]; decide +kernel
  okKr := by decide
  lvC := lvOf4 (run code jt pCuts4 2229 (callS bFsz))
  wC := kCall.trans (by rw [kCall]; rfl)
  okC := by rw [kCall]; decide +kernel
  cl := 2234
  un := 2249
  lockO := 128
  lvJ := lvOf4 (run code jt pCuts4 2232 (joinS .rbp))
  wJ := kJoin.trans (by rw [kJoin]; rfl)
  okJ := by rw [kJoin]; decide +kernel
  lvCl := lvOf4 (run code jt pCuts4 2234 (joinS .rbp))
  wCl := kClose.trans (by rw [kClose]; rfl)
  okCl := by rw [kClose]; decide +kernel
  lvU := lvOf4 (run code jt pCuts4 2249 (unS bFsz 144 128 .rbp [] true))
  wU := kUn.trans (by rw [kUn]; rfl)
  okU := by rw [kUn]; decide +kernel
  okCR := by decide
  okData := by decide
  okN := by decide
  okSl := by decide
  okHs := by decide
  okIt := by decide
  okLo := by decide
  okCs := by decide

end

end ProverAsm.Layout.X64.Build
