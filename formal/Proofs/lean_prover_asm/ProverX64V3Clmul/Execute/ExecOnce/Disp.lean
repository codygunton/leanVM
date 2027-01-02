module

public import ProverX64V3Clmul.Runtime.DispKit.Spec
public meta import ProverX64V3Clmul.Runtime.DispKit.Spec
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import ProverX64V3Clmul.Execute.ExecOnce.Jt
public meta import ProverX64V3Clmul.Execute.ExecOnce.Jt
public import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteExecuteOnce
public meta import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteExecuteOnce
public import Bridge.ProverX64V3Clmul.Code.Execute.ExecutePlanClosure0
public meta import Bridge.ProverX64V3Clmul.Code.Execute.ExecutePlanClosure0

/-!
# `execute_once` (x86-64): `Plan::new`'s dispatch, the kit's site

`Plan::new` numbers the hints' stream names chunk by chunk with `parallel::for_each` over the
chunks (`⌈t / 1024⌉` tasks of `1024` events each, `execute.rs`), inlined in `execute_once` from
`.LExecuteExecuteOnce_35` (231) on. Directives 231 to 243 store the job's captures (the chunks'
buffer at `80(%rsp)`, the captures' pair `(&80(%rsp), &464(%rsp))` at `208(%rsp)`, its address, the
job's environment, at `592(%rsp)`) and call `__tls_get_addr`; from its return the code is lane B's
dispatch kit's (`ProverX64V3Clmul.DispKit`), the site `eoK`:

- the head (244): `IN_TASK` tested and set, its address stored at `8(%rsp)` (the kit's offset `24`,
  a head slot), `TOPOLOGY`'s `Once` word (249); fewer than two tasks is the site's own test
  `t < 1025` on R15, the events' count (`DispSite.nt`: `⌈t / 1024⌉ < 2` exactly then), the task
  count `⌈t / 1024⌉` in RBX; `TOPOLOGY`'s counts (255); `POOL`'s test (259);
- the lock (259 to 296): the dispatch lock at `p + 536`, its address stored at `24(%rsp)` (offset
  `40`), the panic flag at `16(%rsp)` (`32`, 4 bytes, `0`), RBP (`k`, the hints so far, which the
  code reads after the dispatch) saved at `32(%rsp)` (`48`, a `.kept` slot: patch
  DispKit-kept-slot), the job's words (environment `592(%rsp)`, the kit's `608`; vtable
  `.Lanon.fa7bb112913a791c48da4d7d7df50f96.16`; the task count RBX);
- the wake loop (418 to 447: counter RBP, limit R14, workers R12, `syscall`'s address in R13 from
  its GOT slot, the `Pool` R15 and RBX kept), `drain`'s call (297 to 299, back at 300);
- the join (`CLOSED` in RCX from 301, the loop 304, its spin 315) and the release (320: the panic
  lock, the payload, R13 reloaded from `40(%rsp)`, RBP from `32(%rsp)`, the dispatch lock through
  `24(%rsp)`, `resume_unwind` at 369 on a payload);
- the inline path (371): R14's low byte set (no chunk, `P231.chunks`) to the clear, else the
  trampoline (`ExecutePlanClosure0`, `Plan::new`'s closure, `PlanClaimSpec`) on `[0, RBX)` (377), back
  at the clear (378);
- the clear (378) and the end (381): RBX kept, RBP `k`, R13 the frame's word at `40(%rsp)` (`n`).

The kit's frame is `execute_once`'s from RSP `- 16` (its region `0` is `ExecOnce`'s from RSP `- 8`):
`2912` bytes up to and with the return address, so the code's `o(%rsp)` is the kit's `o + 16`.

The walks' leaves (run P1h, `explore-execonce-p1h.txt`, every check below evaluated `true` there, the
lock's with DispKit-kept-slot's `.kept` slot and the close's with its `cExitR`): the head's five in
the kit's `HeadCode` order (states `S0` to `S3`, the last two leaves sharing `S3`), the wake loop's
head (five leaves, states `S0`, `S0`, `S1`, `S1`, `S2`), park (three, `S0`, `S0`, `S1`) and back (two,
`S0`); the lock's seven (the one-worker leaf to 297 refuted by `c24`), the release's eleven.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce.Disp

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverX64V3Clmul.DispKit ProverX64V3Clmul.Runtime.WakeLoop
open ProverX64V3Clmul.Execute.ExecuteExecuteOnce (code)
open ProverX64V3Clmul.Execute.ExecOnce (jt)

set_option Elab.async false

@[expose] public section

/-- `Plan::new`'s job's vtable. -/
def eoVt : Label := ".Lanon.fa7bb112913a791c48da4d7d7df50f96.16"

/-- `IN_TASK`'s address after `__tls_get_addr`: RAX plus `IN_TASK@DTPOFF`. -/
def itS : Sym := .bin .add .W64 (.reg .rax) (.label inTaskDtpoffLabel)

/-- The site's test of fewer than two tasks: the events' count below `1025`. -/
def cN : SBool := .cmp .ult .W64 (.reg .r15) (.lit 1025)

/-- **`Plan::new`'s dispatch site** (from directive 244). -/
def eoK : DispSite where
  head := 244
  inl := 371
  back := 300
  tback := 378
  clear := 378
  done := 381
  fsz := 2912
  itS := itS
  nS := .reg .rbx
  data := 608
  vt := eoVt
  tramp := ProverX64V3Clmul.Execute.ExecutePlanClosure0.entryLabel
  slots := [(24, 8, .it), (32, 4, .zero), (40, 8, .lock), (48, 8, .kept .rbp)]
  hslots := [(24, 8, .it)]
  callRegs := [(.rbx, .kept .rbx)]
  outRegs := [(.rbx, .kept .rbx), (.rbp, .kept .rbp), (.r13, .word 56)]
  headRegs := [(.r13, .word 56)]
  itO := 24
  cI := (SBool.cmp .eq .W8 (.bin .and .W8 (.reg .r14) (.reg .r14)) (.lit 0)).not
  zR := [(.r14, .reg .r14)]
  nt := some cN

/-- The head's registers at the inline path and the pool: the count, `k`, `n`, the no-chunk flag. -/
def eoRs : List (Reg64 × Sym) :=
  [(.rbx, .reg .rbx), (.rbp, .reg .rbp), (.r13, .reg .r13), (.r14, .reg .r14)]

/-- The wake loop's registers: the counter RBP, the workers' bytes R14, the workers R12, `syscall`'s
address R13, the `Pool` R15 and the count RBX kept. -/
def eoR : WakeRegs := ⟨.rbp, .r14, .r12, .r13, [.r15, .rbx]⟩

/-- The slow paths the walks stop at, each refuted by the pool's state (`IN_TASK` set, `TOPOLOGY`'s
and `POOL`'s setups, the locks contended or poisoned, a panic, no worker, a wake on a lock), and
`resume_unwind`'s call on a payload (369). -/
def stops : List Nat :=
  [3060, 3066, 3129, 3132, 3139, 3146, 3157, 3164, 3171, 3177, 3187, 3201, 3288, 3298, 369]

/-- The walks' cuts: the site's and the slow paths. -/
abbrev dCuts (l : List Nat) : List Nat := l ++ stops

sym_walk dHead := run code jt (dCuts [371, 259]) 244 eoK.headS
sym_walk dWHead := run code jt (dCuts [429, 297, 436]) 429 eoR.wakeS
sym_walk dWPark := run code jt (dCuts [429, 297, 436]) 436 eoR.parkS
sym_walk dWBack := run code jt (dCuts [429, 297, 436]) 447 (init [])
sym_walk dInl := run code jt (dCuts [378, 381]) 371 (inlS 2912)
sym_walk dClr := run code jt (dCuts [378, 381]) 378 (clrS eoK [])

/-- The pool path's cuts: the wake loop's setup, `drain`'s call, the wake loop's head, the join's
`CLOSED` loop, its spin, the release, the end. -/
abbrev pCuts : List Nat := dCuts [418, 297, 429, 304, 315, 320, 381]

sym_walk dLock := run code jt pCuts 259 (lockS 2912)
sym_walk dSetup := run code jt pCuts 418 (wake0S .r15)
sym_walk dCall := run code jt pCuts 297 (callS 2912)
sym_walk dJoin := run code jt pCuts 300 (joinS .r15)
sym_walk dClose := run code jt pCuts 304 (joinS .r15)
sym_walk dUn := run code jt pCuts 320 (unS 2912 24 40 .r15 [] true)

variable [Kraken.Labels]

/-- **The head's walk**: the task test the site's (`cN`). -/
def eoH : HeadCode code eoK eoRs where
  jt := jt
  cuts := dCuts [371, 259]
  sIT := 3060
  sTopo := 3066
  pool := 259
  cN := cN
  cT := (SBool.cmp .ult .W64 (.bin .add .W64 (.load 2 8 8) (.load 2 0 8)) (.lit 1)).or
    (.cmp .eq .W64 (.bin .add .W64 (.load 2 8 8) (.load 2 0 8)) (.lit 1))
  s0 := dHead.S0
  s1 := dHead.S1
  s2 := dHead.S2
  s3 := dHead.S3
  s4 := dHead.S3
  wH := dHead
  cN_eval := fun h ↦ by simp [eoK] at h
  cT_eval := fun env perf eff hp he ↦ by
    have hx : (Sym.bin .add .W64 (.load 2 8 8) (.load 2 0 8)).eval env =
        BitVec.ofNat 64 ((eff + perf) % 2 ^ 64) := by
      show BinOp.apply .add .W64 (env.load 2 8 8) (env.load 2 0 8) = _
      rw [he, hp, ProverX64V3Clmul.Trace.add_ofNat_apply]
      apply BitVec.eq_of_toNat_eq
      simp
    show (CmpOp.apply .ult .W64 _ (BitVec.ofNat 64 1) || CmpOp.apply .eq .W64 _ (BitVec.ofNat 64 1)) = _
    rw [hx, ProverX64V3Clmul.Trace.ult_apply (Nat.mod_lt _ (by decide)) (by decide),
      ProverX64V3Clmul.Trace.eq_apply (Nat.mod_lt _ (by decide)) (by decide)]
    rw [Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    omega
  ok := by decide +kernel
  okNt := fun b h ↦ by
    simp only [eoK, Option.some.injEq] at h
    exact h

/-- **The wake loop**, through R13 (`syscall`'s address from its GOT slot, the setup's). -/
def eoW : WakeCode code eoR where
  jt := jt
  cuts := dCuts [429, 297, 436]
  head := 429
  park := 436
  back := 447
  done := 297
  h0 := dWHead.S0
  h1 := dWHead.S1
  h2 := dWHead.S2
  wH_eq := dWHead
  h0_S := by decide +kernel
  h1_S := by decide +kernel
  h2_S := by decide +kernel
  p0 := dWPark.S0
  p1 := dWPark.S1
  wP_eq := dWPark
  p0_S := by decide +kernel
  p1_S := by decide +kernel
  o0 := dWBack.S0
  wO_eq := dWBack
  o0_S := by decide +kernel
  saved := by decide

omit [Kraken.Labels] in
/-- The futex wake of a parked worker has count `1` (RCX, `FUTEX_WAKE`'s `val`): a wake of one. -/
theorem eoW_count : eoW.p1.reg .rcx = some (.lit 1) := by decide +kernel

/-- A walk's leaves. -/
def lvOf : Option (List Leaf) → List Leaf
  | some l => l
  | none => []

/-- **The inline path and the clear**: RBX, RBP and R13 kept. -/
def eoI : InlCode code eoK eoRs where
  jt := jt
  cuts := dCuts [378, 381]
  tr := [(.rbx, .kept .rbx), (.rbp, .kept .rbp), (.r13, .kept .r13)]
  itR := []
  lvI := lvOf (run code jt (dCuts [378, 381]) 371 (inlS 2912))
  wI := dInl.trans (by rw [dInl]; rfl)
  okI := by rw [dInl]; decide +kernel
  lvT := lvOf (run code jt (dCuts [378, 381]) 378 (clrS eoK []))
  wT := dClr.trans (by rw [dClr]; rfl)
  okT := by rw [dClr]; decide +kernel
  lvE := lvOf (run code jt (dCuts [378, 381]) 378 (clrS eoK []))
  wE := dClr.trans (by rw [dClr]; rfl)
  okE := by rw [dClr]; decide +kernel
  okItR := by decide
  okRs := by decide
  okSv := by decide

/-- **`Plan::new`'s dispatch on the pool's path**: the lock from `POOL`'s test (259) to the wake
loop's setup (418), the `Pool` in R15, the workers' bytes in R14, RBX kept; `drain`'s call (297,
back at 300); the join's `CLOSED` loop (304, `CLOSED` in RCX) and the release (320), the lock's
address in the frame word at `40`. -/
def eoD : DispCode code eoK where
  rs := eoRs
  H := eoH
  jt := jt
  cuts := pCuts
  pR := .r15
  lim := .r14
  kr := [.rbx]
  cR := .rcx
  wake0 := 418
  lvL := lvOf (run code jt pCuts 259 (lockS 2912))
  wL := dLock.trans (by rw [dLock]; rfl)
  okL := by rw [dLock]; decide +kernel
  R := eoR
  Wk := .viaReg eoW
  lvS := lvOf (run code jt pCuts 418 (wake0S .r15))
  wS := dSetup.trans (by rw [dSetup]; rfl)
  okS := by rw [dSetup]; decide +kernel
  okKr := by decide
  lvC := lvOf (run code jt pCuts 297 (callS 2912))
  wC := dCall.trans (by rw [dCall]; rfl)
  okC := by rw [dCall]; decide +kernel
  cl := 304
  un := 320
  lockO := 40
  lvJ := lvOf (run code jt pCuts 300 (joinS .r15))
  wJ := dJoin.trans (by rw [dJoin]; rfl)
  okJ := by rw [dJoin]; decide +kernel
  lvCl := lvOf (run code jt pCuts 304 (joinS .r15))
  wCl := dClose.trans (by rw [dClose]; rfl)
  okCl := by rw [dClose]; decide +kernel
  lvU := lvOf (run code jt pCuts 320 (unS 2912 24 40 .r15 [] true))
  wU := dUn.trans (by rw [dUn]; rfl)
  okU := by rw [dUn]; decide +kernel
  okCR := by decide
  okData := by decide
  okN := by decide
  okSl := by decide
  okHs := by decide
  okIt := by decide
  okLo := by decide
  okCs := by decide

end

end ProverX64V3Clmul.Execute.ExecOnce.Disp
