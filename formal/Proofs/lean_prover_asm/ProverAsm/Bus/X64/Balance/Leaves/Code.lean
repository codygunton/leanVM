module

public import ProverAsm.Runtime.X64.DispSite.Cfg
public import ProverAsm.Whir.Rec.Kit.FrameWalk
public import ProverAsm.Contract.Bus.Rows.Balance
public import ProverAsm.Contract.Bus.BalanceCallees
public import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.Bus.LeafProveBalance
import ProverAsm.Heavy
public meta import ProverAsm.Runtime.X64.DispSite.Cfg
public meta import ProverAsm.Contract.Bus.Rows.Balance
public meta import ProverAsm.Contract.Bus.BalanceCallees
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Cut2
public meta import Bridge.ProverX64V3Clmul.Code.Bus.LeafProveBalance

/-!
# The dispatch of the leaves in `leaf::prove_balance`: its code (x86-64)

Directives 2457 to 2588. `__tls_get_addr` gives the thread's block (2458); `IN_TASK` is set, its address kept in R14; with two tasks and two threads or more the pool runs the job (`site`, 2473 to 2586), else the
function calls the trampoline with all tasks (2579 to 2585); then `IN_TASK` is cleared (2587).

The walks: `wTls` to the call of `__tls_get_addr`, `wHead` from its return to one of the two paths, `wInl` to the trampoline's call, `wClr` from the end of either path.
-/

namespace ProverAsm.Bus.X64.Balance.Leaves

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.X64.DispSite
open ProverX64V3Clmul.Bus.LeafProveBalance (code)

set_option Elab.async false

@[expose] public section

/-- The targets of the jumps on the way, among them the exits that no state takes. -/
def jtD : List (Nat × Nat) :=
  [(2460, 4091), (2465, 4105), (2468, 2578), (2472, 2578), (2475, 4172), (2483, 4176), (2487, 4184), (2492, 4192), (2505, 4205), (2509, 3501), (2521, 2517), (2526, 2532), (2531, 2527), (2537, 4213), (2541, 4220),
    (2546, 4226), (2552, 2557), (2556, 4322), (2561, 4236), (2563, 2569), (2568, 4328), (2574, 4246), (2576, 2586), (2577, 4255), (2580, 2586), (3506, 3511), (3510, 2510), (3514, 3507), (3517, 3507), (3522, 3507),
    (3530, 3507)]

/-- **The dispatch by the pool**: the pool in R15, the tasks' number in R12, `IN_TASK`'s address in R14, the lock's address at `16(%rsp)`, the panic flag at `32(%rsp)`, the environment at `2080(%rsp)`. -/
def site : SiteC where
  code := code
  jt := jtD
  N := 2088
  tk := .r12
  kn := []
  start := 2473
  openI := 2501
  ret := 2514
  out := 18
  fin := 2586
  pR := .r15
  slots := []
  regs := [(.r14, .kept)]
  lk := none
  lslot := some 16
  frW := [(32, 4), (16, 8)]
  vt := ".Lanon.fa7bb112913a791c48da4d7d7df50f96.29"
  env := 2080
  cert := ⟨2513, 3512, [.rbp], [], [], [(".LLeafProveBalance_608", 4205), (".LLeafProveBalance_480", 3501), (".LLeafProveBalance_352", 2510), (".LLeafProveBalance_481", 3507), (".LLeafProveBalance_482", 3511)]⟩
  pubX := [4172, 4176, 4184, 4192]
  relX := [4213, 4220, 4226, 4322, 4236, 4328, 4246, 4255]

/-- Before the call of `__tls_get_addr` (2457). -/
def atTls : Cut2 where
  i := 2457
  rs := [(17, 2536)]
  regs := [(.rsp, .ptr 0 8)]
  words := []
  ret := 2459

/-- After it (2459): RAX the thread's block, R12 the tasks' number. Region 1 is `IN_TASK`, region 2 `TOPOLOGY`. -/
def atHead : Cut2 where
  i := 2459
  rs := [(17, 2536), (18, 1), (19, 20)]
  regs := [(.rsp, .ptr 0 8), (.rax, .var 20), (.r12, .var 21)]
  words := []
  ro := [2]
  labels := [(topologyLabel, 2)]
  aliases := [(.bin .add .W64 (.var 20) (.label inTaskDtpoffLabel), 1, 0)]

/-- The path without the pool (2578). -/
def atInl : Cut2 where
  i := 2578
  rs := [(17, 2536)]
  regs := [(.rsp, .ptr 0 8), (.r12, .var 20)]
  words := []
  ret := 2586

/-- The end of both paths (2586): `IN_TASK`'s address in R14. -/
def atEnd : Cut2 where
  i := 2586
  rs := [(17, 2536), (18, 1)]
  regs := [(.rsp, .ptr 0 8), (.r14, .ptr 1 0)]
  words := []

end

sym_walk wTls := run code jtD [] atTls.i atTls.S
sym_walk wHead := run code jtD [2473, 2578, 4091, 4105] atHead.i atHead.S
sym_walk wInl := run code jtD [2586] atInl.i atInl.S
sym_walk wClr := run code jtD [2588] atEnd.i atEnd.S

/-! ## What the walks leave -/

public theorem wTls_ok : writesWithin wTls.S0 [(0, 0, 8)] = true ∧ wTls.S0.reg .rsp = some (.ptr 0 (0 : Nat)) ∧ wTls.S0.reg .rdi = some (.label inTaskTlsIndexLabel) ∧ wTls.S0.reg .r12 = some (.reg .r12) := by decide +kernel

/-- The start of a path: `IN_TASK` is written, its address in R14. -/
@[expose] public def startOk (S : SState) : Bool := writesWithin S [(1, 0, 1)] && S.reg .rsp == some (.ptr 0 8) && S.reg .r12 == some (.var 21) && S.reg .r14 == some (.bin .add .W64 (.var 20) (.label inTaskDtpoffLabel))

public theorem wHead_ok : startOk wHead.S2 = true ∧ startOk wHead.S3 = true := by decide +kernel

public theorem wInl_ok : (writesWithin wInl.S0 [] = true ∧ wInl.S0.reg .rsp = some (.ptr 0 8) ∧ wInl.S0.reg .r14 = some (.reg .r14)) ∧
    writesWithin wInl.S1 [(0, 0, 8)] = true ∧ wInl.S1.reg .rsp = some (.ptr 0 0) ∧ wInl.S1.reg .rdi = some (.ptr 0 2088) ∧ wInl.S1.reg .rsi = some (.lit 0) ∧ wInl.S1.reg .rdx = some (.var 20) ∧
      wInl.S1.reg .r14 = some (.reg .r14) := by decide +kernel

public theorem wClr_ok : writesWithin wClr.S0 [(1, 0, 1)] = true ∧ wClr.S0.reg .rsp = some (.ptr 0 8) ∧ findWrite 1 0 wClr.S0.mem = some (.lit 0, 0) := by decide +kernel

theorem c_pub : site.pubOk = true := by decide +kernel
theorem c_opn : Open.check site.cert site.fins site.code site.hd 60 site.openI (Open.openSt site.pR [] site.cert) = true := by decide +kernel
theorem c_fixed : site.fins.fixed site.cert = true := by decide +kernel
theorem c_fin : site.finOk = true := by decide +kernel
theorem c_chk : Quiet.check site.pR site.slots site.wcode site.out (Quiet.start site.kn) = true := by decide +kernel
theorem c_wait : site.waitOk = true := by decide +kernel
theorem c_last : Quiet.isInstr site.wcode[site.out - 1]? = true := by decide +kernel
theorem c_rel : site.relOk = true := by decide +kernel

/-- **The checks on the pool's path.** -/
public theorem site_ok : site.Ok :=
  ⟨c_pub, c_opn, c_fixed, c_fin, c_chk, c_wait, c_last, c_rel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide,
    by decide⟩

#guard_axioms site_ok

end ProverAsm.Bus.X64.Balance.Leaves
