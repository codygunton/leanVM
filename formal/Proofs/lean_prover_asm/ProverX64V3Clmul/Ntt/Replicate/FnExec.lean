module

public import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Div
public import Elf.X64.Sym.Cfg.AccRoB
public import ProverX64V3Clmul.Pool.Basic
public import ProverX64V3Clmul.Pool.GPowers.Exec
public import Bridge.ProverAsm.Statement.Runtime.Pool
public import Bridge.ProverX64V3Clmul.Code.Ntt.SourceReplicate
public import ProverX64V3Clmul.Runtime.Publish
public import ProverX64V3Clmul.Ntt.Replicate.Arith
import ProverAsm.Heavy
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Div
public meta import Elf.X64.Sym.Cfg.AccRoB
public meta import ProverX64V3Clmul.Pool.Basic
public meta import ProverX64V3Clmul.Pool.GPowers.Exec
public meta import Bridge.ProverAsm.Statement.Runtime.Pool
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.SourceReplicate

/-!
# `source::replicate`'s walks (x86-64)

The function's symbolic runs between its cuts, and what the proof reads of them: the entry and its two `div`s,
`IN_TASK`'s test, the
dispatch lock up to the store that opens the dispatch (95), the locks' release (127), the inline loop (176 to 237) and
the return (351). The window from the opening to `drain`'s return and the wait are no walks here (`FnOpen`).
-/

namespace ProverX64V3Clmul.Ntt.ReplicateFn

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Ntt.SourceReplicate
open ProverX64V3Clmul.Pool (slice)
open ProverAsm.Runtime (topologyLabel poolLabel globalPanicCountLabel inTaskDtpoffLabel inTaskTlsIndexLabel)

@[expose] public section

def frameBytes : Nat := 184

def entryS : SState := init [frameBytes] [(.rsp, .ptr 0 176)]

def divS (i j : Nat) (S : SState) : SState :=
  ((S.setReg .rax (some (.var i))).setReg .rdx (some (.var j))).setFlags unknownFlags

def taskS : SState := initRo [1] [frameBytes, 20, 1] [(.rsp, .ptr 0 8)] [(topologyLabel, 1)] []
  [(.bin .add .W64 (.reg .rax) (.label inTaskDtpoffLabel), 2, 0)]

def lockS : SState := initRo [1, 2] [frameBytes, 12, 8, 640] [(.rsp, .ptr 0 8)]
  [(poolLabel, 1), (globalPanicCountLabel, 2)] [] [(.load 1 0 8, 3, 0)]

def unlockS : SState := initRo [1] [640, 8] [(.r14, .ptr 0 0), (.rbx, .ptr 0 536)] [(globalPanicCountLabel, 1)]

def inl0S : SState :=
  (initRo [1] [frameBytes, 8] [(.rsp, .ptr 0 8)] [] [] [(.load 0 48 8, 0, 88), (.load 0 88 8, 0, 64),
    (.label "memcpy@GOTPCREL", 1, 0)]).withKnownBytes 1 0 8 (.label "memcpy")

def headS : SState :=
  init [frameBytes] [(.rsp, .ptr 0 8), (.r14, .ptr 0 88), (.r12, .ptr 0 64), (.rbp, .label "memcpy"),
    (.r13, .lit 16384)] [] []
    [(.load 0 96 8, 0, 23), (.load 0 104 8, 0, 56), (.load 0 112 8, 0, 72), (.load 0 120 8, 0, 80)]

def doneS : SState := init [frameBytes, 1] [(.rsp, .ptr 0 8)] [] [] [(.load 0 24 8, 1, 0)]

end

set_option Elab.async false

/-- The jumps and their targets, written out: the walks' kernel check then does not search the code for each label. -/
public abbrev jt : List (Nat × Nat) :=
    [(10, 380), (15, 21), (20, 26), (53, 267), (58, 272), (63, 176), (67, 176), (70, 275),
  (77, 278), (81, 285), (86, 292), (100, 302), (104, 238), (115, 111), (120, 127), (126, 122), (132, 309), (136, 316),
  (141, 322), (147, 152), (151, 362), (156, 332), (158, 164), (163, 368), (168, 342), (170, 351), (175, 378),
      (178, 351),
  (184, 212), (211, 351), (215, 374), (219, 227), (224, 233), (225, 186), (232, 186), (236, 208), (237, 186)]

/-- The blocks' ends: the store that opens the dispatch (95), the end of its wait (127), the inline path (176) and its
loop (208, 212), the return (351), and the slow paths. -/
public abbrev cuts : List Nat :=
    [68, 95, 127, 176, 208, 212, 267, 272, 275, 278, 285, 292, 302, 309, 316, 322, 332, 342, 351, 362,
  368, 374, 380]

sym_walk wEntry := run code jt cuts 0 entryS
sym_walk wDiv64 := run code jt cuts 19 (divS 0 1 wEntry.S2)
sym_walk wDiv32 := run code jt cuts 25 (divS 0 1 wEntry.S1)
sym_walk wTask := run code jt cuts 52 taskS
sym_walk wLock := run code jt cuts 68 lockS
sym_walk wUnlock := run code jt cuts 127 unlockS
-- The release with the generation and `Pool::entry` read-only (`runRoB`): its stores miss them.
sym_walk wUnlockB := runRoB code jt cuts 127 unlockS [(0, 0, 8), (0, 256, 8)]

/-- The release's walk stores to neither the generation nor `Pool::entry`: re-run with them read-only it has the same
leaves. -/
public theorem wUnlockB_eq : runRoB code jt cuts 127 unlockS [(0, 0, 8), (0, 256, 8)] = run code jt cuts 127 unlockS :=
  wUnlockB.trans wUnlock.symm
sym_walk wInl0 := run code jt cuts 176 inl0S
sym_walk wInlHead := run code jt cuts 212 headS
sym_walk wInl64 := run code jt cuts 223 (divS 0 1 wInlHead.S2)
sym_walk wInl32 := run code jt cuts 231 (divS 0 1 wInlHead.S1)
sym_walk wNext := run code jt cuts 208 (init [])
sym_walk wDone := run code jt cuts 351 doneS

/-! ## The entry's facts -/

/-- `in_place`'s test: RDX zero. -/
public abbrev rdxZ : SBool := .cmp .eq .W64 (.bin .and .W64 (.reg .rdx) (.reg .rdx)) (.lit 0)

/-- The message's address: RDI in place, else RDX. -/
public abbrev msgS : Sym := .ite rdxZ (.reg .rdi) (.reg .rdx)

/-- `in_place`, a byte. -/
public abbrev ipS : Sym := .ite rdxZ (.lit 1) (.lit 0)

/-- The chunks, `⌈msg_len / 2^14⌉`. -/
public abbrev chunksS : Sym :=
  .bin .sub .W64 (.bin .sub .W64 (.bin .shr .W64 (.reg .rcx) (.lit 14)) (.lit 18446744073709551615))
    (.ite (.cmp .ult .W64 (.bin .and .W32 (.reg .rcx) (.lit 16383)) (.lit 1)) (.lit 1) (.lit 0))

/-- The frame's words at `__tls_get_addr`'s call, `q` the replicas. -/
public abbrev tlsMem (q : Sym) : List Write :=
  [⟨0, 0, 8, .retAddr⟩, ⟨0, 48, 8, .ptr 0 88⟩, ⟨0, 120, 8, .ptr 0 80⟩, ⟨0, 112, 8, .ptr 0 72⟩,
    ⟨0, 104, 8, .ptr 0 56⟩, ⟨0, 96, 8, .ptr 0 23⟩, ⟨0, 88, 8, .ptr 0 64⟩, ⟨0, 80, 8, msgS⟩,
    ⟨0, 72, 8, .reg .rdi⟩, ⟨0, 23, 1, ipS⟩, ⟨0, 64, 8, q⟩, ⟨0, 56, 8, .reg .rcx⟩,
    ⟨0, 128, 8, .reg .rbx⟩, ⟨0, 136, 8, .reg .r12⟩, ⟨0, 144, 8, .reg .r13⟩, ⟨0, 152, 8, .reg .r14⟩,
    ⟨0, 160, 8, .reg .r15⟩, ⟨0, 168, 8, .reg .rbp⟩]

/-- Before each `div`: RAX the dividend, RDX `0`, RCX the divisor. -/
public theorem entryFacts : wEntry.S2.reg .rax = some (.reg .rsi) ∧ wEntry.S2.reg .rdx = some (.lit 0) ∧
    wEntry.S2.reg .rcx = some (.reg .rcx) ∧ wEntry.S1.reg .rax = some (.un .trunc .W32 (.reg .rsi)) ∧
    wEntry.S1.reg .rdx = some (.lit 0) ∧ wEntry.S1.reg .rcx = some (.reg .rcx) := by
  decide +kernel

/-- At `__tls_get_addr`'s call, after each `div`. -/
public theorem tlsFacts : wDiv64.S0.mem = tlsMem (.var 0) ∧
    wDiv32.S0.mem = tlsMem (.un .trunc .W32 (.var 0)) ∧
    wDiv64.S0.reg .r15 = some (.var 0) ∧ wDiv32.S0.reg .r15 = some (.un .trunc .W32 (.var 0)) ∧
    ∀ S ∈ [wDiv64.S0, wDiv32.S0], S.reg .rsp = some (.ptr 0 0) ∧
      S.reg .rdi = some (.label inTaskTlsIndexLabel) ∧ S.reg .rbx = some chunksS ∧
      ProverX64V3Clmul.Pool.GPowers.keepsAll S [.rbp, .r12, .r13, .r14] = true := by
  decide +kernel

/-- The `div`s. -/
public theorem divs : slice code 18 1 = [divDir .W64 .rcx] ∧ slice code 24 1 = [divDir .W32 .rcx] ∧
    slice code 222 1 = [divDir .W64 .rcx] ∧ slice code 230 1 = [divDir .W32 .rcx] := by
  decide +kernel

/-- The code's length, past the `div`s. -/
public theorem codeLen : 240 ≤ code.length := by
  decide +kernel

/-! ## `IN_TASK`'s facts -/

/-- `IN_TASK`'s address as the walk has it: RAX plus its `@DTPOFF`. -/
public abbrev itS : Sym := .bin .add .W64 (.reg .rax) (.label inTaskDtpoffLabel)

/-- After `IN_TASK`'s set, on each path out: R14 `IN_TASK`, R15 the tasks, the byte set, its address at
`fb + 24`. -/
public theorem taskFacts : ∀ S ∈ [wTask.S2, wTask.S3], S.reg .r14 = some itS ∧
    S.reg .r15 = some (.bin .mul .W64 (.reg .r15) (.reg .rbx)) ∧ S.reg .rsp = some (.ptr 0 8) ∧
    S.mem = [⟨0, 24, 8, itS⟩, ⟨2, 0, 1, .lit 1⟩] ∧
    ProverX64V3Clmul.Pool.GPowers.keepsAll S [.rbx, .rbp, .r12, .r13] = true := by
  decide +kernel

/-- The words of the frame at `__tls_get_addr`'s call, on both paths, all below the return address. -/
public theorem tlsWrites : ∀ S ∈ [wDiv64.S0, wDiv32.S0],
    ProverX64V3Clmul.Runtime.wroteAt 0 48 8 (.ptr 0 88) S.mem ∧
    ProverX64V3Clmul.Runtime.wroteAt 0 88 8 (.ptr 0 64) S.mem ∧
    ProverX64V3Clmul.Runtime.wroteAt 0 96 8 (.ptr 0 23) S.mem ∧
    ProverX64V3Clmul.Runtime.wroteAt 0 104 8 (.ptr 0 56) S.mem ∧
    ProverX64V3Clmul.Runtime.wroteAt 0 112 8 (.ptr 0 72) S.mem ∧
    ProverX64V3Clmul.Runtime.wroteAt 0 120 8 (.ptr 0 80) S.mem ∧
    ProverX64V3Clmul.Runtime.wroteAt 0 23 1 ipS S.mem ∧
    ProverX64V3Clmul.Runtime.wroteAt 0 56 8 (.reg .rcx) S.mem ∧
    ProverX64V3Clmul.Runtime.wroteAt 0 72 8 (.reg .rdi) S.mem ∧
    ProverX64V3Clmul.Runtime.wroteAt 0 80 8 msgS S.mem ∧
    ProverX64V3Clmul.Runtime.wroteAt 0 128 8 (.reg .rbx) S.mem ∧
    ProverX64V3Clmul.Runtime.wroteAt 0 136 8 (.reg .r12) S.mem ∧
    ProverX64V3Clmul.Runtime.wroteAt 0 144 8 (.reg .r13) S.mem ∧
    ProverX64V3Clmul.Runtime.wroteAt 0 152 8 (.reg .r14) S.mem ∧
    ProverX64V3Clmul.Runtime.wroteAt 0 160 8 (.reg .r15) S.mem ∧
    ProverX64V3Clmul.Runtime.wroteAt 0 168 8 (.reg .rbp) S.mem ∧
    (∀ w ∈ S.mem, w.r = 0 ∧ w.off + w.n ≤ 176) := by
  decide +kernel

/-- The replicas' word at `fb + 64`: the 64-bit `div`'s quotient, or the 32-bit one's. -/
public theorem tlsQ : ProverX64V3Clmul.Runtime.wroteAt 0 64 8 (.var 0) wDiv64.S0.mem ∧
    ProverX64V3Clmul.Runtime.wroteAt 0 64 8 (.un .trunc .W32 (.var 0)) wDiv32.S0.mem := by
  decide +kernel

/-! ## The end's facts -/

/-- `IN_TASK` cleared (region 1, at the frame's word `fb + 24`), the pops and `ret`. -/
public theorem doneFacts : wDone.S0.mem = [⟨1, 0, 1, .lit 0⟩] ∧ wDone.S0.reg .rsp = some (.ptr 0 184) ∧
    wDone.S0.reg .rbx = some (.load 0 128 8) ∧ wDone.S0.reg .r12 = some (.load 0 136 8) ∧
    wDone.S0.reg .r13 = some (.load 0 144 8) ∧ wDone.S0.reg .r14 = some (.load 0 152 8) ∧
    wDone.S0.reg .r15 = some (.load 0 160 8) ∧ wDone.S0.reg .rbp = some (.load 0 168 8) := by
  decide +kernel

/-! ## The inline loop's facts -/

/-- The task's copy's destination, source and bytes, from the frame's words (`Replicate.Arith`). -/
public abbrev dstI : Sym := Replicate.dstOf (.load 0 72 8) (.load 0 56 8)
public abbrev srcI : Sym := Replicate.srcOf (.load 0 80 8)
public abbrev cntI : Sym := Replicate.cntOf (.load 0 56 8)

/-- The loop's registers in the task's body: RBX the task, R15 the tasks, R12 `replicas`' address
(`fb + 64`), R13 the chunk, R14 the closure (`fb + 88`), RBP `memcpy`. -/
@[expose] public def loopRegsOk (S : SState) : Bool :=
  S.reg .rbx == some (.reg .rbx) && S.reg .r15 == some (.reg .r15) && S.reg .r12 == some (.ptr 0 64) &&
    S.reg .r13 == some (.lit 16384) && S.reg .r14 == some (.ptr 0 88) &&
    S.reg .rbp == some (.label "memcpy")

/-- At `memcpy`'s call: the copy's arguments, RSP the frame's base, the return address pushed. -/
@[expose] public def callOk (S : SState) : Bool :=
  loopRegsOk S && S.reg .rdi == some dstI && S.reg .rsi == some srcI && S.reg .rdx == some cntI &&
    S.reg .rsp == some (.ptr 0 0) && S.mem == [⟨0, 0, 8, .retAddr⟩]

/-- A skipped task: nothing written. -/
@[expose] public def skipOk (S : SState) : Bool := loopRegsOk S && S.reg .rsp == some (.ptr 0 8) && S.mem == []

/-- The inline loop's walks: its entry (176), the head's `div`s (212), the task's body, the next task. -/
public theorem inlFacts :
    wInl0.S1.reg .rbx = some (.lit 0) ∧ wInl0.S1.reg .r12 = some (.load 0 88 8) ∧
    wInl0.S1.reg .r13 = some (.lit 16384) ∧ wInl0.S1.reg .r14 = some (.load 0 48 8) ∧
    wInl0.S1.reg .rbp = some (.label "memcpy") ∧ wInl0.S1.reg .r15 = some (.reg .r15) ∧
    wInl0.S1.reg .rsp = some (.ptr 0 8) ∧ wInl0.S1.mem = [] ∧ wInl0.S0.reg .rsp = some (.ptr 0 8) ∧
    wInl0.S0.mem = [] ∧
    wInlHead.S1.reg .rax = some (.un .trunc .W32 (.reg .rbx)) ∧ wInlHead.S1.reg .rdx = some (.lit 0) ∧
    wInlHead.S1.reg .rcx = some (.load 0 64 8) ∧ wInlHead.S2.reg .rax = some (.reg .rbx) ∧
    wInlHead.S2.reg .rdx = some (.lit 0) ∧ wInlHead.S2.reg .rcx = some (.load 0 64 8) ∧
    callOk wInl64.S1 = true ∧ callOk wInl32.S0 = true ∧ skipOk wInl64.S0 = true ∧ skipOk wInl32.S1 = true ∧
    wNext.S0.reg .rbx = some (.bin .add .W64 (.reg .rbx) (.lit 1)) ∧ wNext.S0.mem = [] ∧
    ProverX64V3Clmul.Pool.GPowers.keepsAll wNext.S0 [.rsp, .rbp, .r12, .r13, .r14, .r15] = true := by
  decide +kernel

/-! ## The pool's path's facts -/

/-- The lock taken and the job's words written, to the store that opens the dispatch: R14 the `Pool`. -/
public theorem lockFacts : wLock.S3.reg .rsp = some (.ptr 0 8) ∧ wLock.S3.reg .r14 = some (.load 1 0 8) ∧
    wLock.S3.reg .rbp = some (.lit 0) ∧ ProverX64V3Clmul.Trace.writesIn [3] wLock.S3 = true := by
  decide +kernel

/-- What the lock writes, in the `Pool` only: the counters, the job's words and the lock. -/
public theorem lockWrites :
    ProverX64V3Clmul.Runtime.keepsOff 3 640 [(128, 136), (384, 392), (512, 540)]
      wLock.S3.mem = true ∧
    ProverX64V3Clmul.Runtime.wroteAt 3 512 8 (.ptr 0 48) wLock.S3.mem = true ∧
    ProverX64V3Clmul.Runtime.wroteAt 3 520 8 (.label ".Lanon.8452a034753561ef8dfe2924a1481160.33")
      wLock.S3.mem = true ∧
    ProverX64V3Clmul.Runtime.wroteAt 3 528 8 (.reg .r15) wLock.S3.mem = true ∧
    ProverX64V3Clmul.Runtime.wroteAt 3 128 8 (.lit 0) wLock.S3.mem = true ∧
    ProverX64V3Clmul.Runtime.wroteAt 3 384 8 (.lit 0) wLock.S3.mem = true ∧
    ProverX64V3Clmul.Runtime.wroteAt 3 536 4 (.lit 1) wLock.S3.mem = true := by
  decide +kernel

/-- A leaf at a cut or stuck: no call, so no return address to check. -/
public def isAt : Stop → Bool
  | .at _ => true
  | .stuck _ => true
  | _ => false

public theorem retOk_of_isAt [Host] {env : Env} {k : Nat} {s : Stop} (h : isAt s = true) :
    s.RetOk env k :=
  match s, h with
  | .at _, _ => trivial
  | .stuck _, _ => trivial

/-- A panic in progress (region 1 `GLOBAL_PANIC_COUNT`). -/
public abbrev gpcU : SBool :=
  (SBool.cmp .eq .W64 (.bin .and .W64 (.bin .shl .W64 (.load 1 0 8) (.lit 1))
    (.bin .shl .W64 (.load 1 0 8) (.lit 1))) (.lit 0)).not

/-- The panic lock free. -/
public abbrev plU : SBool := .cmp .eq .W32 (.lit 0) (.load 0 544 4)

/-- The panic lock poisoned. -/
public abbrev ppU : SBool :=
  (SBool.cmp .eq .W8 (.bin .and .W8 (.un (.zext .W8) .W32 (.load 0 548 1))
    (.un (.zext .W8) .W32 (.load 0 548 1))) (.lit 0)).not

/-- The dispatch lock contended. -/
public abbrev l2U : SBool := .cmp .eq .W32 (.load 0 536 4) (.lit 2)

/-- No payload. -/
public abbrev npU : SBool := .cmp .eq .W64 (.bin .and .W64 (.load 0 552 8) (.load 0 552 8)) (.lit 0)

/-- The "was panicking" flag (RBP) set. -/
public abbrev wpU : SBool := (SBool.cmp .eq .W8 (.bin .and .W8 (.reg .rbp) (.reg .rbp)) (.lit 0)).not

/-- The slow paths' conditions. -/
public abbrev unlockBad : List (SBool × Bool) :=
  [(gpcU, true), (ppU, true), (plU, false), (l2U, true), (npU, false), (wpU, true)]

/-- The locks' release's leaves: to `IN_TASK`'s clear (351), both locks free and no payload; or a slow
path (`resume_unwind`'s call, stuck at 174, among them). -/
public theorem unlockLeaves : ∀ lv, run code jt cuts 127 unlockS = some lv → ∀ lf ∈ lv,
    isAt lf.stop = true ∧ ((lf.stop = .at 351 ∧
      lf.S.mem = [⟨0, 536, 4, .lit 0⟩, ⟨0, 544, 4, .lit 0⟩, ⟨0, 552, 8, .lit 0⟩] ∧
      ProverX64V3Clmul.Trace.writesIn [0] lf.S = true ∧
      ProverX64V3Clmul.Pool.GPowers.keepsAll lf.S [.rsp] = true) ∨ ∃ c ∈ unlockBad, c ∈ lf.conds) := by
  intro lv h
  rw [wUnlock] at h
  injection h with h
  subst h
  decide +kernel

end ProverX64V3Clmul.Ntt.ReplicateFn
