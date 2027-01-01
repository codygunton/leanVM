module

public import Elf.X64.Sym.WalkAcc
public import Bridge.ProverX64V3Clmul.Code.Runtime.ThreadStart
public import Bridge.ProverX64V3Clmul.Code.Runtime.LazyKeyLazyInit
public import Bridge.ProverX64V3Clmul.Code.Pool.Closure0Closure1Shim
public import Bridge.ProverX64V3Clmul.Code.Pool.Closure0Closure1Closure0
public import Bridge.ProverX64V3Clmul.Code.Runtime.Register
public import Bridge.ProverX64V3Clmul.Code.Runtime.SpawnHooksDrop
public import Bridge.ProverX64V3Clmul.Code.Runtime.DropBoxFnOnceSlice
public import Bridge.ProverX64V3Clmul.Code.Std.GetOrInitClosure0
public import Bridge.ProverX64V3Clmul.Code.Isa.OnceCall
public import Bridge.ProverX64V3Clmul.Code.Runtime.ThreadCellInitClosure

/-!
# The places of a worker's start (threads, a thread's start)

Where a worker stands during its start, before the first generation load: in one of the start's functions
(`startCodes`, `CodePc`), in the pool loop's head (`HeadPath`), or at a place of the C library. `StartSafeAt`'s
running case states it (`StartPlace`, `Start/Statement.lean`); the frame walks carry it at each step (`FAcc`,
`Start/Frame.lean`).
-/

namespace ProverAsm.Threads.Start

open NativeRustcX64

@[expose] public section

/-- **The stub `__tls_get_addr@PLT`**, the linker's: `jmpq *__tls_get_addr@GOTPCREL(%rip)`, an instruction of the
program (the certificate's stub section). The same directives as `ProverAsm.P03.stubCode` (`Start.tlsStub_eq`,
`Start/TlsCall.lean`), stated here so that the start's places do not import the certificate. -/
def tlsStubCode : List Directive :=
  [.label "__tls_get_addr@PLT", .instr (.regular .W64 .W64 (.jmp (.mem
    { base := some .rip, idx := none, disp := .sub (.label "__tls_get_addr@GOTPCREL") .after_current_instruction })))]

/-- **The functions of a worker's start**, each whole: `thread_start`, `LazyKey::lazy_init`, the shim that calls the
worker's closure, the spawn hooks, `register`, `SpawnHooks::drop`, `drop_glue<[Box<dyn FnOnce() + Send>]>`,
`OnceLock<Thread>::initialize`, futex `Once::call` and its `call_once_force` closure, and the stub
`__tls_get_addr@PLT` that the TLS calls go through. -/
def startCodes : List (List Directive) :=
  [ProverX64V3Clmul.Runtime.ThreadStart.code, ProverX64V3Clmul.Runtime.LazyKeyLazyInit.code,
    ProverX64V3Clmul.Pool.Closure0Closure1Shim.code, ProverX64V3Clmul.Pool.Closure0Closure1Closure0.code,
    ProverX64V3Clmul.Runtime.Register.code, ProverX64V3Clmul.Runtime.SpawnHooksDrop.code,
    ProverX64V3Clmul.Runtime.DropBoxFnOnceSlice.code, ProverX64V3Clmul.Std.GetOrInitClosure0.code,
    ProverX64V3Clmul.Isa.OnceCall.code, ProverX64V3Clmul.Runtime.ThreadCellInitClosure.code, tlsStubCode]

/-- **The pool loop's directives on a worker's start**: the loop head before the first generation load (`j < 51`)
and its cold paths (`240 ≤ j ≤ 282`: `CURRENT`'s initialisation, `OnceLock::initialize`'s call, the bounds check).
None of the loop's other places (55, 66, 195 among them). -/
def HeadPath (j : Nat) : Prop := j < 51 ∨ (240 ≤ j ∧ j ≤ 282)

/-- **A directive of one of the start's functions** (`startCodes`), placed. -/
abbrev CodePc [Host] (pc : Int64) : Prop :=
  ∃ c ∈ startCodes, ∃ k j, Placed c k ∧ j < c.length ∧ pc = Host.addrOf (k + j)

/-- **A directive of `thread_start` before its box is freed**, placed: up to 66 (the box's `free`) or from 83 to 97
(the id's store and the path that registers `DTORS`). These are the directives of `BoxLive`'s second case. -/
abbrev TsBox [Host] (pc : Int64) : Prop :=
  ∃ k j, Placed ProverX64V3Clmul.Runtime.ThreadStart.code k ∧ j < ProverX64V3Clmul.Runtime.ThreadStart.code.length ∧
    (j ≤ 66 ∨ (83 ≤ j ∧ j ≤ 97)) ∧ pc = Host.addrOf (k + j)

/-- **A directive of `LazyKey::lazy_init`**, placed: `BoxLive`'s third case (`thread_start` calls it before the box's
`free`). -/
abbrev LzPc [Host] (pc : Int64) : Prop :=
  ∃ k j, Placed ProverX64V3Clmul.Runtime.LazyKeyLazyInit.code k ∧
    j < ProverX64V3Clmul.Runtime.LazyKeyLazyInit.code.length ∧ pc = Host.addrOf (k + j)

end

/-- A directive of `lazy_init` is a directive of the start's functions. -/
public theorem LzPc.code [Host] {pc : Int64} (h : LzPc pc) : CodePc pc :=
  let ⟨k, j, hp, hj, he⟩ := h
  ⟨_, by simp [startCodes], k, j, hp, hj, he⟩

/-- A directive of `thread_start` before the box's `free` is a directive of the start's functions. -/
public theorem TsBox.code [Host] {pc : Int64} (h : TsBox pc) : CodePc pc :=
  let ⟨k, j, hp, hj, _, he⟩ := h
  ⟨_, by simp [startCodes], k, j, hp, hj, he⟩

end ProverAsm.Threads.Start
