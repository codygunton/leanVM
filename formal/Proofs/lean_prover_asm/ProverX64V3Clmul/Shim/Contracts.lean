module

public import ProverAsm.Model.End.Entry
public import Bridge.ProverAsm.Statement.Prove
public import ProverX64V3Clmul.Shim.Spec
public import ProverX64V3Clmul.Shim.Start.Statics
public import ProverAsm.Contract.Prove.Env

/-!
# `leanvm_prover_prove`'s callees and entry, as hypotheses

The entry (`ProverX64V3Clmul.Prove.LeanvmProverProve.code`) calls `start`, `cpu::prove`, the drop
glue of `isa::program::Program`, and the runtime's `free` and `memcpy` (through their GOT slots),
and dispatches on `cpu::prove`'s error through a jump table (`.LJTI32_0`). This module states the
contracts the walk (`Shim/Main.lean`) takes of them:

* `StartSpec`: `start(res, input, output)` returns `StartPost` (`ProverAsm.Model.End`) in the
  296-byte slot `res`, the output's `length` and `fault_pc` zeroed, or the run stops on an allocation
  failure (`SpecOrAlloc`). It writes the slot and the two words, and gives the runtime nothing
  (`RtPostW`).
* `CpuProveSpec`: `cpu::prove(res, &program, witness, len, &public, rate)` on a `Program` at RSI
  (`ProgramRepr.programAt`), the witness slice and the public input returns `CpuProvePost` in the
  slot, every live block that is not empty still live (`KeepsLivePos`), the hole left alone
  (`HoleKept`), or stops on an allocation failure.
* `ProgramDropSpec`: the drop glue of a `Program` gives its blocks back to the runtime and leaves
  the hole alone (`HoleKept`). It reads the hint map's jump table (`HintsJtAt`,
  `Shim/Start/Statics.lean`).
* `JumpTableAt`: the five `i32` of `.LJTI32_0` hold the offsets of the error variants' blocks from
  the table, as the linker writes them for the code placed at `k`.
* `EntryHyp`: the entry state: the input spelling `x`, the output, the stack (the 912-byte frame
  and the callees' `S` bytes below it), RSP's alignment, the runtime's state `σ₀`, the GOT slots
  off the stack, and the input, the output, its buffer, the stack and the runtime's memory apart.
-/

namespace ProverX64V3Clmul.Shim

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Model.End ProverAsm.Statement
open LeanVM LeanVM.Prover ProverAsm.Model.Orch

@[expose] public section

/-! ## The callees' labels -/

/-- `leanvm_prover_pin::start`. -/
def startLabel : Label := "_RNvCs4d0hOShpCcT_17leanvm_prover_pin5start"

/-- `lean_vm_core::cpu::prove`. -/
def cpuProveLabel : Label := "_RNvNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu5prove"

/-- `core::ptr::drop_glue::<isa::program::Program>`. -/
def dropProgramLabel : Label :=
  "_RINvNtCskADBYZwJmSU_4core3ptr9drop_glueNtNtCsd8h9mZOP97a_3isa7program7ProgramECs4d0hOShpCcT_17leanvm_prover_pin"

/-- The jump table of `cpu::prove`'s error variants. -/
def jumpTableLabel : Label := ".LJTI32_0"

/-! ## Contracts

`SpecOrAlloc`, `RtPostW` and `CallerObjs` are `Shim/Spec.lean`'s. -/

/-- **The statics memory `SM` apart from `start`'s objects**: the bytes of the program's writable
statics `start`'s callees may write (`RandomState::new`'s `KEYS`, `getrandom`'s statics; the end
theorem's `StaticsMem M`) are not the runtime's, not the call's stack, not the slot, the output's
struct or the input's areas, not a GOT slot, not the read-only data of `startRo`. -/
def StartSMApart [Host] (SM : BitVec 64 → Prop) (σ : RtState) (m : MachineData) (S : Nat)
    (res outp : BitVec 64) (R : BitVec 64 → Prop) : Prop :=
  ∀ p, SM p → ¬ σ.own p ∧ ¬ scratchRet m S p ∧ ¬ InRange res 296 p ∧ ¬ InRange outp 32 p ∧
    ¬ R p ∧ GotApart p 1 ∧ ∀ r ∈ startRo, ¬ InRange r.1 r.2 p

/-- `start(res, input, output)`'s precondition (RDI, RSI, RDX): the runtime's, the input spelling
`x` in `R`, the output naming the buffer `buf` of `cap` bytes, the 296-byte slot, the input, the
output's struct and the slot apart from each other, from the runtime's memory and from the call's
stack; the read-only data `start`'s callees read (`StartStatics`); the statics memory `SM` apart
from those (`StartSMApart`), holding `TABLES` and its buffers (`Program::new`'s `g_pow` builds
them). -/
def StartPre [Host] (rt : Runtime) (S : Nat) (SM : BitVec 64 → Prop) (σ : RtState) (x : Input)
    (R : BitVec 64 → Prop) (buf : BitVec 64) (cap : Nat) (m : MachineData) : Prop :=
  let res := reg m .rdi; let outp := reg m .rdx
  RtPre rt S σ m ∧ m.df = false ∧ InputAt R m.dmem (reg m .rsi) x ∧ OutputAt m.dmem outp buf cap 1 ∧
    CallerObjs σ m S [(res, 296), (outp, 32)] ∧ Apart res 296 outp 32 ∧ GotApart res 296 ∧
    GotApart outp 32 ∧
    (∀ p, R p → ¬ σ.own p ∧ ¬ scratchRet m S p ∧ ¬ InRange res 296 p ∧ ¬ InRange outp 32 p) ∧
    StartStatics σ m.dmem (ProverAsm.Statement.TranscriptTier.stackRegion m S) [(res, 296), (outp, 32)] ∧
    StartSMApart SM σ m S res outp R ∧
    ∀ r ∈ ProgramNew.tablesRegion :: Build.X64.gPowBlocks m.dmem, ∀ i < r.2, SM (r.1 + BitVec.ofNat 64 i)

/-- `start`'s postcondition: the runtime from `σ` to some `σ'`, memory changed in the slot, the
output's `length` and `fault_pc` (both `0`) and the statics memory `SM`, `StartPost`; the hole left
alone (`HoleKept`, decision 11). -/
def StartPostM [Kraken.Labels] (PR : ProgramRepr) (rt : Runtime) (S : Nat) (SM : BitVec 64 → Prop)
    (σ : RtState) (x : Input) (m m' : MachineData) : Prop :=
  let res := reg m .rdi; let outp := reg m .rdx
  ∃ σ', RtPostW rt S σ σ' (fun p ↦ InRange res 296 p ∨ InRange (at' outp 16) 16 p ∨ SM p) m m' ∧
    m'.df = false ∧ OutputWritten m'.dmem outp 0 0 ∧ StartPost PR x outp res σ m σ' m'.dmem ∧
      HoleKept m m'

/-- **`start`'s contract**, with the statics memory `SM`. -/
def StartSpec [Host] (PR : ProgramRepr) (rt : Runtime) (S : Nat) (SM : BitVec 64 → Prop) : Prop :=
  ∀ σ x R buf cap, SpecOrAlloc (Kraken.label! startLabel) (StartPre rt S SM σ x R buf cap)
    (StartPostM PR rt S SM σ x)

/-- **`start`'s contract, its run stopping at any stop entry** (`SpecOrStop`): the form `start`'s
proof gives, `Program::new`'s callee `g_pow` building its tables through `OnceLock::initialize`,
whose contract stops (decision 14 makes `StartSpec` this form). -/
def StartSpecStop [Host] (PR : ProgramRepr) (rt : Runtime) (S : Nat) (SM : BitVec 64 → Prop) :
    Prop :=
  ∀ σ x R buf cap, SpecOrStop (Kraken.label! startLabel) (StartPre rt S SM σ x R buf cap)
    (StartPostM PR rt S SM σ x)

/-- **The witness slice in the blocks `wbl`**: in any memory that agrees with `d` on the bytes of
`wbl`, the slice at `ptr` holds `ws` (its elements and their heaps lie in `wbl`). -/
def WitnessIn (PR : ProgramRepr) (d : DataMem) (ptr : Nat) (ws : List (String × List (List LeanVM.Parameters.E)))
    (wbl : List HeapBlock) : Prop :=
  ∀ d' : DataMem, (∀ b ∈ wbl, ∀ i < b.2,
    d'.get? (b.1 + BitVec.ofNat 64 i) = d.get? (b.1 + BitVec.ofNat 64 i)) →
    SliceAt 48 8 PR.witnessElem d' ptr ws

/-- `cpu::prove(res, &program, witness, len, &public, rate)`'s precondition (RDI, RSI, RDX, RCX,
R8, R9) for the input `x`: the runtime's, a `Program` holding `program` at RSI, its blocks `bl`
live and off the call's stack, the witness slice of `program`'s witness in live blocks off the
call's stack (`WitnessIn`), the public input `x.input`, the rate `ρ`; the slot, the program and the public
input apart from the runtime's memory and the call's stack, the slot from the runtime's GOT slots, the
program's blocks distinct and apart from the slot;
the environment its callees dispatch in (`ProveFrame`, the pool ready or not yet set up, the bytes
they read none of the runtime's, off the call's stack and the slot: `EnvApart`), the plan
`Plan::new` builds well formed (`PW`), the process's environment as the executor takes it (`NP`).
-/
def CpuProvePre [Kraken.Labels] (PR : ProgramRepr) (rt : Runtime) (S : Nat) (σ : RtState)
    (T : Nat) (pool wp cell tb : BitVec 64) (sc : ProverAsm.Statement.Commit.X64.Scratches)
    (PW : ProverAsm.Model.Execute.Plan → Prop) (NP : RtState → DataMem → Prop)
    (x : Input) (program : ProverAsm.Model.Shim.Program) (bl : List HeapBlock) (ρ : Nat)
    (m : MachineData) : Prop :=
  let res := reg m .rdi; let pa := reg m .rsi; let pi := reg m .r8
  RtPre rt S σ m ∧ m.df = false ∧ ProverAsm.Contract.Prove.ProveFrame S m ∧
    (ProverAsm.Contract.Prove.ProveState σ T pool wp cell tb sc m ∨
      ProverAsm.Contract.Prove.ProveStateUninit S σ T pool wp tb sc m) ∧
    ProverAsm.Contract.Prove.EnvApart S [(res, 296)] σ T pool wp cell tb sc m m.dmem ∧
    PW (ProverAsm.Contract.Prove.planOf program) ∧ NP σ m.dmem ∧
    PR.programAt m.dmem pa program bl ∧ (∀ b ∈ bl, b ∈ σ.live) ∧
    (∀ b ∈ bl, ∀ i < b.2, ¬ scratchRet m S (b.1 + BitVec.ofNat 64 i)) ∧
    SliceAt 48 8 PR.witnessElem m.dmem (reg m .rdx).toNat program.decoded.witness ∧
    (∃ wbl, WitnessIn PR m.dmem (reg m .rdx).toNat program.decoded.witness wbl ∧
      (∀ b ∈ wbl, ∀ i < b.2, ¬ scratchRet m S (b.1 + BitVec.ofNat 64 i)) ∧ ∀ b ∈ wbl, b ∈ σ.live) ∧
    (reg m .rcx).toNat = program.decoded.witness.length ∧
    (∀ j < 6, fieldOf m.dmem pi j = (publicInputWords x.input).getD j 0) ∧ (reg m .r9).toNat = ρ ∧
    CallerObjs σ m S [(res, 296), (pa, 216), (pi, 48)] ∧ GotApart res 296 ∧
    bl.Nodup ∧ ProverAsm.Statement.Commit.X64.RegionsApart bl [(res, 296)]

/-- The runtime keeps every live heap block that is not empty live. -/
def KeepsLivePos (σ σ' : RtState) : Prop := ∀ b ∈ σ.live, 0 < b.2 → b ∈ σ'.live

/-- `cpu::prove`'s postcondition: the runtime from `σ` to some `σ'`, the hole left alone
(`HoleKept`), every live block that is not empty still live, memory changed in the slot,
`CpuProvePost` for the pool's `T` threads. -/
def CpuProvePostM [Kraken.Labels] {Trace Block : Type} (C : Callees (EntryTypes Trace Block))
    (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (x : Input)
    (program : ProverAsm.Model.Shim.Program) (ρ : Nat) (m m' : MachineData) : Prop :=
  let res := reg m .rdi
  ∃ σ', RtPostW rt S σ σ' (InRange res 296) m m' ∧ m'.df = false ∧ HoleKept m m' ∧
    KeepsLivePos σ σ' ∧
    CpuProvePost C x program ρ T res σ m σ' m'.dmem

/-- **`cpu::prove`'s contract** on the input `x`, worker `0`'s thread-local block `tb`, the
scratches at offset `off`. -/
def CpuProveSpec [Host] {Trace Block : Type} (PR : ProgramRepr)
    (C : Callees (EntryTypes Trace Block)) (rt : Runtime) (S : Nat) (cell tb : BitVec 64)
    (off : Nat) (PW : ProverAsm.Model.Execute.Plan → Prop) (NP : RtState → DataMem → Prop)
    (x : Input) : Prop :=
  ∀ σ T pool wp (sc : ProverAsm.Statement.Commit.X64.Scratches) program bl ρ, sc.off = off →
    SpecOrAlloc (Kraken.label! cpuProveLabel)
      (CpuProvePre PR rt S σ T pool wp cell tb sc PW NP x program bl ρ)
      (CpuProvePostM C rt S σ T x program ρ)

/-- The drop glue of a `Program` at RDI holding `p` with its blocks `bl`, live: the runtime's
precondition; the 216 bytes and the hint map's jump table (`HintsJtAt`) apart from its memory, its
GOT slots and the call's stack; no byte of the blocks in either or on the call's stack. -/
def ProgramDropPre [Kraken.Labels] (PR : ProgramRepr) (rt : Runtime) (S : Nat) (σ : RtState)
    (p : ProverAsm.Model.Shim.Program) (bl : List HeapBlock) (m : MachineData) : Prop :=
  let jt := (Kraken.label! hintsJtLabel).toBitVec
  RtPre rt S σ m ∧ m.df = false ∧ PR.programAt m.dmem (reg m .rdi) p bl ∧ bl.Nodup ∧
    (∀ b ∈ bl, b ∈ σ.live) ∧ CallerObjs σ m S [(reg m .rdi, 216), (jt, 64)] ∧
    HintsJtAt m.dmem ∧ Apart (reg m .rdi) 216 jt 64 ∧ GotApart (reg m .rdi) 216 ∧ GotApart jt 64 ∧
    ∀ b ∈ bl, ∀ i < b.2, ¬ InRange (reg m .rdi) 216 (b.1 + BitVec.ofNat 64 i) ∧
      ¬ InRange jt 64 (b.1 + BitVec.ofNat 64 i) ∧ ¬ scratchRet m S (b.1 + BitVec.ofNat 64 i)

/-- **The drop glue's contract**: the runtime takes the program's blocks back, the hole left alone
(`HoleKept`). -/
def ProgramDropSpec [Host] (PR : ProgramRepr) (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ p bl, Spec (Kraken.label! dropProgramLabel) (ProgramDropPre PR rt S σ p bl)
    (fun m m' ↦ (∃ σ', RtPost rt S σ σ' (fun a ↦ ∃ b ∈ bl, InRange b.1 b.2 a) m m') ∧
      m'.df = false ∧ HoleKept m m')

/-! ## The jump table -/

/-- The directives of the error variants' blocks, the jump table's targets in its order:
`InvalidRate`, `Execution`, `UnconstrainedReads`, `WitnessOutOfRange`, `GrindFailed`. -/
def jumpTargets : List Nat := [87, 177, 171, 174, 168]

/-- **The jump table** in `d`: data memory at `.LJTI32_0`, 20 bytes not wrapping around, its `j`th
`i32` the offset of target `j`'s address (the code placed at `k`) from the table. -/
def JumpTableAt [Host] (d : DataMem) (k : Nat) : Prop :=
  let t := (Kraken.label! jumpTableLabel).toBitVec
  Mapped d t 20 ∧ NoWrap t 20 ∧ ∀ j (h : j < 5), ∃ v : BitVec 32,
    BytesAt d (t + BitVec.ofNat 64 (4 * j)) ((List.range 4).map fun i ↦ (v.toNat / 256 ^ i % 256).toUInt8) ∧
    t + v.signExtend 64 = (Host.addrOf (k + jumpTargets[j])).toBitVec

/-! ## The entry -/

/-- The entry's frame: six pushes, 856 bytes, and the return address of its calls. -/
abbrev frameSize : Nat := 912

/-- **A call of the entry**: its code at `k`, its entry state `m0`, the runtime `rt` at `σ₀`, the
callees' stack `S`, the output's buffer `buf` of `cap` bytes, the statics memory `SM` its callees
may write (the end theorem's `StaticsMem M`). -/
structure Ctx where
  k : Nat
  m0 : MachineData
  rt : Runtime
  S : Nat
  σ₀ : RtState
  buf : BitVec 64
  cap : Nat
  SM : BitVec 64 → Prop

namespace Ctx

/-- The input's address. -/
def inp (c : Ctx) : BitVec 64 := reg c.m0 .rdi

/-- The output's address. -/
def outp (c : Ctx) : BitVec 64 := reg c.m0 .rsi

/-- The frame's base, RSP at the entry's calls. -/
def base (c : Ctx) : BitVec 64 := rspOf c.m0 - BitVec.ofNat 64 frameSize

/-- The callees' stack, the `S` bytes below the frame. -/
def Below (c : Ctx) (a : BitVec 64) : Prop := InRange (c.base - BitVec.ofNat 64 c.S) c.S a

/-- The jump table's address. -/
def jt [Kraken.Labels] (_c : Ctx) : BitVec 64 := (Kraken.label! jumpTableLabel).toBitVec

/-- The hint map drop's jump table's address. -/
def hjt [Kraken.Labels] (_c : Ctx) : BitVec 64 := (Kraken.label! hintsJtLabel).toBitVec

/-- **The entry's objects**: the stack (the callees', the frame, the return address), the input's
192 bytes, the output's 32, the jump table's 20, the buffer. -/
def objs [Kraken.Labels] (c : Ctx) : List (BitVec 64 × Nat) :=
  [(c.base - BitVec.ofNat 64 c.S, c.S + frameSize + 8), (c.inp, 192), (c.outp, 32), (c.jt, 20),
    (c.buf, c.cap)]

end Ctx

/-- **The entry state**, `leanvm_prover_prove(input, output)` called with the input spelling `x` in
`R` and the output naming the buffer: the stack holds the frame and the callees' `S` bytes below
it, RSP 8 off a multiple of 16 (the ABI's), the runtime at `σ₀`, the direction flag clear, the jump
tables of the entry and of the hint map's drop placed; the entry's objects (`Ctx.objs`) do not wrap around, are apart, none of the runtime's
memory nor of its GOT slots; the input's areas `R` apart from the output, the buffer, the stack and
the runtime's memory. -/
structure EntryHyp [Host] (c : Ctx) (x : Input) (R : BitVec 64 → Prop) : Prop where
  input : InputAt R c.m0.dmem c.inp x
  output : OutputAt c.m0.dmem c.outp c.buf c.cap 1
  stack : StackOk c.m0 (frameSize + c.S)
  align : (rspOf c.m0).toNat % 16 = 8
  rt : RtPre c.rt c.S c.σ₀ c.m0
  df : c.m0.df = false
  jt : JumpTableAt c.m0.dmem c.k
  noWrap : ∀ o ∈ c.objs, NoWrap o.1 o.2
  apart : c.objs.Pairwise fun o o' ↦ Apart o.1 o.2 o'.1 o'.2
  notOwn : ∀ o ∈ c.objs, ∀ i < o.2, ¬ c.σ₀.own (o.1 + BitVec.ofNat 64 i)
  gotApart : ∀ o ∈ c.objs, GotApart o.1 o.2
  /-- The hint map drop's jump table `.LJTI11_0` placed, apart from the entry's objects, none of
  the runtime's memory nor of its GOT slots. -/
  hintsJt : HintsJtAt c.m0.dmem
  hintsJtApart : ∀ o ∈ c.objs, Apart o.1 o.2 c.hjt 64
  hintsJtOwn : ∀ i < 64, ¬ c.σ₀.own (c.hjt + BitVec.ofNat 64 i)
  hintsJtGot : GotApart c.hjt 64
  /-- The read-only data `start`'s callees read, apart from the entry's objects and the stack
  (the frame and the callees' `S` bytes below it). -/
  statics : StartStatics c.σ₀ c.m0.dmem (c.base - BitVec.ofNat 64 c.S, c.S + frameSize + 8) c.objs
  /-- **The statics memory `SM`** (the end theorem's `StaticsMem M`): data memory at the entry,
  none of the runtime's, apart from the GOT slots, the entry's objects, the read-only data `start`
  reads (`startRo`) and the input's areas. -/
  sm : ∀ p, c.SM p → (c.m0.dmem.get? p).isSome ∧ ¬ c.σ₀.own p ∧ GotApart p 1 ∧
    (∀ o ∈ c.objs, ¬ InRange o.1 o.2 p) ∧ (∀ r ∈ startRo, ¬ InRange r.1 r.2 p) ∧ ¬ R p
  /-- `TABLES` and its buffers in the statics memory (`Program::new`'s `g_pow` builds them). -/
  smTables : ∀ r ∈ ProgramNew.tablesRegion :: Build.X64.gPowBlocks c.m0.dmem, ∀ i < r.2,
    c.SM (r.1 + BitVec.ofNat 64 i)
  areas : ∀ p, R p → ¬ InRange c.outp 32 p ∧ ¬ InRange c.buf c.cap p ∧
    ¬ InRange (c.base - BitVec.ofNat 64 c.S) (c.S + frameSize + 8) p ∧ ¬ c.σ₀.own p

end

end ProverX64V3Clmul.Shim
