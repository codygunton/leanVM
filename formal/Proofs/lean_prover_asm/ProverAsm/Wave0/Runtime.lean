import ProverAsm.Contract.Prove.ReadyState
import ProverAsm.Contract.Layout.BuildCallees
import ProverAsm.Layout.TableFill.Job
import ProverX64V3Clmul.Trace.Append.Body.Whole
import ProverX64V3Clmul.Execute.SegRun.Top.ColdNext
import ProverX64V3Clmul.Pool.SegRun.Dispatch
import ProverX64V3Clmul.Pool.FinishCall.Finish
import ProverAsm.Contract.Prove.ColdPool
import ProverAsm.Runtime.DispatchRt
import ProverAsm.Runtime.SegQuiet
import ProverAsm.Runtime.X64.LoneClaim
import ProverX64V3Clmul.Runtime.HoleRt
import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution
import Bridge.ProverX64V3Clmul.Code.Pool.ParallelDrain
import Bridge.ProverX64V3Clmul.Code.Pool.ParallelPoolClosure0
import Bridge.ProverX64V3Clmul.Code.Pool.TopologyTopologyClosure0
import Bridge.ProverX64V3Clmul.Code.Isa.OnceCall
import Bridge.ProverX64V3Clmul.Code.Execute.ExecuteRunClosure0
import Bridge.ProverX64V3Clmul.Code.Runtime.ReserveCore
import Bridge.ProverX64V3Clmul.Code.Pool.Closure0Closure0
import Bridge.ProverX64V3Clmul.Code.Witness.SplitStackClosure3Closure0
import Bridge.ProverX64V3Clmul.Code.KeccakGkr.RunClosure1Closure0
import Bridge.ProverX64V3Clmul.Code.Witness.Closure5Closure2
import Bridge.ProverX64V3Clmul.Code.Witness.Closure5Closure3Closure0
import Bridge.ProverX64V3Clmul.Code.Witness.TableFill
import Bridge.ProverX64V3Clmul.Code.Witness.TableFill2
import Bridge.ProverX64V3Clmul.Code.Witness.TableFill3
import Bridge.ProverX64V3Clmul.Code.Witness.TableFill4
import Bridge.ProverX64V3Clmul.Code.Witness.TableFill5
import Bridge.ProverX64V3Clmul.Code.Witness.Closure0Closure22
import Bridge.ProverX64V3Clmul.Code.Witness.Closure0Closure23
import Bridge.ProverX64V3Clmul.Code.Witness.Closure2Closure2
import Bridge.ProverX64V3Clmul.Code.Witness.Closure0Closure24
import Bridge.ProverX64V3Clmul.Code.Witness.Closure0Closure2
import Bridge.ProverX64V3Clmul.Code.Verifier.FieldClmul
import Bridge.ProverX64V3Clmul.Code.Field.F64Inv
import Bridge.ProverX64V3Clmul.Code.Field.Gf264Frobenius

/-!
# P.04–05 — v14 x86v3clmul early runtime

Proof targets on `eb503720c4897d7c43a75ccde9d79b9d0f2e727f`, not axioms.
The P.03 producer still owes `LoadedImage` for these exact inventories, or `CallImage`
for the same loaded instance at a retained call. `Host` below is that instance, not a
stand-in assembled from witness routines. `Runtime`, `RtState`, stack budgets and
TLS bases are shared witnesses, not independently chosen at each projection.
-/

namespace Wave0.Runtime

open NativeRustcX64
open ProverAsm.Statement ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove.EntryImage

inductive Entry where
  | prove | execute

def Entry.label : Entry → Kraken.Label
  | .prove => proveLabel
  | .execute => executeLabel

def Entry.image : Entry → Image
  | .prove => proveImage
  | .execute => executeImage

def Entry.unit : Entry → Nat
  | .prove => 1
  | .execute => 8

/-- Caller-supplied SysV arguments and stack, not the end theorem's `EntryPre` (which
would already assume the runtime contracts being supplied). `R` is the actual
`InputAt` footprint; the output header and units are those of the selected C entry. -/
def ShimCall (e : Entry) (n : Nat) (x : Input) (R : BitVec 64 → Prop)
    (buf : BitVec 64) (cap : Nat) (ret : Int64) [Host] (st : MachineState) : Prop :=
  st.pc = Kraken.label! e.label ∧
  InputAt R st.data.dmem (reg st.data .rdi) x ∧
  OutputAt st.data.dmem (reg st.data .rsi) buf cap e.unit ∧
  StackOk st.data n ∧ (rspOf st.data).toNat % 16 = 8 ∧ st.data.df = false ∧
  BytesAt st.data.dmem (rspOf st.data)
    (LeanVM.Protocol.KeccakHash.wordBytes (UInt64.ofBitVec ret.toBitVec)) ∧
  (∀ p, R p → ¬ InRange (reg st.data .rsi) 32 p ∧ ¬ InRange buf (e.unit * cap) p ∧ ¬ scratchRet st.data n p) ∧
  (∀ p, InRange (reg st.data .rsi) 32 p → ¬ InRange buf (e.unit * cap) p ∧ ¬ scratchRet st.data n p) ∧
  (∀ p, InRange buf (e.unit * cap) p → ¬ scratchRet st.data n p)

/-- P.04 ABI/runtime entry. `ShimCall` comes from the native caller and P.03 gives the
same image tuple, including the relocated GOT facts in `RtAt`. Caller ownership
rules out an argument or stack alias with the allocator. The retained arm reuses the preceding actual return's ready state
and its held-memory discipline; a fresh image is not silently assumed on that arm.
Source: the shim `src/lib.rs`, `EntryPre`, `EntryImagePre`, `EntryImage.next_call`,
`Runtime.Basic.RtPre`. `n` must accommodate caller frames above `S`. -/
def P04Entry [Host] (e : Entry) (rt : Runtime) (S n : Nat) (σ : RtState)
    (tb cell : BitVec 64) (off : Nat) (x : Input) (R M : BitVec 64 → Prop)
    (buf : BitVec 64) (cap : Nat) (ret : Int64) (st : MachineState) : Prop :=
  ShimCall e n x R buf cap ret st → RtAt rt σ st.data.dmem →
  (∀ q, CallByte n e.unit R buf cap st.data q → ¬ σ.own q ∧ ∀ b ∈ σ.live, ¬ InRange b.1 b.2 q) →
  (∀ l ∈ runtimeSyms, ∀ i < 8, ¬ scratchRet st.data n (gotAddr l + BitVec.ofNat 64 i)) →
  σ.tls 0 = tb → cell = tb + addrOf workerIdDtpoffLabel → RuntimeFits rt S → S ≤ n →
  (LoadedImage e.image σ tb off n e.unit R buf cap st.data ∨
    CallImage e.image σ tb off n e.unit R buf cap st.data ∧
    ReadyState σ tb cell off M st.data.dmem ∧ MemSafe e.image σ M ∧
    (∀ q, CallByte n e.unit R buf cap st.data q → ¬ M q)) →
  RtPre rt S σ st.data ∧
    ScratchDtpoff off ∧ GotSeen st.data S ∧
    WordAt st.data.dmem (tb + addrOf inTaskDtpoffLabel) 1 0 ∧
    WordAt st.data.dmem cell 8 0 ∧ CallImage e.image σ tb off n e.unit R buf cap st.data

/-- The actual callee entry at a pinned caller instruction: the call pushes the
address of the next directive and leaves the direction flag clear. -/
def CallEdge [Host] (k next : Nat) (l : Kraken.Label)
    (st callee : MachineState) : Prop :=
  callee.pc = Kraken.label! l ∧ rspOf callee.data = rspOf st.data - 8#64 ∧
  retOf callee.data = Host.addrOf (k + next) ∧ callee.data.df = false

/-- P.04 first powers allocation at `cpu::prove_execution` directive 186.
The real build frame holds the lookup span at RSP+160, derived at S1 from
`BuildArgs.run.span`. The positive branch puts `8*n` in RDI. Applying the
approved libc contract must actually return at directive 187 with the owned
block or a null allocation (not a generic stop). Source: `Build/{Cuts,S1}`,
`Runtime.Alloc.MallocSpec`. -/
def P04PowersAlloc [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ k σ st (a : ProverAsm.Contract.Layout.BuildArgs),
    NativeRustcX64.Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k →
    st.pc = Host.addrOf (k + 186) →
    let n := a.run.span
    RtPre rt (S + 8) σ st.data → (rspOf st.data).toNat % 16 = 0 → st.data.df = false →
    WordAt st.data.dmem (rspOf st.data + 160#64) 8 n →
    0 < n → n < 2 ^ 61 → (reg st.data .rdi).toNat = 8 * n →
    MallocSpec rt S →
    step1 Host.exe st (fun callee =>
      CallEdge k 187 "malloc" st callee ∧ RtPre rt S σ callee.data ∧
      (reg callee.data .rdi).toNat = 8 * n ∧
      Eventually (step1 Host.exe) (fun st' =>
        st'.pc = Host.addrOf (k + 187) ∧ rspOf st'.data = rspOf st.data ∧ st'.data.df = false ∧
        ∃ σ', Allocated rt S σ σ' callee.data st'.data (reg st'.data .rax)
          (8 * n) (MallocAligned (8 * n))) callee)

/-- P.04 inline padding zero. The bound slice is the real chunk view at
RSP+1344, not an arbitrary destination. The same task index in R15 determines
the start and length of the range. RBP is the resolved GOT target carried to the
loop head; its preservation is a caller obligation. Source: `Build/D2Cuts`
(1186 to 1226), `witness::split_stack`, `Runtime.Libc.MemsetSpec`. -/
def P04PaddingZero [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ k σ st (base : BitVec 64) n t,
    NativeRustcX64.Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k →
    st.pc = Host.addrOf (k + 1186) →
    RtPre rt (S + 8) σ st.data → (rspOf st.data).toNat % 16 = 0 → st.data.df = false →
    WordAt st.data.dmem (rspOf st.data + 1344#64) 8 base.toNat →
    WordAt st.data.dmem (rspOf st.data + 1352#64) 8 65536 →
    WordAt st.data.dmem (rspOf st.data + 1360#64) 8 n →
    WordAt st.data.dmem (rspOf st.data + 2200#64) 8 (rspOf st.data + 240#64).toNat →
    WordAt st.data.dmem (rspOf st.data + 2208#64) 8 (rspOf st.data + 1344#64).toNat →
    (reg st.data .rbx).toNat = (n + 65535) / 65536 →
    reg st.data .r14 = rspOf st.data + 2200#64 →
    (reg st.data .r15).toNat = t → reg st.data .rbp = addrOf "memset" →
    65536 * t < n → Mapped st.data.dmem base (8 * n) → NoWrap base (8 * n) →
    (∀ q, InRange base (8 * n) q → ¬ scratchRet st.data (S + 8) q ∧ ¬ σ.own q) →
    MemsetSpec S →
    let dst := base + BitVec.ofNat 64 (8 * (65536 * t))
    let size := 8 * min 65536 (n - 65536 * t)
    Eventually (step1 Host.exe) (fun callee =>
      CallEdge k 1226 "memset" st callee ∧ StackOk callee.data S ∧ MemsetPre callee.data ∧
      reg callee.data .rdi = dst ∧ (reg callee.data .rsi).setWidth 8 = (0 : BitVec 8) ∧
      (reg callee.data .rdx).toNat = size ∧
      Eventually (step1 Host.exe) (fun st' =>
        st'.pc = Host.addrOf (k + 1226) ∧ rspOf st'.data = rspOf st.data ∧ st'.data.df = false ∧
        BytesAt st'.data.dmem dst (List.replicate size 0) ∧ UpToScratch S MemsetPost callee.data st'.data)
        callee) st

/-- P.04 `memcpy` after the build, at the real 2631 instruction (not the
generic function entry). The caller owns the two mapped disjoint ranges in its
ABI registers; S6 must show these are the ranges of the moved object's bytes.
The resolved target comes from the loaded GOT, not from an unbound callee.
Source: `Build/Cuts`, `b27-map.md` row 5, and `Runtime.Libc.MemcpySpec`. -/
def P04BuildCopy [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ k σ st,
    NativeRustcX64.Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k →
    st.pc = Host.addrOf (k + 2631) →
    let dst := reg st.data .rdi
    let src := reg st.data .rsi
    let n := 296
    (reg st.data .rdx).toNat = n →
    RtPre rt (S + 8) σ st.data → (rspOf st.data).toNat % 16 = 0 → st.data.df = false →
    Mapped st.data.dmem dst n → Mapped st.data.dmem src n →
    NoWrap dst n → NoWrap src n → Apart dst n src n →
    (∀ q, InRange dst n q ∨ InRange src n q → ¬ scratchRet st.data (S + 8) q ∧ ¬ σ.own q) →
    MemcpySpec S →
    step1 Host.exe st (fun callee =>
      CallEdge k 2632 "memcpy" st callee ∧ StackOk callee.data S ∧ MemcpyPre callee.data ∧
      reg callee.data .rdi = dst ∧ reg callee.data .rsi = src ∧ (reg callee.data .rdx).toNat = n ∧
      Eventually (step1 Host.exe) (fun st' =>
        st'.pc = Host.addrOf (k + 2632) ∧ rspOf st'.data = rspOf st.data ∧ st'.data.df = false ∧
        reg st'.data .rax = dst ∧ BytesAt st'.data.dmem dst (bytesOf st.data.dmem src n) ∧
        UpToScratch S MemcpyPost callee.data st'.data) callee)

/-- P.04 pages release at the real S6 `free` (2642). Directive 2639 is the loop
label; 2640–2641 load the page pointer and advance the index. The concrete block named in
RDI must be live and off the stack. Only that block is retired; retain the exact
`FreePost` because the allocator may unmap it. The caller supplies membership in
the page-drop list and cannot use this projection to free an unrelated block.
Source: `Build/Cuts`, `b27-map.md` row 5, `Runtime.Alloc.FreeSpec`. -/
def P04PagesFree [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ k σ st n,
    NativeRustcX64.Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k →
    st.pc = Host.addrOf (k + 2642) → reg st.data .r12 = addrOf "free" →
    let p := reg st.data .rdi
    RtPre rt (S + 8) σ st.data → (rspOf st.data).toNat % 16 = 0 → st.data.df = false →
    p ≠ 0 → (p, n) ∈ σ.live → Mapped st.data.dmem p n → NoWrap p n →
    (∀ q, InRange p n q → ¬ scratchRet st.data (S + 8) q) →
    FreeSpec rt S →
    step1 Host.exe st (fun callee =>
      CallEdge k 2643 "free" st callee ∧ reg callee.data .rdi = p ∧ FreePre rt S σ n callee.data ∧
      Eventually (step1 Host.exe) (fun st' => st'.pc = Host.addrOf (k + 2643) ∧
        rspOf st'.data = rspOf st.data ∧ st'.data.df = false ∧ FreePost rt S σ n callee.data st'.data) callee)

/-- P.04 scoped memory supplier on the same P.03 host. These are concrete call
edges, argument bindings and return obligations. Remaining early sites must be
bound by their owning callers, not inferred from this projection. -/
def P04Memory [Host] (rt : Runtime) (S : Nat) : Prop :=
  P04PowersAlloc rt S ∧ P04PaddingZero rt S ∧ P04BuildCopy rt S ∧ P04PagesFree rt S

/-- P.05 internal setup supplier. Instantiate the existing machine specs, with the
same runtime and TLS witnesses as P.04. Their own call preconditions are obligations
of the inlined cold callers, not authority to assume a PoolReady entry. `Once` is
needed by topology, first worker start and first-use tables. Source: `Runtime.Setup`,
`Runtime.Once`, `EntryImage.ColdTopology` and `EntryImage.ColdPool`. -/
def P05Setup [Host] (rt : Runtime) (S : Nat) (tb : BitVec 64) (off : Nat) : Prop :=
  TopologyInitSpec rt S tb ∧ PoolInitSpec rt S tb off ∧ OnceCallSpec rt S

/-- P.05 pooled wait supplier. Reuse the exact machine contract: the conclusion is
the caller's wait cut, not the return from `drain`. `Safe` is a typed same-job
obligation for the caller's placed claim bodies (P.06 for segment effects), not an
axiom about an arbitrary `Post` or a claim derived from the pool's being ready.
Source: `Runtime.Machine.DrainSpecMachine`, `C12/TCB-runtime.md`. -/
def P05Wait [Host] (rt : Runtime) (S Sw : Nat) (cell : BitVec 64) (off : Nat) : Prop :=
  ∀ Sj, S ≤ Sj → Sj ≤ Sw → DrainSpecMachine rt Sj cell off

/-- P.05 wait on the proof's hole-owning runtime. This is an open lifting
target for the same pinned drain, not a new external assumption. `contracts_hole`
transports the other contracts but explicitly takes this one separately.
Source: `ProverX64V3Clmul.Runtime.HoleCalls`, `Build/Hole`. -/
def P05HoleWait [Host] (rt : Runtime) (Sr Sw : Nat) (cell : BitVec 64) (off : Nat) : Prop :=
  ∀ (d₀ : DataMem) Sd, Sr ≤ Sd → Sd ≤ Sw →
    DrainSpecMachine (ProverX64V3Clmul.Runtime.holeRt rt d₀) Sd cell off

/-- P.05 memory, allocation, TLS and destructor contracts for an inline
worker. The actual C instance is checked at `rt.budget`, not inferred from a
contract at some larger budget. P.03 supplies DF preservation and `spec_df`
refines the existing `bcmp` contract; no stronger external ABI axiom is added.
Source: `Runtime.X64.LoneClaim.LoneLib`, `Witness.BcmpDf`, `Runtime.HoleCalls`. -/
def P05ClaimLib [Host] (rt : Runtime) (tb cell : BitVec 64) (off : Nat) : Prop :=
  DfKept → Contracts rt rt.budget tb cell off →
  LoneLib rt tb ∧ ∀ (d₀ : DataMem), LoneLib (ProverX64V3Clmul.Runtime.holeRt rt d₀) tb

/-- These placements are supplied by P.02–03 on the same Host as the caller
proofs. `Placed` checks the body's leading label as well as its instructions. -/
def BodiesPlaced [Host] (bodies : List (List Directive)) : Prop :=
  ∀ body ∈ bodies, ∃ k, NativeRustcX64.Placed body k

def RuntimeBodies : List (List Directive) :=
  [ProverX64V3Clmul.Pool.ParallelDrain.code,
    ProverX64V3Clmul.Pool.ParallelPoolClosure0.code,
    ProverX64V3Clmul.Pool.TopologyTopologyClosure0.code,
    ProverX64V3Clmul.Isa.OnceCall.code,
    ProverX64V3Clmul.Execute.ExecuteRunClosure0.code]

def BuildBodies : List (List Directive) :=
  [ProverX64V3Clmul.Runtime.ReserveCore.code,
    ProverX64V3Clmul.Pool.Closure0Closure0.code,
    ProverX64V3Clmul.Witness.SplitStackClosure3Closure0.code,
    ProverX64V3Clmul.KeccakGkr.RunClosure1Closure0.code,
    ProverX64V3Clmul.Witness.Closure5Closure2.code,
    ProverX64V3Clmul.Witness.Closure5Closure3Closure0.code]

def FillBodies : List (List Directive) :=
  [ProverX64V3Clmul.Witness.TableFill.code, ProverX64V3Clmul.Witness.TableFill2.code,
    ProverX64V3Clmul.Witness.TableFill3.code, ProverX64V3Clmul.Witness.TableFill4.code,
    ProverX64V3Clmul.Witness.TableFill5.code, ProverX64V3Clmul.Witness.Closure0Closure22.code,
    ProverX64V3Clmul.Witness.Closure0Closure23.code, ProverX64V3Clmul.Witness.Closure2Closure2.code,
    ProverX64V3Clmul.Witness.Closure0Closure24.code, ProverX64V3Clmul.Witness.Closure0Closure2.code,
    ProverX64V3Clmul.Verifier.FieldClmul.code, ProverX64V3Clmul.Field.F64Inv.code,
    ProverX64V3Clmul.Field.Gf264Frobenius.code]

/-- The additional address facts consumed by build's `PoolPlaced`, not merely
`PoolReady`. Source: `drafts/glue/poolplaced/PoolPlaced.lean` and `BuildReady`. -/
structure PoolPlacement [Kraken.Labels] (σ : RtState) (T : Nat) (p wp cell : BitVec 64)
    (sc : Scratches) (d : DataMem) : Prop where
  scratch : ∀ q, DispatchReads p wp T cell d q ∨ WorkerMem σ wp T sc.tbs d q →
    ¬ InRegions (sc.regions T) q
  starts : 2 ≤ T → StartApart σ T sc.tbs
  tables : ∀ i < T, ∀ q, TlsByte sc i q →
    ¬ InRange (addrOf ProverAsm.Statement.Build.X64.gPowTablesLabel) 56 q
  buffers : ∀ q, InRegions (ProverAsm.Statement.Build.X64.gPowBlocks d) q →
    ¬ (DispatchReads p wp T cell d q ∨ WorkerMem σ wp T sc.tbs d q) ∧ ¬ InRegions (sc.regions T) q

/-- P.05 handoff at build directive 118, after execute has already set
`TOPOLOGY`. A ready topology does not imply a ready POOL. `hold` is the
caller's preserved block list; `rs` names all protected caller regions,
including the program/seed and layout. The same stack+frame range is used
on both arms. Source: `drafts/buildcold/INVENTORY.md`, `BuildPre`,
`ReadyState`, and the review-2 separation findings. -/
def BuildDispatchAt [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState)
    (tb : BitVec 64) (off : Nat) (hold rs : List (BitVec 64 × Nat)) (m : MachineData) : Prop :=
  let cell := tb + addrOf workerIdDtpoffLabel
  let low := rspOf m - BitVec.ofNat 64 S
  let guarded := (low, S + 2888) :: rs
  RtPre rt S σ m ∧ StackOffLive σ low (S + 8) ∧
    (∀ b ∈ ProverAsm.Statement.Build.X64.gPowBlocks m.dmem, b ∈ hold) ∧
    ∃ T < 2 ^ 64, TopologyAt T m.dmem ∧
      ((∃ line, ColdAt proveImage rt σ tb off line m ∧
        RegionsApart [(scratchCell tb off, scratchCellBytes), lineBlock line] guarded) ∨
       ∃ p wp sc, sc.tbs 0 = tb ∧ sc.off = off ∧ PoolReady σ T p wp cell sc m.dmem ∧
         (2 ≤ T → PoolPlaces σ T p wp cell sc m.dmem) ∧
         PoolPlacement σ T p wp cell sc m.dmem ∧
         ScratchPre T sc guarded ∧
         ProverAsm.Contract.Layout.BlocksOffPool σ p wp T sc.tbs m.dmem guarded)

/-- P.05 supplies the runtime slice of the real 118 entry. The preceding
caller supplies `LeftReady` on that same state (P.08 must carry it through),
the ready topology, stack ownership and the held-byte partition. Retained
placement is the invariant supplied by the preceding setup/dispatch, not a
property inferred from `PoolReady` alone. `Still` lets TABLES' retained
buffers belong to both the held list and M without permitting a worker or
scratch alias with them. Source: `ReadyState.PoolWarm`, `ColdAt.of_left`. -/
def P05BuildEntry [Host] (rt : Runtime) (S : Nat) (tb : BitVec 64) (off : Nat) : Prop :=
  ∀ k σ (M : BitVec 64 → Prop) hold rs (st : MachineState),
    NativeRustcX64.Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k →
    st.pc = Host.addrOf (k + 118) →
    let m := st.data
    let cell := tb + addrOf workerIdDtpoffLabel
    let low := rspOf m - BitVec.ofNat 64 S
    let guarded := (low, S + 2888) :: rs
    ImageLink proveImage tb → LeftReady proveImage rt σ tb cell off M m →
    (∃ T < 2 ^ 64, TopologyAt T m.dmem) →
    RtPre rt S σ m → StackOffLive σ low (S + 8) →
    (∀ b ∈ ProverAsm.Statement.Build.X64.gPowBlocks m.dmem, b ∈ hold) →
    (∀ q, InRegions guarded q → ¬ StartStatic q ∧ (M q → Still tb m.dmem q)) →
    (∀ T p wp sc, sc.tbs 0 = tb → sc.off = off → PoolReady σ T p wp cell sc m.dmem →
      PoolPlacement σ T p wp cell sc m.dmem) →
    BuildDispatchAt rt S σ tb off hold rs m

/-- P.05 first cold POOL setup in build, at the actual initializer call after
a dispatch decides to pool. TOPOLOGY is already detected, so the input count
comes from its existing words. The normal result supplies the freshly
allocated pool (`SetUp`); a stop must be reachable from this same setup call.
Source: `ColdPool.pool_setup` and `Runtime.SetupStop`. -/
def P05BuildColdSetup [Host] (rt : Runtime) (Si : Nat) (tb : BitVec 64) (off : Nat) : Prop :=
  BodiesPlaced RuntimeBodies → PoolInitSpec rt Si tb off → ImageLink proveImage tb →
  ∀ σ line T m,
    2 ≤ T → T < 2 ^ 64 → ColdAt proveImage rt σ tb off line m →
    SetupStack proveImage Si σ tb line m → TopologyAt T m.dmem →
    Eventually (step1 Host.exe) (fun last =>
      (last.pc = retOf m ∧ rspOf last.data = rspOf m + 8#64 ∧
        ∃ σ' p wp, SetUp proveImage rt Si σ σ' tb off line T p wp m last.data) ∨
      (ProverX64V3Clmul.DispKit.SetupStop last ∧
        ProverX64V3Clmul.DispKit.RunTo Host.exe ⟨m, Kraken.label! poolInitLabel⟩ last))
      ⟨m, Kraken.label! poolInitLabel⟩

/-- P.05 fresh placement. `SetUp` is the actual initializer's memory result
from `pool_setup`, with fresh thread records and scratch cells. The old table
buffers are caller-owned live allocations and are not the dispatcher's
preexisting scratch line. The linked TABLES header is in the frozen image,
so the fresh TLS cells cannot consume it. Source: `ColdPool.SetUp` and the
open `PoolPlaced` projection in `drafts/glue/poolplaced/`. -/
def P05FreshPlacement [Host] (rt : Runtime) (S : Nat) (tb : BitVec 64) (off : Nat) : Prop :=
  ∀ (e : Entry) σ σ' line T p wp (m m' : MachineData),
    ImageLink e.image tb → ColdAt e.image rt σ tb off line m →
    SetUp e.image rt S σ σ' tb off line T p wp m m' →
    (∀ b ∈ ProverAsm.Statement.Build.X64.gPowBlocks m'.dmem, b ∈ σ.live) →
    (∀ q, InRange (lineBlock line).1 (lineBlock line).2 q →
      ¬ InRegions (ProverAsm.Statement.Build.X64.gPowBlocks m'.dmem) q) →
    PoolPlacement σ' T p wp (tb + addrOf workerIdDtpoffLabel)
      (setUpScratches σ' off line) m'.dmem

/-- P.05 retain placement across a dispatch that does not move `TABLES`.
`DispatchRt` is the actual return (including the *new* lines), not an assumed
separation post. `live` describes which old bytes the caller protected from
release; `DispatchRt` then excludes them from fresh scratch allocations.
A first fill that allocates `TABLES` must furnish its new buffer ownership in
the joined producer, rather than use this retained-buffer rule. Source:
`drafts/glue/poolplaced/PoolPlaced.lean`, `PoolPlaced.dispatch`. -/
def P05PreservePlacement [Host] (rt : Runtime) (cell : BitVec 64) : Prop :=
  ∀ σ σ' T p wp sc freed lines (m m' : MachineData),
    PoolPlacement σ T p wp cell sc m.dmem →
    DispatchRt rt σ σ' p wp cell T sc freed lines m m' →
    (∀ q, DispatchReads p wp T cell m.dmem q ∨ WorkerMem σ wp T sc.tbs m.dmem q ∨
      InRegions (ProverAsm.Statement.Build.X64.gPowBlocks m.dmem) q →
      (m.dmem.get? q).isSome ∧ ¬ σ.own q ∧ ¬ InRegions freed q) →
    ProverAsm.Statement.Build.X64.gPowBlocks m'.dmem = ProverAsm.Statement.Build.X64.gPowBlocks m.dmem →
    PoolPlacement σ' T p wp cell { sc with lines := lines } m'.dmem

open ProverAsm.Contract.Layout ProverAsm.Statement.Build.X64 in
/-- P.05 joined table-fill subcalls. Strengthen the existing table-fill post
with placement on the very same new runtime and scratch lines as the job's
return. This covers a first-use fill allocating `TABLES`, as well as an
unchanged table with newly allocated scratch. The vtable/receiver at directive
2112 supplies `TableFillPre`; its six calls instantiate their own windows and
receiver values. Source: `BuildCallees.TableFillSpec` and `tables.rs`. -/
def P05TableFillReturn [Host] (rt : Runtime) (S Sw Sf Sd : Nat) (cell tb : BitVec 64) (off : Nat) : Prop :=
  BodiesPlaced (RuntimeBodies ++ FillBodies) → RuntimeContracts rt S Sw tb cell off →
  S ≤ Sd → Sd ≤ Sw → S + 72464 ≤ Sf → 72464 + Sd + drainFrame ≤ Sf →
  MemSpecs rt.budget →
  ∀ v kind, (v, kind) ∈ tableKinds → ProverAsm.Layout.TableFill.FillClaimIn rt Sd kind →
  ∀ σ T p wp (sc : Scratches) a, sc.tbs 0 = tb → sc.off = off →
    SpecOrStop (Kraken.label! v.fill)
      (fun m => TableFillPre rt Sf σ T p wp cell tb sc kind a m ∧ PoolPlacement σ T p wp cell sc m.dmem)
      (fun m m' =>
        let ctx := reg m .rsi
        let cols := kind.fill (a.ctx kind) a.out
        ∃ σ' lines, DispatchPostAt rt Sf σ σ' p wp cell T sc
          (fun q => InRegions a.regions q ∨ InRange (ctx + 96#64) 8 q ∨
            InRange (addrOf gPowTablesLabel) 56 q ∨ InRegions (gPowBlocks m'.dmem) q)
          m.dmem lines m m' ∧
          PoolPlacement σ' T p wp cell { sc with lines := lines } m'.dmem ∧
          WordAt m'.dmem (tb + addrOf inTaskDtpoffLabel) 1 0 ∧ GPowTablesAt σ' m'.dmem ∧
          ProverAsm.Statement.Commit.UsizeAt m'.dmem (ctx + 96#64) kind.nCommittedColumns ∧
          ∀ i (h : i < a.windows.length), a.windows[i].2 = a.height →
            ProverAsm.Statement.Commit.KsAt m'.dmem a.windows[i].1 (cols.getD i #[]).toList)

/-- P.05 cold-pool progress, reusing the source-reviewed segment caller type.
This checks placement of the actual `SegmentsRun` body, its frame/TLS layout,
and `Eventually` from 2006 to the lock at 2028 or the setup stop. It does not
assert that reaching the lock completes any worker. Source: `SegRun.Top.ColdWalk`.
The existing `ColdStop` is not a deployment stop-provenance receipt. -/
def P05ColdProgress [Host] (rt : Runtime) (S : Nat) (tb : BitVec 64) (off : Nat) : Prop :=
  ∀ c : ProverX64V3Clmul.Execute.SegRun.Top.Ctx, c.rt = rt →
    (type_of% (@ProverX64V3Clmul.Execute.SegRun.Top.cold_setup ‹Host› (c := c) (tb := tb) (off := off) (Si := S))) ∧
    (type_of% (@ProverX64V3Clmul.Execute.SegRun.Top.seg_cold ‹Host› (c := c) (tb := tb) (off := off) (Si := S)))

open ProverX64V3Clmul.Pool.FinishCall in
/-- P.05 inline segment worker entry, stated from the live caller frame at
2019. This is the binding half of `Pool.SegRun.Inline.inline_call`. We spell
out this projection so its import does not bring in the conflicting `sJ`
helper from `Inline` alongside `ColdCode`. P.06 proves the worker itself. -/
def P05InlineSegmentEntry [Host] (rt : Runtime) (tb cell : BitVec 64) (off : Nat) : Prop :=
  ∀ (F : SiteG) k n st, F.tbs 0 = tb → F.cell = cell → F.off = off →
    NativeRustcX64.Placed ProverX64V3Clmul.Execute.SegmentsRun.code k →
    F.PassCtx rt → F.T < 2 → WordAt F.d (F.R + 72#64) 8 n →
    st.pc = Host.addrOf (k + 2019) → rspOf st.data = F.R → st.data.df = false →
    Kept F.d st.data.dmem → SameOutside F.d st.data.dmem (InRange F.it 1) →
    Eventually (step1 Host.exe) (fun callee =>
      CallEdge k 2023 ProverX64V3Clmul.Pool.SegRun.segTrampoline st callee ∧
      reg callee.data .rdi = F.R + 448#64 ∧ reg callee.data .rsi = 0 ∧
      reg callee.data .rdx = BitVec.ofNat 64 n ∧ reg callee.data .rbx = reg st.data .rbx ∧
      Kept F.d callee.data.dmem ∧
      SameOutside F.d callee.data.dmem (fun q => InRange F.it 1 q ∨ InRange (F.R - 8#64) 8 q)) st

open ProverX64V3Clmul.Pool.FinishCall in
/-- P.05 inline return tail. After the actual segment worker returned to 2023,
the caller reaches 2131 and clears its task byte without changing the worker's
outputs. `F` here is the *rebased* caller frame after P.06's worker return.
Source: `Pool.SegRun.Inline.seg_inline`'s `sJ` branch and `Dispatch.seg_clear`. -/
def P05InlineSegmentExit [Host] (rt : Runtime) (tb cell : BitVec 64) (off : Nat) : Prop :=
  ∀ (F : SiteG) k st, F.tbs 0 = tb → F.cell = cell → F.off = off →
    NativeRustcX64.Placed ProverX64V3Clmul.Execute.SegmentsRun.code k →
    F.PassCtx rt → F.T < 2 → st.pc = Host.addrOf (k + 2023) →
    rspOf st.data = F.R → st.data.df = false → st.data.dmem = F.d →
    WordAt st.data.dmem (F.R + 64#64) 8 F.it.toNat →
    WordAt st.data.dmem F.it 1 1 →
    Eventually (step1 Host.exe) (fun last =>
      last.pc = Host.addrOf (k + 2131) ∧ rspOf last.data = F.R ∧ last.data.df = false ∧
      reg last.data .rbx = reg st.data .rbx ∧ WordAt last.data.dmem F.it 1 0 ∧
      Kept st.data.dmem last.data.dmem ∧ SameOutside st.data.dmem last.data.dmem (InRange F.it 1)) st

open ProverX64V3Clmul.Pool.FinishCall in
/-- P.05 retained segment progress and finish's real handoff into append.
`seg_dispatch` reaches 2019 on the inline arm; the separate inline entry target
binds its actual worker call. The source types include placed code and progress
to the caller cut or stop. Job/finish inputs (including source PCs) are owed
by P.06–07. Source: `Pool.SegRun.Dispatch` and `FinishCall.finish_to_append`. -/
def P05SegmentFinishProgress [Host] (rt : Runtime) (tb cell : BitVec 64) (off : Nat) : Prop :=
  (∀ F : SiteG, F.tbs 0 = tb → F.cell = cell → F.off = off →
    type_of% (@ProverX64V3Clmul.Pool.SegRun.seg_dispatch ‹Host› (F := F) (rt := rt))) ∧
  P05InlineSegmentEntry rt tb cell off ∧ P05InlineSegmentExit rt tb cell off ∧
  (∀ F : FinG, F.tbs 0 = tb → F.cell = cell → F.off = off →
    type_of% (@ProverX64V3Clmul.Pool.FinishCall.finish_to_append ‹Host› (rt := rt) (F := F)))

open ProverX64V3Clmul.Trace.Append in
/-- P.05 append joined return, with the four pinned placements of the actual
six-table caller and rows' closures. `Body.append_whole` supplies `Eventually`
to `AppendRet` (including released guards, scratch and all six tables), or
a stop. The runtime's leaf budget `S` and worker budget `Sd` are independent of
the larger append budget `Sappend`. Keep `AppendCallSite` and the internal
callee/claim obligations from the checked type. Its broad `AtStop` still needs
deployment-side provenance. -/
def P05AppendReturn [Host] (rt : Runtime) (S Sw : Nat) (tb cell : BitVec 64) (off : Nat) : Prop :=
  BodiesPlaced RuntimeBodies → RuntimeContracts rt S Sw tb cell off →
  ∀ Sappend Sd (C : CallG), C.tbk = tb → C.cell = cell → C.off = off →
    S ≤ Sd → Sd ≤ Sw → Sd + drainFrame ≤ Sappend →
    type_of% (@Body.append_whole ‹Host› (rt := rt) (S := Sappend) (Sw := Sw) (Sd := Sd) (C := C))

/-- P.05 budgets through the build's allocated window. The leaf allocation may
run under reserve's own frame. Pool dispatch uses the worker budget in addition
to its dispatch frame and the caller's push. No table-fill frame is charged
before the window. Source: `Build/S2Run`, `BuildPre`, and `BuildStacks`. -/
structure BuildWindowBudget (Sbuild Sr Sd Si Ss : Nat) : Prop where
  reserve : Sr + 136 ≤ Sbuild
  setup : Si + 8 ≤ Sbuild
  drain : Sd + drainFrame + 8 ≤ Sbuild
  sort : Ss + 8 ≤ Sbuild
  padding : ProverAsm.Statement.Keccak.linearStack + 1408 ≤ Sbuild

/-- P.05 budgets through the joined runtime handoff. Distinguish the linear
subcall's `S2` and the memory-copy leaf's `Sm` from the claim budget. The
`KECCAK` fill's own confined job proof still owes its stack bound; this record
does not infer that bound from the four reviewed fill trampolines.
Source: `BuildStacks`, `build_2009`, `fills_spec`, `REVIEW-2-WAVE0-BUILD.md`. -/
structure BuildFullBudget (rt : Runtime) (Sbuild Sr Sd Si Ss S2 Sm : Nat) : Prop
    extends BuildWindowBudget Sbuild Sr Sd Si Ss where
  workerRuntime : rt.budget ≤ S2
  claim : S2 + 2728 ≤ Sd
  linear : ProverAsm.Statement.Keccak.linearStack ≤ S2 + 1328
  inlineClaim : Sd + 768 ≤ Sbuild
  laterCopy : Sm + 488 ≤ Sbuild
  fillClaim : rt.budget + 4312 ≤ Sd
  fillDrain : 72464 + Sd + drainFrame + 8 ≤ Sbuild
  fillLibc : Sr + 72464 + 8 ≤ Sbuild
  fillSetup : Si + 72464 + 8 ≤ Sbuild

open ProverAsm.Contract.Layout in
/-- P.05 build progress to the runtime-only handoff. The actual build input
and placed code are required. Callee properties remain conditional on the real
bodies and sizes, including the padding block before the committed writer and
the per-table fills. Unlike `BuildSpec`, this concludes no witness, layout
or column values. The initial cold transition is owed before `BuildPre`
can be used on that arm; a ready-only `BuildPre` does not discharge it.
Source: `BuildCallees.BuildSpec`, `Build/Cuts`, `BuildReady`. -/
def P05BuildProgress [Host] (rt : Runtime) (S Sw Sbuild : Nat) (tb cell : BitVec 64) (off : Nat) : Prop :=
  BodiesPlaced (RuntimeBodies ++ BuildBodies ++ FillBodies) → RuntimeContracts rt S Sw tb cell off →
  ∀ k Sj Sl Sb Sp Sf SdFill Ss Si S2 Sm,
    NativeRustcX64.Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k →
    BuildFullBudget rt Sbuild S Sj Si Ss S2 Sm → S ≤ Sj → Sj ≤ Sw →
    S ≤ Si → PoolInitSpec rt Si tb off → P05BuildColdSetup rt Si tb off →
    MemcpySpec Sm → P05HoleWait rt S Sw cell off → P05ClaimLib rt tb cell off →
    Sb + 8 ≤ Sbuild → Sl + 8 ≤ Sbuild → Sp + 8 ≤ Sbuild → Sf + 8 ≤ Sbuild → Ss + 8 ≤ Sbuild →
    S ≤ SdFill → SdFill ≤ Sw → rt.budget + 4312 ≤ SdFill →
    S + 72464 ≤ Sf → Si + 72464 ≤ Sf → 72464 + SdFill + drainFrame ≤ Sf →
    RustAllocSpec rt S →
    ProverAsm.Statement.RawVec.ReserveSpecFor ProverAsm.Statement.RawVec.coreReserveSym 24 8 true rt S →
    MemSpecs rt.budget → (∀ kind, ProverAsm.Layout.TableFill.FillClaimIn rt SdFill kind) →
    GPowersJobSpec rt Sj off cell → PadTailJobSpec rt Sj off cell → MemoryImageJobSpec rt Sj off cell →
    BytecodeCountersJobSpec rt Sj off cell → ProverAsm.Witness.X64.Lanes.LanesSpec rt Sl →
    ProverAsm.Statement.Keccak.LinearSpec → BlockLanesIntoSpec rt Sb → NCommittedSpec → PaddingSpec rt Sp →
    P05TableFillReturn rt S Sw Sf SdFill cell tb off → IpnsortSpec rt Ss →
    ∀ σ T p wp (sc : Scratches) a, sc.tbs 0 = tb → sc.off = off →
      FragmentOrStop (Host.addrOf (k + 118)) (Host.addrOf (k + 2656))
        (fun m => BuildPre rt Sbuild σ T p wp cell tb sc proveBuildLoc a m ∧
          PoolPlacement σ T p wp cell sc m.dmem)
        (fun m m' => ∃ σ' lines, DispatchRt rt σ σ' p wp cell T sc a.taken lines m m' ∧
          PoolPlacement σ' T p wp cell { sc with lines := lines } m'.dmem ∧
          WordAt m'.dmem (tb + addrOf inTaskDtpoffLabel) 1 0)

/-- P.05 dispatch through actual cold, retained and inline segment callers.
Their source types check frame separation and `WordAt` at R+64/R+72; the
published job's `JobPre` gives the count bound used for `CounterRoom`. The
machine wait uses the runtime's `j < entryClosed`, not a stronger entrant
bound. Path cuts cover the caller, not purported control inside external
callees. Reuses `seg_cold`, `seg_dispatch` and `finish_to_append`. -/
def P05Dispatch [Host] (rt : Runtime) (S : Nat) (tb cell : BitVec 64) (off : Nat) : Prop :=
  BodiesPlaced RuntimeBodies →
  P05ColdProgress rt S tb off ∧ P05SegmentFinishProgress rt tb cell off

/-- P.05 joined returns from the actual append, table and build callers.
Each starts with its concrete callsite/frame predicate. The boundary is an
`Eventually` normal return or stop, not a trace that may pass a stop and later
return. The normal returns use the scratch witnesses and live regions returned
on that path. Stop provenance for inherited `AtStop` remains open. -/
def P05JoinedReturn [Host] (rt : Runtime) (S Sw : Nat) (tb cell : BitVec 64) (off : Nat) : Prop :=
  P05AppendReturn rt S Sw tb cell off ∧
  (∀ Sf Sd, P05TableFillReturn rt S Sw Sf Sd cell tb off) ∧
  (∀ Sbuild, S + 8 ≤ Sbuild → P05BuildProgress rt S Sw Sbuild tb cell off)

/-- P.05 early runtime supplier on one P.03-loaded host. The approved external
runtime contracts supply setup, wait, futex, TLS and memory-call behavior;
internal allocation wrappers, reserve and job proofs remain named caller
obligations. `S` budgets the runtime's calls, `Sw` budgets worker claims:
neither is the entire caller's stack. -/
def P05 [Host] (rt : Runtime) (S Sw : Nat) (tb cell : BitVec 64) (off : Nat) : Prop :=
  S ≤ Sw → cell = tb + addrOf workerIdDtpoffLabel → ScratchDtpoff off →
  RuntimeContracts rt S Sw tb cell off →
  P05Setup rt S tb off ∧ P05Wait rt S Sw cell off ∧ P05HoleWait rt S Sw cell off ∧
  P05ClaimLib rt tb cell off ∧ P05Dispatch rt S tb cell off ∧
  (∀ Sbuild, P05BuildEntry rt Sbuild tb off) ∧
  (∀ Si, S ≤ Si → P05BuildColdSetup rt Si tb off) ∧
  P05FreshPlacement rt S tb off ∧ P05PreservePlacement rt cell ∧
  P05JoinedReturn rt S Sw tb cell off

/-!
Witness obligations (not supplied by a successful elaboration):
* One-thread shim entry and a nonempty inline site; additionally a zero-work
  inline cut, with no invented trampoline call.
* First pooled entry with at least two tasks and a nonempty claim by a worker
  other than 0, observing initializer, publication, completed writes, wait and
  release. Then a second call on that same pool, with no initializer and with
  the first return's TLS/ownership premises.
* Changing the published call slot to the same-typed `call_once`, or returning
  while the old `exited` value differs from the closed entry count, must fail.
-/

end Wave0.Runtime
