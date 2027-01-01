module

public import Bridge.ProverAsm.Statement.Commit.X64
public import Bridge.ProverAsm.Statement.Whir.X64
public import ProverAsm.Model.Whir.Recursive.Fold
public import ProverX64V3Clmul.Runtime.AllocAbort
public import ProverAsm.Runtime.X64.AllocStop
public import Bridge.ProverX64V3Clmul.Code.Whir.WhirRoundMsgLsb
public import Bridge.ProverX64V3Clmul.Code.Whir.WhirFoldAndMsgLsb

/-!
# A sumcheck round of WHIR's recursive prover: the contracts of its two functions (x86-64)

- `round_msg_lsb(f, b)` (`RoundPre`, `RoundPost`): the message of `f` against `b`;
- `fold_and_msg_lsb(f, b, r)` (`FoldPre`, `FoldPost`): `f` and `b` folded at `r`, in two new vectors, and the message of the folded tables.

Each returns, or the process ends at a failed allocation (`SpecOrAbort`): no panic of the code is an end. Each dispatches at most once, with one slot a worker. That `b` is as long as `f` is an input
fact: the code only asserts it in debug builds. The values are the model's (`roundMsgLsb`, `foldAndMsgLsb`).
-/

namespace ProverX64V3Clmul.Whir.Rounds

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir
open ProverAsm.Statement (TablesAt tableRegions RodataSafe vtableRegions dispatchVtables tlsIndexRegions TlsIndexAt)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash LeanVM.Prover
open ProverX64V3Clmul.Runtime (SpecOrAbort)
open ProverAsm.Model.Whir.Recursive (roundMsgLsb foldAndMsgLsb)

@[expose] public section

/-! ## What both take -/

/-- The word `1`, by which `adjacent_dots` selects lanes. -/
def dotsTables : List (Label × List UInt8) := [(".LCPI721_0", wordBytes 1)]

/-- `round_msg_lsb`'s constants: the reduction's table, and `adjacent_dots`'. -/
def roundTables : List (Label × List UInt8) := (".LCPI670_0", reduceShuffleBytes) :: dotsTables

/-- `fold_and_msg_lsb`'s: its own, those of its inner closure, and `adjacent_dots`'. -/
def foldTables : List (Label × List UInt8) :=
  (".LCPI672_0", reduceShuffleBytes) :: (".LCPI720_0", layersShuffleBytes) :: (".LCPI720_1", reduceShuffleBytes) :: dotsTables

/-- The vtable of `round_msg_lsb`'s job, whose `call` slot holds the claim's code. -/
def roundVtables : List (Label × Label) :=
  [(ProverAsm.Statement.Whir.X64.roundMsgVtableLabel,
    "_RNCINvCsbEINLP2WzYj_8parallel16drain_into_slotsTNtNtNtNtCs7VU6Pm764Vb_21primitives_x86v3clmul5field6f192x83sum4Acc8BK_ENCINvB4_10map_reduceBJ_NCNvNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul4whir13round_msg_lsbs0_0NCB2i_0NCB2i_s_0E0Es_0B2m_")]

/-- The vtable of `fold_and_msg_lsb`'s. -/
def foldVtables : List (Label × Label) :=
  [(ProverAsm.Statement.Whir.X64.foldMsgVtableLabel,
    "_RNCINvCsbEINLP2WzYj_8parallel16drain_into_slotsTuTNtNtNtNtCs7VU6Pm764Vb_21primitives_x86v3clmul5field6f192x83sum4Acc8BM_EENCINvB4_21map_reduce_with_stateuBL_NCINvNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul4whir21accumulate_msg_chunksNCNvB2A_16fold_and_msg_lsb0E0NCB2x_s_0NCINvB4_21map_reduce_chunks_mutINtNtNtCskADBYZwJmSU_4core3mem12maybe_uninit11MaybeUninitNtNtBS_8gf2_64x34F192EKj2_uBL_B2v_B41_NCB2x_s0_0NCB2x_s1_0E0B6m_E0Es_0B2C_")]

/-- The read-only data of a dispatch: the `tls_index`es of `IN_TASK` and `WORKER_ID`, and the vtables `vs`. -/
def roundRo [Kraken.Labels] (vs : List (Label × Label)) : List (BitVec 64 × Nat) :=
  tlsIndexRegions [addrOf inTaskTlsIndexLabel, addrOf workerIdTlsIndexLabel] ++ vtableRegions (dispatchVtables vs)

/-- **What a call of either finds**, with `S` bytes of stack, `ts` its tables, `vs` its vtable, and `rs` the caller's regions, of which the first is the result:

- the calling rule, the runtime at `σ`, the pool of `T` threads set up with the workers' scratches `sc`, so few that the code's sizes of the slots do not overflow;
- the constants: the tables with their bytes, the vtable and the two `tls_index`es;
- what is apart: the regions from each other, the stack, the runtime and its GOT slots, the scratches, the pool and what its threads read; the dispatcher's `IN_TASK` and the read-only data of the
  dispatch from all that the call may write. -/
structure Env [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches) (ts : List (Label × List UInt8)) (vs : List (Label × Label))
    (rs : List (BitVec 64 × Nat)) (m : MachineData) : Prop where
  rt : RtPre rt S σ m
  rule : CallRule m
  few : FewThreads T
  ready : PoolReady σ T pool wp cell sc m.dmem
  tables : TablesAt m S ts
  vtables : VtablesAt m.dmem vs
  rodata : RodataSafe σ pool wp T m.dmem (tableRegions ts ++ [(ProverAsm.Statement.TranscriptTier.panicCountAddr, 8)])
  apart : RegionsRo σ m S rs (tableRegions ts)
  scratches : ScratchPre T sc (rs ++ tableRegions ts)
  panic : PanicFree S (rs ++ tableRegions ts ++ sc.regions T) m
  shared : SharedApart σ S pool wp T cell sc (rs ++ tableRegions ts) m (tableRegions ts)
  dispatch : InlineDispatchPre S σ T pool wp sc vs m
  bytes : ∀ q, q = sc.tbs 0 + addrOf inTaskDtpoffLabel ∨ InRegions (roundRo vs) q → (m.dmem.get? q).isSome ∧ ¬ σ.own q ∧ GotApart q 1 ∧ ¬ scratchRet m S q ∧
    ¬ InRegions (sc.regions T) q ∧ ¬ InRegions (rs.take 1) q ∧
    ¬ (DispatchReads pool wp T (sc.tbs 0 + addrOf workerIdDtpoffLabel) m.dmem q ∨ WorkerMem σ wp T sc.tbs m.dmem q)
  inTask : ¬ InRegions (rs ++ tableRegions ts ++ roundRo vs) (sc.tbs 0 + addrOf inTaskDtpoffLabel)
  inTaskRo : 2 ≤ T → ¬ ThreadRo (sc.tbs 0 + addrOf inTaskDtpoffLabel)
  index : TlsIndexAt m.dmem (addrOf inTaskTlsIndexLabel) ∧ TlsIndexAt m.dmem (addrOf workerIdTlsIndexLabel)

/-- **What either leaves besides its values**: the runtime, the pool and the scratches after one call that dispatches, no block of the caller gone, and the hole left alone; memory changed in the `n` bytes of the result
and in what such a call may write. -/
structure After [Kraken.Labels] (rt : Runtime) (S : Nat) (σ σ' : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches) (lines' : Nat → BitVec 64 × Nat) (n : Nat)
    (m m' : MachineData) : Prop where
  rt : DispatchRt rt σ σ' pool wp cell T sc [] lines' m m'
  saved : SavedOff (RtMem σ T sc.lines m.dmem) m m'
  df : m'.df = false
  hole : HoleKept m m'
  same : SameOutside m.dmem m'.dmem fun p ↦ DispatchMem S σ pool wp T sc m p ∨ InRange (reg m .rdi) n p

/-! ## `round_msg_lsb` -/

/-- **The entry of `round_msg_lsb`**: the result's 48 bytes at RDI, `f` at RSI and RDX, `b` at RCX and R8; their length is even and not zero. -/
structure RoundPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches) (f b : List E) (m : MachineData) : Prop where
  env : Env rt S σ T pool wp cell sc roundTables roundVtables [(reg m .rdi, 48), (reg m .rsi, 24 * f.length), (reg m .rcx, 24 * f.length)] m
  lens : (reg m .rdx).toNat = f.length ∧ (reg m .r8).toNat = f.length ∧ b.length = f.length
  size : 0 < f.length ∧ f.length % 2 = 0
  f : EsAt m.dmem (reg m .rsi) f
  b : EsAt m.dmem (reg m .rcx) b
  result : Mapped m.dmem (reg m .rdi) 48

/-- **Its return**: the message at RDI, `u_0` and then `u_2`. -/
def RoundPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches) (f b : List E) (m m' : MachineData) : Prop :=
  ∃ σ' lines', After rt S σ σ' T pool wp cell sc lines' 48 m m' ∧ EsAt m'.dmem (reg m .rdi) [(roundMsgLsb f.toArray b.toArray).u0, (roundMsgLsb f.toArray b.toArray).u2]

/-- **`round_msg_lsb`**, on a pool of `T` threads, the dispatcher's thread-local storage at `tb`, its `WORKER_ID` at `cell`. -/
def RoundSpec [Host] (rt : Runtime) (S : Nat) (cell tb : BitVec 64) : Prop :=
  ∀ σ T pool wp (sc : Scratches) f b, sc.tbs 0 = tb → SpecOrAbort (Kraken.label! WhirRoundMsgLsb.entryLabel) (RoundPre rt S σ T pool wp cell sc f b) (RoundPost rt S σ T pool wp cell sc f b)

/-! ## `fold_and_msg_lsb` -/

/-- **The entry of `fold_and_msg_lsb`**: the result's 96 bytes at RDI, `f` at RSI and RDX, `b` at RCX and R8, and `r` at R9; the length of `f` and `b` is a power of two, `2` or more. -/
structure FoldPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches) (f b : List E) (r : E) (m : MachineData) : Prop where
  env : Env rt S σ T pool wp cell sc foldTables foldVtables
    [(reg m .rdi, 96), (reg m .rsi, 24 * f.length), (reg m .rcx, 24 * f.length), (reg m .r9, 24)] m
  lens : (reg m .rdx).toNat = f.length ∧ (reg m .r8).toNat = f.length ∧ b.length = f.length
  size : ∃ k, f.length = 2 ^ (k + 1)
  f : EsAt m.dmem (reg m .rsi) f
  b : EsAt m.dmem (reg m .rcx) b
  r : EsAt m.dmem (reg m .r9) [r]
  result : Mapped m.dmem (reg m .rdi) 96

/-- A new `Vec<F192>` at `a` that holds `xs`: its buffer at `ptr`, of the capacity `xs.length`, is a live block handed out in the call, and no worker's scratch line after it. -/
def NewVec (S : Nat) (σ σ' : RtState) (T : Nat) (sc : Scratches) (lines' : Nat → BitVec 64 × Nat) (a ptr : BitVec 64) (xs : List E) (m m' : MachineData) : Prop :=
  VecEAt m'.dmem a ptr xs ∧ UsizeAt m'.dmem a xs.length ∧ FreshD S σ σ' T sc.lines m m' ptr (24 * xs.length) ∧ (ptr, 24 * xs.length) ∉ ({ sc with lines := lines' } : Scratches).blocks T

/-- **Its return**: at RDI the folded `f`, at RDI `+ 24` the folded `b`, each a new vector, in two different blocks, and at RDI `+ 48` their message, `u_0` and then `u_2`. -/
def FoldPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches) (f b : List E) (r : E) (m m' : MachineData) : Prop :=
  let v := foldAndMsgLsb f.toArray b.toArray r
  ∃ σ' lines' pf pb, After rt S σ σ' T pool wp cell sc lines' 96 m m' ∧ NewVec S σ σ' T sc lines' (reg m .rdi) pf v.1.toList m m' ∧
    NewVec S σ σ' T sc lines' (off (reg m .rdi) 24) pb v.2.1.toList m m' ∧ (pf, 24 * v.1.size) ≠ (pb, 24 * v.2.1.size) ∧ EsAt m'.dmem (off (reg m .rdi) 48) [v.2.2.u0, v.2.2.u2]

/-- **`fold_and_msg_lsb`**, on a pool of `T` threads, the dispatcher's thread-local storage at `tb`, its `WORKER_ID` at `cell`. -/
def FoldSpec [Host] (rt : Runtime) (S : Nat) (cell tb : BitVec 64) : Prop :=
  ∀ σ T pool wp (sc : Scratches) f b r, sc.tbs 0 = tb →
    SpecOrAbort (Kraken.label! WhirFoldAndMsgLsb.entryLabel) (FoldPre rt S σ T pool wp cell sc f b r) (FoldPost rt S σ T pool wp cell sc f b r)

end

end ProverX64V3Clmul.Whir.Rounds
