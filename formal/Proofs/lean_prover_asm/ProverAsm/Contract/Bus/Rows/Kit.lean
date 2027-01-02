module

public import ProverAsm.Model.Bus.Stages
public import ProverAsm.Contract.Prove.Cut
public import ProverAsm.Contract.Prove.LayoutPlaced
public import ProverX64V3Clmul.Runtime.DispKit.LibDf
public import ProverAsm.Contract.Bus.BalanceEntry
public import ProverX64V3Clmul.DropGlue.Contract
public import Bridge.ProverX64V3Clmul.Code.Bus.LeafProveBalance
public import Bridge.ProverX64V3Clmul.Code.Bus.LeafBlockFill
public import Bridge.ProverX64V3Clmul.Code.Bus.GkrProveProductsWith
public import Bridge.ProverX64V3Clmul.Code.Bus.TableSumcheckProve
import ProverAsm.Heavy

/-!
# What the rows of C8 share: the ends, the held blocks, the transcript

**The form of a row.** It starts at the ENTRY of a function (`prove_execution`, `leaf::prove_balance`, `gkr::prove_products_with`, `table_sumcheck::prove`) with its precondition, and says what the
machine holds at a cut. A start inside a function would have to name each register and each word of the frame that the code reads later. The full state at a cut is a lemma of the
proof side, which the next row's proof uses.

**What a row promises at its cut** is what the next stage and the end theorem need: the transcript and the proof's bytes, the specification's own state there (`Model/Bus/Stages.lean`), the heap blocks that the
frame holds, the pool and the runtime, and the words by which the function returns.

**First arrival.** A cut inside a loop is passed many times. A row says that the run comes there with the named step's data. That it comes there for the first time with this data is
the end theorem's.

**The ends are refused allocations**, computed from the code. No panic is an end.
-/

namespace ProverAsm.Contract.Bus.Rows

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Prove.Cut
open LeanVM.Parameters LeanVM.Protocol.Compile

@[expose] public section

/-! ## The premises -/

/-- **The code that the bus runs and the contracts of the library**, with `S0` bytes of stack for the library and `Sw` for a worker, whose largest job (the leaves) needs 68848 bytes, the 128 below RSP that `products_into`'s kernel uses among them: each ingested function is placed; the library's contracts, and the direction
flag at the three calls whose contracts do not state it. The premises of `prove_execution_ends` have the same library (`ProveLibraryDf`). -/
structure BusCalls [Host] (rt : Runtime) (S0 Sw : Nat) (tb cell : BitVec 64) (off : Nat) : Prop where
  list : ProverAsm.Contract.Prove.PlacedCode.ListPlaced
  more : ProverAsm.Contract.Prove.PlacedCode.MorePlaced
  contracts : RuntimeContracts rt S0 Sw tb cell off
  df : ProverX64V3Clmul.DispKit.LibDf rt S0 tb off
  worker : S0 + 68848 ≤ Sw

/-! ## The ends -/

/-- **The bus's three functions and the leaves' fill call each allocation by its name**, so `allocsOf` has all of them. -/
theorem bus_namesAllocs : ∀ F ∈ [ProverX64V3Clmul.Bus.LeafProveBalance.code, ProverX64V3Clmul.Bus.LeafBlockFill.code, ProverX64V3Clmul.Bus.GkrProveProductsWith.code,
    ProverX64V3Clmul.Bus.TableSumcheckProve.code], NamesAllocs F := by decide +kernel

/-- **The leaves' jobs allocate too**: `LeafBlock::fill`, which a claim of `build_leaves`' dispatch runs on any worker, calls `posix_memalign`. -/
def leafJobAllocs [Host] (calls : List LibSite) : Prop := ∃ kf, Placed ProverX64V3Clmul.Bus.LeafBlockFill.code kf ∧ calls = allocsOf ProverX64V3Clmul.Bus.LeafBlockFill.code kf 0 916

/-! ## Blocks and values that the frame holds -/

/-- **What a cut inside a function keeps of the call entered at `m0`**, at a state `m` with the runtime at `σ'`, the scratches' `lines` and the heap blocks `own`. `freed`: the blocks that the call may take;
`W`: what it may write besides what code that dispatches may write; `sp`: RSP there; `slots`: where the frame has the registers to restore. -/
structure BodyKept [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (freed W : List (BitVec 64 × Nat)) (sp : BitVec 64)
    (slots : List (Reg64 × BitVec 64)) (m0 : MachineData) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (own : List (BitVec 64 × Nat)) (m : MachineData) : Prop where
  rsp : rspOf m = sp
  df : m.df = false
  saved : Saved slots m0 m.dmem
  ret : retOf {m with regs := m0.regs} = retOf m0
  run : DispatchRt rt σ σ' pool wp cell T sc freed lines m0 m
  inTask : WordAt m.dmem (tb + addrOf inTaskDtpoffLabel) 1 0
  hole : HoleKept m0 m
  mem : SameOutside m0.dmem m.dmem fun p ↦ DispatchMem S σ pool wp T sc m0 p ∨ InRange (tb + addrOf inTaskDtpoffLabel) 1 p ∨ InRegions W p
  own : OwnOk S m0 σ' own

/-- **The function returned to its caller**: the registers it keeps; the runtime and the pool, which lost no block but those of `freed`; what may have changed; the result's blocks `own`. What was data memory still is, but for
the runtime's and the freed blocks (`kept`). No block of the result is one that the caller keeps (`old`), and none is a worker's scratch line. A block that the function does not free is not excluded. -/
structure Back [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (freed W : List (BitVec 64 × Nat)) (m0 : MachineData) (σ' : RtState)
    (own : List (BitVec 64 × Nat)) (st : MachineState) : Prop where
  pc : st.pc = retOf m0
  rsp : rspOf st.data = rspOf m0 + 8#64
  df : st.data.df = false
  saved : ∀ r, calleeSaved r = true → reg st.data r = reg m0 r
  run : ∃ lines, DispatchRt rt σ σ' pool wp cell T sc freed lines m0 st.data ∧ ∀ b ∈ own, b ∉ ({ sc with lines := lines } : Scratches).blocks T
  inTask : WordAt st.data.dmem (tb + addrOf inTaskDtpoffLabel) 1 0
  hole : HoleKept m0 st.data
  mem : SameOutside m0.dmem st.data.dmem fun p ↦ DispatchMem S σ pool wp T sc m0 p ∨ InRange (tb + addrOf inTaskDtpoffLabel) 1 p ∨ InRegions W p
  kept : KeptOff (fun q ↦ RtMem σ T sc.lines m0.dmem q ∨ InRegions freed q) m0.dmem st.data.dmem
  old : ∀ b ∈ own, b ∈ σ.live → b ∈ freed ∨ b ∈ sc.blocks T
  own : OwnOk S m0 σ' own

/-! ### The blocks that a result's drop frees

The caller frees a `Vec`'s buffer if its capacity is not `0`, whatever its length, and it has to free each block once. So a result says more than that its bytes are held: the addresses that its drop frees, read from memory, are
those of blocks that are each named once (`Named`). -/

/-- **The addresses `addrs` name held blocks**, each once. -/
def Named (own : List (BitVec 64 × Nat)) (addrs : List (BitVec 64)) : Prop := ∃ bl : List (BitVec 64 × Nat), bl.map (·.1) = addrs ∧ bl.Nodup ∧ ∀ b ∈ bl, b ∈ own

open ProverX64V3Clmul.DropGlue (vecFree arrayFree ptrOf) in
/-- What the drop of a `Vec` at `a` frees, whose elements of `size` bytes have a `Vec` at each offset of `os`: the elements', then its own buffer. -/
def vecsFree (size : Nat) (os : List Nat) (d : DataMem) (a : BitVec 64) : List (BitVec 64) :=
  arrayFree size (ptrOf d a 1) (ProverAsm.Model.End.fieldOf d a 2) (fun p ↦ os.flatMap fun o ↦ vecFree d (off p o)) ++ vecFree d a

/-- What the drops of a `BusProof` at `a` free: the claims, the point, the three sides' forms. -/
def busFree (d : DataMem) (a : BitVec 64) : List (BitVec 64) :=
  vecsFree 56 [0] d a ++ ProverX64V3Clmul.DropGlue.vecFree d (off a 24) ++ (List.range 3).flatMap fun l ↦ vecsFree 72 [0, 24] d (off a (48 + 24 * l))

/-- What the drop of the table sumcheck's result at `a` frees: for each table its point and its values, then the array. -/
def claimsFree (d : DataMem) (a : BitVec 64) : List (BitVec 64) := vecsFree claimsBytes [0, 24] d a

/-- The proof's block of the `ProverState` at `ps`. -/
def proofFree (d : DataMem) (ps : BitVec 64) : List (BitVec 64) := ProverX64V3Clmul.DropGlue.vecFree d (off ps TranscriptTier.proofOff)

/-- The registers that `prove_products_with` and `table_sumcheck::prove` push, below the return address at `RSP`, and RBP their frame pointer. -/
def rbpSlots (m0 : MachineData) : List (Reg64 × BitVec 64) :=
  [(.rbx, rspOf m0 - 48#64), (.r12, rspOf m0 - 40#64), (.r13, rspOf m0 - 32#64), (.r14, rspOf m0 - 24#64), (.r15, rspOf m0 - 16#64), (.rbp, rspOf m0 - 8#64)]

/-- Word `o` of the local area of `n` bytes that such a function makes at a multiple of 64 (`andq $-64, %rsp; subq $n, %rsp`). -/
def areaAt (m0 : MachineData) (n o : Nat) : BitVec 64 := ((rspOf m0 - 48#64) &&& BitVec.ofInt 64 (-64)) - BitVec.ofNat 64 n + BitVec.ofNat 64 o

/-- **The transcript `t` in the `ProverState` at `ps`, with the sponge `sp` and `bytes` more in the proof**: no grind's challenge waits; the openings as they were; the proof's block held. -/
def TranscriptNow (own : List (BitVec 64 × Nat)) (σ' : RtState) (d : DataMem) (ps : BitVec 64) (t : PsArgs) (sp : Sponge) (bytes : List UInt8) : Prop :=
  sp.ground = none ∧ ∃ pv, TranscriptTier.ProverStateAt σ' d ps sp (t.proof ++ bytes) t.openings { t.heap with proof := pv } ∧ ∀ b ∈ pv.block 1, b ∈ own

end

end ProverAsm.Contract.Bus.Rows
