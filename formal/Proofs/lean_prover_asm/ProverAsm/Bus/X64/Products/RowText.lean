module

public import ProverAsm.Bus.X64.Balance.Stages
public import ProverAsm.Contract.Prove.Cut
public import ProverAsm.Contract.Prove.LayoutPlaced
public import ProverX64V3Clmul.Runtime.DispKit.LibDf
public import ProverAsm.Model.Gkr.Products.Rounds
public import ProverAsm.Contract.Bus.BalanceEntry
public import ProverAsm.Contract.Bus.Callees
public import Bridge.ProverX64V3Clmul.Code.Bus.GkrProveProductsWith
import ProverAsm.Heavy

/-!
# The rows on `gkr::prove_products_with`, and what they share

A row starts at the entry of the function with its precondition (`ProductsCall`) and says what the machine holds at a cut: the head of the loop over a layer's rounds (`RoundLoopHead`), the return
(`ProductsReturn`). Its one other end is a refused allocation (`StageStop` at `stageOf`): of the function, or of a function that it calls. The full state at a cut is in `Products/Frame.lean`.
-/

namespace ProverAsm.Bus.X64.Products.RowText

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Callees ProverAsm.Model.Bus.Stages ProverAsm.Bus.X64.Stages
open LeanVM.Semantics LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Prover

@[expose] public section

/-! ## The premises -/

/-- **The placed code and the contracts of the library**, with `S0` bytes of stack for the library and `Sw` for a worker: each ingested function is placed; the library's contracts, and the direction
flag at the three calls whose contracts do not state it. -/
structure BusCalls [Host] (rt : Runtime) (S0 Sw : Nat) (tb cell : BitVec 64) (off : Nat) : Prop where
  list : ProverAsm.Contract.Prove.PlacedCode.ListPlaced
  more : ProverAsm.Contract.Prove.PlacedCode.MorePlaced
  contracts : RuntimeContracts rt S0 Sw tb cell off
  df : ProverX64V3Clmul.DispKit.LibDf rt S0 tb off
  worker : S0 + 68736 ≤ Sw

/-- The stack that `prove_balance` and all below it need, `S0` for the library. -/
def busStack (S0 : Nat) : Nat := S0 + 73728

/-! ## What a cut keeps of the call -/

/-- **What a cut inside a function keeps of the call entered at `m0`**, at a state `m` with the runtime at `σ'`, the scratches' `lines` and the heap blocks `own`. `freed`: the blocks that the call may take;
`W`: what it may write besides what code that dispatches may write; `sp`: RSP there; `slots`: where the frame has the registers to restore. What was data memory still is, but for the runtime's and the freed
blocks (`kept`: `free` may unmap its pages). A held block is not one that the caller keeps (`old`), and no worker's scratch line (`offLines`). -/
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
  kept : KeptOff (fun q ↦ RtMem σ T sc.lines m0.dmem q ∨ InRegions freed q) m0.dmem m.dmem
  old : ∀ b ∈ own, b ∈ σ.live → b ∈ freed ∨ b ∈ sc.blocks T
  offLines : ∀ b ∈ own, b ∉ ({ sc with lines := lines } : Scratches).blocks T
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

/-- The registers that the function pushes, below the return address at `RSP`, and RBP their frame pointer. -/
def rbpSlots (m0 : MachineData) : List (Reg64 × BitVec 64) :=
  [(.rbx, rspOf m0 - 48#64), (.r12, rspOf m0 - 40#64), (.r13, rspOf m0 - 32#64), (.r14, rspOf m0 - 24#64), (.r15, rspOf m0 - 16#64), (.rbp, rspOf m0 - 8#64)]

/-- Word `o` of the local area of `n` bytes that such a function makes at a multiple of 64 (`andq $-64, %rsp; subq $n, %rsp`). -/
def areaAt (m0 : MachineData) (n o : Nat) : BitVec 64 := ((rspOf m0 - 48#64) &&& BitVec.ofInt 64 (-64)) - BitVec.ofNat 64 n + BitVec.ofNat 64 o

/-- The transcript `t` in the `ProverState` at `ps`, with the sponge `sp` and `bytes` more in the proof, whose block is `pv`'s: no grind's challenge waits; the openings as they were. -/
def TranscriptIn (σ' : RtState) (d : DataMem) (ps : BitVec 64) (t : PsArgs) (sp : Sponge) (bytes : List UInt8) (pv : TranscriptTier.VecHdr) : Prop :=
  sp.ground = none ∧ TranscriptTier.ProverStateAt σ' d ps sp (t.proof ++ bytes) t.openings { t.heap with proof := pv }

/-- **The transcript with the sponge `sp` and `bytes` more in the proof** (`TranscriptIn`), the proof's block held. -/
def TranscriptNow (own : List (BitVec 64 × Nat)) (σ' : RtState) (d : DataMem) (ps : BitVec 64) (t : PsArgs) (sp : Sponge) (bytes : List UInt8) : Prop :=
  sp.ground = none ∧ ∃ pv, TranscriptTier.ProverStateAt σ' d ps sp (t.proof ++ bytes) t.openings { t.heap with proof := pv } ∧ ∀ b ∈ pv.block 1, b ∈ own

/-! ## The entry -/

/-- **The vtables `vs` of a function's jobs, which `drain` reads after the function wrote its frame**: off what the call writes (`rw`), off the stack, none of the runtime's, of the pool's or of the
scratches'. -/
def VtablesOff [Kraken.Labels] (S : Nat) (σ : RtState) (T : Nat) (pool wp : BitVec 64) (sc : Scratches) (rw : List (BitVec 64 × Nat)) (vs : List (Label × Label)) (m : MachineData) : Prop :=
  let ro := vtableRegions (dispatchVtables vs)
  RegionsRo σ m S rw ro ∧ RodataSafe σ pool wp T m.dmem ro ∧ ScratchPre T sc ro

/-- The product of a tree's leaves, its root. -/
def rootOf (D : Nat) (P : Array E) : E := ((treeLayers D P).getD D #[]).getD 0 0

/-- **The entry of `prove_products_with`**: the contract's precondition; the push and the pull tree have one root, which the code asserts; what the jobs read besides, the `tls_index` of `WORKER_ID` (four of
the six trampolines read it) and their vtables, which are none of the bytes that a dispatch reads from the pool or that the pool's threads write (`vtablesOff`): a worker can start during any dispatch. The constants and that `tls_index` are in no worker's
scratch, `IN_TASK` is none of the constants, and no constant meets a GOT slot (`constants`): a dispatch writes the scratches, and the code `IN_TASK`. `runs`: each run of ones
ends in its tree. `small`: a tree has at most `2 ^ 56` leaves. Without these two a `Vec` of the function could double past `2 ^ 63` bytes, which is a panic. `constantsOff`: the constants
and that `tls_index`, which the claims read while the pool runs, are none of those bytes either. `hole`: no byte of the hole is data memory, which a claim's run asks. `Contract.Bus.Rows.ProductsCall` is the entry as the rows state it; `ProductsTwo.products_met` has a state with two threads for that one. -/
structure ProductsCall [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (g : ProductsArgs) (m : MachineData) : Prop where
  pre : ProductsPre rt S σ T pool wp cell sc g m
  tbs : sc.tbs 0 = tb
  root : rootOf g.D (g.P 1) = rootOf g.D (g.P 0)
  workerId : TlsIndexAt m.dmem (addrOf workerIdTlsIndexLabel) ∧ RodataSafe σ pool wp T m.dmem (tlsIndexRegions [addrOf workerIdTlsIndexLabel]) ∧
    RegionsRo σ m S (g.regions m ++ [(tb + addrOf inTaskDtpoffLabel, 1)]) (tlsIndexRegions [addrOf workerIdTlsIndexLabel])
  vtables : VtablesOff S σ T pool wp sc (g.regions m ++ [(tb + addrOf inTaskDtpoffLabel, 1)]) (gkrVtables ++ fillEqVtables) m
  threads : FewThreads T
  proof : g.ps.proof.length < 2 ^ 32
  vtablesOff : ∀ q, InRegions (vtableRegions (dispatchVtables (gkrVtables ++ fillEqVtables))) q →
    ¬ (DispatchReads pool wp T cell m.dmem q ∨ WorkerMem σ wp T sc.tbs m.dmem q)
  constants : ScratchPre T sc (tableRegions productsRodata ++ tlsIndexRegions [addrOf workerIdTlsIndexLabel]) ∧ ¬ InRegions (tableRegions productsRodata) (tb + addrOf inTaskDtpoffLabel) ∧
    ∀ r ∈ tableRegions productsRodata, GotApart r.1 r.2
  runs : ∀ t, ∀ r ∈ (g.leaves t).ones, r.2 ≤ 2 ^ g.D
  small : g.D ≤ 56
  constantsOff : ∀ q, InRegions (tableRegions productsRodata ++ tlsIndexRegions [addrOf workerIdTlsIndexLabel]) q → ¬ (DispatchReads pool wp T cell m.dmem q ∨ WorkerMem σ wp T sc.tbs m.dmem q)
  hole : HoleUnmapped m.dmem

/-! ## The cuts -/

abbrev productsCode : List Directive := ProverX64V3Clmul.Bus.GkrProveProductsWith.code

/-- Word `o` of the body's frame, for the call entered at `m0`. -/
def gf (m0 : MachineData) (o : Nat) : BitVec 64 := areaAt m0 3072 o

/-- **What a cut in `prove_products_with` keeps of the call `g` entered at `m0`** (`BodyKept`). The call takes the leaves' blocks and may take the proof's. -/
abbrev ProductsKept [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (g : ProductsArgs) (m0 : MachineData) (σ' : RtState)
    (lines : Nat → BitVec 64 × Nat) (own : List (BitVec 64 × Nat)) (m : MachineData) : Prop :=
  BodyKept rt S σ T pool wp tb cell sc (g.taken ++ g.ps.proofBlock) (g.regions m0) (gf m0 0) (rbpSlots m0) m0 σ' lines own m

/-- **Each group that the fold left unwritten is covered by the runs of ones**: its bytes are not initialised, and no code reads them. -/
def NonesCovered (st : Layer) : Prop := ∀ i (h : i < st.groups.size), st.groups[i] = none → ProverAsm.Model.Gkr.Vertical.covered st.ones (16 * i) (16 * i + 16) = true

/-- **The `QuaternaryLayerState` at `p` holds the layer `t`**, of four children a row: as a table of rows, or as the groups that the vertical fold wrote. It stores a prefix, and ones follow it; it also lists
runs of rows that are ones (`Rep`). A group that is not written has ones alone (`NonesCovered`). Each of its four buffers is held: the rows, the groups, the spare groups and the runs. -/
def LayerHeld (own : List (BitVec 64 × Nat)) (d : DataMem) (p : BitVec 64) (t : Array E) : Prop :=
  ∃ (vp : BitVec 64) (vcap : Nat) (st : Layer), LayerAt d p vp vcap st ∧ ProverAsm.Model.Gkr.Rep st.rows st.ones st.logicalRows ∧ ProverAsm.Model.Gkr.Sorted st.ones ∧ NonesCovered st ∧
    ProverAsm.Model.Gkr.fullT st.rows st.logicalRows = t ∧ Held own vp (24 * vcap) ∧
    (∃ q c, VecAt d (off p 24) q st.groups.size ∧ UsizeAt d (off p 24) c ∧ Held own q (1536 * c)) ∧ (∃ q c n, VecAt d (off p 48) q n ∧ UsizeAt d (off p 48) c ∧ n ≤ c ∧ Held own q (1536 * c)) ∧
    ∃ q c, VecAt d (off p 72) q st.ones.length ∧ UsizeAt d (off p 72) c ∧ Held own q (16 * c)

/-- **The ends of a part of the function besides its own cuts**: from `s0`, a refused allocation of the function or of a function that it calls. -/
abbrev ProductsRefused [Host] (k : Nat) (s0 st : MachineState) : Prop := StageStop (stageOf productsCode k 0 productsCode.length) s0 st

/-- **A row of `prove_products_with`**: from its entry, for each call with what `need` asks, the run comes to `Cut`, or an allocation was refused: of the function or of a function that it calls. Its jobs allocate
nothing. The two roots that the code asserts to be equal are equal (`ProductsCall`). -/
def FromProducts [Host] (rt : Runtime) (S0 Sw : Nat) (tb cell : BitVec 64) (offS : Nat) (need : ProductsArgs → Prop)
    (Cut : (k S : Nat) → (σ : RtState) → (T : Nat) → (pool wp : BitVec 64) → (sc : Scratches) → (g : ProductsArgs) → (m0 : MachineData) → MachineState → Prop) : Prop :=
  BusCalls rt S0 Sw tb cell offS → ∀ k, Placed productsCode k → ∀ S σ T pool wp sc g m0, busStack S0 ≤ S + 2464 → rt.budget = S0 → sc.off = offS → need g → ProductsCall rt S σ T pool wp tb cell sc g m0 →
    Eventually (step1 Host.exe) (fun st ↦ Cut k S σ T pool wp sc g m0 st ∨ ProductsRefused k ⟨m0, Kraken.label! proveProductsLabel⟩ st) ⟨m0, Kraken.label! proveProductsLabel⟩

/-- **The rounds of a layer of four children** (`gkr.rs`): from the entry of `prove_products_with` to the head of the loop over the rounds (5159), with `r` rounds of the step `j` done, for each step of two
levels and each round of it. At the head of the round `r` RBX is `r`.

There the prover holds the specification's state (`productsAt g j r`): the transcript after the step's combiner and `r` rounds; the challenges of those rounds, as the `Vec` at 2184; the three layers folded at
them, at 1808, 1912 and 2016 (`LayerHeld`). A layer is in rows or in groups, as the last fold left it. Two forms hold the same layer, and the next round reads either.

The next round's message is computed already and lies in the frame. It is a function of the state, so it is a fact of the loop's invariant (`Products/Frame.lean`) and not of this row. So are the point, the
three values and the layers below, which the code reads after the step.

The one other end is a refused allocation. The run comes to the head many times: once for each step and round. That it comes here for the first time with `j` and `r` is the end theorem's. -/
def RoundLoopHead [Host] (rt : Runtime) (S0 Sw : Nat) (tb cell : BitVec 64) (offS : Nat) : Prop :=
  ∀ j r, FromProducts rt S0 Sw tb cell offS (fun g ↦ 2 ≤ leftAt g.D j ∧ leftAt g.D j % 2 = 0 ∧ r < g.D - leftAt g.D j) fun k S σ T pool wp sc g m0 st ↦
    st.pc = Host.addrOf (k + 5159) ∧ reg st.data .rbx = BitVec.ofNat 64 r ∧
      ∃ σ' lines own x sp bytes, ProductsKept rt S σ T pool wp tb cell sc g m0 σ' lines own st.data ∧
        transcriptRun (productsAt g j r) g.ps.sponge = some (x, sp, bytes) ∧ TranscriptNow own σ' st.data.dmem (reg m0 .rdx) g.ps sp bytes ∧
        VecHeld own st.data.dmem (gf m0 2184) x.rs ∧
        LayerHeld own st.data.dmem (gf m0 1808) x.fold.t₀ ∧ LayerHeld own st.data.dmem (gf m0 1912) x.fold.t₁ ∧ LayerHeld own st.data.dmem (gf m0 2016) x.fold.t₂

/-- **The three trees' proof**: the whole run of `prove_products_with`.

At the return the transcript is the specification's after the whole walk (`productsA`): the roots, and for each layer its rounds and its children. The result holds the point and the three trees' values there.
The caller then has two blocks of this call, the proof's `pv` and the point's `z`: each is in the list once, so they are apart.
An odd depth has one step of one level, and it is the first; each other step has two levels (`leftAt_succ`). The leaves' blocks are taken.

The one other end is a refused allocation. In particular the code's assertion that the push and the pull tree have one root does not fail. The cut is the return, so the run comes to it once. -/
def ProductsReturn [Host] (rt : Runtime) (S0 Sw : Nat) (tb cell : BitVec 64) (offS : Nat) : Prop :=
  FromProducts rt S0 Sw tb cell offS (fun g ↦ 0 < g.D) fun _ S σ T pool wp sc g m0 st ↦
    ∃ σ' pv, ∃ z : TranscriptTier.VecHdr, ∃ point values sp bytes, Back rt S σ T pool wp tb cell sc (g.taken ++ g.ps.proofBlock) (g.regions m0) m0 σ' (pv.block 1 ++ z.block 24) st ∧
      transcriptRun (productsA g.D g.P) g.ps.sponge = some ((point, values), sp, bytes) ∧
      sp.ground = none ∧ TranscriptTier.ProverStateAt σ' st.data.dmem (reg m0 .rdx) sp (g.ps.proof ++ bytes) g.ps.openings { g.ps.heap with proof := pv } ∧
      VecEAt st.data.dmem (reg m0 .rdi) z.ptr point ∧ UsizeAt st.data.dmem (reg m0 .rdi) z.cap.toNat ∧ values.length = 3 ∧ EsAt st.data.dmem (off (reg m0 .rdi) 24) values

end

end ProverAsm.Bus.X64.Products.RowText
