module

public import ProverAsm.Commit.X64.Rows.Pre
public import ProverAsm.Model.Merkle.Complete.Groups
public import Bridge.ProverX64V3Clmul.Code.Ntt.AdditiveNttF64Rows
public import Bridge.ProverX64V3Clmul.Code.Whir.WhirRecursiveProverWithPreparedBasis
public import Bridge.ProverAsm.Statement.Whir.Layout
public import ProverAsm.Commit.X64.Keep.End

/-!
# C4.08: the state at the L0 call of `rows`

`L0RowsHandoff` is the state of `recursive_prover_with_prepared_basis` after `group_positions` has returned (directive
3283). `RowsPreAtL0` is the run from there to the entry of `rows`, called at 3292, with the precondition of the rows'
theorems. `RowsPreAtL0_holds` (`Rows/L0Enter.lean`) proves it.
-/

namespace Deployment.C4.Target

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement (TablesAt tableRegions RodataSafe vtableRegions dispatchVtables tlsIndexRegions TlsIndexAt)
open LeanVM.Parameters LeanVM.Protocol.Compile
open ProverAsm.Commit.X64.Keep

@[expose] public section

/-- C4.08 body geometry exported by C4.07/C5.05 for L0. `CodewordAt` alone does not require a
rebuildable plan for tag 2, or say a before-deep buffer has the initialized full extent. Those
facts matter to the live-row layer call; a periodic value equation is not a length guarantee. -/
def L0RowsBacking (d : DataMem) (packet : BitVec 64) (T N ρ rw nLanes : Nat) : Prop :=
  let deep := planDeepStart T N rw ρ
  UsizeAt d (off packet 32) deep ∧ UsizeAt d (off packet 40) (planFit (2 ^ 17) rw) ∧
    (UsizeAt d packet 0 ∨
      UsizeAt d packet 1 ∧ UsizeAt d (off packet 64) (2 ^ N * rw) ∨
      UsizeAt d packet 2 ∧ UsizeAt d (off packet 48) nLanes ∧ RebuildsFromLanes T N rw ρ)

/-- C4.08: the message argument of the L0 `rows` call, fixed by the codeword's tag at `packet`. `lanes.finish(keep_stack)`
keeps the lanes' stack only when the codeword is `Nothing` (tag 2; `whir.rs:686`, `keep_stack = matches!(codeword,
Codeword::Nothing(..))`), and then it is the committed witness `w`; otherwise the stack is freed and replaced by
`Vec::new()` (asm 267546–267561), so the message is empty. `commit_keeping` picks `Nothing` only when the codeword
exceeds `KEEP_CODEWORD_MAX_BYTES` (logN ≥ 26 at ρ ≤ 4), so on the guests the message is empty. -/
def L0RowsMsg (d : DataMem) (packet : BitVec 64) (w msg : List K) : Prop :=
  (UsizeAt d packet 2 → msg = w) ∧ (¬ UsizeAt d packet 2 → msg = [])

/-- C4.08: the model list exported by L0 `CutTree::group_positions` over the tree of the committed witness `w`, consumed
by `rows`. -/
def l0Positions (logN ρ : Nat) (w : List K) (qs : List Nat) : List Nat :=
  let N := logN - 6 + ρ
  let tree : ProverAsm.Model.Merkle.CutTree :=
    ⟨2 ^ N, cutOf N, fun j q => treeNode N (committedWord logN ρ w) j q⟩
  tree.groupPositions qs

/-- C4.08: incoming caller state at 3283, not the `RowsPre` of a fabricated callee entry.
The actual group return supplies the `Vec<usize>` at RSP+336; C10 carries the moved commitment of the
committed witness `w` (a ghost from C4.07's commit) into this frame. The stack `Vec` (pointer at
RSP+664, length at RSP+560) is the call's message `msg`: `w`, live, for a `Nothing` codeword (tag 2), and
otherwise empty with the dangling pointer, which owns no block (`L0RowsMsg`); its block is named only for tag 2. Its
region is among `rs` for each tag: `RowsPre` asks that the message's pointer, also of an empty message, points inside no
other region. P.03/C12 supply the mapped frame and return slot,
pool, placed read-only tables, and their separation from the exact regions named here (`RegionsRo`: the
linker merges equal tables, so two tables may share bytes, as `RowsPre` has it). The
group is nonempty because the L0 query list is nonempty; sortedness and per-index bounds are
derived from the group's model, not hypotheses on a separately chosen list. The clauses from `InlineDispatchPre` on are
what `RowsMore` needs at the entry: the dispatcher's `IN_TASK` byte `it` and the read-only data `ro` are off all that the
call and its dispatches write; the two `tls_index`es; the codeword's record as data memory; the codeword's size,
which for tag 2 no buffer bounds; and the count of positions, without which the list of their sub-blocks could overflow
its layout, a panic. Obligation of C10.08: the count of queries gives it. The last clause: the live blocks, the Merkle nodes among them, are
off the stack argument and the return slot, which the call writes. -/
def L0RowsHandoff [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat)
    (pool wp cell : BitVec 64) (sc : Scratches) (logN ρ : Nat) (b : ProverAsm.Statement.Whir.DataBufs)
    (w msg : List K) (qs : List Nat) (stackPtr groupPtr : BitVec 64) (m : MachineData) : Prop :=
  let N := logN - 6 + ρ
  let nLanes := w.length / 2 ^ (logN - 6)
  let rw := rowWordsOf nLanes
  let ps := l0Positions logN ρ w qs
  let packet := frameAt m 1504
  let rs := [(frameAt m 256, 24), (packet, codewordBytes), (stackPtr, 8 * msg.length), (groupPtr, 8 * ps.length)] ++
    (CodewordBuf m.dmem packet).toList ++ nttRegions (frameAt m 1576) b.ev b.tb N
  let ts := tableRegions runLayersTables
  let it := sc.tbs 0 + addrOf inTaskDtpoffLabel
  let ro := tlsIndexRegions [addrOf inTaskTlsIndexLabel, addrOf scratchTlsIndexLabel] ++
    vtableRegions (dispatchVtables rowsVtables)
  m.df = false ∧ (rspOf m).toNat % 16 = 0 ∧ RtPre rt (S + 8) σ m ∧
    NoWrap (rspOf m) 7768 ∧ PoolReady σ T pool wp cell sc m.dmem ∧
    6 ≤ logN ∧ 1 ≤ ρ ∧ ρ ≤ 4 ∧ N ≤ 63 ∧
    0 < nLanes ∧ nLanes ≤ rw ∧ w.length = nLanes * 2 ^ (logN - 6) ∧
    qs ≠ [] ∧ (∀ q ∈ qs, q < 2 ^ N) ∧
    ProverAsm.Statement.Whir.ProverDataAt m.dmem packet b logN ρ w ∧
    L0RowsBacking m.dmem packet T N ρ rw nLanes ∧ L0RowsMsg m.dmem packet w msg ∧
    UsizeAt m.dmem (frameAt m 664) stackPtr.toNat ∧ UsizeAt m.dmem (frameAt m 560) msg.length ∧
    ProverAsm.Statement.Whir.VecUsizesAt m.dmem (frameAt m 336) groupPtr ps ∧
    (UsizeAt m.dmem packet 2 → KsAt m.dmem stackPtr msg ∧ ∃ n, 8 * msg.length ≤ n ∧ (stackPtr, n) ∈ σ.live) ∧
    (∃ cap, UsizeAt m.dmem (frameAt m 336) cap ∧ (groupPtr, 8 * cap) ∈ σ.live) ∧
    (∀ blk ∈ dataBlocks b m.dmem packet, blk ∈ σ.live) ∧
    Mapped m.dmem (frameAt m 256) 24 ∧ TablesAt m (S + 8) runLayersTables ∧ VtablesAt m.dmem rowsVtables ∧
    RodataSafe σ pool wp T m.dmem (ts ++ [(ProverAsm.Statement.TranscriptTier.panicCountAddr, 8)]) ∧
    RegionsRo σ m (S + 8) rs ts ∧ ScratchPre T sc (rs ++ ts) ∧
    PanicFree (S + 8) (rs ++ ts ++ sc.regions T) m ∧ SharedApart σ (S + 8) pool wp T cell sc (rs ++ ts) m ts ∧
    InlineDispatchPre (S + 8) σ T pool wp sc rowsVtables m ∧
    (∀ q, q = it ∨ InRegions ro q → (m.dmem.get? q).isSome ∧ ¬ σ.own q ∧ GotApart q 1 ∧ ¬ scratchRet m (S + 8) q ∧
      ¬ InRegions (sc.regions T) q ∧ ¬ InRange (frameAt m 256) 24 q ∧
      ¬ (DispatchReads pool wp T (sc.tbs 0 + addrOf workerIdDtpoffLabel) m.dmem q ∨ WorkerMem σ wp T sc.tbs m.dmem q)) ∧
    ¬ InRegions (rs ++ ts ++ ro) it ∧ (2 ≤ T → ¬ ThreadRo it) ∧
    TlsIndexAt m.dmem (addrOf inTaskTlsIndexLabel) ∧ TlsIndexAt m.dmem (addrOf scratchTlsIndexLabel) ∧
    ScratchDtpoff sc.off ∧ Mapped m.dmem packet codewordBytes ∧ 8 * (rw * 2 ^ N) < 2 ^ 63 ∧ ps.length < 2 ^ 51 ∧
    StackOffLive σ (rspOf m - BitVec.ofNat 64 8) 16

/-- C4.08, `RowsPre` producer: pinned assembly lines 268796–268806, directives 3283–3292
inclusive (`CutTree::group_positions` called at 3282; `rows` return address 3293).
The argument moves and direct call must produce the real callee entry and its frame. The
precondition is the group-return frame, with no `RowsPre` and no assumed call step. RCX and R8
carry the stack `msg` (`L0RowsMsg`: empty unless the codeword is `Nothing`); the lanes are the
committed witness `w`'s. -/
def RowsPreAtL0 [Host] : Prop :=
  ∀ (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches)
      (k kr logN ρ : Nat) (b : ProverAsm.Statement.Whir.DataBufs) (w msg : List K) (qs : List Nat)
      (stackPtr groupPtr : BitVec 64) (m : MachineData),
    Placed ProverX64V3Clmul.Whir.WhirRecursiveProverWithPreparedBasis.code k →
    Placed ProverX64V3Clmul.Ntt.AdditiveNttF64Rows.code kr → CxaThreadAtexitLinked →
    L0RowsHandoff rt S σ T pool wp cell sc logN ρ b w msg qs stackPtr groupPtr m →
    let N := logN - 6 + ρ
    let rows := 2 ^ (logN - 6)
    let nLanes := w.length / rows
    let rw := rowWordsOf nLanes
    let packet := frameAt m 1504
    Eventually (step1 Host.exe) (fun st =>
      st.pc = Kraken.label! rowsLabel ∧ retOf st.data = Host.addrOf (k + 3293) ∧ rspOf st.data = rspOf m - 8#64 ∧
      reg st.data .rdi = frameAt m 256 ∧ reg st.data .rsi = frameAt m 1576 ∧ reg st.data .rdx = packet ∧
      reg st.data .rcx = stackPtr ∧ reg st.data .r9 = groupPtr ∧
      ProverAsm.Statement.Whir.ProverDataAt st.data.dmem packet b logN ρ w ∧
      L0RowsBacking st.data.dmem packet T N ρ rw nLanes ∧ L0RowsMsg st.data.dmem packet w msg ∧
      RowsPre rt S σ T pool wp cell sc N ρ rw (laneMsg w nLanes rw rows) msg (l0Positions logN ρ w qs) st.data ∧
      ProverAsm.Commit.X64.Rows.RowsMore S σ T pool wp sc N rw (l0Positions logN ρ w qs) st.data)
      ⟨m, Host.addrOf (k + 3283)⟩

end

#guard_axioms RowsPreAtL0

end Deployment.C4.Target
