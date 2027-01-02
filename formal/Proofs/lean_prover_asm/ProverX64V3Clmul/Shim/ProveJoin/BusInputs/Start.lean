import ProverX64V3Clmul.Shim.ProveJoin.BusTables.Next
import ProverX64V3Clmul.Shim.ProveJoin.Rows.Stages
import ProverAsm.Heavy

/-!
# C8.01 in two parts: to the commitment's end, and from there to the bus

- `CommitReturned`: what the code from 3748 to the call of `prove_balance` reads, and what that call and the code after it need of the state at 3748;
- `CommitToBus`: the stretch from there to the call (`BusCall`), with no dispatch. It has no proof yet; its walks are in `BusInputs/Walks.lean` and `BusInputs/WalksCol.lean`;
- `FromCommit`: the run from the entry of `prove_execution` to 3748, a row in the form of `FromExecution`. It has no proof yet.

The two are to give C8.01 (`BusCallInputs`).

The cut at 3748 that is proved (`Packet`, `OodOf`) says less than `CommitReturned`.
-/

namespace ProverX64V3Clmul.Shim.ProveJoin.BusInputs

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverX64V3Clmul.Shim.ProveJoin.Rows
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Balance ProverAsm.Contract.Bus.Rows ProverAsm.Model.Bus.Stages ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Commit.X64.Keep (dataBlocks)
open ProverAsm.Statement.Whir (DataBufs)
open ProverAsm.Model.End (HeapBlock)
open ProverX64V3Clmul.DropGlue (vecVecFree vecVecReads VecOk)
open LeanVM.Semantics LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Prover
open ProverX64V3Clmul.DispKit (Trace)

/-- The directive after the commitment: the packet's place. -/
def commitEnd : Nat := 3748

/-- The first of KECCAK's output columns, and of its input columns: the slices that the code takes from the two `Vec`s at 1848 and 1872, with their numbers. -/
def virtSides : List (Nat × Nat × Nat) := [(1848, 116, 36), (1872, 152, 27)]

/-- **The virtual columns**: each of the two `Vec`s has its columns, in order, each in a `Vec` of its own, whose buffer is one of the blocks `bs`. -/
def VirtualAt (d : DataMem) (mx : MachineData) (cols : List (List K)) (bs : List (BitVec 64 × Nat)) : Prop :=
  ∀ s ∈ virtSides, ∃ p : BitVec 64, VecAt d (xf mx s.1) p s.2.2 ∧ ∀ w < s.2.2, ∃ b : BitVec 64, VecKAt d (off p (24 * w)) b (cols.getD (s.2.1 + w) []) ∧
    ∃ n, (b, n) ∈ bs ∧ 8 * (cols.getD (s.2.1 + w) []).length ≤ n

/-- **The three sides of the bus**, as the `Layout` at 1896 has them: the lists that `prove_balance` takes. -/
def SidesAt (d : DataMem) (mx : MachineData) (W : Witness) : Prop :=
  ∀ s ∈ [(1896, (sidesOf W.layout).1), (1920, (sidesOf W.layout).2.1), (1944, (sidesOf W.layout).2.2)], ∃ p, VecAt d (xf mx s.1) p s.2.length ∧ ProverAsm.Contract.Bus.Balance.BlocksAt d p s.2

/-- **The commitment of `prove_execution` has returned**, at 3748, in the run entered at `mx`; `columns`, `layout` are the blocks of the virtual columns and of the `Layout`, which is `L`:

- `kept`: what a cut keeps of the call, the blocks `own` held;
- `start`, `transcript`, `commitment`: the specification's state before the bus, the `ProverState` at 960 and the commitment, as `BusCall` has them;
- `layoutAt`, `sides`: the `Layout` at 1896 is the witness's, and its three lists are the sides of the bus; they read only the `Layout` and its blocks;
- `columnsAt`, `virtual`: the virtual columns;
- `program`: the `Program` at the word 224 has the stacked bytecode, and no code of the stretch or of `prove_balance` writes a byte of the two, which are also none of the linked file's constants and none of the pool's or its threads' words;
- `bound`: the largest size of an allocation, at 920, with which the code tests the size of the blocks' list;
- `shape` to `result`: the words that the code after the bus reads;
- `held`: the named blocks are held, each is named once. -/
structure CommitReturned [Host] (cd : Nat) (x : ProverAsm.Statement.Input) (rt : Runtime) (S : Nat) (σ : RtState) (cold : Option Nat) (T : Nat) (pool wp tb cell : BitVec 64) (off' : Nat) (sc : Scratches)
    (ebl kbl : List HeapBlock) (mx : MachineData) (W : Witness) (z : List E × E) (ps : ProverAsm.Model.Transcript.ProverState) (σ' : RtState) (T' : Nat) (pool' wp' : BitVec 64) (sc' : Scratches)
    (own : List (BitVec 64 × Nat)) (t : PsArgs) (q : BitVec 64) (stack : List K) (bufs : DataBufs) (zb : BitVec 64) (columns layout : List (BitVec 64 × Nat)) (L : ProverAsm.Model.Layout.LayoutRs)
    (program bytes : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (cd + commitEnd)
  start : BusStart x W z ps
  kept : ExecKept rt S σ cold T pool wp tb cell off' sc ebl kbl mx σ' T' pool' wp' sc' own 0 st.data
  transcript : ProverAsm.Model.Transcript.Holds ps.fs t.sponge ∧ t.proof = ps.proof ∧ t.openings = [] ∧ PsPre σ' (xf mx 960) t st.data.dmem ∧ ∀ b ∈ t.heap.blocks, b ∈ own
  commitment : CommitmentKept own T' x W z mx q stack bufs zb st.data
  layoutAt : ProverAsm.Contract.Bus.Callees.LayoutIn st.data.dmem (xf mx 1896) layout L ∧ L.placements = ProverAsm.Model.Witness.Columns.stackedPlacements W.layout ∧ L.taus.toList = W.layout.tableLogHeights ∧ L.rows.toList = W.rows
  sides : ∀ d, (∀ p, InRange (xf mx 1896) 208 p ∨ InRegions layout p → d.get? p = st.data.dmem.get? p) → SidesAt d mx W
  columnsAt : columns.map (·.1) = vecVecFree st.data.dmem (xf mx 1848) ++ vecVecFree st.data.dmem (xf mx 1872) ∧ VecOk st.data.dmem (xf mx 1848) ∧ VecOk st.data.dmem (xf mx 1872) ∧
    ∀ r ∈ vecVecReads st.data.dmem (xf mx 1848) ++ vecVecReads st.data.dmem (xf mx 1872), ∃ c ∈ columns, Shim.Drop.Within r.1 r.2 c.1 c.2
  virtual : VirtualAt st.data.dmem mx (W.cols.toList.map Array.toList) columns
  program : NoWrap program 152 ∧ WordAt st.data.dmem (xf mx 224) 8 program.toNat ∧ WordAt st.data.dmem (off program 136) 8 bytes.toNat ∧ WordAt st.data.dmem (off program 144) 8 W.layout.bytecode.length ∧
    KsAt st.data.dmem bytes W.layout.bytecode ∧ bytes ≠ 0 ∧ bytes.toNat % 8 = 0 ∧
    ∀ p, InRange program 152 p ∨ InRange bytes (8 * W.layout.bytecode.length) p → BusTables.Free S mx σ' T' pool' wp' tb sc' own st.data.dmem p ∧ GotApart p 1 ∧ ¬ InRegions proveImageAll.fixed p ∧
      ¬ (DispatchReads pool' wp' T' cell st.data.dmem p ∨ WorkerMem σ' wp' T' sc'.tbs st.data.dmem p)
  bound : WordAt st.data.dmem (xf mx 920) 8 (2 ^ 63 - 8)
  shape : WordAt st.data.dmem (xf mx 2112) 8 (ProverAsm.Model.Orch.shape (W.rows.getD LeanVM.Protocol.Verifier.opKeccak 0)).nLog ∧
    WordAt st.data.dmem (xf mx 2120) 8 (ProverAsm.Model.Orch.shape (W.rows.getD LeanVM.Protocol.Verifier.opKeccak 0)).depth ∧ WordAt st.data.dmem (xf mx 2128) 8 (W.rows.getD LeanVM.Protocol.Verifier.opKeccak 0)
  input : ∀ p ∈ [(912, 0), (1336, 1), (128, 3), (904, 4)], WordAt st.data.dmem (xf mx p.1) 8 ((ProverAsm.Statement.publicInputWords x.input).getD p.2 0)
  result : WordAt st.data.dmem (xf mx 1816) 8 (reg mx .rdi).toNat
  threads : FewThreads T'
  held : (∀ c ∈ columns ++ layout, c ∈ own) ∧ (columns ++ layout).Nodup ∧ (takenLater own t.heap bufs q zb mx st.data).Nodup ∧ ∀ c ∈ takenLater own t.heap bufs q zb mx st.data, c ∉ columns ++ layout

/-- **C8.01, the second part**: from 3748 to the call of `prove_balance`. The ends are the refused allocations of the function and of the functions that it calls there. -/
def CommitToBus [Host] : Prop := Rows.Stretch commitEnd balanceCall
  (fun cd x rt S σ cold T pool wp tb cell off sc ebl kbl mx r _ j ↦ ∃ W z ps σ' T' pool' wp' sc' own t q stack bufs zb columns layout L program bytes,
    CommitReturned cd x rt S σ cold T pool wp tb cell off sc ebl kbl mx W z ps σ' T' pool' wp' sc' own t q stack bufs zb columns layout L program bytes (r j))
  fun cd x rt S σ cold T pool wp tb cell off sc ebl kbl mx r _ j ↦ ∃ W z ps σ' T' pool' wp' sc' own a q stack bufs zb,
    BusCall cd x rt S σ cold T pool wp tb cell off sc ebl kbl mx W z ps σ' T' pool' wp' sc' own a q stack bufs zb (r j)

/-- **C8.01, the first part**: from the entry of `prove_execution` to 3748. The ends may be at any call in the text of the function: the calls that let the proof's `Vec` grow are at its end. -/
def FromCommit [Host] : Prop := FromExecution execJobAllocs execCode.length fun cd x rt S σ cold T pool wp tb cell off sc ebl kbl mx st ↦
  ∃ W z ps σ' T' pool' wp' sc' own t q stack bufs zb columns layout L program bytes,
    CommitReturned cd x rt S σ cold T pool wp tb cell off sc ebl kbl mx W z ps σ' T' pool' wp' sc' own t q stack bufs zb columns layout L program bytes st

end ProverX64V3Clmul.Shim.ProveJoin.BusInputs
