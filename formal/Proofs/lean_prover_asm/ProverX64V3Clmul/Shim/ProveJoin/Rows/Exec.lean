import ProverX64V3Clmul.Shim.ProveJoin.Rows.Values
import ProverAsm.Contract.Bus.Rows.Balance
import ProverAsm.Commit.X64.CallMatrixTarget
import ProverAsm.Contract.Prove.ProveToOod
import ProverAsm.Contract.Whir.PcsOpen
import ProverAsm.Model.OrchA.Pcs
import ProverAsm.Commit.X64.Keep.CommitNamed
import ProverX64V3Clmul.Runtime.SetupStopIn
import ProverX64V3Clmul.Runtime.OwnEnd
import Bridge.ProverX64V3Clmul.Code.KeccakGkr.RunClosure1Closure0
import ProverAsm.Heavy

/-!
# C7.09 and C8.01: `prove_execution` up to the bus

Both rows start at the entry of `cpu::prove_execution`, with the premises of `prove_execution_ends`, and end at the call of `leaf::prove_balance`. They are two parts of one cut (`BusCall`): C7.09 has the
columns' views, C8.01 the whole call.

**Why the entry, and not 3748.** Prove's end theorem needs a run that comes to the bus from `prove_execution`'s entry: the run from Prove's own entry ends there (`AtProveExecution`). The proved cut at 3748
(`OodOf`) does not name RBP nor the words at 224, 920 and 1832 to 1888 of the frame, which the code reads after it. The proof may still go through 3748; then that cut's lemma has to name them.
-/

namespace ProverX64V3Clmul.Shim.ProveJoin.Rows

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Balance ProverAsm.Model.Bus.Stages ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove
open ProverAsm.Statement.Whir (DataBufs)
open ProverAsm.Model.End (HeapBlock EntryTypes)
open ProverAsm.Model.Orch (Execution Blocks Callees)
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced)
open LeanVM.Semantics LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Prover
open ProverAsm.Statement.Build.X64 (GPowTablesAt)
open ProverAsm.Commit.X64.Keep (dataBlocks)
open ProverAsm.Contract.Bus.Rows Deployment.C2.Target

/-- `prove_execution`'s pinned code. -/
abbrev execCode : List Directive := ProverX64V3Clmul.Prove.CpuProveExecution.code

/-! ## The calls -/

/-- The directive of `prove_execution`'s call of `leaf::prove_balance`, computed from the pinned code. The next one is the return address that the call pushes. -/
def balanceCall : Nat := callIndex execCode proveBalanceLabel

/-- The directive of its call of `table_sumcheck::prove`. -/
def tableCall : Nat := callIndex execCode tableProveLabel

/-- The directive `i` of `prove_execution` is the call of `l`. -/
def callsAt (i : Nat) (l : Label) : Bool := (directCalls execCode l).contains i

theorem bus_calls : callsAt balanceCall proveBalanceLabel = true ∧ callsAt tableCall tableProveLabel = true := by decide +kernel

/-! ## The ends -/

/-- **The allocations of the jobs that `prove_execution`'s run up to the bus publishes**: those of `witness::run`'s job, which it calls through a register, and those of `transform`'s claims. The other
jobs up to there allocate nothing. -/
def execJobAllocs [Host] (calls : List LibSite) : Prop := ∃ kr kg kc, Placed ProverX64V3Clmul.KeccakGkr.RunClosure1Closure0.code kr ∧ Placed ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code kg ∧
  Placed ProverX64V3Clmul.Commit.MerkleProgressClosure02.code kc ∧ calls = regAllocsOf ProverX64V3Clmul.KeccakGkr.RunClosure1Closure0.code kr ++ ProverAsm.Commit.X64.Keep.transformCalls kg kc

/-- `witness::run`'s job has two such calls, both of `calloc`, and none by name. -/
theorem runJob_allocs : regCalls ProverX64V3Clmul.KeccakGkr.RunClosure1Closure0.code = [(87, "calloc@GOTPCREL"), (93, "calloc@GOTPCREL")] ∧
    ∀ c ∈ callsIn ProverX64V3Clmul.KeccakGkr.RunClosure1Closure0.code 0 ProverX64V3Clmul.KeccakGkr.RunClosure1Closure0.code.length, allocOf.lookup (c.2.getD "") |>.isNone := by decide +kernel

/-- `prove_execution` calls each allocation by its name. -/
theorem exec_namesAllocs : NamesAllocs execCode := by decide +kernel

/-- **The ends of a run of `prove_execution` from `s0` before directive `hi`**, `jobs` the lists of its claims' allocations: a refused allocation of the function, of a function that it calls, or of a claim;
or, where the process has no pool yet, an end of a setup of the pool that the execution `r` itself calls (`TopoOwn`, `PoolOwn`). -/
def ExecRefused [Host] (jobs : List LibSite → Prop) (cd hi : Nat) (cold : Option Nat) (r : Nat → MachineState) (rt : Runtime) (tb : BitVec 64) (off : Nat) (s0 st : MachineState) : Prop :=
  (∃ calls, jobs calls ∧ StageStop { stageOf execCode cd 0 hi with disps := [⟨Kraken.label! ProverAsm.Contract.Prove.proveExecutionLabel, calls⟩] } s0 st) ∨ (cold.isSome ∧ (ProverX64V3Clmul.DispKit.TopoOwn r rt tb st ∨ ProverX64V3Clmul.DispKit.PoolOwn r rt tb off st))

/-! ## The state at a cut -/

/-- Word `o` of the body's frame, for the call entered at `mx`: six pushes and 2888 bytes. -/
def xf (mx : MachineData) (o : Nat) : BitVec 64 := rspOf mx - 2936#64 + BitVec.ofNat 64 o

/-- The pool's storage at the entry. -/
def poolOf (cold : Option Nat) (T : Nat) (pool wp : BitVec 64) (sc : Scratches) : PoolSt := if cold.isSome then .cold (sc.lines 0) else .warm T pool wp sc

/-- **What a cut in `prove_execution` keeps of the call entered at `mx`**, at a state `m` with the runtime at `σ'`, the pool `T'`, `pool'`, `wp'`, `sc'` and the heap blocks `own`. `ebl`, `kbl`: the blocks that the
call takes.

- `rsp` to `ret`: the frame (RSP `δ` lower), the direction flag, the registers to restore, the return address;
- `rt`, `live`: the runtime; no live block of the entry is gone but those that the call takes and the scratches' lines;
- `ready` to `count`: the pool is set up, and is the entry's where the entry had one;
- `tables`: `gpow`'s tables are built;
- `mem`, `hole`: what may have changed. -/
structure ExecKept [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (cold : Option Nat) (T : Nat) (pool wp tb cell : BitVec 64) (off : Nat) (sc : Scratches) (ebl kbl : List HeapBlock)
    (mx : MachineData) (σ' : RtState) (T' : Nat) (pool' wp' : BitVec 64) (sc' : Scratches) (own : List (BitVec 64 × Nat)) (δ : Nat) (m : MachineData) : Prop where
  rsp : rspOf m = xf mx 0 - BitVec.ofNat 64 δ
  df : m.df = false
  saved : ∀ r ∈ [(Reg64.rbx, 2888), (.r12, 2896), (.r13, 2904), (.r14, 2912), (.r15, 2920), (.rbp, 2928)], WordAt m.dmem (xf mx r.2) 8 (reg mx r.1).toNat
  ret : retOf {m with regs := mx.regs} = retOf mx
  rt : RtAt rt σ' m.dmem
  live : ∀ b ∈ σ.live, 0 < b.2 → b ∉ ebl ++ kbl → b ∉ sc.blocks T → b ∈ σ'.live
  ready : PoolReady σ' T' pool' wp' cell sc' m.dmem
  tbs : sc'.tbs 0 = tb ∧ sc'.off = off
  samePool : cold = none → T' = T ∧ pool' = pool ∧ wp' = wp ∧ sc'.tbs = sc.tbs
  count : ∀ n, cold = some n → T' = n
  inTask : WordAt m.dmem (tb + addrOf inTaskDtpoffLabel) 1 0
  tables : GPowTablesAt σ' m.dmem ∧ ProverAsm.Contract.Layout.TablesBuilt m.dmem
  hole : HoleKept mx m
  mem : SameOutside mx.dmem m.dmem fun p ↦ scratch mx S p ∨ σ.own p ∨ (mx.dmem.get? p).isNone ∨ ReturnW σ tb (poolOf cold T pool wp sc) mx.dmem p ∨
    InRegions ((reg mx .rdi, 296) :: (reg mx .rdx, 296) :: (reg mx .rcx, 24) :: (ebl ++ kbl)) p
  own : OwnOk S mx σ' own

/-- **The columns are views, not copies** (C7.09): a committed column lies in the stack at `q`, at its placement; a virtual column of the Keccak table, which the layout does not place, in a held block
of its own. -/
def Views (own : List (BitVec 64 × Nat)) (W : Witness) (q : BitVec 64) (a : BalanceArgs) : Prop :=
  a.colBufs.length = W.layout.placements.length ∧ a.cols.length = W.layout.placements.length ∧
    ∀ i < a.colBufs.length, match W.layout.placements.getD i none with
      | some p => a.colBufs.getD i 0 = off q (8 * p.index)
      | none => Held own (a.colBufs.getD i 0) (8 * (a.cols.getD i []).length)

/-- **The commitment that the opening takes**, still there: the stack `q` in its `Vec` at 1824, with the words of the specification's stack; the `ProverData`, the out-of-domain claim and the sizes at 2192; their
buffers held. -/
def CommitmentKept (own : List (BitVec 64 × Nat)) (x : ProverAsm.Statement.Input) (W : Witness) (z : List E × E) (mx : MachineData) (q : BitVec 64) (stack : List K) (bufs : DataBufs) (zb : BitVec 64)
    (m : MachineData) : Prop :=
  ProverAsm.Model.OrchA.StackCut stack.toArray W.stack W.layout.stackLog ∧ VecKAt m.dmem (xf mx 1824) q stack ∧ Held own q (8 * stack.length) ∧
    ProverAsm.Contract.Whir.CommittedAt m.dmem (xf mx 2192) bufs W.layout.stackLog x.rho stack zb z.1 z.2 ∧ Held own zb (24 * z.1.length) ∧ (∀ b ∈ dataBlocks bufs m.dmem (xf mx 2192), b ∈ own)

/-- **The call of `prove_balance`** in the run of `prove_execution` entered at `mx`, its code at `cd`. -/
structure BusCall [Host] (cd : Nat) (x : ProverAsm.Statement.Input) (rt : Runtime) (S : Nat) (σ : RtState) (cold : Option Nat) (T : Nat) (pool wp tb cell : BitVec 64) (off : Nat) (sc : Scratches)
    (ebl kbl : List HeapBlock) (mx : MachineData) (W : Witness) (z : List E × E) (ps : ProverAsm.Model.Transcript.ProverState) (σ' : RtState) (T' : Nat) (pool' wp' : BitVec 64) (sc' : Scratches)
    (own : List (BitVec 64 × Nat)) (a : BalanceArgs) (q : BitVec 64) (stack : List K) (bufs : DataBufs) (zb : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Kraken.label! proveBalanceLabel
  ret : retOf st.data = Host.addrOf (cd + (balanceCall + 1))
  start : BusStart x W z ps
  kept : ExecKept rt S σ cold T pool wp tb cell off sc ebl kbl mx σ' T' pool' wp' sc' own 8 st.data
  call : BalanceCall rt (S - 2944) σ' T' pool' wp' tb cell sc' a st.data
  data : a.L = W.layout ∧ a.colsA = W.cols
  views : Views own W q a
  transcript : ProverAsm.Model.Transcript.Holds ps.fs a.ps.sponge ∧ a.ps.proof = ps.proof ∧ a.ps.openings = [] ∧ balancePs st.data = xf mx 960 ∧ ∀ b ∈ a.ps.heap.blocks, b ∈ own
  result : reg st.data .rdi = xf mx 480
  commitment : CommitmentKept own x W z mx q stack bufs zb st.data

/-! ## The rows -/

/-- **A row of `prove_execution`**, on each execution `r` that is at its entry at the place `i`: for each call that `cpu::prove` makes after a run of the executor (`AtProveExecution`), the run comes to `Cut`; or it ends before its build with an error of the
input (`FrontErr`: a read of an unwritten cell, or a witness too large); or an allocation was refused. The premises are those of `prove_execution_ends`,
that all the prover's functions are placed, since the run goes on past the code that `RunCode` names, and that a worker has the stack for the largest job of the leaves (`buildLeaves_sufficient`). -/
def FromExecution [Host] (jobs : List LibSite → Prop) (hi : Nat)
    (Cut : (cd : Nat) → (x : ProverAsm.Statement.Input) → (rt : Runtime) → (S : Nat) → (σ : RtState) → (cold : Option Nat) → (T : Nat) → (pool wp tb cell : BitVec 64) → (off : Nat) → (sc : Scratches) →
      (ebl kbl : List HeapBlock) → (mx : MachineData) → MachineState → Prop) : Prop :=
  ∀ {Block : Type} (C : Callees (EntryTypes RunTrace Block)) (Rel : OnceRel RunTrace Block) (b : ProverX64V3Clmul.Shim.Ctx) (x : ProverAsm.Statement.Input) (tb cell : BitVec 64) (off : Nat)
    (Hm : DataMem → BitVec 64 → Prop) szs secs sp sq sv (Sw So cd : Nat), ProverAsm.Contract.Prove.PlacedCode.RunCode cd → ListPlaced → MorePlaced → ProveLink → LayoutSecs szs secs sp sq sv →
    ProveLibraryDf b.rt b.S Sw So tb cell off → b.rt.budget + 68736 ≤ Sw → ProveModel C Rel x → ∀ σ0 program bl m σ e ks ebl kbl mx cold T pool wp sc,
    AtProveExecution C b tb cell off Hm x σ0 program bl m σ e ks ebl kbl mx cold T pool wp sc →
    ∀ (r : Nat → MachineState) (i : Nat), ProverX64V3Clmul.DispKit.Trace r → r i = ⟨mx, Kraken.label! ProverAsm.Contract.Prove.proveExecutionLabel⟩ → ∃ j, i ≤ j ∧ (Cut cd x b.rt (b.S - 1024) σ cold T pool wp tb cell off sc ebl kbl mx (r j) ∨
      FrontErr (warmHold σ tb T pool wp sc mx.dmem) C b.rt (execStack b) cd σ x program e ks ebl kbl x.rho mx (r j) ∨ ExecRefused jobs cd hi cold r b.rt tb off (r i) (r j))

/-- **C8.01, the bus's inputs** (`cpu/mod.rs`): from the entry of `prove_execution` to its call of `leaf::prove_balance`, over the witness's build, the stack's commitment and the out-of-domain value.

There the machine holds the specification's state where the bus starts (`BusStart`): the witness of the input's execution, and the transcript after the sizes, the root and the out-of-domain value. The call
has the witness's layout and all its columns, as views (`Views`), and the repaired precondition with what the callee needs besides (`BalanceCall`). The commitment, its out-of-domain claim and the stack
are as the opening will take them.

`BalanceCall`'s last clauses come from this state:

- `inputsOff`, for the blocks: the layout's, the columns' and the program's buffers are live blocks, and the pool's blocks are others. The pool's are those that the first dispatch's hold names
  (`warmHold`, from `AtProveExecution.pool`) or, for a cold pool, those that its setup took; a block taken after is none of them, and the program's block is the call's own (`entry`, `bl`);
- `inputsOff`, for the arrays of owners and spans and the columns' slices: they are in the frame of `prove_execution` (`kept.rsp`) or in held blocks, and the image's statics and the threads' storage are
  off the call's stack (`pool.image.held`);
- `inputsGot`: live blocks by `GotSlots` (`kept.rt`), the frame by `GotOffStack` of the entry's runtime;
- `vtablesOff`: `pool.image` (the linked file). `proveImageAll.reads` must name these vtables whole, 48 bytes each, as `commitVtableReads` does for the commitment's; `slots` has only the `call` words of
  `balanceVtables` and `gkrVtables`. The precondition's clauses on whole vtables (`BalancePre`, `VtablesOff`) need the same;
- `bytecode`: the program's `Vec` in `bl`, whose buffer the slice is;
- `hole`: `AtProveExecution.pool` (`WarmBaseAt.hole`) and `kept.hole`.

The ends are the cut, a return with an error of the input before the build, a refused allocation, and, only where the process has no pool yet, an end of the pool's setup. The call is made once, so the run comes to
the cut once. -/
def BusCallInputs [Host] : Prop :=
  FromExecution execJobAllocs balanceCall fun cd x rt S σ cold T pool wp tb cell off sc ebl kbl mx st ↦
    ∃ W z ps σ' T' pool' wp' sc' own a q stack bufs zb, BusCall cd x rt S σ cold T pool wp tb cell off sc ebl kbl mx W z ps σ' T' pool' wp' sc' own a q stack bufs zb st

/-- **C7.09, the columns' views**: the same run to the same call, and of it the columns alone: each committed column of the specification's witness lies in the stack at its placement, each virtual one in a held
block, and the call's blocks, owners and spans are the layout's (`InputsAt`). `BusCallInputs` gives it (`viewHandoff_of`), so the two rows have one proof. -/
def ViewHandoff [Host] : Prop :=
  FromExecution execJobAllocs balanceCall fun _ x _ _ _ _ _ _ _ _ _ _ _ _ _ mx st ↦ st.pc = Kraken.label! proveBalanceLabel ∧
    ∃ (t : LeanVM.Semantics.Execution x.prog) (W : Witness) (own : List (BitVec 64 × Nat)) (a : BalanceArgs) (q : BitVec 64) (stack : List K), x.execution = .ok t ∧ witness? x.prog x.input t = some W ∧
      a.L = W.layout ∧ a.colsA = W.cols ∧ Views own W q a ∧ VecKAt st.data.dmem (xf mx 1824) q stack ∧ ProverAsm.Model.OrchA.StackCut stack.toArray W.stack W.layout.stackLog ∧ a.InputsAt st.data st.data.dmem

theorem viewHandoff_of [Host] (h : BusCallInputs) : ViewHandoff := by
  intro Block C Rel b x tb cell off Hm szs secs sp sq sv Sw So cd h1 h1' h1'' h2 h3 h4 hw h5 σ0 program bl m σ e ks ebl kbl mx cold T pool wp sc h6 r i hr hi
  refine (h C Rel b x tb cell off Hm szs secs sp sq sv Sw So cd h1 h1' h1'' h2 h3 h4 hw h5 σ0 program bl m σ e ks ebl kbl mx cold T pool wp sc h6 r i hr hi).imp fun j h ↦ h.imp_right fun h ↦ h.imp_left ?_
  rintro ⟨W, z, ps, σ', T', pool', wp', sc', own, a, q, stack, bufs, zb, h⟩
  obtain ⟨⟨t, ht, hW⟩, -⟩ := h.start
  exact ⟨h.pc, t, W, own, a, q, stack, ht, hW, h.data.1, h.data.2, h.views, h.commitment.2.1, h.commitment.1, h.call.inputs.inputsAt⟩

/-! ## The checks -/

/-- **The state where the bus starts is an honest run's**, so `prove_balance`'s premise on its data (`HonestBus`) holds at the real call. -/
theorem BusStart.honest {x : ProverAsm.Statement.Input} {W : Witness} {z : List E × E} {ps : ProverAsm.Model.Transcript.ProverState} (h : BusStart x W z ps) : HonestBus W.layout W.cols :=
  let ⟨⟨t, _, hW⟩, _⟩ := h
  ⟨x.prog, x.input, t, W, hW, rfl, rfl⟩

/-- **The stack at `prove_balance`'s call is enough**, from the stack that `prove_execution_ends` asks for. -/
theorem balance_stack [Host] {b : ProverX64V3Clmul.Shim.Ctx} {Sw So : Nat} {tb cell : BitVec 64} {off : Nat} (h : ProveLibraryDf b.rt b.S Sw So tb cell off) : busStack b.rt.budget ≤ b.S - 1024 - 2944 := by
  have := h.build
  unfold busStack
  omega

/-- **Another out-of-domain claim or witness does not fit**: the input has one execution, one witness and one state at the bus. -/
theorem busStart_unique {x : ProverAsm.Statement.Input} {W W' : Witness} {z z' : List E × E} {ps ps' : ProverAsm.Model.Transcript.ProverState} (h : BusStart x W z ps) (h' : BusStart x W' z' ps') :
    W = W' ∧ z = z' ∧ ps = ps' := by
  obtain ⟨⟨t, ht, hW⟩, ho⟩ := h
  obtain ⟨⟨t', ht', hW'⟩, ho'⟩ := h'
  obtain rfl : t = t' := Except.ok.inj (ht.symm.trans ht')
  obtain rfl : W = W' := Option.some.inj (hW.symm.trans hW')
  have := Option.some.inj (ho.symm.trans ho')
  exact ⟨rfl, congrArg Prod.fst this, congrArg Prod.snd this⟩

#guard_axioms viewHandoff_of
#guard_axioms busStart_unique
#guard_axioms BusStart.honest
#guard_axioms balance_stack
#guard_axioms runJob_allocs

end ProverX64V3Clmul.Shim.ProveJoin.Rows
