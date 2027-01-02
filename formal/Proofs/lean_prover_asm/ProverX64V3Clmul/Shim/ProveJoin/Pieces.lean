import ProverX64V3Clmul.Shim.ProveJoin.Rows.Stages
import ProverX64V3Clmul.Shim.ProveJoin.Legal
import ProverX64V3Clmul.Shim.StartK.PNew
import ProverAsm.Heavy

/-!
# The pieces of Prove's end statement

Each piece of `ProveCorrect` is here as one statement with a name. None is a field of a structure.

**All speak of an execution `r` of a legal call (`ProveRun`) that stands still at the return address of the call** (`Halts1`). The end statement is taken at the host that has data there, so this is no loss: it makes "the first return" the same as "a return".

On the way of the proof:

- `ToExecution`: `r` passed the entry of `prove_execution` with what the executor left there (proved, `toExecution`);
- from that entry to the return with the specification's proof: the rows of C8, C9 and C10, and the stretches between them (`Rows/Stages.lean`);
- `FromExecutionReturn`: from there to `cpu::prove`'s return.

On the ends. The contracts say that a function succeeds or fails, and not why:

- `CauseOfRefusal`: where the process ends for want of memory, `r` asked for memory and got none, or it is inside a dispatch;
- `CauseOfStatus4`: a return with status 4 comes after a request for memory that got none;
- `SetupStopNamed`, `SetupStopInExecution`, `RandomStopNamed`: a stop in a setup of the pool, or in a request for random bytes, is one of the ends of the end statement.
-/

namespace ProverX64V3Clmul.Shim.ProveJoin

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement LeanVM.Prover
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Model.End (HeapBlock EntryTypes fieldOf proveBytes)
open ProverAsm.Model.End.Repr (shimRepr)
open ProverAsm.Model.Orch (Callees Execution Blocks)
open ProverAsm.Runtime.Hrk (Seen)
open ProverAsm.Statement.Closed (End NoMemory NotLeft)
open ProverX64V3Clmul.DispKit (BackFrom PoolOwn SetupStopOf TopoOwn)
open ProverX64V3Clmul.Execute.ExecOnce
open ProverX64V3Clmul.Hints (GPowHdr)
open ProverX64V3Clmul.Runtime (MemoryAbort)
open ProverX64V3Clmul.Shim.StartK (StartRefusedAt StartEndlessAt StartBlockedAt)
open ProverAsm.Contract.Bus.Rows ProverX64V3Clmul.Shim.ProveJoin.Rows

/-- **`r` stands still from its first place at the return address `a` on.** -/
def Halts1 (a : Int64) (r : Nat → MachineState) : Prop := ∀ n l, (r n).pc = a → n ≤ l → r l = r n

/-- **`r` comes to an end of the end statement before it leaves the call.** -/
def Ends [Host] (e : BitVec 64) (r : Nat → MachineState) : Prop := ∃ j, NotLeft r j ∧ End e r j

/-- **One execution of a legal call that stands still at the return address**, and no handler of std that ends the process is at that address. -/
structure HaltedRun [Host] (r : Nat → MachineState) (b : Ctx) (x : Input) (R M : BitVec 64 → Prop) (t : Option GPowHdr) (tb : BitVec 64) (off Sw S Sc kp ke : Nat) (V : Seen) (eno : BitVec 64) : Prop where
  run : ProveRun r b x R M t tb off Sw S Sc kp ke V eno
  worker : b.rt.budget + 68736 ≤ Sw
  link : ProveLink
  hole : HoleOff b.rt
  halts : Halts1 (retOf b.m0) r
  apart : ∀ l ∈ stopEntries, retOf b.m0 ≠ Kraken.label! l

/-! ## On the way -/

/-- **The data of `prove_execution`'s call at the place `i`**, on an execution that has called `cpu::prove` with the data `m` and comes to the build: the executor gave the run `e` and the lanes `ks` (`AtProveExecution`), for a model `C` of the executor that the contracts know (`ProveModel`).
`clean`: the run has no error of the input, so `prove_execution` returns with none before its build. -/
structure ExecutionPlace [Host] (r : Nat → MachineState) (b : Ctx) (x : Input) (M : BitVec 64 → Prop) (t : Option GPowHdr) (tb : BitVec 64) (off ke : Nat) (σ : RtState) (program : ProverAsm.Model.Shim.Program) (bl : List HeapBlock) (m : MachineData)
    (C : Callees (EntryTypes RunTrace Unit)) (Rel : OnceRel RunTrace Unit) (σ1 : RtState) (e : Execution (EntryTypes RunTrace Unit)) (ks : Blocks) (ebl kbl : List HeapBlock) (mx : MachineData) (cold : Option Nat) (T : Nat) (pool wp : BitVec 64) (sc : ProverAsm.Statement.Commit.X64.Scratches) (i : Nat) : Prop where
  here : r i = ⟨mx, Kraken.label! proveExecutionLabel⟩
  model : ProveModel C Rel x
  entry : AtProveExecution C b tb (tb + addrOf workerIdDtpoffLabel) off (callMem tb M t) x σ program bl m σ1 e ks ebl kbl mx cold T pool wp sc
  clean : ∀ j, i ≤ j → ¬ FrontErr (warmHold σ1 tb T pool wp sc mx.dmem) C b.rt (execStack b) ke σ1 x program e ks ebl kbl x.rho mx (r j)

/-- **The entry of `prove_execution` on the same execution** (proved, `toExecution` in `ToExecution.lean`). An execution that comes to the build's start passed the entry of `prove_execution` after its call of `cpu::prove`. -/
def ToExecution : Prop := ∀ [Host], ∀ r b x R M t tb off Sw S Sc kp ke V eno, HaltedRun r b x R M t tb off Sw S Sc kp ke V eno → ∀ i c σ program bl m z, BuildPlace r b x R M t tb off kp ke i c σ program bl m z →
  ∃ C Rel σ1 e ks ebl kbl mx cold T pool wp sc q, c ≤ q ∧ ExecutionPlace r b x M t tb off ke σ program bl m C Rel σ1 e ks ebl kbl mx cold T pool wp sc q

/-- **`prove_execution` has returned at the place `j`, with the result of the specification** (`ExecutionDone`, C11.09), on the call of Prove from `b`. -/
def DoneAt [Host] (r : Nat → MachineState) (b : Ctx) (x : Input) (tb : BitVec 64) (off : Nat) (σ1 : RtState) (ebl kbl : List HeapBlock) (mx : MachineData) (cold : Option Nat) (T : Nat) (pool wp : BitVec 64) (sc : ProverAsm.Statement.Commit.X64.Scratches) (j : Nat) : Prop :=
  ExecutionDone x b.rt (b.S - 1024) σ1 cold T pool wp tb (tb + addrOf workerIdDtpoffLabel) off sc ebl kbl mx (r j)

/-- **`cpu::prove`, called with the data `m`, came back in the state `f` with the specification's proof**, or with the error of a grind where the specification's prover makes none. `C`: a model of the callees whose result this is. -/
def CoreProof [Host] (b : Ctx) (tb : BitVec 64) (off : Nat) (M : BitVec 64 → Prop) (t : Option GPowHdr) (x : Input) (σ : RtState) (program : ProverAsm.Model.Shim.Program) (m : MachineData) (f : MachineState) : Prop :=
  BackFrom m f ∧ ∃ C : Callees (EntryTypes RunTrace Unit),
    ((∃ bytes, proveBytes C x.prog x.input program program.decoded.witness x.rho = .ok bytes ∧ x.proof = some bytes) ∨ proveBytes C x.prog x.input program program.decoded.witness x.rho = .error .grindFailed ∧ x.proof = none) ∧
    CpuSharedRet (publishVocab tb off σ m m.dmem) C b.rt b.S (callMine b.S m) x program x.rho σ (callMem tb M t m.dmem) m f.data

/-- **Open: from `prove_execution`'s return to `cpu::prove`'s.** That code moves the result and frees the run and the lanes. It asks for no memory, so there is no other end. -/
def FromExecutionReturn : Prop := ∀ [Host], ∀ r b x R M t tb off Sw S Sc kp ke V eno, HaltedRun r b x R M t tb off Sw S Sc kp ke V eno → ∀ i c σ program bl m, CallPlace r b tb off R M t x i c σ program bl m →
  ∀ C Rel σ1 e ks ebl kbl mx cold T pool wp sc q, c ≤ q → ExecutionPlace r b x M t tb off ke σ program bl m C Rel σ1 e ks ebl kbl mx cold T pool wp sc q →
  ∀ j, q ≤ j → DoneAt r b x tb off σ1 ebl kbl mx cold T pool wp sc j → ∃ f, j ≤ f ∧ CoreProof b tb off M t x σ program m (r f)

/-! ## The ends -/

/-- **Open: the cause of an end for want of memory.** For a refused allocation it is a request of `r` that got none, or `r` is inside a dispatch. For the C library's own end (`LibAbort`), which `transform` and
the opening have, the end statement has no case outside of the pool's setup: `End.taskMemory` asks for a handler of Rust. So this premise can not be proved until `End` names that end. -/
def CauseOfRefusal : Prop := ∀ [Host], ∀ r b x R M t tb off Sw S Sc kp ke V eno, HaltedRun r b x R M t tb off Sw S Sc kp ke V eno → ∀ n, NotLeft r n → MemoryAbort (r n) → Ends eno r

/-- **Open: the cause of the status 4.** -/
def CauseOfStatus4 : Prop := ∀ [Host], ∀ r b x R M t tb off Sw S Sc kp ke V eno, HaltedRun r b x R M t tb off Sw S Sc kp ke V eno → ∀ n, NotLeft r n → BackFrom b.m0 (r n) → status (r n).data = 4 → NoMemory r 0 n

/-- **Open: a stop in a setup of the pool, up to the build.** The setup is one that `r` itself calls. -/
def SetupStopNamed : Prop := ∀ [Host], ∀ r b x R M t tb off Sw S Sc kp ke V eno, HaltedRun r b x R M t tb off Sw S Sc kp ke V eno →
  ∀ n, SetupStopOf (TopoOwn r b.rt tb) (PoolOwn r b.rt tb off) b.rt tb off ⟨b.m0, Host.addrOf b.k⟩ (r n) → Ends eno r

/-- **Open: a stop in a setup of the pool that `prove_execution` makes.** `OwnEnd.other`: `r` made the call of the setup and has returned from it, and is later in a state that is also an end of a setup. Then `r` may go on to the return. -/
def SetupStopInExecution : Prop := ∀ [Host], ∀ r b x R M t tb off Sw S Sc kp ke V eno, HaltedRun r b x R M t tb off Sw S Sc kp ke V eno → ∀ i c σ program bl m, CallPlace r b tb off R M t x i c σ program bl m →
  ∀ C Rel σ1 e ks ebl kbl mx cold T pool wp sc q, c ≤ q → ExecutionPlace r b x M t tb off ke σ program bl m C Rel σ1 e ks ebl kbl mx cold T pool wp sc q → cold.isSome →
  ∀ n, q ≤ n → TopoOwn r b.rt tb (r n) ∨ PoolOwn r b.rt tb off (r n) → Ends eno r ∨ ∃ j, q ≤ j ∧ DoneAt r b x tb off σ1 ebl kbl mx cold T pool wp sc j

/-- **Open: a stop in a request for random bytes.** -/
def RandomStopNamed : Prop := ∀ [Host], ∀ r b x R M t tb off Sw S Sc kp ke V eno, HaltedRun r b x R M t tb off Sw S Sc kp ke V eno →
  ∀ n, StartRefusedAt b V eno r n ∨ StartEndlessAt b eno r n ∨ StartBlockedAt b r n → Ends eno r

/-! ## The process at the return -/

/-- **The process at Prove's return, with what it has of the memory**: as in `ProveReturned`, and two things more: the kept bytes are bytes that were kept, or the C library's, or not mapped (`grow`); and so is each new heap block (`new`). -/
def ProcessGrown [Host] (b : Ctx) (tb : BitVec 64) (off : Nat) (M : BitVec 64 → Prop) (t : Option GPowHdr) (m : MachineData) : Prop :=
  ∃ σ M' t', RtAt b.rt σ m.dmem ∧ (∀ q, σ.own q → LateByte b tb M t q) ∧ KeptState σ tb off M' t' m ∧ (∀ c ∈ b.σ₀.live, ¬ ProverAsm.Runtime.Meets (sharedMem tb M t) c → c ∈ σ.live) ∧
    (∀ q, KeptByte σ tb M' t' q → KeptByte b.σ₀ tb M t q ∨ LateByte b tb M t q) ∧ ∀ c ∈ σ.live, c ∈ b.σ₀.live ∨ ∀ q, InRange c.1 c.2 q → LateByte b tb M t q

/-- **Open: the process keeps no byte that was the caller's.** Each return of Prove has `ProcessGrown`. `LateKept` has `new` for the returns after the build; nothing has `grow` for Prove yet. Execute has both (`RightReturn`). -/
def ReturnGrows : Prop := ∀ [Host], ∀ r b x R M t tb off Sw S Sc kp ke V eno, HaltedRun r b x R M t tb off Sw S Sc kp ke V eno → ∀ n, ProveReturned b tb off M t (r n) → ProcessGrown b tb off M t (r n).data

end ProverX64V3Clmul.Shim.ProveJoin
