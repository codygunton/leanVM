import ProverX64V3Clmul.Shim.ExecuteJoin.Texts
import ProverX64V3Clmul.Shim.ProveJoin.Pieces
import ProverAsm.Heavy

/-!
# C11.02: the program at the core call (x86-64)

`start` decodes the input's records and makes the program. C11.02's decoder (`DecodeMappedRecords`) ends at `start`'s return, and C11.06 begins at the entry's return and its cause. Between them is the **core call**: `cpu::prove` in Prove, `execute_with` in Execute. These two texts say what is there:
the program of the input with its bytecode and the sponge's IV, the witness, the public input and, for Prove, the rate.

- **`ProveProgramPrepared`**: each execution of a legal call of Prove comes to the call of `cpu::prove` with the program, or to a return before it, or to an end with a name. If it stands still at the call's return address, it was not there before.
- **`ExecuteProgramPrepared`**: the same for Execute and `execute_with`, and the execution was not at the call's return address before.

The premises and the ends of each are those of C11.06 for the same entry. `PreparedOf.lean` has the proofs.

**Not said**: what the core call does (C11.03, C11.04, C11.09); for Prove, that a return with status 4 has a refused request for memory as its cause (`CauseOfStatus4`); records that spell no input.
-/

namespace ProverX64V3Clmul.Shim.ProveJoin.Rows

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Model.End.Repr (shimRepr)
open ProverAsm.Runtime.Hrk (Seen)
open ProverAsm.Statement.Closed (End NoMemory NotLeft)
open ProverX64V3Clmul.DispKit (BackFrom Trace)
open ProverX64V3Clmul.Shim.ExecuteJoin (AllPlaced AtExit)
open ProverX64V3Clmul.Shim.ProveJoin (Halts1)
open LeanVM LeanVM.Protocol.Verifier

/-- **The program `p` at the address `a` of `d` is the one of the input `x`**: `start` made it from the input's records.

- `bytecode`: its stacked words, which the memory holds (`shimRepr.programAt` in the callee's precondition), are the specification's bytecode of the program;
- `iv`: its stored Fiat-Shamir IV is the one of this bytecode;
- `witness`: its witness entries are the input's. -/
structure ProgramOf (x : Input) (p : ProverAsm.Model.Shim.Program) (d : DataMem) (a : BitVec 64) : Prop where
  made : StartProgram x p
  bytecode : p.stacked.map ProverAsm.Model.Shim.kOf = (bytecodeWords x.prog).toArray
  iv : BytesAt d (a + 184#64) (LeanVM.Protocol.KeccakHash.digestBytes (fiatShamirIv (bytecodeWords x.prog)))
  witness : p.decoded.witness = x.adv.streams

section
variable [Host]

/-- **`cpu::prove` is called at `st`**, by the call of Prove from `b`: it returns to directive 75 of Prove, and RSP is that of Prove's own code. `program`: RSI has the program of the input, and the callee's precondition holds: the witness is in RDX and RCX, the public input in R8, the rate in R9. -/
structure ProveCoreCall (b : Ctx) (x : Input) (st : MachineState) : Prop where
  pc : st.pc = Kraken.label! cpuProveLabel
  ret : retOf st.data = Host.addrOf (b.k + 75)
  rsp : rspOf st.data = b.base
  program : ∃ σ p bl, ProgramOf x p st.data.dmem (reg st.data .rsi) ∧ CpuProvePreGot shimRepr b.rt b.S σ x p bl x.rho st.data

/-- **`execute_with` is called at `st`**, by `cpu::execute::execute` in the call `c` of Execute: it returns to directive 8 of this function, and RSP is below the frames of the two. `program`: as in `ProveCoreCall`; there is no rate, and R9 has the empty `Vec` for the lanes. -/
structure ExecuteCoreCall (c : ExecuteJoin.Call) (st : MachineState) : Prop where
  pc : st.pc = Kraken.label! executeWithLabel
  ret : ∃ ke, Placed ProverX64V3Clmul.Execute.ExecuteExecute.code ke ∧ retOf st.data = Host.addrOf (ke + 8)
  rsp : rspOf st.data = rspOf c.m - BitVec.ofNat 64 (ExecuteJoin.entryFrame + ExecuteJoin.coreFrame)
  program : ∃ σ p bl, ProgramOf c.x p st.data.dmem (reg st.data .rsi) ∧ ExecuteWithPre shimRepr c.rt c.Te σ c.x p bl st.data

/-- C11.02, Prove · **Each execution of a legal call comes to the call of `cpu::prove` with the program of the input; or it returns before, with nothing written but the status; or it is at an end with a name.** The status is 4, as `start` gave no program.

**Before the core call and before that return it was not at the return address of the call**, at whatever RSP, if it stands still from its first place there on (`Halts1`). So do all executions that the join takes: those on the host with data at the return address.

For a rate that is not taken the text also allows a return with status 16. The code makes the core call there too, and `cpu::prove` refuses the rate; but what is proved of the entry's code does not tell this return from one before the call. -/
def ProveProgramPrepared : Prop :=
  ∀ r b x R M t tb off Sw S Sc kp ke V eno, ProveRun r b x R M t tb off Sw S Sc kp ke V eno →
    ∃ n, (Halts1 (retOf b.m0) r → NotLeft r n) ∧ (ProveCoreCall b x (r n) ∨
      (BackFrom b.m0 (r n) ∧ (status (r n).data = 4 ∨ ¬ x.RateOk ∧ status (r n).data = 16) ∧ OutputWritten (r n).data.dmem b.outp 0 0)) ∨
      StopAt r b tb off V eno n

/-- C11.02, Execute · **Each execution of a legal call comes to the call of `execute_with` with the program of the input; or it returns before, with status 4 and nothing else written, after a request for memory in this call that got none; or it is at an end with a name.** Before that place it was not at the return address of the call, at whatever RSP. -/
def ExecuteProgramPrepared : Prop :=
  ∀ c : ExecuteJoin.Call, AllPlaced → c.Legal → ∀ (r : Nat → MachineState) (V : Seen) (e : BitVec 64), Trace r → AtExit c r V e → r 0 = c.start →
    ∃ n, NotLeft r n ∧ (ExecuteCoreCall c (r n) ∨
      (BackFrom c.m (r n) ∧ status (r n).data = 4 ∧ OutputWritten (r n).data.dmem (reg c.m .rsi) 0 0 ∧ NoMemory r 0 n) ∨
      End e r n)

end

end ProverX64V3Clmul.Shim.ProveJoin.Rows
