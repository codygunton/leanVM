module

public import ProverX64V3Clmul.Shim.Contracts
public import ProverAsm.Contract.Prove.Dispatch

/-!
# `cpu::prove`'s contract

`CpuProveSpec`: the contract the entry's walk takes of `cpu::prove` (`Shim/Contracts.lean` describes it with the
entry's other callees'). `cpu::prove` dispatches to the thread pool `E` (`PoolEnv`), so besides its result it writes
what a dispatch writes (`PoolEnv.Writes`).
-/

namespace ProverX64V3Clmul.Shim

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Model.End ProverAsm.Statement
open LeanVM LeanVM.Prover ProverAsm.Model.Orch
open ProverAsm.Contract.Prove (PoolEnv)

@[expose] public section

/-- `cpu::prove(res, &program, witness, len, &public, rate)`'s precondition (RDI, RSI, RDX, RCX,
R8, R9) for the input `x`: the runtime's, a `Program` holding `program` at RSI, its blocks `bl`
live and off the call's stack, the witness slice of `program`'s witness in blocks off the call's
stack (`WitnessIn`), the public input `x.input`, the rate `ρ`; the slot, the program and the public
input apart from the runtime's memory and the call's stack, the slot from the runtime's GOT slots; the
thread pool `E` ready or not yet set up, its bytes off those objects and the program's blocks, the ones
the dispatches write off the witness's. -/
def CpuProvePre [Kraken.Labels] (PR : ProgramRepr) (rt : Runtime) (S : Nat) (σ : RtState)
    (E : PoolEnv) (x : Input) (program : ProverAsm.Model.Shim.Program) (bl : List HeapBlock) (ρ : Nat)
    (m : MachineData) : Prop :=
  let res := reg m .rdi; let pa := reg m .rsi; let pi := reg m .r8
  RtPre rt S σ m ∧ m.df = false ∧ PR.programAt m.dmem pa program bl ∧ (∀ b ∈ bl, b ∈ σ.live) ∧
    (∀ b ∈ bl, ∀ i < b.2, ¬ scratchRet m S (b.1 + BitVec.ofNat 64 i)) ∧
    SliceAt 48 8 PR.witnessElem m.dmem (reg m .rdx).toNat program.decoded.witness ∧
    (∃ wbl, WitnessIn PR m.dmem (reg m .rdx).toNat program.decoded.witness wbl ∧
      ∀ b ∈ wbl, ∀ i < b.2, ¬ scratchRet m S (b.1 + BitVec.ofNat 64 i) ∧
        ¬ E.Writes m.dmem (b.1 + BitVec.ofNat 64 i)) ∧
    (reg m .rcx).toNat = program.decoded.witness.length ∧
    (∀ j < 6, fieldOf m.dmem pi j = (publicInputWords x.input).getD j 0) ∧ (reg m .r9).toNat = ρ ∧
    CallerObjs σ m S [(res, 296), (pa, 216), (pi, 48)] ∧ GotApart res 296 ∧
    E.State S σ m ∧ E.Off S ([(res, 296), (pa, 216), (pi, 48)] ++ bl) σ m m.dmem

/-- `cpu::prove`'s postcondition: the runtime from `σ` to some `σ'`, every live block that is not
empty still live, memory changed in the slot and what the dispatches write (`PoolEnv.Writes`),
`CpuProvePost`. -/
def CpuProvePostM [Kraken.Labels] {Trace Block : Type} (C : Callees (EntryTypes Trace Block))
    (rt : Runtime) (S : Nat) (σ : RtState) (E : PoolEnv) (x : Input)
    (program : ProverAsm.Model.Shim.Program) (ρ : Nat) (m m' : MachineData) : Prop :=
  let res := reg m .rdi
  ∃ σ', RtPostW rt S σ σ' (fun p ↦ InRange res 296 p ∨ E.Writes m.dmem p) m m' ∧ m'.df = false ∧
    KeepsLivePos σ σ' ∧
    CpuProvePost C x program ρ res σ m σ' m'.dmem

/-- **`cpu::prove`'s contract** on the input `x`, the dispatcher's `WORKER_ID` at `cell` and block of
thread-local storage at `tb`, the scratches at offset `off`, for a program `start` returns on `x`
(`StartProgram`): the entry calls it on no other. -/
def CpuProveSpec [Host] {Trace Block : Type} (PR : ProgramRepr)
    (C : Callees (EntryTypes Trace Block)) (rt : Runtime) (S : Nat)
    (cell tb : BitVec 64) (off : Nat) (x : Input) : Prop :=
  ∀ σ (E : PoolEnv) program bl ρ, E.On cell tb off → StartProgram x program →
    SpecOrAlloc (Kraken.label! cpuProveLabel) (CpuProvePre PR rt S σ E x program bl ρ)
    (CpuProvePostM C rt S σ E x program ρ)

end

end ProverX64V3Clmul.Shim
