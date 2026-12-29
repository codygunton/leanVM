module

public import ProverAsm.Contract.Prove.ExecuteShared
import ProverAsm.Heavy

/-!
# `execute_once` with the shared memory: the one executor contract that `execute_with` asks

`execute::execute_with` (`execute.rs:790`) calls `execute_once` with segments. If a segment's check fails (`None`), it
truncates the lanes to their length at the call and calls `execute_once` again, without segments.

- `ExecuteOnceShared`: the contract, in the words of `ExecuteWithShared` (`Contract/Prove/ExecuteShared.lean`). It is
wider than `execute_with`'s in two parts, each for the second call: the `Vec` is empty with any capacity, and its buffer
  (`vecBlock 200`) may be written and freed.
- `OnceRuns`: what `execute_with`'s run is, from the results `R` of `execute_once`. `R` is a relation, since a run with
  segments is one of more than one that the model allows (the tiling, the trace).
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Prove ProverAsm.Model.End ProverAsm.Statement
open ProverX64V3Clmul.Shim
open LeanVM LeanVM.Prover ProverAsm.Model.Orch

@[expose] public section

section
variable (Trace Block : Type)

/-- The results that `execute_once` may give for a program, with segments or not: `None`, a run or an error, and the
lanes. -/
abbrev OnceRel : Type :=
  ProverAsm.Model.Shim.Program → Bool →
    Except (EntryTypes Trace Block).ExecError (Option (Execution (EntryTypes Trace Block))) → Blocks → Prop

end

/-- `execute::execute_once`. -/
def executeOnceLabel : Label :=
  "_RNvNtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu7execute12execute_once"

section
variable {Trace Block : Type}

/-- **`execute_with`'s run is the first call's, or the second's if the first is `None`**; the second call is never
`None` (`expect`'s panic). -/
structure OnceRuns (C : Callees (EntryTypes Trace Block)) (R : OnceRel Trace Block) (x : Input)
    (program : ProverAsm.Model.Shim.Program) : Prop where
  ok : ∀ e ks, R program true (.ok (some e)) ks →
    C.executeWith program program.decoded.witness (x.input.word0, x.input.word1) = (.ok e, ks)
  err : ∀ e ks, R program true (.error e) ks →
    C.executeWith program program.decoded.witness (x.input.word0, x.input.word1) = (.error e, ks)
  rerunOk : ∀ e ks ks0, R program true (.ok none) ks0 → R program false (.ok (some e)) ks →
    C.executeWith program program.decoded.witness (x.input.word0, x.input.word1) = (.ok e, ks)
  rerunErr : ∀ e ks ks0, R program true (.ok none) ks0 → R program false (.error e) ks →
    C.executeWith program program.decoded.witness (x.input.word0, x.input.word1) = (.error e, ks)
  serial : ∀ ks, ¬ R program false (.ok none) ks

/-- **What `execute_once`'s slot at `a` holds** for the result `o`, in the blocks `bl`: `None` (the niche `-1`), an
error (the niche `-2`, `ExecError` from word `1`) or the run. -/
def OnceSlot (XR : ExecRepr Trace Block) (d : DataMem) (a : BitVec 64) (bl : List HeapBlock) :
    Except (EntryTypes Trace Block).ExecError (Option (Execution (EntryTypes Trace Block))) → Prop
  | .ok none => fieldOf d a 0 = 2 ^ 64 - 1 ∧ bl = []
  | .ok (some e) => fieldOf d a 0 ≠ 2 ^ 64 - 1 ∧ fieldOf d a 0 ≠ 2 ^ 64 - 2 ∧ XR.execAt d a e bl
  | .error e => fieldOf d a 0 = 2 ^ 64 - 2 ∧
    ResultAt (fun e : (EntryTypes Trace Block).ExecError ↦ e.pc)
      (fun e : (EntryTypes Trace Block).ExecError ↦ e.fault)
      (fun k ↦ fieldOf d a (k + 1)) d (.error (.execution e)) bl

/-- The buffer of the `Vec` of lanes at a call of `execute_once`. -/
def onceBuf [Kraken.Labels] (m : MachineData) : List HeapBlock :=
  vecBlock 200 (fieldOf m.dmem (reg m .r9) 0) (fieldOf m.dmem (reg m .r9) 1)

/-- What a call of `execute_once` writes: the slot (RDI), the `Vec` (R9) and the flag's byte. -/
def onceWr [Kraken.Labels] (m : MachineData) : List HeapBlock :=
  [(reg m .rdi, 296), (reg m .r9, 24), (rspOf m + 8#64, 1)]

/-- The program and the public input. -/
def onceRd [Kraken.Labels] (m : MachineData) : List HeapBlock := [(reg m .rsi, 216), (reg m .r8, 48)]

/-- `execute_once(slot, &program, witness, len, &public, &mut lanes, segments)`'s precondition (RDI, RSI, RDX, RCX, R8,
R9, the flag in the byte at `8(%rsp)`): `ExecuteWithPre`'s arguments, the `Vec` of length `0` with any capacity, its
buffer not null, 8-byte aligned, live; what the call writes apart from each other and from what it reads; the program's
and the witness's blocks off what it writes and off the `Vec`'s buffer; the program off the runtime's GOT slots; the
shared memory `H`; `SegCall`, and `SegReads` for the program and the public input; the call's stack and the `Vec` have no `SrcByte` of
`m0` (`notSrc`), so no live block has a byte of them.

`align`: the code stores its frame's vectors with aligned moves (179548, `vmovaps %xmm0, 112(%rsp)`), and the set-ups of
`TOPOLOGY` and `POOL` and `drain` ask the same of their calls. That the program is `start`'s on `x`, so that each hint's
`pc` lies in the program, is no clause: `PR.only (StartProgram x)` says it (`ProgramRepr.only`). -/
structure ExecuteOncePre [Kraken.Labels] (V : ExecVocab) (Z : BitVec 64 → Prop) (σ0 : RtState) (m0 : MachineData)
    (PR : ProgramRepr) (rt : Runtime) (S : Nat) (σ : RtState) (H : BitVec 64 → Prop) (x : Input)
    (program : ProverAsm.Model.Shim.Program) (bl : List HeapBlock) (seg : Bool) (m : MachineData) : Prop where
  rt : RtPre rt S σ m
  df : m.df = false
  align : (rspOf m).toNat % 16 = 8
  prog : PR.programAt m.dmem (reg m .rsi) program bl
  blLive : ∀ b ∈ bl, b ∈ σ.live
  blOff : ∀ b ∈ bl, ∀ i < b.2, ¬ scratchRet m S (b.1 + BitVec.ofNat 64 i) ∧
    ∀ o ∈ onceWr m ++ onceBuf m, ¬ InRange o.1 o.2 (b.1 + BitVec.ofNat 64 i)
  slice : SliceAt 48 8 PR.witnessElem m.dmem (reg m .rdx).toNat program.decoded.witness
  len : (reg m .rcx).toNat = program.decoded.witness.length
  pub : ∀ j < 6, fieldOf m.dmem (reg m .r8) j = (publicInputWords x.input).getD j 0
  len0 : fieldOf m.dmem (reg m .r9) 2 = 0
  cap : 200 * fieldOf m.dmem (reg m .r9) 0 < 2 ^ 63
  ptr : BitVec.ofNat 64 (fieldOf m.dmem (reg m .r9) 1) ≠ 0 ∧
    (BitVec.ofNat 64 (fieldOf m.dmem (reg m .r9) 1)).toNat % 8 = 0
  buf : ∀ b ∈ onceBuf m, b ∈ σ.live ∧ ¬ Meets H b ∧ ∀ i < b.2, ¬ scratchRet m S (b.1 + BitVec.ofNat 64 i) ∧
    ∀ o ∈ onceWr m ++ onceRd m, ¬ InRange o.1 o.2 (b.1 + BitVec.ofNat 64 i)
  flag : ProverAsm.Runtime.WordAt m.dmem (rspOf m + 8#64) 1 seg.toNat
  objs : CallerObjs σ m S (onceWr m ++ onceRd m)
  apart : (onceWr m).Pairwise fun o o' ↦ Apart o.1 o.2 o'.1 o'.2
  apartRd : ∀ o ∈ onceWr m, ∀ o' ∈ onceRd m, Apart o.1 o.2 o'.1 o'.2
  got : ∀ o ∈ onceWr m, GotApart o.1 o.2
  progGot : GotApart (reg m .rsi) 216
  shared : SharedAt V S σ H (onceWr m ++ onceRd m) m
  inputs : InputsOff PR H (fun p ↦ ∃ o ∈ onceWr m ++ onceBuf m, InRange o.1 o.2 p) S σ program bl m
  run : SegCall Z σ0 m0 S (onceWr m) σ m
  reads : SegReads Z σ0 m0 (onceRd m)
  held : HeldIn Z σ0 m0 σ H
  notSrc : ∀ q, scratchRet m S q ∨ InRange (reg m .r9) 24 q → ¬ SrcByte σ0 m0 q

/-- `execute_once`'s postcondition: `SharedStep`, the slot, the `Vec` and its buffer written, the buffer and the named
blocks of the shared memory perhaps freed; a result `o` with lanes `ks` that `R` allows, in the slot and in the `Vec`;
each of their blocks live, and from `Source` (a buffer that the call keeps is from the buffer that it got). -/
def ExecuteOncePost [Kraken.Labels] (V : ExecVocab) (R : OnceRel Trace Block) (XR : ExecRepr Trace Block) (rt : Runtime)
    (S : Nat) (σ : RtState) (H : BitVec 64 → Prop) (program : ProverAsm.Model.Shim.Program) (seg : Bool)
    (m m' : MachineData) : Prop :=
  ∃ σ' H', SharedStep V rt S σ σ' H H'
      (fun p ↦ InRange (reg m .rdi) 296 p ∨ InRange (reg m .r9) 24 p ∨ ∃ b ∈ onceBuf m, InRange b.1 b.2 p)
      (fun b ↦ b ∈ onceBuf m ∨ V.frees σ m.dmem H b) m m' ∧
    ∃ o ks ebl kbl, R program seg o ks ∧ XR.vecAt m'.dmem (reg m .r9) ks kbl ∧
      HandedOut σ m (fun b ↦ b ∈ onceBuf m ∨ V.frees σ m.dmem H b) σ' H' (ebl ++ kbl) ∧
      OnceSlot XR m'.dmem (reg m .rdi) ebl o ∧ ((∃ e, o = .ok (some e)) → ∃ T, TopologyAt T m'.dmem)

/-- `SpecOrAlloc` with the stops `Stp` in the place of `AtAllocFailure`. -/
def SpecOrStop [Host] (Stp : MachineState → Prop) (entry : Int64) (P : MachineData → Prop)
    (Q : MachineData → MachineData → Prop) : Prop :=
  ∀ m, P m → Eventually (step1 Host.exe)
    (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Q m st.data) ∨ Stp st) ⟨m, entry⟩

/-- **`execute_once`'s contract** for its calls in the run from `m0`, with the stops `Stp`: the call returns with the
postcondition, or the run reaches a state in `Stp`. `Stp` is `AtAllocFailure` where `TOPOLOGY` and `POOL` are set up; in
a process with no pool it also has the stops of their set-ups (`SetupStop`), which are no allocation failures. -/
def ExecuteOnceSharedIn [Host] (Stp : MachineState → Prop) (V : ExecVocab) (PR : ProgramRepr) (R : OnceRel Trace Block)
    (XR : ExecRepr Trace Block) (rt : Runtime) (S : Nat) (x : Input) (Z : BitVec 64 → Prop) (σ0 : RtState)
    (m0 : MachineData) : Prop :=
  ∀ σ H program bl seg, SpecOrStop Stp (Kraken.label! executeOnceLabel)
    (ExecuteOncePre V Z σ0 m0 PR rt S σ H x program bl seg) (ExecuteOncePost V R XR rt S σ H program seg)

/-- **`execute_once`'s contract** for its calls in the run from `m0`: the only stop is the failure of an allocation. -/
def ExecuteOnceShared [Host] (V : ExecVocab) (PR : ProgramRepr) (R : OnceRel Trace Block) (XR : ExecRepr Trace Block)
    (rt : Runtime) (S : Nat) (x : Input) (Z : BitVec 64 → Prop) (σ0 : RtState) (m0 : MachineData) : Prop :=
  ∀ σ H program bl seg, SpecOrAlloc (Kraken.label! executeOnceLabel)
    (ExecuteOncePre V Z σ0 m0 PR rt S σ H x program bl seg) (ExecuteOncePost V R XR rt S σ H program seg)

end

end

public section

/-- With `AtAllocFailure` as the only stop, `ExecuteOnceSharedIn` is `ExecuteOnceShared`. -/
theorem executeOnceSharedIn_alloc {Trace Block : Type} [Host] {V : ExecVocab} {PR : ProgramRepr}
    {R : OnceRel Trace Block}
    {XR : ExecRepr Trace Block} {rt : Runtime} {S : Nat} {x : Input} {Z : BitVec 64 → Prop} {σ0 : RtState}
    {m0 : MachineData} : ExecuteOnceSharedIn AtAllocFailure V PR R XR rt S x Z σ0 m0 ↔
      ExecuteOnceShared V PR R XR rt S x Z σ0 m0 := .rfl

end

end ProverAsm.Contract.Prove.EntryImage
