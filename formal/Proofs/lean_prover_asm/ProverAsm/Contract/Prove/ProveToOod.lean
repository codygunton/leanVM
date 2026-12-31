module

public import ProverX64V3Clmul.Runtime.DispKit.LibDf
public import ProverAsm.Contract.Prove.ProveLibraryDf
public import ProverAsm.Contract.Prove.FirstCall
public import ProverAsm.Contract.Prove.RunSizesOf
public import ProverAsm.Contract.Prove.ToOod
public import ProverAsm.Contract.Prove.RunLibs
import all ProverAsm.Contract.Prove.FirstCall
import ProverX64V3Clmul.Shim.Drop.Prog.Spec
import ProverAsm.Heavy

/-!
# `leanvm_prover_prove` from its entry to the end of `ood_sample`

**`prove_to_ood`**: a legal call of `leanvm_prover_prove`, from its entry through `start`, `cpu::prove`, `execute_with`
and `prove_execution` to the end of `ood_sample` (directive 3748 of `prove_execution`), whether or not the pool is set
up at the entry. **`prove_to_ood_first`**: the first call in a process, whose state the loaded image gives. The pieces
are `prove_to_execution_k` and `prove_execution_to_ood_shared`; no walk is done again.

**One list of premises**, in groups:

| group | what it says | who gives it |
| --- | --- | --- |
| `ListPlaced`, `MorePlaced`, `Placed` | the functions are in the text, Prove at `b.k` | the check of the linked file |
| `ProveLink`, `LayoutSecs` | facts on the linked file that `LinkOk` does not have | the check of the linked file |
| `LoadedImage`, `ProcessStart` | the file in memory, the statics' first values | the loader, the process's start |
| `ProveLibrary` | the contracts of the library, at one stack | the runtime's contracts |
| `ProveInput` | the arguments, the stack, the heap | the caller |
| `LegalCall` | the last two groups in one, for a later call | the end of the call before (open), the caller |
| `StartSpecK`, `ExecuteOnceShared` | the contracts of `start` and of `execute_once` | their proofs |
| `ProveModel` | what the executor's model gives | the executor's meaning |

No premise is one that an earlier stage gives: the state at `prove_execution`'s entry, the sizes of the run
(`runSizes_of`), the places of the caller's objects (`callerPlaces_of`) and the ready statics (`readyCall_first`) are
proved.

**The ends** are `ProveOodEnd`'s.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open ProverAsm.Model.End.Repr (CallShape callRepr)
open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Layout ProverAsm.Contract.Prove
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Build.X64 (gPowInitVtableLabel)
open ProverAsm.Commit.X64.Keep (jobStack commitStack stack_eqs)
open ProverAsm.Contract.Prove.PlacedCode (RunCode ListPlaced MorePlaced runCode)
open ProverAsm.Model.End (HeapBlock EntryTypes)
open ProverAsm.Model.End.Repr (shimRepr)
open ProverAsm.Model.Orch (Execution Blocks Callees)
open NativeRustc.ElfWitness (Sizes FlatSec)
open ProverX64V3Clmul.Shim (StartProgram CpuProvePreGot frameSize)
open ProverX64V3Clmul.Shim.StartK (StartSpecK startWrites)
open ProverX64V3Clmul.Shim.ProveExec (hF)
open ProverX64V3Clmul.Shim.CpuProve (AtCall)
open LeanVM LeanVM.Prover LeanVM.Parameters

@[expose] public section

/-! ## The premises -/

/-- **The linked file's part for the run up to the end of the build**, that `LinkOk` does not have: the read-only data
that the build and a pool's threads read are apart (`BuildLink`), and std's path error is not at the address `0`. -/
structure BuildRunLink [Kraken.Labels] : Prop where
  build : BuildLink
  path : addrOf hrkPathError ≠ 0

/-- **The linked file's part for the run into the commitment**: `BuildRunLink`, the read-only data that the
commitment's jobs read are apart (`CommitLink`), and the vtables of the claims' and of `TABLES`' `Once` do not wrap
around. -/
structure ProveLink [Kraken.Labels] : Prop extends BuildRunLink where
  commit : CommitLink
  claim : NoWrap (addrOf claimOnceVtableLabel) (vtableCallMut + 8)
  gPow : NoWrap (addrOf gPowInitVtableLabel) 40

/-- **The library**, with `S` bytes of stack below Prove's frame and `Sw` for a worker: its contracts at the budget
`rt.budget`, each function's return with the direction flag kept, and the stacks. `once`: the stack `So` of
`execute_once`. -/
structure ProveLibrary [Host] (rt : Runtime) (S Sw So : Nat) (tb cell : BitVec 64) (off : Nat) : Prop where
  contracts : RuntimeContracts rt rt.budget Sw tb cell off
  df : DfKept
  build : rt.budget + 128448 ≤ S
  layout : 2 * rt.budget + 9936 ≤ S
  once : So + 1696 ≤ S
  worker : rt.budget + 51888 ≤ Sw

/-- **`ProveLibrary` gives the library without `DfKept`**, on a host where every step keeps the direction flag. -/
theorem ProveLibrary.toDf [Host] {rt : Runtime} {S Sw So off : Nat} {tb cell : BitVec 64} (B : ProveLibrary rt S Sw So tb cell off) :
    ProveLibraryDf rt S Sw So tb cell off :=
  ⟨B.contracts, .of_contracts B.df B.contracts, B.build, B.layout, B.once, B.worker⟩

/-- **What the executor's model gives** for the input `x`: each run of `execute_with` is one of `execute_once`'s
(`OnceRuns`), and a run that it returns has the rows and the counters of a run of the machine, with fewer than `2^60`
accesses. -/
structure ProveModel {Block : Type} (C : Callees (EntryTypes RunTrace Block)) (Rel : OnceRel RunTrace Block)
    (x : ProverAsm.Statement.Input) : Prop where
  once : ∀ program, OnceRuns C Rel x program
  known : ∀ program e ks, StartProgram x program →
    C.executeWith program program.decoded.witness (x.input.word0, x.input.word1) = (.ok e, ks) → RunKnown e program ks
  span : ∀ program e ks, StartProgram x program →
    C.executeWith program program.decoded.witness (x.input.word0, x.input.word1) = (.ok e, ks) →
      ∀ g buf cap L inputs, (argsOf e g program ks buf cap L inputs).run.span < 2 ^ 60

/-- **The memory that the prover's calls share** in one call of Prove, once `start` has built `TABLES` in the memory
`d`: `M`, that a call holds at Prove's entry, `TABLES`' buffers, the statics, and `TABLE`'s if it is built (`t`). -/
abbrev callMem [Kraken.Labels] (tb : BitVec 64) (M : BitVec 64 → Prop) (t : Option ProverX64V3Clmul.Hints.GPowHdr)
    (d : DataMem) : BitVec 64 → Prop :=
  sharedMem tb (withTables M d) t

/-- **A legal call of `leanvm_prover_prove`** at the entry `b`, first or later, with the pool set up or not. `M` is what
the earlier calls left to the prover's statics (`ReadyCall`): data memory, off the image (`safe`), off the call's
objects (`apart`) and off `KEYS`. `R` is the input's areas. -/
structure LegalCall [Host] (b : ProverX64V3Clmul.Shim.Ctx) (x : ProverAsm.Statement.Input) (R : BitVec 64 → Prop)
    (tb cell : BitVec 64)
    (off : Nat) (M : BitVec 64 → Prop) (t : Option ProverX64V3Clmul.Hints.GPowHdr) : Prop where
  hyp : ProverX64V3Clmul.Shim.EntryHyp b x R
  image : CallImage proveImageAll b.σ₀ tb off (frameSize + b.S) 1 R b.buf b.cap b.m0
  hole : HoleUnmapped b.m0.dmem
  ready : ReadyCall b.σ₀ tb cell off M t b.m0.dmem
  safe : MemSafe proveImageAll b.σ₀ M
  mapped : ∀ p, M p → (b.m0.dmem.get? p).isSome
  cellEq : cell = tb + addrOf workerIdDtpoffLabel
  inputHole : ∀ p, R p → ¬ InHole p
  apart : ∀ q, HeldMem b.σ₀ (sharedMem tb M t) q → ¬ CallByte (frameSize + b.S) 1 R b.buf b.cap b.m0 q
  keys : ∀ p, M p → ¬ InRange (ProverX64V3Clmul.Shim.StartK.keysCell tb) 24 p
  inputMapped : ∀ p, R p → (b.m0.dmem.get? p).isSome
  live : StackOffLive b.σ₀ (b.base - BitVec.ofNat 64 b.S) (b.S + frameSize + 8)

/-! ## The ends -/

/-- **`cpu::prove`'s entry in the call**: `start` made `program` from the input, with its blocks `bl`; the runtime is at
`σ` and the state is `m`. -/
structure AtProve [CallShape] [Host] (b : ProverX64V3Clmul.Shim.Ctx) (tb cell : BitVec 64) (off : Nat) (Hm : DataMem → BitVec 64 →
    Prop) (x : ProverAsm.Statement.Input) (σ : RtState)
    (program : ProverAsm.Model.Shim.Program) (bl : List HeapBlock) (m : MachineData) : Prop where
  made : StartProgram x program
  pre : CpuProvePreGot callRepr b.rt b.S σ x program bl x.rho m
  shared : SharedCall callRepr tb cell off b.σ₀ b.m0 (Hm m.dmem) b.S σ
    program bl m
  places : CallerPlaces b.S σ m

/-- **`prove_execution`'s entry in the call**, after `AtProve`: `execute_with` gave the run `e` and the lanes `ks`, with
their blocks `ebl` and `kbl`; the runtime is at `σ1` and the state is `mx`; and the pool there is `pool`, set up or not
(`cold`). -/
structure AtProveExecution [CallShape] [Host] {Block : Type} (C : Callees (EntryTypes RunTrace Block))
    (b : ProverX64V3Clmul.Shim.Ctx) (tb cell : BitVec 64)
    (off : Nat) (Hm : DataMem → BitVec 64 → Prop) (x : ProverAsm.Statement.Input) (σ : RtState)
    (program : ProverAsm.Model.Shim.Program)
    (bl : List HeapBlock) (m : MachineData) (σ1 : RtState) (e : Execution (EntryTypes RunTrace Block)) (ks : Blocks)
    (ebl kbl : List HeapBlock) (mx : MachineData) (cold : Option Nat) (T : Nat) (pool wp : BitVec 64)
    (sc : Scratches) : Prop where
  prove : AtProve b tb cell off Hm x σ program bl m
  ran : C.executeWith program program.decoded.witness (x.input.word0, x.input.word1) = (.ok e, ks)
  entry : ∃ H, SharedEntry (runRepr Block) b.rt tb cell off b.σ₀ b.m0
    (fun p ↦ callMine b.S m p ∨ HeldMem σ (Hm m.dmem) p) σ m (b.S - 1024) σ1 H x program bl e ks ebl kbl
    x.rho mx
  call : AtCall (fun d ↦ ∃ T, TopologyAt T d) m bl (ebl ++ kbl) mx
  tables : TablesBuilt mx.dmem
  sizes : RunSizes mx
  pool : WarmBaseAt cold σ1 mx tb off (b.S - 1024) 0 (fun _ ↦ False) 0 0 T pool wp cell sc

/-- The stack of the callees of `prove_execution`, below its frame. -/
abbrev execStack (b : ProverX64V3Clmul.Shim.Ctx) : Nat := b.S - 3968

/-- **`ProveOodEnd` for any causes `Lc` of a stop in `layout_of`.** **The ends of the run** from Prove's entry `b`, with `prove_execution` at `cd`:

- `ood`: the end of `ood_sample`, with the commitment to the witness of this run's build (`OodOf`);
- `front`: an error of `prove_execution` before its build (`FrontErr`);
- `stop`: a stop of `prove_execution`, by its stage (`ProveStopOf Lc`);
- `ran`: `cpu::prove`'s return to Prove, after an error of `execute_with`;
- `final`: Prove's return with an error of the input, or a failed allocation (`FinalK`). -/
inductive ProveOodEndOf [CallShape] [Host] (Lc : ProverAsm.Contract.Prove.EntryImage.LayoutEnds) {Block : Type} (C : Callees (EntryTypes RunTrace Block)) (b : ProverX64V3Clmul.Shim.Ctx)
    (tb cell : BitVec 64)
    (off cd : Nat) (Hm : DataMem → BitVec 64 → Prop) (x : ProverAsm.Statement.Input) (st : MachineState) : Prop
  | ood {σ program bl m σ1 e ks ebl kbl mx cold T pool wp sc}
      (at_ : AtProveExecution C b tb cell off Hm x σ program bl m σ1 e ks ebl kbl mx cold T pool wp sc)
      (pc : st.pc = Host.addrOf (cd + 3748))
      (ood : OodOf cold b.rt (execStack b + 8) σ1 T pool wp cell tb off sc e program ks
        (LeanVM.Protocol.Verifier.fiatShamirIv (program.stacked.map ProverAsm.Model.Shim.kOf).toList)
        (publicInputDigest x.input) mx st.data)
  | front {σ program bl m σ1 e ks ebl kbl mx cold T pool wp sc}
      (at_ : AtProveExecution C b tb cell off Hm x σ program bl m σ1 e ks ebl kbl mx cold T pool wp sc)
      (err : FrontErr (warmHold σ1 tb T pool wp sc mx.dmem) C b.rt (execStack b) cd σ1 x program e ks ebl kbl x.rho mx
        st)
  | stop {σ program bl m σ1 e ks ebl kbl mx cold T pool wp sc}
      (at_ : AtProveExecution C b tb cell off Hm x σ program bl m σ1 e ks ebl kbl mx cold T pool wp sc)
      (stop : ProveStopOf Lc b.rt (execStack b) (b.rt.budget + 8) tb off cd (BuiltAt cold b.rt (execStack b + 8) σ1 T pool wp
        cell tb off sc e program ks
        (LeanVM.Protocol.Verifier.fiatShamirIv (program.stacked.map ProverAsm.Model.Shim.kOf).toList)
        (publicInputDigest x.input) mx) mx st)
  | ran {σ program bl m} (at_ : AtProve b tb cell off Hm x σ program bl m) (pc : st.pc = retOf m)
      (rsp : rspOf st.data = rspOf m + 8#64)
      (post : ∃ σ' H', CallPost b.rt b.S σ σ' (fun p ↦ InRange (reg m .rdi) 296 p ∨
          HeldMem σ (Hm m.dmem) p) (fun p ↦ False ∨ HeldMem σ (Hm m.dmem) p) m st.data ∧
        st.data.df = false ∧
        (readyVocab tb cell off b.σ₀ b.m0).Sh.At σ' st.data.dmem H')
  | final (end_ : FinalK C b tb x st)

/-- **The ends of the run** from Prove's entry `b`, with `prove_execution` at `cd`:

- `ood`: the end of `ood_sample`, with the commitment to the witness of this run's build (`OodOf`);
- `front`: an error of `prove_execution` before its build (`FrontErr`);
- `stop`: a stop of `prove_execution`, by its stage (`ProveStop`);
- `ran`: `cpu::prove`'s return to Prove, after an error of `execute_with`;
- `final`: Prove's return with an error of the input, or a failed allocation (`FinalK`). -/
inductive ProveOodEnd [CallShape] [Host] {Block : Type} (C : Callees (EntryTypes RunTrace Block)) (b : ProverX64V3Clmul.Shim.Ctx)
    (tb cell : BitVec 64)
    (off cd : Nat) (Hm : DataMem → BitVec 64 → Prop) (x : ProverAsm.Statement.Input) (st : MachineState) : Prop
  | ood {σ program bl m σ1 e ks ebl kbl mx cold T pool wp sc}
      (at_ : AtProveExecution C b tb cell off Hm x σ program bl m σ1 e ks ebl kbl mx cold T pool wp sc)
      (pc : st.pc = Host.addrOf (cd + 3748))
      (ood : OodOf cold b.rt (execStack b + 8) σ1 T pool wp cell tb off sc e program ks
        (LeanVM.Protocol.Verifier.fiatShamirIv (program.stacked.map ProverAsm.Model.Shim.kOf).toList)
        (publicInputDigest x.input) mx st.data)
  | front {σ program bl m σ1 e ks ebl kbl mx cold T pool wp sc}
      (at_ : AtProveExecution C b tb cell off Hm x σ program bl m σ1 e ks ebl kbl mx cold T pool wp sc)
      (err : FrontErr (warmHold σ1 tb T pool wp sc mx.dmem) C b.rt (execStack b) cd σ1 x program e ks ebl kbl x.rho mx
        st)
  | stop {σ program bl m σ1 e ks ebl kbl mx cold T pool wp sc}
      (at_ : AtProveExecution C b tb cell off Hm x σ program bl m σ1 e ks ebl kbl mx cold T pool wp sc)
      (stop : ProveStop b.rt (execStack b) (b.rt.budget + 8) tb off cd (BuiltAt cold b.rt (execStack b + 8) σ1 T pool wp
        cell tb off sc e program ks
        (LeanVM.Protocol.Verifier.fiatShamirIv (program.stacked.map ProverAsm.Model.Shim.kOf).toList)
        (publicInputDigest x.input) mx) mx st)
  | ran {σ program bl m} (at_ : AtProve b tb cell off Hm x σ program bl m) (pc : st.pc = retOf m)
      (rsp : rspOf st.data = rspOf m + 8#64)
      (post : ∃ σ' H', CallPost b.rt b.S σ σ' (fun p ↦ InRange (reg m .rdi) 296 p ∨
          HeldMem σ (Hm m.dmem) p) (fun p ↦ False ∨ HeldMem σ (Hm m.dmem) p) m st.data ∧
        st.data.df = false ∧
        (readyVocab tb cell off b.σ₀ b.m0).Sh.At σ' st.data.dmem H')
  | final (end_ : FinalK C b tb x st)

/-- `ProveOodEndOf` gives `ProveOodEnd`. -/
theorem ProveOodEndOf.main [CallShape] [Host] {Block : Type} {C : Callees (EntryTypes RunTrace Block)} {b : ProverX64V3Clmul.Shim.Ctx}
    {tb cell : BitVec 64}
    {off cd : Nat} {Hm : DataMem → BitVec 64 → Prop} {x : ProverAsm.Statement.Input} {st : MachineState} (h : ProveOodEndOf ProverAsm.Contract.Prove.EntryImage.LayoutCause C b tb cell off cd Hm x st) :
    ProveOodEnd C b tb cell off cd Hm x st := by
  cases h with
  | ood at_ pc ood => exact .ood at_ pc ood
  | front at_ err => exact .front at_ err
  | stop at_ stop => exact .stop at_ stop.main
  | ran at_ pc rsp post => exact .ran at_ pc rsp post
  | final end_ => exact .final end_

section
variable [Host] {b : ProverX64V3Clmul.Shim.Ctx} {x : ProverAsm.Statement.Input} {R : BitVec 64 → Prop}
    {tb cell : BitVec 64} {off Sw So cd : Nat}
  {Hm : DataMem → BitVec 64 → Prop} {M : BitVec 64 → Prop} {t : Option ProverX64V3Clmul.Hints.GPowHdr}
  {Block : Type} {C : Callees (EntryTypes RunTrace Block)} {Rel : OnceRel RunTrace Block}
  {szs : Sizes} {secs : List (FlatSec Instr ConstExpr)} {sp sq sv : FlatSec Instr ConstExpr}

/-- The function at place `i` of the list's functions of `isa`. -/
private theorem isa_placed (h : ListPlaced) (i : Nat) {l : String} {F : Program}
    (hi : ProverAsm.Statement.X64.isaFns[i]? = some (l, F)) : ∃ k, Placed F k :=
  h (l, F) (List.mem_flatten.mpr ⟨ProverAsm.Statement.X64.isaFns, by simp [ProverAsm.Statement.X64.proverDirs],
    List.mem_of_getElem? hi⟩)

/-- **`prove_execution_ends` for any causes `Lc` of a stop in `layout_of`** that have a failed allocation. -/
theorem prove_execution_ends_causes_on [CallShape] {Lc : ProverAsm.Contract.Prove.EntryImage.LayoutEnds} (hLc : ProverAsm.Contract.Prove.EntryImage.HasAlloc Lc) (K : RunCode cd) (L : ProveLink) (E : LayoutSecs szs secs sp sq sv)
    (B : ProveLibraryDf b.rt b.S Sw So tb cell off) (X : ProveModel C Rel x) {σ : RtState}
    {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {m : MachineData} (A : AtProve b tb cell off Hm x σ
    program bl m)
    {st : MachineState} (h : AtExecution C (runRepr Block) b.rt tb cell off b.σ₀ b.m0
      (Hm m.dmem) σ m b.S (b.S - 1024) x program bl x.rho st) (hb : TablesBuilt st.data.dmem) :
    Eventually (step1 Host.exe) (ProveOodEndOf Lc C b tb cell off cd Hm x) st := by
  obtain ⟨hpc, σ1, H, e, ks, ebl, kbl, hran, he, hc⟩ := h
  obtain ⟨mx, pc⟩ := st
  obtain rfl : pc = Host.addrOf cd := hpc.trans (K.main.label (j := 0) rfl)
  have h1 := B.build
  have h2 := B.layout
  have hP : hF.P = 2936 := rfl
  have hS : b.S - 1024 = execStack b + hF.P + 8 := by
    show b.S - 1024 = b.S - 3968 + hF.P + 8
    omega
  have hS8 : execStack b = b.S - 3968 := rfl
  obtain ⟨-, e2, -, e4⟩ := stack_eqs b.rt.budget
  have hpre := he.1
  have hlive : ∀ y ∈ bl, NoWrap y.1 y.2 := fun y hy ↦
    (hpre.1.1.2.2.1.2.2 y (hpre.1.2.2.2.2.2.1 y (by simp [hy]))).2.1
  obtain ⟨prog, κ, img, steps, hrun⟩ := X.known program e ks A.made hran
  have hz : RunSizes mx := runSizes_of hrun hpre.1.2.2.1 hlive hpre.1.2.2.2.1
  obtain ⟨hL, hM, hC, hstk⟩ := he.caller A.pre hc (by omega) (by omega) A.places hz
  have ht := he.topology hc.known
  have he' := he
  rw [hS] at he' hL hstk
  have hlib := contracts_up B.contracts.1 (Nat.le_refl _)
  obtain ⟨cold, T, pool, wp, sc, hW, hrun'⟩ := prove_execution_to_ood_shared_causes_on hLc (C := C) K he' A.shared.image
      A.shared.writes
    A.shared.hole ht hb L.build L.path (by omega) hlib.2.2.2.2.2.2.2.2.1
    (LayoutCall.of_run K (LayoutLib.of_contracts B.contracts.1 (Nat.le_add_right _ 176)) E (by omega) (by omega) (by
    omega)
      (by omega))
    (ColdLibsDf.of_contracts B.contracts B.df (by omega) B.worker) L.commit L.claim B.contracts
    (by have := B.worker; omega) (by omega) B.df.bcmp hstk hL hM hC hrun (X.span program e ks A.made
    hran)
  have hA : AtProveExecution C b tb cell off Hm x σ program bl m σ1 e ks ebl kbl mx cold T pool wp sc :=
    ⟨A, hran, ⟨H, he⟩, hc, hb, hz, by rw [hS]; exact hW⟩
  refine hrun'.mono fun st h ↦ ?_
  rcases h with ⟨hpc, h⟩ | h | h
  · exact .ood hA hpc h
  · exact .front hA h
  · exact .stop hA h

/-- **`prove_execution_ends_causes_on` for the C entry's program** (`shimRepr`). -/
theorem prove_execution_ends_causes {Lc : ProverAsm.Contract.Prove.EntryImage.LayoutEnds} (hLc : ProverAsm.Contract.Prove.EntryImage.HasAlloc Lc) (K : RunCode cd) (L : ProveLink) (E : LayoutSecs szs secs sp sq sv)
    (B : ProveLibraryDf b.rt b.S Sw So tb cell off) (X : ProveModel C Rel x) {σ : RtState}
    {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {m : MachineData} (A : AtProve b tb cell off Hm x σ
    program bl m)
    {st : MachineState} (h : AtExecution C (runRepr Block) b.rt tb cell off b.σ₀ b.m0
      (Hm m.dmem) σ m b.S (b.S - 1024) x program bl x.rho st) (hb : TablesBuilt st.data.dmem) :
    Eventually (step1 Host.exe) (ProveOodEndOf Lc C b tb cell off cd Hm x) st :=
  prove_execution_ends_causes_on hLc K L E B X A h hb

/-- **From `prove_execution`'s entry in the call to the end of `ood_sample`.** -/
theorem prove_execution_ends_on [CallShape] (K : RunCode cd) (L : ProveLink) (E : LayoutSecs szs secs sp sq sv)
    (B : ProveLibraryDf b.rt b.S Sw So tb cell off) (X : ProveModel C Rel x) {σ : RtState}
    {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {m : MachineData} (A : AtProve b tb cell off Hm x σ
    program bl m)
    {st : MachineState} (h : AtExecution C (runRepr Block) b.rt tb cell off b.σ₀ b.m0
      (Hm m.dmem) σ m b.S (b.S - 1024) x program bl x.rho st) (hb : TablesBuilt st.data.dmem) :
    Eventually (step1 Host.exe) (ProveOodEnd C b tb cell off cd Hm x) st :=
  (prove_execution_ends_causes_on ProverAsm.Contract.Prove.EntryImage.hasAlloc_cause K L E B X A h hb).mono fun _ ↦ ProveOodEndOf.main

/-- **`prove_execution_ends_on` for the C entry's program** (`shimRepr`). -/
theorem prove_execution_ends (K : RunCode cd) (L : ProveLink) (E : LayoutSecs szs secs sp sq sv)
    (B : ProveLibraryDf b.rt b.S Sw So tb cell off) (X : ProveModel C Rel x) {σ : RtState}
    {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {m : MachineData} (A : AtProve b tb cell off Hm x σ
    program bl m)
    {st : MachineState} (h : AtExecution C (runRepr Block) b.rt tb cell off b.σ₀ b.m0
      (Hm m.dmem) σ m b.S (b.S - 1024) x program bl x.rho st) (hb : TablesBuilt st.data.dmem) :
    Eventually (step1 Host.exe) (ProveOodEnd C b tb cell off cd Hm x) st :=
  prove_execution_ends_on K L E B X A h hb

/-- **`prove_to_ood` for any causes `Lc` of a stop in `layout_of`** that have a failed allocation. -/
theorem prove_to_ood_causes
    -- The placed code.
    {Lc : ProverAsm.Contract.Prove.EntryImage.LayoutEnds} (hLc : ProverAsm.Contract.Prove.EntryImage.HasAlloc Lc) (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k)
    (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    -- The linked file.
    (L : ProveLink) (E : LayoutSecs szs secs sp sq sv)
    -- The library.
    (B : ProveLibraryDf b.rt b.S Sw So tb cell off)
    -- The state at the call, with the input.
    (I : LegalCall b x R tb cell off M t)
    -- The contracts of `start` and of `execute_once`, and the executor's model.
    (hstart : StartSpecK shimRepr b.rt b.S (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb)
    (hone : ∀ σ program bl m, SharedCall shimRepr tb cell off b.σ₀ b.m0 (callMem tb M t m.dmem) b.S σ program bl m →
      ExecuteOnceShared (readyVocab tb cell off b.σ₀ b.m0) shimRepr Rel (runRepr Block) b.rt So x
        (fun p ↦ callMine b.S m p ∨ HeldMem σ (callMem tb M t m.dmem) p) σ m)
    (X : ProveModel C Rel x) :
    Eventually (step1 Host.exe) (ProveOodEndOf Lc C b tb cell off cd (callMem tb M t) x) ⟨b.m0, Host.addrOf b.k⟩ := by
  have K := runCode hl hm hcd
  have h1 := B.build
  have h2 := B.once
  have hlib := contracts_up B.contracts.1 (show b.rt.budget ≤ b.S - 1024 by omega)
  have hlib' := contracts_up B.contracts.1 (show b.rt.budget ≤ b.S by omega)
  have hlib0 := contracts_up B.contracts.1 (Nat.le_refl _)
  obtain ⟨kd, hkd⟩ := isa_placed hl 31 rfl
  obtain ⟨kh, hkh⟩ := isa_placed hl 19 rfl
  have hdrop := ProverX64V3Clmul.Shim.Drop.Prog.programDrop_spec (S := b.S) shimRepr hkd hkh
    hlib0.2.2.2.2.2.2.2.2.1 (by omega)
  refine (prove_to_execution_run (C := C) (XR := runRepr Block) (Rel := Rel) (So := So) (Sc := b.S - 1024) K I.hyp
    I.image I.hole I.ready I.safe I.mapped I.cellEq I.inputHole I.apart hp hstart L.path I.keys I.inputMapped I.live
    hlib'.2.2.2.2.2.2.2.2.1 hdrop X.once hone hlib.1 hlib.2.2.2.2.2.2.2.2.1 (by omega) (by omega)).bind fun st h ↦ ?_
  rcases h with ⟨σ, program, bl, m, a1, a2, a3, a4, h | ⟨r1, r2, r3⟩⟩ | h
  · exact prove_execution_ends_causes hLc K L E B X ⟨a1, a2, a3, a4⟩ h.1 h.2
  · exact .done _ (.ran ⟨a1, a2, a3, a4⟩ r1 r2 r3)
  · exact .done _ (.final h)

/-- **`leanvm_prover_prove` from its entry to the end of `ood_sample`**, for each legal call. The groups of premises are
the table's in the module's text; `ProveOodEnd` has the ends. -/
theorem prove_to_ood
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k)
    (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    -- The linked file.
    (L : ProveLink) (E : LayoutSecs szs secs sp sq sv)
    -- The library.
    (B : ProveLibraryDf b.rt b.S Sw So tb cell off)
    -- The state at the call, with the input.
    (I : LegalCall b x R tb cell off M t)
    -- The contracts of `start` and of `execute_once`, and the executor's model.
    (hstart : StartSpecK shimRepr b.rt b.S (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb)
    (hone : ∀ σ program bl m, SharedCall shimRepr tb cell off b.σ₀ b.m0 (callMem tb M t m.dmem) b.S σ program bl m →
      ExecuteOnceShared (readyVocab tb cell off b.σ₀ b.m0) shimRepr Rel (runRepr Block) b.rt So x
        (fun p ↦ callMine b.S m p ∨ HeldMem σ (callMem tb M t m.dmem) p) σ m)
    (X : ProveModel C Rel x) :
    Eventually (step1 Host.exe) (ProveOodEnd C b tb cell off cd (callMem tb M t) x) ⟨b.m0, Host.addrOf b.k⟩ :=
  (prove_to_ood_causes ProverAsm.Contract.Prove.EntryImage.hasAlloc_cause hl hm hp hcd L E B I hstart hone X).mono fun _ ↦ ProveOodEndOf.main

/-- **The first call in a process is legal.** -/
theorem legalCall_first (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k)
    (hn : NoWrap (addrOf gPowInitVtableLabel) 40)
    (hI : LoadedImage proveImageAll b.σ₀ tb off (frameSize + b.S) 1 R b.buf b.cap b.m0)
    (hP : ProcessStart b.σ₀ tb off b.m0.dmem) (I : ProveInput b x R) :
    LegalCall b x (InMem R b.m0.dmem) tb (tb + addrOf workerIdDtpoffLabel) off
      (OwnThread tb (tb + addrOf workerIdDtpoffLabel) off) none where
  hyp := entryHyp_first hp hI hn I
  image := callImage_mapped hI.callImage
  hole := I.hole
  ready := readyCall_first hI hP
  safe := ownThread_safe hI proveImageAll_statics
  mapped _ hp := (ownThread_off hI proveImageAll_statics hp).1
  cellEq := rfl
  inputHole _ hp := hole_isSome I.hole hp.2
  apart _ hq hc := shared_off_first hI hq (hc.imp_left And.left)
  keys := keys_off_first hI
  inputMapped _ hp := hp.2
  live := I.live

/-- **`prove_to_ood_first` for any causes `Lc` of a stop in `layout_of`** that have a failed allocation. -/
theorem prove_to_ood_first_causes
    -- The placed code.
    {Lc : ProverAsm.Contract.Prove.EntryImage.LayoutEnds} (hLc : ProverAsm.Contract.Prove.EntryImage.HasAlloc Lc) (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k)
    (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    -- The linked file.
    (L : ProveLink) (E : LayoutSecs szs secs sp sq sv)
    -- The library.
    (B : ProveLibraryDf b.rt b.S Sw So tb (tb + addrOf workerIdDtpoffLabel) off)
    -- The first state of the process.
    (hI : LoadedImage proveImageAll b.σ₀ tb off (frameSize + b.S) 1 R b.buf b.cap b.m0)
    (hP : ProcessStart b.σ₀ tb off b.m0.dmem)
    -- The input.
    (I : ProveInput b x R)
    -- The contracts of `start` and of `execute_once`, and the executor's model.
    (hstart : StartSpecK shimRepr b.rt b.S (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb)
    (hone : ∀ σ program bl m, SharedCall shimRepr tb (tb + addrOf workerIdDtpoffLabel) off b.σ₀ b.m0
    (callMem tb (OwnThread tb (tb + addrOf workerIdDtpoffLabel) off) none m.dmem) b.S σ program bl m →
      ExecuteOnceShared (readyVocab tb (tb + addrOf workerIdDtpoffLabel) off b.σ₀ b.m0) shimRepr Rel (runRepr Block)
          b.rt So x
        (fun p ↦ callMine b.S m p ∨ HeldMem σ (callMem tb (OwnThread tb (tb + addrOf workerIdDtpoffLabel) off) none
            m.dmem) p) σ m)
    (X : ProveModel C Rel x) :
    Eventually (step1 Host.exe) (ProveOodEndOf Lc C b tb (tb + addrOf workerIdDtpoffLabel) off cd
        (callMem tb (OwnThread tb (tb + addrOf workerIdDtpoffLabel) off) none) x) ⟨b.m0, Host.addrOf b.k⟩ :=
  prove_to_ood_causes hLc hl hm hp hcd L E B (legalCall_first hp L.gPow hI hP I) hstart hone X

/-- **The first call of `leanvm_prover_prove` in a process, from its entry to the end of `ood_sample`**
(`prove_to_ood`). Its state is given by the loaded image and the process's start. -/
theorem prove_to_ood_first
    -- The placed code.
    (hl : ListPlaced) (hm : MorePlaced) (hp : Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code b.k)
    (hcd : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd)
    -- The linked file.
    (L : ProveLink) (E : LayoutSecs szs secs sp sq sv)
    -- The library.
    (B : ProveLibraryDf b.rt b.S Sw So tb (tb + addrOf workerIdDtpoffLabel) off)
    -- The first state of the process.
    (hI : LoadedImage proveImageAll b.σ₀ tb off (frameSize + b.S) 1 R b.buf b.cap b.m0)
    (hP : ProcessStart b.σ₀ tb off b.m0.dmem)
    -- The input.
    (I : ProveInput b x R)
    -- The contracts of `start` and of `execute_once`, and the executor's model.
    (hstart : StartSpecK shimRepr b.rt b.S (ProverAsm.Statement.TranscriptTier.InRegions (startWrites tb)) tb)
    (hone : ∀ σ program bl m, SharedCall shimRepr tb (tb + addrOf workerIdDtpoffLabel) off b.σ₀ b.m0
    (callMem tb (OwnThread tb (tb + addrOf workerIdDtpoffLabel) off) none m.dmem) b.S σ program bl m →
      ExecuteOnceShared (readyVocab tb (tb + addrOf workerIdDtpoffLabel) off b.σ₀ b.m0) shimRepr Rel (runRepr Block)
          b.rt So x
        (fun p ↦ callMine b.S m p ∨ HeldMem σ (callMem tb (OwnThread tb (tb + addrOf workerIdDtpoffLabel) off) none
            m.dmem) p) σ m)
    (X : ProveModel C Rel x) :
    Eventually (step1 Host.exe) (ProveOodEnd C b tb (tb + addrOf workerIdDtpoffLabel) off cd
        (callMem tb (OwnThread tb (tb + addrOf workerIdDtpoffLabel) off) none) x) ⟨b.m0, Host.addrOf b.k⟩ :=
  (prove_to_ood_first_causes ProverAsm.Contract.Prove.EntryImage.hasAlloc_cause hl hm hp hcd L E B hI hP I hstart hone X).mono fun _ ↦ ProveOodEndOf.main

end

end

#guard_axioms prove_execution_ends
#guard_axioms prove_execution_ends_causes
#guard_axioms prove_to_ood
#guard_axioms prove_to_ood_causes
#guard_axioms legalCall_first
#guard_axioms prove_to_ood_first
#guard_axioms prove_to_ood_first_causes

end ProverAsm.Contract.Prove.EntryImage
