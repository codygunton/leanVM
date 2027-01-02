module

public import ProverX64V3Clmul.Execute.ExecOnce.SegCutsAtRun
public import ProverX64V3Clmul.Execute.ExecOnce.OnceTied
public import ProverX64V3Clmul.Execute.ExecOnce.OnceTotal
public import ProverX64V3Clmul.Execute.ExecOnce.TightKit
public import ProverX64V3Clmul.Execute.SegRun.Top.OnceRuns
public import ProverX64V3Clmul.Execute.SegRun.Top.PoolCall
public import ProverAsm.Contract.Prove.DispatchShared
public import ProverX64V3Clmul.Execute.ExecOnce.WitnessBlocks
public import ProverX64V3Clmul.Execute.SegRun.Top.SegCuts
import ProverAsm.Contract.Prove.HoldShared
import ProverAsm.Heavy

/-!
# `execute_once`'s call of `segments::run` with all that it has (x86-64)

`RunCall` does not say how the call's kit reads the rows and the Keccak states, so the walks' postconditions in it do not either. It also leaves out facts of the call that the run has.

- **`SeedCallAt`**: `RunCall`, and: the arguments and the return address, `TABLES` as before, the pool with the exact write set of a dispatch, and the kit (`KitAt`). `SeedCallAt.held`: the kit's `Held` is
  `RowsHeld`;
- **`WideCall`**: the call's precondition with all of the caller's shared reads and with the write set by the entry's pool (`SeedCallAt.wide`; `SeedCallIn.elems`: the witness in its elements' own blocks);
- `tables_from`, `eoReadsOf_same`: `TABLES` and the shared reads at the call, from what the walk to it knows.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open ProverAsm.Model.End.Repr (CallShape callRepr)
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement (Input ValidInput)
open ProverAsm.Statement.TranscriptTier (Region InRegions VecHdr VecHdrAt)
open ProverAsm.Model.End
open ProverAsm.Model.Execute (WalkState Plan)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Orch (Blocks Execution)
open ProverAsm.Model.Segments (toExecution RunSteps run0 startMem)
open ProverAsm.Model.Trace (Emit RowSet)
open ProverX64V3Clmul.Execute.ExecuteExecuteOnce (code)
open ProverX64V3Clmul.Execute.WalkMem (fixedKit rowsHeld WalkW lanesBytes)
open LeanVM.Semantics (LeanIsaProgram)

open ProverAsm.Model.Execute (planNew)
open ProverAsm.Contract.Layout (TablesBuilt)
open ProverAsm.Statement.Build.X64 (gPowTablesLabel gPowBlocks GPowTablesAt)

@[expose] public section

/-- **The registers at a call of the interpreter**, for the call `f` of `execute_once`: the stack is the frame's base, and the five arguments are the result's place, the plan, the memory, the run and the
lanes' `Vec`. -/
def SeedArgsAt [Kraken.Labels] (f : Call) (m : MachineData) : Prop :=
  rspOf m = f.fr.base ∧ reg m .rdi = f.fr.base + 216#64 ∧ reg m .rsi = f.fr.base + 600#64 ∧ reg m .rdx = f.fr.base + 1496#64 ∧ reg m .rcx = f.fr.base + 808#64 ∧ reg m .r8 = f.vec

/-- **The kit of a call `c` of `segments::run`**: it reads the rows and the Keccak states as they are in memory (`tightKit`), its shared reads `R` are some of those of the call `f` of `execute_once`
(`eoReadsOf`, the witness in the blocks `wb`), few together, and the plan's buffers `pb` are live and none of the objects' blocks. -/
def KitAt [WalkMem.SitesLaw] [Kraken.Labels] (f : Call) (wb : List Region) (c : SegRun.Top.Ctx) : Prop :=
  ∃ (pb : List Region) (R : BitVec 64 → Prop), c.K = tightKit R ∧ SegWalk.NoLong R ∧ (∀ q, R q → eoReadsOf f wb pb q) ∧ ∀ b ∈ pb, b ∈ c.σ0.live ∧ b ∉ c.bl0

/-- **The precondition of the call `c` for the shared reads `R`**, and for each write set of the dispatches in `G`. -/
def WideAt [Host] (c : SegRun.Top.Ctx) (G R : BitVec 64 → Prop) : Prop :=
  ∀ W : BitVec 64 → Prop, (∀ q, W q → G q) → SegRunPre (fixedKit R rowsHeld) (topoEnv W) c.rt c.S c.σ0 c.plan c.prog c.threads c.x0 c.es0 c.bl0 c.tb0 c.m0

/-- **The precondition of the call `c` with all shared reads of the call `f` of `execute_once`** (`eoReadsOf`), the witness in the blocks `wb` and the plan's buffers `pb` live, and with the write set that the entry of `f` gives (`DispatchWr`),
for each pool `P` that memory shows there. -/
def WideCall [Host] (f : Call) (wb : List Region) (tb : BitVec 64) (off : Nat) (c : SegRun.Top.Ctx) : Prop :=
  ∃ pb : List Region, (∀ b ∈ pb, b ∈ c.σ0.live ∧ b ∉ c.bl0) ∧ ∀ P : PoolSt, P.At f.σ tb (tb + addrOf workerIdDtpoffLabel) off f.m0.dmem →
    SegRunPre (fixedKit (eoReadsOf f wb pb) rowsHeld) (topoEnv (DispatchWr f.σ tb P f.m0.dmem c.threads)) c.rt c.S c.σ0 c.plan c.prog c.threads c.x0 c.es0 c.bl0 c.tb0 c.m0

/-- **`RunCall` with all that the call has at its entry.** -/
structure SeedCallAt [CallShape] [Host] (rt' : Runtime) (tb : BitVec 64) (off S k' ks : Nat) (x : Input) (program : ProverAsm.Model.Shim.Program) (σ : RtState) (m : MachineData) (c : SegRun.Top.Ctx) : Prop
    extends RunCall rt' tb off S ks x program m c where
  args : SeedArgsAt (callOf rt' (S + segRunFrame) σ program m) c.m0
  /-- The return address: directive 1230 of `execute_once`. -/
  ret : retOf c.m0 = Host.addrOf (k' + 1230)
  /-- `isa::g_pow`'s `TABLES` are built, with the bytes that they have at `m`. -/
  tables : GPowTablesAt c.σ0 c.m0.dmem ∧ ProverAsm.Runtime.WordAt c.m0.dmem (addrOf gPowTablesLabel + 48#64) 4 0 ∧
    ∀ q, InRange (addrOf gPowTablesLabel) 56 q ∨ InRegions (gPowBlocks m.dmem) q → c.m0.dmem.get? q = m.dmem.get? q
  env : ∃ W, c.E = topoEnv W
  /-- The pool there, set up or not; the environment lets a dispatch write exactly what a dispatch of that pool writes. -/
  pool : SegRun.Top.PoolCall c (tb + addrOf workerIdDtpoffLabel) off 0
  kit : ∃ wb, ProverX64V3Clmul.Shim.WitnessIn callRepr m.dmem (reg m .rdx).toNat program.decoded.witness wb ∧ KitAt (callOf rt' (S + segRunFrame) σ program m) wb c
  /-- The same call with all shared reads of `execute_once`'s, for some blocks `wb` among ones that hold the witness, and the write set of its entry's pool. -/
  wide : ∃ wb, (∃ wb', ProverX64V3Clmul.Shim.WitnessIn callRepr m.dmem (reg m .rdx).toNat program.decoded.witness wb' ∧ ∀ b ∈ wb, b ∈ wb') ∧ WideCall (callOf rt' (S + segRunFrame) σ program m) wb tb off c

/-- **`SeedCallAt`, and where the witness's elements own their blocks (`OwnElems`, for the shared memory `H`), the same with exactly these blocks.** So the kit's reads are the statement's (`eoReads`). -/
structure SeedCallIn [CallShape] [Host] (rt' : Runtime) (tb : BitVec 64) (off S k' ks : Nat) (x : Input) (program : ProverAsm.Model.Shim.Program) (σ : RtState) (H : BitVec 64 → Prop) (m : MachineData) (c : SegRun.Top.Ctx) : Prop
    extends SeedCallAt rt' tb off S k' ks x program σ m c where
  elems : OwnElems σ H m program → WideCall (callOf rt' (S + segRunFrame) σ program m) (ProverAsm.Model.End.elemsBlocks m.dmem (reg m .rdx) 0 program.decoded.witness.length) tb off c

end

public section

/-- The shared reads are the same for two calls with one frame and one program. -/
theorem eoReadsOf_same [Kraken.Labels] {c c' : Call} {wb pb : List Region} (hf : c'.fr.base = c.fr.base) (hpr : c'.prog = c.prog)
    (hb : ProverAsm.Model.End.programBlocks c'.m0.dmem c'.prog = ProverAsm.Model.End.programBlocks c.m0.dmem c.prog) : eoReadsOf c' wb pb = eoReadsOf c wb pb := by
  funext q
  unfold eoReadsOf callerBlksOf
  rw [hb, hpr, hf]

/-- **`TABLES` at a state of the walk**, for a shared memory `H` at `m` with the `TABLES` that were built in `w0`: they are there, built, with the bytes that they have at `m`. -/
theorem tables_from [Host] {tb cell : BitVec 64} {off : Nat} {σs σ r : RtState} {ms m : MachineData} {w0 w d : DataMem} {H Hq : BitVec 64 → Prop}
    {h0 : HistPre (onceVocab tb cell off σs ms w0).whole σ H m (· ∈ onceBuf m)} (h : (callVocab tb cell off σs ms w0 σ H m h0 w).Sh.At r d Hq)
    (hm : TablesKept w0 σ m.dmem H) (ht : ProverAsm.Runtime.WordAt m.dmem (addrOf gPowTablesLabel + 48#64) 4 0) (hb : TablesBuilt w0) :
    GPowTablesAt r d ∧ ProverAsm.Runtime.WordAt d (addrOf gPowTablesLabel + 48#64) 4 0 ∧
      ∀ q, InRange (addrOf gPowTablesLabel) 56 q ∨ InRegions (gPowBlocks m.dmem) q → d.get? q = m.dmem.get? q := by
  obtain ⟨⟨H1, ⟨hr, hk⟩, -, -, -⟩, -, -⟩ := h
  have ha := (hk.1 hb).1
  have hc := (hm.1 hb).1
  obtain ⟨M, t, hv, -⟩ := vocab_iff.1 hr
  have e : gPowBlocks m.dmem = gPowBlocks w0 := gPowBlocks_same fun i hi ↦ (hc _ (.inl (inRange_offset hi))).2
  have same : ∀ q, TablesMem m.dmem q → d.get? q = m.dmem.get? q := fun q hq ↦ by
    have hq' : TablesMem w0 q := hq.imp_right fun h ↦ e ▸ h
    exact (ha q hq').2.trans (hc q hq').2.symm
  refine ⟨hv.ready.tables, ht.of_agree fun i hi ↦ same _ (.inl ?_), same⟩
  rw [show (48#64 : BitVec 64) = BitVec.ofNat 64 48 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact inRange_offset (by omega)

section
variable [Host] {rt : Runtime} {tb : BitVec 64} {off S k ks : Nat} {x : Input} {program : ProverAsm.Model.Shim.Program} {σ : RtState} {m : MachineData} {c : SegRun.Top.Ctx}

/-- **The kit reads the rows and the Keccak states as they are in memory** (`RowsHeld`). So each walk's postcondition in this call says which of them memory has. -/
theorem SeedCallAt.held [CallShape] (h : SeedCallAt rt tb off S k ks x program σ m c) : c.K.Held = rowsHeld.Held := by
  obtain ⟨_, -, _, _, e, -⟩ := h.kit
  rw [e]
  rfl

end

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.SeedCallAt.held
#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.tables_from
