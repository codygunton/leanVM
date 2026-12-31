module

public import ProverX64V3Clmul.Execute.ExecOnce.SeedCallAt
import ProverAsm.Contract.Prove.HoldShared
import ProverAsm.Heavy

/-!
# `execute_once`'s call of `walk::<Mem>` without segments, with all that it has (x86-64)

- **`SecondCallAt`**: at the call of `walk::<Mem>` from `execute_once` without segments (its return address is directive 1250): the arguments, the place of the lookup table in `R9`, `TABLES` as before, the plan's buffers live, and the
  precondition at the program's seed with all shared reads of `execute_once`'s call;
- **`second_words`**: it holds at each such call, where `start` built `TABLES` (`hb`).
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
open ProverX64V3Clmul.Execute.WalkMem (fixedKit rowsHeld WalkW lanesBytes WalkMemPre WalkMemPost)
open LeanVM.Semantics (LeanIsaProgram)

open ProverAsm.Model.Execute (planNew)
open ProverAsm.Contract.Layout (TablesBuilt)
open ProverAsm.Statement.Build.X64 (gPowTablesLabel gPowBlocks GPowTablesAt)

@[expose] public section

/-- **The call `st` of `walk::<Mem>` in the call of `execute_once` at `m` without segments**, in the runtime's state `σ`: the arguments, `R9`, and for one state `r` of the runtime `TABLES` with the bytes that they have at `m`, the plan's
buffers `pb` live, and the precondition at the program's seed with no stop. The shared reads are all those of `execute_once`'s call (`eoReadsOf`), the witness in some blocks `wb` among ones that hold it: the elements' own where they own them (`OwnElems`). -/
def SecondCallAt [CallShape] [Host] (rt : Runtime) (S : Nat) (x : Input) (program : ProverAsm.Model.Shim.Program) (σ : RtState) (H : BitVec 64 → Prop) (m : MachineData) (st : MachineState) : Prop :=
  SeedArgsAt (callOf rt (S + segRunFrame) σ program m) st.data ∧ reg st.data .r9 = (callOf rt (S + segRunFrame) σ program m).fr.base + 88#64 ∧
    ∃ (wb pb : List Region) (r : RtState) (bl : List Region) (t : Option Hints.GPowHdr), (∃ wb', ProverX64V3Clmul.Shim.WitnessIn callRepr m.dmem (reg m .rdx).toNat program.decoded.witness wb' ∧ ∀ b ∈ wb, b ∈ wb') ∧
      (OwnElems σ H m program → wb = ProverAsm.Model.End.elemsBlocks m.dmem (reg m .rdx) 0 program.decoded.witness.length) ∧ (∀ b ∈ pb, b ∈ r.live ∧ b ∉ bl) ∧
      (GPowTablesAt r st.data.dmem ∧ ProverAsm.Runtime.WordAt st.data.dmem (addrOf gPowTablesLabel + 48#64) 4 0 ∧
        ∀ q, InRange (addrOf gPowTablesLabel) 56 q ∨ InRegions (gPowBlocks m.dmem) q → st.data.dmem.get? q = m.dmem.get? q) ∧
      WalkMemPre (fixedKit (eoReadsOf (callOf rt (S + segRunFrame) σ program m) wb pb) rowsHeld) rt (S + 2448) r (planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1 x.prog
        (seedState (program.decoded.compiled program.decoded.hints) program.decoded.witness program.decoded.mainFrame x.input.word0 x.input.word1) [] .never bl t st.data

end

public section

section
variable [Host]

/-- **`SecondCallAt` at the call of `walk::<Mem>`**, from what the seed's run gives there. -/
theorem second_words [CallShape] {rt : Runtime} {tb cell : BitVec 64} {off S S1 T k : Nat} {σs σ0 σ r : RtState} {ms m0 m : MachineData} {w : DataMem} {Z H Hq G : BitVec 64 → Prop} {D : (BitVec 64 → Prop) → List Region → Prop} {x : Input}
    {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {seg : Bool} {t : Option Hints.GPowHdr} {st : MachineState} {wb : List Region}
    (h : ExecuteOncePre (onceVocab tb cell off σs ms m0.dmem).whole Z σ0 m0 callRepr rt S1 σ H x program bl seg m) (hb : TablesBuilt m0.dmem)
    (hw : ∃ wb', ProverX64V3Clmul.Shim.WitnessIn callRepr m.dmem (reg m .rdx).toNat program.decoded.witness wb' ∧ ∀ b ∈ wb, b ∈ wb')
    (ho : OwnElems σ H m program → wb = ProverAsm.Model.End.elemsBlocks m.dmem (reg m .rdx) 0 program.decoded.witness.length)
    (b1 : (callVocab tb cell off σs ms m0.dmem σ H m h.histPre w).Sh.At r st.data.dmem Hq) (hbk : programBlocks w (reg m .rsi) = programBlocks m.dmem (reg m .rsi))
    (hc : RealCall k (onceCall (callVocab tb cell off σs ms m0.dmem σ H m h.histPre w) rt (S + segRunFrame) σ (HeldMem σ H) program { m with dmem := w }) (program.decoded.compiled program.decoded.hints) program.decoded.witness wb x.prog
      x.input.word0 x.input.word1 rt S T G D false r Hq t st) : SecondCallAt rt S x program σ H m st := by
  obtain ⟨_, pb, bl1, hd, hpb, -, -, h9, hpre, -⟩ := hc
  have hsame := eoReadsOf_same (c := callOf rt (S + segRunFrame) σ program m) (c' := onceCall (callVocab tb cell off σs ms m0.dmem σ H m h.histPre w) rt (S + segRunFrame) σ (HeldMem σ H) program { m with dmem := w }) (wb := wb) (pb := pb) rfl rfl hbk
  refine ⟨⟨hd.rsp, hd.rdi, hd.rsi, hd.rdx, hd.rcx, hd.r8⟩, h9, wb, pb, r, bl1, t, hw, ho, hpb, tables_from b1 h.shared.1.2 (h.tabled hb) hb, ?_⟩
  exact cast (congrArg (fun R ↦ WalkMemPre (fixedKit R rowsHeld) rt (S + 2448) r (planNew (program.decoded.compiled program.decoded.hints) program.decoded.witness).1 x.prog
    (seedState (program.decoded.compiled program.decoded.hints) program.decoded.witness program.decoded.mainFrame x.input.word0 x.input.word1) [] .never bl1 t st.data) hsame) hpre

end

end

end ProverX64V3Clmul.Execute.ExecOnce

#guard_axioms ProverX64V3Clmul.Execute.ExecOnce.second_words
