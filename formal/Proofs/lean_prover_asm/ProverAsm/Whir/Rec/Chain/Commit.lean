module

public import ProverAsm.Whir.Rec.Chain.Points
public import ProverAsm.Whir.Rec.Commit.CommitGrind
import ProverAsm.Whir.Rec.Grind.Levels
import ProverAsm.Heavy

/-!
# The link of the commitment (x86-64)

`link_commit`: from `AtCommit` (2456) to `AtGrind` (3209) in each level but the last, by `commit_grind`.
-/

namespace ProverAsm.Whir.Rec.Chain

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit ProverAsm.Contract.Commit.Merkle ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Model.Merkle ProverAsm.Whir.Rec.Kit ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64
open ProverAsm.Statement.Transcript
open ProverAsm.Statement.TranscriptTier (PsCallPre addRootSym addRootStack AddRootPre AddRootPost rootObserved VecHdr SampleVecPre SampleVecPost sampleVecSym)
open ProverAsm.Commit.X64.Finish (FlagsSet)
open ProverX64V3Clmul.Runtime (SpecOrAbort AllocAbort MemoryAbort)
open ProverAsm.Model.Whir.Recursive (LevelState roundsAt commitAt ligeroCommitExt)
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Whir.Rec.Kit ProverAsm.Statement.Whir.X64
open ProverAsm.Whir.Rec.Kit ProverAsm.Statement.Whir.X64
open ProverAsm.Statement.TranscriptTier (VecHdr PsHeap rcSize PsCallPre observeSym ObserveSpec ObservePre ObservePost observeStack)
open ProverAsm.Statement.Transcript (observed)
open ProverAsm.Contract.Bus.BalanceCallees (sendLabel SendPre SendPost)
open ProverX64V3Clmul.Runtime (SpecOrAbort AllocAbort)
open ProverAsm.Statement.Whir (PsBufs proverStateBytes)
open ProverAsm.Whir.Open (itAt)
open ProverAsm.Whir.X64.RecDrain (OptEAt tabA)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Prover
open ProverAsm.Model.Whir.Recursive (LevelState)
open ProverAsm.Statement.TranscriptTier (addRootSym addRootStack AddRootPre AddRootPost rootObserved sampleVecSym SampleVecPre SampleVecPost)
open ProverX64V3Clmul.Mle.EqTab (EqTabPre EqTabPost)
open ProverAsm.Whir.Rec.Commit

set_option linter.unusedSectionVars false

public section

variable [Host] {rt : Runtime} {S Sr Sd Sc Se : Nat} {σ : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W : Array E}
  {m0 : MachineData} {k kl kd kt i lanes : Nat} {st s0 : MachineState} {StpS : MachineState → Prop} {Ss : Nat}

local notation "taken" => a.owned ++ a.psBufs.blocks

/-- **A level's commitment.** The premise `hsink` is open: the job that hashes the rows of a commitment in this function. -/
theorem link_commit (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb) (hhole : HoleOff rt) (hp : Placed recCode k) (hpl : Placed log2Code kl) (hpd : Placed spanCode kd)
    (hpt : Placed ProverX64V3Clmul.Whir.RecursiveProverWithPreparedBasisClosure2Closure1.code kt) (hplt : PltJmp "__tls_get_addr") (htls : TlsGetAddrSpec rt Sr tb) (hd : DrainSpecMachine rt Sd cell sc.off)
    (hstd : ∀ σ dim, SpecOrAbort (Kraken.label! standardLabel) (StandardPre rt Sr σ dim) (StandardPost rt Sr σ dim))
    (hnew : ∀ σ nl rw dw lw, SpecOrAbort (Kraken.label! newLabel) (NewPre rt Sr σ nl rw dw lw) (NewPostAligned rt Sr σ lanes nl rw dw lw)) (halloc : RustAllocSpec rt Sr) (hcopy : MemcpySpec rt Sr) (hmem : PosixMemalignSpec rt Sr)
    (hfree : FreeSpec rt Sr) (hfin : ∀ σ st np up ups fp, SpecOrAbort (Kraken.label! finishLabel) (fun m ↦ FinishPre rt Sr lanes σ st np up ups fp m ∧ FlagsSet m.dmem fp) fun m m' ↦ FinishPostCap rt Sr σ st np up ups fp m m' ∧ m'.df = false)
    (hmsg : WithMessageSpecTo MemoryAbort StpS InHole rt Sr Ss cell tb sc.off) (hrows : TransformRowsSpecOnceTo MemoryAbort StpS InHole rt Sr Ss cell tb sc.off)
    (hsink : RecSink StpS rt S Sr Ss lanes σ T pool wp tb cell sc taken a.ps m0) (hobs : ObserveSpec)
    (hsend : ∀ σ sp proof openings h bs, SpecOrAbort (Kraken.label! sendLabel) (SendPre rt Sr σ sp proof openings h bs) (SendPost rt Sr σ sp proof openings h bs))
    (hadd : ∀ σ sp proof openings h root, SpecOrAbort (Kraken.label! addRootSym) (AddRootPre rt Sr σ sp proof openings h root) (AddRootPost rt Sr σ sp proof openings h root))
    (hsamp : ∀ σ sp pf os h, SpecOrAbort (Kraken.label! sampleVecSym) (SampleVecPre rt Sr σ sp pf os h) (SampleVecPost rt Sr σ sp pf os h))
    (heq : ∀ X S σ lines D r, SpecOrAbort (Kraken.label! eqTableL) (EqTabPre rt S Sc σ X lines D r) (EqTabPost rt S σ X lines D r)) (hSc : 160 ≤ Sc) (hSe : Se + (recFrame + 8) ≤ S)
    (hstk : ∀ mu < 31, ProverX64V3Clmul.Mle.EqTab.frameSize + ProverX64V3Clmul.Mle.FillTab.stackFor mu Sc ≤ Se) (hSo : observeStack + (recFrame + 8) ≤ S) (hSa : addRootStack Sr + (recFrame + 8) ≤ S) (hbud : rt.budget + 112 ≤ Sd) (hSrd : Sr + 112 ≤ Sd)
    (hS : Sd + drainFrame + 8 + recFrame ≤ S) (hSr : Sr + (recFrame + 8) ≤ S) (hS4 : 40 + (recFrame + 8) ≤ S)
    (hi : i + 1 < a.levels.length) (h : Commits rt S σ T pool wp tb cell sc a W m0 k s0 i st) :
    Eventually (step1 Host.exe) (fun st' ↦ Grinds rt S σ T pool wp tb cell sc a W m0 k s0 i st' ∨ StageStop (recStage k) s0 st') st := by
  obtain ⟨hr, level, before, hL, hpc, σ1, own, s, hs, hC⟩ := h
  have hmu : s.mu < 31 := (Grind.roundsAt_sizes (start := recStart a W) hs hE.pre.2.2.2.2.2.2.2.1 hL.level).2.1
  exact commit_grind hE hI htb hhole hp hpl hpd hpt hplt htls hd hstd hnew halloc hcopy hmem hfree hfin hmsg hrows hsink hobs hsend hadd hsamp heq hSc hSe (hstk _ hmu) hSo hSa hbud hSrd hS hSr hS4 hL.level (List.getElem?_eq_getElem hi) hs hC hpc hr (fun st' h ↦ .inr h)
    fun st' σ2 own2 s' z h1 h2 h3 h4 ↦ .inl ⟨h4, h3, level, before, hL, _, s', z, σ2, own2, List.getElem?_eq_getElem hi, h1, h2⟩

end

#guard_axioms link_commit

end ProverAsm.Whir.Rec.Chain
