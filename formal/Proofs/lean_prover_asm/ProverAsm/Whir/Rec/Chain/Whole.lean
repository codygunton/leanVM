module

public import ProverAsm.Whir.Rec.Chain.Steps
public import ProverAsm.Whir.Rec.Chain.Commit
public import ProverAsm.Whir.Rec.Rounds.First
import ProverAsm.Heavy

/-!
# The recursive prover from its first level's rounds to its return (x86-64)

`rec_return`: from the end of level `0`'s rounds (directive 2453, `AtFirst`) the function returns (`RecEnd`), or an allocation was refused. By `levels_return` over the proved links.

Its premises are the contracts of the functions and jobs that the code calls, the sizes of their stacks, and two that are open: `hsink`, the job that hashes the rows of a commitment, and `hsparse`, the sparse arm of the induction.
-/

namespace ProverAsm.Whir.Rec.Chain

open ProverAsm.Runtime hiding digestBytes
open LeanVM.Protocol.KeccakHash hiding digestBytes
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Prover
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir ProverAsm.Contract.Whir ProverAsm.Contract.Prove.Cut ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Rec.Commit
open ProverAsm.Model.Whir.Recursive (LevelState levelAt roundsAt commitAt queriesAt openedAt lastSent finalAt finalAt_eq_none)
open ProverAsm.Statement.Keccak (KeccakFSpec LeafHashSpec HashManySpec leafHashStack)
open Deployment.C4.Target (L0RowsBacking)
open ProverX64V3Clmul.Whir.Open
open ProverX64V3Clmul.Whir.Open.GrowVecs (GrowVecsSpec)
open ProverX64V3Clmul.Whir.JoinBytes (JoinSpec)
open ProverAsm.Contract.Bus.TableInputs (PowersSpec)
open ProverAsm.Statement.TranscriptTier (DuplexSpec addScalarStack grindStack duplexStack)
open ProverAsm.Transcript.X64Tier.Callees (GrindAllocOffSpec)
open ProverAsm.Transcript.X64Tier.SampleQueries (CallSpec)
open ProverAsm.Whir.Rec.Weights (LevelSizes opened_sizes)
open ProverAsm.Whir.Rec.OpenFirst (RowsZeroSpec dom)
open ProverAsm.Whir.Rec.Last (ScalarSpec)
open ProverAsm.Contract.Layout.F64Inv (InvTablesSpec)
open ProverX64V3Clmul.Whir.EvalSk (SkSpec)
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit ProverAsm.Contract.Commit.Merkle ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Model.Merkle ProverAsm.Whir.Rec.Kit ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64
open ProverAsm.Statement.TranscriptTier (PsCallPre addRootSym addRootStack AddRootPre AddRootPost rootObserved VecHdr SampleVecPre SampleVecPost sampleVecSym)
open ProverAsm.Commit.X64.Finish (FlagsSet)
open ProverX64V3Clmul.Runtime (SpecOrAbort AllocAbort MemoryAbort)
open ProverAsm.Model.Whir.Recursive (LevelState roundsAt commitAt ligeroCommitExt)
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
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

variable [Host] {rt : Runtime} {S Sr Sw Sd Sc Se Sg Ns Np Ni Sh Sv Sz Sm So Ss : Nat} {σ : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W : Array E}
  {m0 : MachineData} {k kl kf kd kt kg kj ks kq kb lanes : Nat} {st s0 : MachineState} {StpS : MachineState → Prop} {σ1 : RtState} {own : List (BitVec 64 × Nat)} {level : Whir.Level} {s : LevelState}

local notation "taken" => a.owned ++ a.psBufs.blocks

/-- **From the end of the first level's rounds to the return.** Conditions not shown together: no state is given here that meets all the premises. -/
theorem rec_return
    (hp : Placed recCode k) (hround : ProverX64V3Clmul.Whir.Rounds.RoundSpec rt Sr cell tb) (hfold : ProverX64V3Clmul.Whir.Rounds.FoldSpec rt Sr cell tb) (hlsb : ProverX64V3Clmul.Whir.FoldLsbFn.FoldLsbSpec kf rt Sr cell tb sc.off)
    (hadd : AddScalarAbortSpec rt Sr) (hdup : DuplexSpec) (halloc : RustAllocSpec rt Sr) (hfree : FreeSpec rt Sr) (hSa : addScalarStack Sr + (recFrame + 8) ≤ S) (hSr0 : Sr + (recFrame + 16) ≤ S)
    (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb) (hhole : HoleOff rt) (hpl : Placed log2Code kl) (hpd : Placed spanCode kd)
    (hpt : Placed ProverX64V3Clmul.Whir.RecursiveProverWithPreparedBasisClosure2Closure1.code kt) (hplt : PltJmp "__tls_get_addr") (htls : TlsGetAddrSpec rt Sr tb) (hd : DrainSpecMachine rt Sd cell sc.off)
    (hstd : ∀ σ dim, SpecOrAbort (Kraken.label! standardLabel) (StandardPre rt Sr σ dim) (StandardPost rt Sr σ dim))
    (hnew : ∀ σ nl rw dw lw, SpecOrAbort (Kraken.label! newLabel) (NewPre rt Sr σ nl rw dw lw) (NewPostAligned rt Sr σ lanes nl rw dw lw)) (hcopy : MemcpySpec rt Sr) (hmem : PosixMemalignSpec rt Sr)
    (hfin : ∀ σ st np up ups fp, SpecOrAbort (Kraken.label! finishLabel) (fun m ↦ FinishPre rt Sr lanes σ st np up ups fp m ∧ FlagsSet m.dmem fp) fun m m' ↦ FinishPostCap rt Sr σ st np up ups fp m m' ∧ m'.df = false)
    (hmsg : WithMessageSpecTo MemoryAbort StpS InHole rt Sr Ss cell tb sc.off) (hrows : TransformRowsSpecOnceTo MemoryAbort StpS InHole rt Sr Ss cell tb sc.off)
    (hsink : RecSink StpS rt S Sr Ss lanes σ T pool wp tb cell sc taken a.ps m0) (hobs : ObserveSpec)
    (hsend : ∀ σ sp proof openings h bs, SpecOrAbort (Kraken.label! sendLabel) (SendPre rt Sr σ sp proof openings h bs) (SendPost rt Sr σ sp proof openings h bs))
    (haddCommit : ∀ σ sp proof openings h root, SpecOrAbort (Kraken.label! addRootSym) (AddRootPre rt Sr σ sp proof openings h root) (AddRootPost rt Sr σ sp proof openings h root))
    (hsamp : ∀ σ sp pf os h, SpecOrAbort (Kraken.label! sampleVecSym) (SampleVecPre rt Sr σ sp pf os h) (SampleVecPost rt Sr σ sp pf os h))
    (heq : ∀ X S σ lines D r, SpecOrAbort (Kraken.label! eqTableL) (EqTabPre rt S Sc σ X lines D r) (EqTabPost rt S σ X lines D r)) (hSc : 160 ≤ Sc) (hSe : Se + (recFrame + 8) ≤ S)
    (hstk : ∀ mu < 31, ProverX64V3Clmul.Mle.EqTab.frameSize + ProverX64V3Clmul.Mle.FillTab.stackFor mu Sc ≤ Se) (hSo : observeStack + (recFrame + 8) ≤ S) (hSaCommit : addRootStack Sr + (recFrame + 8) ≤ S)
    (hbud : rt.budget + 112 ≤ Sd) (hSrd : Sr + 112 ≤ Sd) (hS : Sd + drainFrame + 8 + recFrame ≤ S) (hSr : Sr + (recFrame + 8) ≤ S) (hS4 : 40 + (recFrame + 8) ≤ S) (hG : GrindAllocOffSpec rt Sg tb cell sc.off)
    (hSaQuery : CallSpec rt Ns) (hPo : PowersSpec rt Np) (hnG : grindStack Sg + (recFrame + 8) ≤ S) (hnS : Ns + (recFrame + 8) ≤ S) (hnD : duplexStack + (recFrame + 8) ≤ S) (hnP : Np + (recFrame + 8) ≤ S)
    (hopen : LigeroOpenSpec rt Sw cell tb sc.off) (haddOpen : AddOpeningSpec rt Sw) (hSr0Open : Sw + (recFrame + 16) ≤ S) (hpos : GroupPositionsSpec rt Sw) (hrowsOpen : RowsZeroSpec rt Sw cell tb sc.off) (hgs : GroupsSpec rt Sw)
    (hallocOpen : RustAllocSpec rt Sw) (hre : RustReallocSpec rt Sw) (hmal : MallocSpec rt Sw) (hfreeOpen : FreeSpec rt Sw) (hgr : GrowVecsSpec rt Sw) (hj : JoinSpec kj rt Sw) (hkf : KeccakFSpec) (hlh : LeafHashSpec rt Sh)
    (hhm : HashManySpec rt Sh) (hSk : leafHashStack Sh + (recFrame + 8) ≤ S) (hmc : MemcpySpec rt Sm) (hSm : Sm + (recFrame + 8) ≤ S) (hsort : ProverX64V3Clmul.Whir.Sorts.UsizeSpec rt So) (hSoOpen : So + (recFrame + 8) ≤ S)
    (hback : L0RowsBacking m0.dmem a.data T (dom a) a.ρ (ProverAsm.Statement.Commit.X64.rowWordsOf a.nLanes) a.nLanes) (hSr40 : 40 ≤ Sr) (hsk : SkSpec ks rt Sv) (hms : MemsetSpec rt Sz) (hinv : InvTablesSpec Ni)
    (hN : ProverX64V3Clmul.Field.Inv.invStack ≤ Ni) (hpg : Placed ProverX64V3Clmul.Whir.Closure0Closure0Closure02.code kq) (hpb : Placed ProverX64V3Clmul.Whir.Closure1Closure0Closure02.code kb)
    (hbudInduce : rt.budget ≤ Sd + drainFrame) (hSd : 120 ≤ Sd) (hSkInduce : Sv + (recFrame + 8) ≤ S) (hSmInduce : Sz + (recFrame + 8) ≤ S) (hNS : Ni + (recFrame + 8) ≤ S)
    (hsparse : ∀ i st, Sparse rt S σ T pool wp tb cell sc a W m0 k s0 i st → Eventually (step1 Host.exe) (fun st' ↦ Induces rt S σ T pool wp tb cell sc a W m0 k s0 i st' ∨ StageStop (recStage k) s0 st') st)
    (hpgGlue : Placed ProverX64V3Clmul.Whir.WhirGlueClosure0.code kg) (hSdGlue : 904 ≤ Sd) (haddLast : ScalarSpec rt Sr) (hmalLast : MallocSpec rt Sr)
    (hv : a.levels[0]? = some level) (hs : roundsAt keccakF1600 a.levels (recStart a W) 0 = some s) (h : AtFirst rt S σ T pool wp tb cell sc a m0 σ1 own level (recStart a W) s st.data) (hpc : st.pc = Host.addrOf (k + 2453))
    (hr : Reaches s0 st) : Eventually (step1 Host.exe) (fun st' ↦ RecEnd rt S σ T pool wp tb cell sc a W m0 st' ∨ StageStop (recStage k) s0 st') st := by
  have h2 := ladder_two (ladder_of hE)
  have L : Links rt S σ T pool wp tb cell sc a W m0 k s0 :=
    { rounds := fun i st hi h ↦ link_rounds (hp := hp) (hround := hround) (hfold := hfold) (hlsb := hlsb) (hadd := hadd) (hdup := hdup) (halloc := halloc) (hfree := hfree) (hSa := hSa) (hSr0 := hSr0) (hE := hE) (hI := hI) (htb := htb) (hi := hi) (h := h)
      commit := fun i st hi h ↦ link_commit (hE := hE) (hI := hI) (htb := htb) (hhole := hhole) (hp := hp) (hpl := hpl) (hpd := hpd) (hpt := hpt) (hplt := hplt) (htls := htls) (hd := hd) (hstd := hstd) (hnew := hnew) (halloc := halloc) (hcopy := hcopy) (hmem := hmem) (hfree := hfree) (hfin := hfin) (hmsg := hmsg) (hrows := hrows) (hsink := hsink) (hobs := hobs) (hsend := hsend) (hadd := haddCommit) (hsamp := hsamp) (heq := heq) (hSc := hSc) (hSe := hSe) (hstk := hstk) (hSo := hSo) (hSa := hSaCommit) (hbud := hbud) (hSrd := hSrd) (hS := hS) (hSr := hSr) (hS4 := hS4) (hi := hi) (h := h)
      query := fun i st h ↦ link_query (hp := hp) (hG := hG) (hSa := hSaQuery) (hDu := hdup) (hPo := hPo) (hnG := hnG) (hnS := hnS) (hnD := hnD) (hnP := hnP) (hE := hE) (hI := hI) (htb := htb) (hfree := hfree) (hSr := hSr) (h := h)
      openings := fun i st h ↦ link_open (hp := hp) (hopen := hopen) (hadd := haddOpen) (hSr0 := hSr0Open) (hE := hE) (hI := hI) (htb := htb) (hpos := hpos) (hrows := hrowsOpen) (hgs := hgs) (halloc := hallocOpen) (hre := hre) (hmal := hmal) (hfree := hfreeOpen) (hgr := hgr) (hj := hj) (hkf := hkf) (hlh := hlh) (hhm := hhm) (hSk := hSk) (hmc := hmc) (hSm := hSm) (hsort := hsort) (hSo := hSoOpen) (hback := hback) (h := h)
      fold := fun i st h ↦ link_fold (hp := hp) (hpd := hpd) (halloc := halloc) (hmc := hcopy) (hfree := hfree) (hSr := hSr) (hSr40 := hSr40) (hE := hE) (hI := hI) (htb := htb) (h := h)
      induce := fun i st h ↦ link_induce (hp := hp) (hsk := hsk) (halloc := halloc) (hmem := hmem) (hfree := hfree) (hms := hms) (hinv := hinv) (hN := hN) (hpg := hpg) (hpb := hpb) (hd := hd) (hbud := hbudInduce) (hSd := hSd) (hSk := hSkInduce) (hSr := hSr) (hSm := hSmInduce) (hNS := hNS) (hSS := hS) (hE := hE) (hI := hI) (htb := htb) (hsparse := hsparse i) (h := h)
      glue := fun i st h ↦ link_glue (hp := hp) (hpd := hpd) (hpg := hpgGlue) (hPo := hPo) (hN := hnP) (hd := hd) (hbud := hbudInduce) (hSd := hSdGlue) (hSg := hS) (hE := hE) (hI := hI) (htb := htb) (hfree := hfree) (hSr := hSr) (h := h)
      last := fun i st hi hlast h ↦ link_last (hp := hp) (hadd := haddLast) (hG := hG) (hSa := hSaQuery) (hnA := hSa) (hnG := hnG) (hnS := hnS) (hE := hE) (hI := hI) (htb := htb) (hopen := hopen) (haddO := haddOpen) (hSw0 := hSr0Open) (hSr0 := hSr0) (hpd := hpd) (hmal := hmalLast) (hfree := hfree) (haddA := hadd) (hdup := hdup) (hround := hround) (hfold := hfold) (hSaA := hSa) (hS40 := hS4) (hi := hi) (hlast := hlast) (h := h) }
  refine (Rounds.first_commit hp (by omega) hE hI htb h hpc hr).bind fun s1 ⟨p1, h1, r1⟩ ↦ ?_
  exact levels_return L h2 (a.levels.length - 1) 0 s1 (by omega) ⟨r1, level, _, ⟨hv, rfl⟩, p1, σ1, own, s, hs, h1⟩

end

#guard_axioms rec_return

end ProverAsm.Whir.Rec.Chain
