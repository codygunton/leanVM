module

public import ProverAsm.Whir.Rec.Chain.Points
public import ProverAsm.Whir.Rec.Grind.Stretch
public import ProverAsm.Whir.Rec.OpenFirst.Whole
public import ProverAsm.Whir.Rec.OpenLater.Stretch
public import ProverAsm.Whir.Rec.Weights.Arm
public import ProverAsm.Whir.Rec.Weights.DenseArm
import ProverAsm.Whir.Rec.Commit.CommitGrind
public import ProverAsm.Whir.Rec.Weights.Glue
public import ProverAsm.Whir.Rec.Weights.Next
public import ProverAsm.Whir.Rec.Last.Whole
public import ProverAsm.Whir.Rec.Tail.Over
import ProverAsm.Whir.Rec.Chain.Sizes
import ProverAsm.Heavy

/-!
# The links of the chain that are proved (x86-64)

Each from the theorem of its stretch, over the contracts of the functions that the stretch calls. `link_induce` takes the sparse arm of the induction as a premise.
-/

namespace ProverAsm.Whir.Rec.Chain

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Prover
open ProverAsm.Runtime hiding digestBytes
open LeanVM.Protocol.KeccakHash hiding digestBytes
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

set_option linter.unusedSectionVars false

public section

variable [Host] {rt : Runtime} {S Sr Sw Sd Sg Ns Np N Sk Sm So : Nat} {σ : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W : Array E}
  {m0 : MachineData} {k kl kd kg kj i : Nat} {st s0 : MachineState}

/-- The points reached are reached from the call. -/
theorem keep {Q : MachineState → Prop} (hr : Reaches s0 st) (h : Eventually (step1 Host.exe) Q st) : Eventually (step1 Host.exe) (fun st' ↦ Q st' ∧ Reaches s0 st') st :=
  (eventually_reaches h).mono fun _ h ↦ ⟨h.1, hr.trans h.2⟩

omit [Host] in
theorem ladder_of [Kraken.Labels] (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) : Whir.ladder (recStart a W).mu a.ρ = some a.levels := hE.pre.2.2.2.2.2.2.2.1

theorem start_size (a : RecArgs) (W : Array E) : (recStart a W).p.size = 2 ^ (recStart a W).mu := by
  show (stackTableA a.μ a.stack.toArray).size = _
  rw [stackTableA, Array.size_ofFn]
  rfl

theorem link_rounds
    (hp : Placed recCode k) (hround : ProverX64V3Clmul.Whir.Rounds.RoundSpec rt Sr cell tb) (hfold : ProverX64V3Clmul.Whir.Rounds.FoldSpec rt Sr cell tb) (hlsb : ProverX64V3Clmul.Whir.FoldLsbFn.FoldLsbSpec kl rt Sr cell tb sc.off)
    (hadd : AddScalarAbortSpec rt Sr) (hdup : DuplexSpec) (halloc : RustAllocSpec rt Sr) (hfree : FreeSpec rt Sr) (hSa : addScalarStack Sr + (recFrame + 8) ≤ S) (hSr0 : Sr + (recFrame + 16) ≤ S)
    (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb)
    (hi : i ≠ 0) (h : Starts rt S σ T pool wp tb cell sc a W m0 k s0 i st) :
    Eventually (step1 Host.exe) (fun st' ↦ Commits rt S σ T pool wp tb cell sc a W m0 k s0 i st' ∨ StageStop (recStage k) s0 st') st := by
  obtain ⟨hr, hpc, level, before, hL, σ1, own, h⟩ := h
  exact (keep hr (Rounds.rounds_later hp hround hfold hlsb hadd hdup halloc hfree hSa hSr0 hE hI htb hi hL.level hL.before h hpc hr)).mono fun st' h ↦ h.1.imp_left fun h1 ↦ ⟨h.2, level, before, hL, h1⟩

/-- The model has no proof where a level finds no nonce. -/
theorem end_none (hE : RecEntry rt S σ T pool wp tb cell sc a W m0)
    (h : (∃ j < a.levels.length - 1, ∃ s z, commitAt keccakF1600 a.levels (recStart a W) j = some (s, z) ∧ s.ps.grind keccakF1600 Whir.queryGrindingBits = none ∧ RecReturned rt S σ T pool wp tb cell sc a m0 s.ps 1 st) ∨
      ∃ s, lastSent keccakF1600 a.levels (recStart a W) (a.levels.length - 1) = some s ∧ s.ps.grind keccakF1600 Whir.queryGrindingBits = none ∧ RecReturned rt S σ T pool wp tb cell sc a m0 s.ps 1 st) :
    RecEnd rt S σ T pool wp tb cell sc a W m0 st := by
  have hlen := ladder_two (ladder_of hE)
  have hf : finalAt keccakF1600 a.levels (recStart a W) = none := by
    obtain ⟨h1, -, h3⟩ := finalAt_eq_none (π := keccakF1600) (levels := a.levels) (start := recStart a W) rfl (l := a.levels.length - 1) (by omega)
    refine h3.mpr (h1.mpr ?_)
    rcases h with ⟨j, hj, s, z, a1, a2, -⟩ | ⟨s, a1, a2, -⟩
    · exact .inl ⟨j, hj, s, z, a1, a2⟩
    · exact .inr ⟨s, a1, a2⟩
  unfold RecEnd
  rw [hf]
  exact h

theorem link_query
    (hp : Placed recCode k) (hG : GrindAllocOffSpec rt Sg tb cell sc.off) (hSa : CallSpec rt Ns) (hDu : DuplexSpec) (hPo : PowersSpec rt Np) (hnG : grindStack Sg + (recFrame + 8) ≤ S) (hnS : Ns + (recFrame + 8) ≤ S)
    (hnD : duplexStack + (recFrame + 8) ≤ S) (hnP : Np + (recFrame + 8) ≤ S) (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb) (hfree : FreeSpec rt Sr)
    (hSr : Sr + (recFrame + 8) ≤ S)
    (h : Grinds rt S σ T pool wp tb cell sc a W m0 k s0 i st) :
    Eventually (step1 Host.exe) (fun st' ↦ Queries rt S σ T pool wp tb cell sc a W m0 k s0 i st' ∨ RecEnd rt S σ T pool wp tb cell sc a W m0 st' ∨ StageStop (recStage k) s0 st') st := by
  obtain ⟨hr, hpc, level, before, hL, next, s, z, σ1, own, hnx, hc, h⟩ := h
  have hlen := commitAt_length (ladder_of hE) hL.level hc
  have hfew := hE.few.2.1
  have hst : (recStart a W).ps.proof.length = a.proof.length := rfl
  refine (keep hr (Grind.grind_queried hp hG hSa hDu hPo hnG hnS hnD hnP hE hI htb hL.level hnx hc (by omega) h hpc hr)).bind fun s1 ⟨h1, r1⟩ ↦ ?_
  rcases h1 with ⟨p1, σ2, own2, s2, qs, lam, q1, q2⟩ | h1 | h1
  · exact .done _ (.inl ⟨r1, p1, level, before, hL, next, s2, z, qs, lam, σ2, own2, hnx, q1, q2⟩)
  · have hg := h1.2.2.1
    refine (Return.level_none hp hfree hSr hE hI htb h1).mono fun st' h2 ↦ .inr (.inl (end_none hE (.inl ⟨i, ?_, s, z, hc, hg, h2⟩)))
    have := (List.getElem?_eq_some_iff.mp hnx).1
    omega
  · exact .done _ (.inr (.inr h1))

theorem link_open
    (hp : Placed recCode k) (hopen : LigeroOpenSpec rt Sr cell tb sc.off) (hadd : AddOpeningSpec rt Sr) (hSr0 : Sr + (recFrame + 16) ≤ S) (hE : RecEntry rt S σ T pool wp tb cell sc a W m0)
    (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb) (hpos : GroupPositionsSpec rt Sr) (hrows : RowsZeroSpec rt Sr cell tb sc.off) (hgs : GroupsSpec rt Sr) (halloc : RustAllocSpec rt Sr)
    (hre : RustReallocSpec rt Sr) (hmal : MallocSpec rt Sr) (hfree : FreeSpec rt Sr) (hgr : GrowVecsSpec rt Sr) (hj : JoinSpec kj rt Sr) (hkf : KeccakFSpec) (hlh : LeafHashSpec rt Sk) (hhm : HashManySpec rt Sk)
    (hSk : leafHashStack Sk + (recFrame + 8) ≤ S) (hmc : MemcpySpec rt Sm) (hSm : Sm + (recFrame + 8) ≤ S) (hsort : ProverX64V3Clmul.Whir.Sorts.UsizeSpec rt So) (hSo : So + (recFrame + 8) ≤ S)
    (hback : L0RowsBacking m0.dmem a.data T (dom a) a.ρ (rowWordsOf a.nLanes) a.nLanes)
    (h : Queries rt S σ T pool wp tb cell sc a W m0 k s0 i st) :
    Eventually (step1 Host.exe) (fun st' ↦ Opens rt S σ T pool wp tb cell sc a W m0 k s0 i st' ∨ StageStop (recStage k) s0 st') st := by
  obtain ⟨hr, hpc, level, before, hL, next, s, z, qs, lam, σ1, own, hnx, hq, h⟩ := h
  by_cases hi : i = 0
  · subst hi
    obtain rfl : recStart a W = before := Option.some.inj hL.before
    refine (keep hr (OpenFirst.open_first hp hpos hrows hgs halloc hre hmal hfree hgr hj hadd hSr0 hkf hlh hhm hSk hmc hSm hsort hSo hE hI htb hback hL.level hnx hq h hpc hr)).mono fun st' ⟨h1, r1⟩ ↦ h1.imp_left fun ⟨p1, σ2, own2, s2, q1, q2⟩ ↦ ?_
    exact ⟨r1, p1, level, _, hL, next, s2, z, qs, lam, _, σ2, own2, hnx, q1, q2⟩
  · refine (keep hr (OpenLater.open_later hp hopen hadd hSr0 hE hI htb hi hL.level hnx hL.before hq h hpc hr)).mono fun st' ⟨h1, r1⟩ ↦ h1.imp_left fun ⟨p1, σ2, own2, s2, t, rows, q1, _, _, q2⟩ ↦ ?_
    exact ⟨r1, p1, level, before, hL, next, s2, z, qs, lam, rows, σ2, own2, hnx, q1, q2⟩

theorem link_fold
    (hp : Placed recCode k) (hpd : Placed spanCode kd) (halloc : RustAllocSpec rt Sr) (hmc : MemcpySpec rt Sr) (hfree : FreeSpec rt Sr) (hSr : Sr + (recFrame + 8) ≤ S) (hSr40 : 40 ≤ Sr)
    (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb)
    (h : Opens rt S σ T pool wp tb cell sc a W m0 k s0 i st) :
    Eventually (step1 Host.exe) (fun st' ↦ Folds rt S σ T pool wp tb cell sc a W m0 k s0 i st' ∨ StageStop (recStage k) s0 st') st := by
  obtain ⟨hr, hpc, level, before, hL, next, s, z, qs, lam, rows, σ1, own, hnx, hq, h⟩ := h
  exact (Weights.rows_folded hp hpd halloc hmc hfree hSr hSr40 hE hI htb hL.level hnx hq h hpc hr).mono fun st' h1 ↦ h1.imp_left fun ⟨⟨p1, σ2, own2, q2⟩, r1⟩ ↦ ⟨r1, p1, level, before, hL, next, s, z, qs, lam, σ2, own2, hnx, hq, q2⟩

/-- **The code chose the sparse arm** in level `i` (directive 4652): RBX the logarithm of the word's length, R15 that of the inverse rate. -/
@[expose] def Sparse (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (a : RecArgs) (W : Array E) (m0 : MachineData) (k : Nat) (s0 : MachineState) (i : Nat) (st : MachineState) : Prop :=
  Reaches s0 st ∧ st.pc = Host.addrOf (k + 4652) ∧ ∃ level before, InLevel a W i level before ∧ ∃ next s z qs lam σ' own, a.levels[i + 1]? = some next ∧ openedAt keccakF1600 a.levels (recStart a W) i = some (s, z, qs, lam) ∧
    12 ≤ s.mu ∧ 8 * 2 ^ level.logInvRate < qs.length ∧ reg st.data .rbx = BitVec.ofNat 64 (s.mu + level.logInvRate) ∧ reg st.data .r15 = BitVec.ofNat 64 level.logInvRate ∧
    AtFolded rt S σ T pool wp tb cell sc a m0 σ' own i level next before s z qs lam st.data

/-- **The induction.** The sparse arm, `hsparse`, is an open premise. -/
theorem link_induce {ks kq kb : Nat} (hp : Placed recCode k) (hsk : SkSpec ks rt Sk) (halloc : RustAllocSpec rt Sr) (hmem : PosixMemalignSpec rt Sr) (hfree : FreeSpec rt Sr) (hms : MemsetSpec rt Sm) (hinv : InvTablesSpec N) (hN : ProverX64V3Clmul.Field.Inv.invStack ≤ N)
    (hpg : Placed ProverX64V3Clmul.Whir.Closure0Closure0Closure02.code kq) (hpb : Placed ProverX64V3Clmul.Whir.Closure1Closure0Closure02.code kb) (hd : DrainSpecMachine rt Sd cell sc.off) (hbud : rt.budget ≤ Sd + drainFrame) (hSd : 120 ≤ Sd)
    (hSk : Sk + (recFrame + 8) ≤ S) (hSr : Sr + (recFrame + 8) ≤ S) (hSm : Sm + (recFrame + 8) ≤ S) (hNS : N + (recFrame + 8) ≤ S) (hSS : Sd + drainFrame + 8 + recFrame ≤ S)
    (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb)
    (hsparse : ∀ st, Sparse rt S σ T pool wp tb cell sc a W m0 k s0 i st → Eventually (step1 Host.exe) (fun st' ↦ Induces rt S σ T pool wp tb cell sc a W m0 k s0 i st' ∨ StageStop (recStage k) s0 st') st)
    (h : Folds rt S σ T pool wp tb cell sc a W m0 k s0 i st) :
    Eventually (step1 Host.exe) (fun st' ↦ Induces rt S σ T pool wp tb cell sc a W m0 k s0 i st' ∨ StageStop (recStage k) s0 st') st := by
  obtain ⟨hr, hpc, level, before, hL, next, s, z, qs, lam, σ1, own, hnx, hq, h⟩ := h
  have hl := ladder_of hE
  have Z := opened_sizes hl hL.level hnx hq
  refine (Weights.arm_choice hp (by omega) hE hI htb Z h hpc hr).bind fun s1 ⟨h1, r1, h2⟩ ↦ ?_
  rcases h2 with ⟨p1, hsi, -⟩ | ⟨p1, c1, c2, c3, c4⟩
  · refine (Weights.dense_arm hp hsk halloc hmem hfree hms hinv hN hpg hpb hd hbud hSd hSk hSr hSm hNS hSS hE hI htb Z (fun hi ↦ ?_) h1 hsi p1 r1).mono fun st' h3 ↦ h3.imp_left fun ⟨p2, ⟨σ2, own2, h3⟩, r2⟩ ↦ ⟨r2, p2, level, before, hL, next, s, z, qs, lam, σ2, own2, hnx, hq, h3⟩
    obtain ⟨-, -, h5, -, h4, -⟩ := Rounds.level_start hl (start_size a W) hE.weight.1 hi hL.level hL.before
    omega
  · exact hsparse s1 ⟨r1, p1, level, before, hL, next, s, z, qs, lam, σ1, own, hnx, hq, c1, c2, c3, c4, h1⟩

theorem link_glue
    (hp : Placed recCode k) (hpd : Placed spanCode kd) (hpg : Placed ProverX64V3Clmul.Whir.WhirGlueClosure0.code kg) (hPo : PowersSpec rt N) (hN : N + (recFrame + 8) ≤ S) (hd : DrainSpecMachine rt Sd cell sc.off)
    (hbud : rt.budget ≤ Sd + drainFrame) (hSd : 904 ≤ Sd) (hSg : Sd + drainFrame + 8 + recFrame ≤ S) (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb)
    (hfree : FreeSpec rt Sr) (hSr : Sr + (recFrame + 8) ≤ S)
    (h : Induces rt S σ T pool wp tb cell sc a W m0 k s0 i st) :
    Eventually (step1 Host.exe) (fun st' ↦ Starts rt S σ T pool wp tb cell sc a W m0 k s0 (i + 1) st' ∨ StageStop (recStage k) s0 st') st := by
  obtain ⟨hr, hpc, level, before, hL, next, s, z, qs, lam, σ1, own, hnx, hq, h⟩ := h
  have hl := ladder_of hE
  refine (Weights.weights_glued hp hpd hpg hPo hN hd hbud hSd hSg hE hI htb hL.level hnx hq h hpc hr).bind fun s1 h1 ↦ h1.elim (fun ⟨p1, hlv, ⟨σ2, own2, h1⟩, r1⟩ ↦ ?_) fun h ↦ .done _ (.inr h)
  have hlen := ProverAsm.Model.Whir.Recursive.ladder_length hl
  have hi := (List.getElem?_eq_some_iff.mp hnx).1
  obtain ⟨-, -, -, hmu, -, -⟩ := Rounds.level_start hl (start_size a W) hE.weight.1 (Nat.succ_ne_zero i) hnx hlv
  have hρ := (ProverAsm.Model.Whir.Recursive.ladder_range hl).2.1
  have hr1 := (Grind.ladder_sizes hl hnx).2.2.2.2.1
  exact (Weights.level_next hp hfree hSr hE hI htb (by omega) (by omega) (by omega) h1 p1 r1).mono fun st' ⟨p2, ⟨σ3, own3, h3⟩, r2⟩ ↦ .inl ⟨r2, p2, next, _, ⟨hnx, hlv⟩, σ3, own3, h3⟩

theorem link_last
    (hp : Placed recCode k) (hadd : ScalarSpec rt Sr) (hG : GrindAllocOffSpec rt Sg tb cell sc.off) (hSa : CallSpec rt Ns) (hnA : addScalarStack Sr + (recFrame + 8) ≤ S) (hnG : grindStack Sg + (recFrame + 8) ≤ S)
    (hnS : Ns + (recFrame + 8) ≤ S) (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb) (hopen : LigeroOpenSpec rt Sw cell tb sc.off) (haddO : AddOpeningSpec rt Sw) (hSw0 : Sw + (recFrame + 16) ≤ S)
    (hSr0 : Sr + (recFrame + 16) ≤ S) (hpd : Placed spanCode kd) (hmal : MallocSpec rt Sr) (hfree : FreeSpec rt Sr) (haddA : AddScalarAbortSpec rt Sr) (hdup : DuplexSpec)
    (hround : ProverX64V3Clmul.Whir.Rounds.RoundSpec rt Sr cell tb) (hfold : ProverX64V3Clmul.Whir.Rounds.FoldSpec rt Sr cell tb) (hSaA : addScalarStack Sr + (recFrame + 8) ≤ S) (hS40 : 40 + (recFrame + 8) ≤ S)
    (hi : 1 ≤ i) (hlast : i + 1 = a.levels.length) (h : Commits rt S σ T pool wp tb cell sc a W m0 k s0 i st) :
    Eventually (step1 Host.exe) (fun st' ↦ RecEnd rt S σ T pool wp tb cell sc a W m0 st' ∨ StageStop (recStage k) s0 st') st := by
  obtain ⟨hr, level, before, hL, hpc, σ1, own, s, hs, hC⟩ := h
  have hl := ladder_of hE
  have hsz := Commit.roundsAt_psize hl (start_size a W) hs
  have hlen := roundsAt_length hl hL.level hs
  have hfew := hE.few.2.1
  have hst : (recStart a W).ps.proof.length = a.proof.length := rfl
  have hln : a.levels.length - 1 = i := by omega
  refine (keep hr (Last.commit_last hp hadd hG hSa hnA hnG hnS hE hI htb hL.level hi hlast hs hsz (by omega) hC hpc hr)).bind fun s1 ⟨h1, r1⟩ ↦ ?_
  rcases h1 with ⟨p1, w400, σ2, own2, s2, qs, q1, q2⟩ | h1 | h1
  · refine (keep r1 (Last.last_opened hp hopen haddO hSw0 hE hI htb hL.level hL.before q1 q2 w400 p1 r1)).bind fun s2 ⟨h2, r2⟩ ↦ h2.elim (fun h2 ↦ ?_) fun h ↦ .done _ (.inr h)
    refine (Tail.last_return hp hpd hmal hfree haddA hdup hround hfold hSr0 hSaA hS40 hE hI htb hL.level hL.before h2 r2).mono fun st' h3 ↦ h3.imp_left fun ⟨ps', e, h⟩ ↦ ?_
    unfold RecEnd
    rw [e]
    exact h
  · refine (Return.last_none hp hpd hfree (by omega) hS40 hE hI htb h1).mono fun st' ⟨s3, e1, e2, h⟩ ↦ .inl (end_none hE (.inr ⟨s3, ?_, e2, h⟩))
    rw [hln]
    exact e1
  · exact .done _ (.inr h1)

end

#guard_axioms link_rounds
#guard_axioms link_query
#guard_axioms link_open
#guard_axioms link_fold
#guard_axioms link_induce
#guard_axioms link_glue
#guard_axioms link_last

end ProverAsm.Whir.Rec.Chain
