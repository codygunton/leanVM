module

public import ProverAsm.Whir.Rec.Commit.GrindCut
public import ProverAsm.Whir.Rec.Commit.Play
import ProverAsm.Whir.Rec.Grind.Ground
import ProverAsm.Whir.Rec.Grind.Levels
import ProverAsm.Model.Whir.Induce.LanesEquiv
import ProverAsm.Heavy

/-!
# A level's next commitment: from the level's rounds to the call of `grind` (directives 2456 to 3209, x86-64)

`commit_grind`: from the cut `AtCommit` the code commits to the folded polynomial, sends the root and the out-of-domain value, and comes to the cut `AtGrind` in the model's state after `commit`. The process ends before only at a refused allocation.
-/

namespace ProverAsm.Whir.Rec.Commit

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

set_option linter.unusedSectionVars false

public section

/-- **After the rounds of level `i`** the folded polynomial has `2 ^ mu` scalars. -/
theorem roundsAt_psize {π : KeccakState → KeccakState} {levels : List Whir.Level} {start s : LevelState} {ρ i : Nat} (hl : Whir.ladder start.mu ρ = some levels) (hp : start.p.size = 2 ^ start.mu)
    (hs : roundsAt π levels start i = some s) : s.p.size = 2 ^ s.mu := by
  obtain ⟨s0, h1, h⟩ := Option.bind_eq_some_iff.mp hs
  obtain ⟨level, hv, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp h
  have h0 := (Grind.ladder_sizes hl hv).1
  rw [Grind.muAfter_eq, List.take_add_one, hv] at h0
  simp only [Option.toList_some, List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil] at h0
  have hi := (List.getElem?_eq_some_iff.mp hv).1
  have hsum : (levels.map (·.fold)).sum ≤ start.mu := by
    have h2 := (Grind.ladder_sizes hl (l := levels.length - 1) (List.getElem?_eq_getElem (by omega))).1
    rw [Grind.muAfter_eq, show levels.length - 1 + 1 = levels.length by omega, List.take_length] at h2
    omega
  obtain ⟨hz, hm⟩ := ProverAsm.Model.Whir.Recursive.levelAt_size hp hsum i s0 hi h1
  exact ProverAsm.Model.Whir.Recursive.rounds_size (π := π) _ _ _ _ _ hz (by omega) r hr

section
variable [Host] {rt : Runtime} {S Sr Sd Sc Se : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W : Array E}
  {m0 : MachineData} {own : List (BitVec 64 × Nat)} {k kl kd kt i lanes : Nat} {level next : Whir.Level} {before s : LevelState} {st s0 : MachineState} {StpS : MachineState → Prop} {Ss : Nat}

local notation "taken" => a.owned ++ a.psBufs.blocks

/-- **From the level's rounds to the call of `grind`.** -/
theorem commit_grind (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb) (hhole : HoleOff rt) (hp : Placed recCode k) (hpl : Placed log2Code kl) (hpd : Placed spanCode kd)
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
    (hstk : ProverX64V3Clmul.Mle.EqTab.frameSize + ProverX64V3Clmul.Mle.FillTab.stackFor s.mu Sc ≤ Se) (hSo : observeStack + (recFrame + 8) ≤ S) (hSa : addRootStack Sr + (recFrame + 8) ≤ S) (hbud : rt.budget + 112 ≤ Sd) (hSrd : Sr + 112 ≤ Sd)
    (hS : Sd + drainFrame + 8 + recFrame ≤ S) (hSr : Sr + (recFrame + 8) ≤ S) (hS4 : 40 + (recFrame + 8) ≤ S)
    (hv : a.levels[i]? = some level) (hn : a.levels[i + 1]? = some next) (hs : roundsAt keccakF1600 a.levels (recStart a W) i = some s)
    (hC : AtCommit rt S σ T pool wp tb cell sc a m0 σ' own i level before s st.data) (hpc : st.pc = Host.addrOf (k + 2456)) (hr : Reaches s0 st) {R : MachineState → Prop} (stop : ∀ st', StageStop (recStage k) s0 st' → R st')
    (cont : ∀ st' σ'' own' s' z, commitAt keccakF1600 a.levels (recStart a W) i = some (s', z) → AtGrind rt S σ T pool wp tb cell sc a m0 σ'' own' i level next before s' z st'.data → st'.pc = Host.addrOf (k + 3209) → Reaches s0 st' → R st') : Eventually (step1 Host.exe) R st := by
  have hl : Whir.ladder a.μ a.ρ = some a.levels := hE.pre.2.2.2.2.2.2.2.1
  have hsz : s.p.size = 2 ^ s.mu := roundsAt_psize (start := recStart a W) hl (by show (LeanVM.Prover.stackTableA a.μ a.stack.toArray).size = _; rw [LeanVM.Prover.stackTableA, Array.size_ofFn]; rfl) hs
  obtain ⟨-, h5⟩ := sizes_ok (start := recStart a W) hl hs hn hsz
  obtain ⟨-, h31, h0f, -, -, h1, -⟩ := Grind.roundsAt_sizes hs hl hv
  have h2 : 1 ≤ next.logInvRate := Nat.le_trans (ProverAsm.Model.Whir.Recursive.ladder_range hl).2.1 (Grind.ladder_sizes hl hn).2.2.2.2.1
  have hg := Grind.roundsAt_ground hs hv h0f
  obtain ⟨sp, pb, hh, hps, hbl, hnd, hA⟩ := hC.base.transcript
  refine commit_root hE hI htb hp hpl hpd hstd hnew halloc hcopy hfin hmsg hrows hsink hSr hS4 hv hn hs hsz hC hpc hr stop fun st2 σ2 l2 w ev tb' nodes n cap hM hpc2 r15 hcom hcb hnr hz hr2 ↦ ?_
  have hsubA : ∀ b ∈ own, b ∈ (nodes, 32 * cap) :: (w, 8 * n) :: (tabBlocks ev tb' (s.mu - next.fold + next.logInvRate) ++ own) := fun b hb ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ hb))
  have hps2 : ProverStateAt st2.data.dmem a.ps sp s.ps.proof s.ps.openings pb := Eqs.proverState (fun j hj ↦ hM.state _ (inRange_lt' hj)) hM.same hbl hps
  obtain ⟨⟨-, -, -, hv1, hdg, -⟩, -, -, -, -, hnodes, -⟩ := id hcom
  have h0 : cutNodes (s.mu - next.fold + next.logInvRate) (cutOf (s.mu - next.fold + next.logInvRate)) (ligeroCommitExt s.p (s.mu - next.fold) next.fold next.logInvRate) ≠ [] := List.ne_nil_of_length_pos (nodes_pos _ _)
  obtain ⟨b, hb, rfl, hbc⟩ := hnodes.resolve_left (Nat.ne_of_gt (Nat.mul_pos (by decide) (nodes_pos _ _)))
  have hroot := cutNodes_last _ _ h0
  obtain ⟨s', g1, g2, g3, g4, g5, g6, g7, g8⟩ := commit_play (next := next) hh hroot
  have h512 : FrWord m0 512 s.p.size st2.data := by
    obtain ⟨q, ⟨⟨c, -, -, h16, -⟩, -⟩, -⟩ := hC.base.tables.1
    rw [Array.length_toList] at h16
    exact hM.word (show FrWord m0 512 s.p.size st.data from ProverAsm.Bus.X64.wordAt_of_usizeAt (by rw [show 512 = 496 + 16 from rfl, fr_off]; exact h16)) (by decide +kernel) (by decide)
  have h7824 : FrWord m0 7824 a.ps.toNat st2.data := by
    have := hC.base.fixed.words (7824, a.ps.toNat) (by simp [recFixed])
    rw [hC.base.fixed.rsp] at this
    exact hM.word this (by decide +kernel) (by decide)
  have hndp : (pb.blocks.map (·.1)).Nodup := (List.nodup_append.mp hnd).2.1
  have hstay : Stays own (without own ((hdrOf pb.proof).block 1)) (levelBufs m0 st.data) := fun b hb hq ↦ mem_without.mpr ⟨hb, fun hx ↦ by
    obtain ⟨rest, hsp, -⟩ := blocks_split hps
    exact (List.nodup_append.mp hnd).2.2 _ (List.mem_append_left _ hq) _ (List.mem_map_of_mem (hsp ▸ List.mem_append_left _ hx)) rfl⟩
  have hP := (tables_keep hM.frame (hM.same.sub fun b hb ↦ (mem_without.mp hb).1) (own' := without _ ((hdrOf pb.proof).block 1)) (fun b hb ↦ mem_without.mpr ⟨hsubA b (mem_without.mp hb).1, (mem_without.mp hb).2⟩)
    hC.base.tables hC.base.capW (by decide +kernel) (by decide) hstay).1
  refine send_all hE hI htb (tab_align hE) hhole hp hpt hplt htls hd hmem hfree hobs hsend hadd hsamp heq hSc hSe hstk hSo hSa hbud hSrd hS hM.kept r15 (cap := b.2) (by rw [show 2808 = 2688 + 120 from rfl, fr_off]; exact hv1) hdg h0 hb hbc
    (by omega) (by omega) hsz hz.log h512 (hM.word hC.base.inTask (by decide +kernel) (by decide)) h7824 hP hps2 (fun b hb ↦ hsubA b (hbl b hb)) hndp (hh.ground.symm.trans hg) hpc2 hr2 stop
    fun st3 σ3 l3 v buf ↦ ?_
  intro z hk3 hf3 ho3 hpc3 heq3 rdi r14 r13 v1 r15' r12 rbx hvb hps3 hr3
  refine cont st3 σ3 _ s' z ?_ (grind_cut hE h1 h2 hC hps hbl hnd hA hM hcom hcb hnr hz hk3 hf3 ho3 heq3 ?_ rdi r14 r13 v1 r15' r12 rbx hvb hps3 g6 g7 g8 g2 g3 g4 g5) hpc3 hr3
  · unfold commitAt
    rw [hs, Option.bind_some, hn, Option.bind_some]
    exact g1
  · rw [Array.length_toList, ProverAsm.Model.Whir.Induce.size_eqTable]
    exact Nat.two_pow_pos _

end

end

#guard_axioms commit_grind

end ProverAsm.Whir.Rec.Commit
