module

public import ProverAsm.Whir.Rec.Commit.MessageEnd
public import ProverAsm.Whir.Rec.Commit.RowsEnd
public import ProverAsm.Whir.Rec.Commit.RootAll
public import ProverAsm.Whir.Rec.Commit.Front
import ProverAsm.Whir.Rec.Grind.Ground
import ProverAsm.Whir.Rec.Grind.Levels
import ProverAsm.Heavy

/-!
# A level's next commitment: from the level's rounds to the new commitment (directives 2456 to 2818, x86-64)

- `encode_all`: the plan, then one of the two ways of the encode.
- `commit_root`: then the tree, and the new commitment in its place.
-/

namespace ProverAsm.Whir.Rec.Commit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit ProverAsm.Contract.Commit.Merkle ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Model.Merkle ProverAsm.Whir.Rec.Kit ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64
open ProverAsm.Commit.X64.Finish (FlagsSet)
open ProverX64V3Clmul.Runtime (SpecOrAbort AllocAbort MemoryAbort)
open ProverAsm.Model.Whir.Recursive (LevelState roundsAt)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol

set_option linter.unusedSectionVars false

@[expose] public section

/-- The words of the frame that the encode leaves and that later steps or cuts read: the offset and the value. -/
def commitWords (i : Nat) (level next : Whir.Level) (s : LevelState) : List (Nat × Nat) :=
  [(224, 16), (752, 2), (784, 0), (40, 2 ^ (s.mu - 4 + next.logInvRate)), (88, 2 ^ s.mu), (160, s.mu), (720, 63 - s.mu), (656, 2 ^ (s.mu + level.logInvRate)), (2576, i + 1)]

/-- The check of `ladder_small`. -/
def smallOk (μ : Nat) (levels : List Whir.Level) (l : Nat) : Bool := levels[l + 1]?.all fun next ↦ Nat.ble (μ - ((levels.take (l + 1)).map (·.fold)).sum - 4 + next.logInvRate) 48

end

public section

theorem small_table : ((List.range 31).all fun μ ↦ (List.range 5).all fun ρ ↦ (List.range ((Whir.ladder μ ρ).getD []).length).all (smallOk μ ((Whir.ladder μ ρ).getD []))) = true := by
  decide +kernel

/-- **A later commitment has at most `2^48` rows.** -/
theorem ladder_small {μ ρ l : Nat} {levels : List Whir.Level} {next : Whir.Level} (h : Whir.ladder μ ρ = some levels) (hn : levels[l + 1]? = some next) : Grind.muAfter μ levels l - 4 + next.logInvRate ≤ 48 := by
  obtain ⟨h1, h2⟩ := Grind.ladder_some h
  have ht := List.all_eq_true.mp (List.all_eq_true.mp small_table μ (List.mem_range.mpr h1)) ρ (List.mem_range.mpr h2)
  rw [h, Option.getD_some] at ht
  rw [Grind.muAfter_eq]
  have := List.all_eq_true.mp ht l (List.mem_range.mpr (by have := (List.getElem?_eq_some_iff.mp hn).1; omega))
  simpa only [smallOk, hn, Option.all_some, Nat.ble_eq] using this

theorem commitWords_clear {i : Nat} {level next : Whir.Level} {s : LevelState} {Ls : List (Nat × Nat)} (h : ([224, 752, 784, 40, 88, 160, 720, 656, 2576].all fun o ↦ clear Ls o) = true) : ∀ w ∈ commitWords i level next s, clear Ls w.1 = true := fun w hw ↦ by
  refine List.all_eq_true.mp h w.1 ?_
  have := List.mem_map_of_mem (f := (·.1)) hw
  simpa only [commitWords, List.map_cons, List.map_nil] using this

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W : Array E}
  {m0 : MachineData} {own : List (BitVec 64 × Nat)} {k kl kd i lanes : Nat} {level next : Whir.Level} {before s : LevelState} {st s0 : MachineState} {StpS : MachineState → Prop} {Ss : Nat}

local notation "taken" => a.owned ++ a.psBufs.blocks

/-- **From the level's rounds to the end of the encode.** -/
theorem encode_all (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb) (hp : Placed recCode k) (hpl : Placed log2Code kl)
    (hstd : ∀ σ dim, SpecOrAbort (Kraken.label! standardLabel) (StandardPre rt Sr σ dim) (StandardPost rt Sr σ dim))
    (hnew : ∀ σ nl rw dw lw, SpecOrAbort (Kraken.label! newLabel) (NewPre rt Sr σ nl rw dw lw) (NewPostAligned rt Sr σ lanes nl rw dw lw)) (halloc : RustAllocSpec rt Sr) (hcopy : MemcpySpec rt Sr)
    (hmsg : WithMessageSpecTo MemoryAbort StpS InHole rt Sr Ss cell tb sc.off) (hrows : TransformRowsSpecOnceTo MemoryAbort StpS InHole rt Sr Ss cell tb sc.off)
    (hsink : RecSink StpS rt S Sr Ss lanes σ T pool wp tb cell sc taken a.ps m0) (hSr : Sr + (recFrame + 8) ≤ S) (hS4 : 40 + (recFrame + 8) ≤ S)
    (hv : a.levels[i]? = some level) (hn : a.levels[i + 1]? = some next) (hs : roundsAt keccakF1600 a.levels (recStart a W) i = some s) (hsz : s.p.size = 2 ^ s.mu)
    (hC : AtCommit rt S σ T pool wp tb cell sc a m0 σ' own i level before s st.data) (hpc : st.pc = Host.addrOf (k + 2456)) (hr : Reaches s0 st) {R : MachineState → Prop} (stop : ∀ st', StageStop (recStage k) s0 st' → R st')
    (cont : ∀ st' σ'' lines'' ev tb' np up ups f nf w n, Encoded rt S σ T pool wp tb cell sc taken a.ps m0 st.data.dmem own lanes (s.mu - 4) next.logInvRate s.p (commitWords i level next s) σ'' lines'' ev tb' np up ups f nf w n st'.data →
      1 ≤ s.mu - 4 → s.mu - 4 ≤ 26 → st'.pc = Host.addrOf (k + 2780) → Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hl : Whir.ladder a.μ a.ρ = some a.levels := hE.pre.2.2.2.2.2.2.2.1
  have hsm := ladder_small hl hn
  rw [← show s.mu = Grind.muAfter a.μ a.levels i from Grind.roundsAt_mu hs] at hsm
  obtain ⟨q, hq, hqo⟩ := hC.base.tables.1
  have w504 : wordOf st.data.dmem (fr m0 504) 8 = q.toNat := by
    obtain ⟨⟨cap, -, h8, -⟩, -⟩ := hq
    exact usize_word (by rw [show 504 = 496 + 8 from rfl, fr_off]; exact h8)
  have h1 : 1 ≤ 2 ^ s.mu := Nat.one_le_two_pow
  obtain ⟨⟨q', c⟩, hqc, rfl, hc⟩ : ∃ b ∈ own, b.1 = q ∧ 24 * s.p.toList.length ≤ b.2 := hqo.resolve_left (by rw [Array.length_toList, hsz]; omega)
  rw [Array.length_toList] at hc
  refine commit_front hE hI htb hp hpl hstd hnew hSr (by omega) hv hn hs hsz hC hpc hr stop fun st1 σ1 l1 ev tb' np up ups hM hN hB hap hal hz w136 w16 w224 w40 w752 w784 w96 hL1 hL2 hr1 hr2 rbx rbp r13 r15 r8 hlt hway hre ↦ ?_
  have e4 : s.mu - 4 + 4 = s.mu := by omega
  have hP : Planned rt S σ T pool wp tb cell sc taken a.ps m0 st.data.dmem own lanes (s.mu - 4) next.logInvRate s.p q' (commitWords i level next s) σ1 l1 ev tb' np up ups st1.data := by
    refine ⟨hM, hN, hB, hap, hal, fun w hw ↦ ?_, w136, w16, by rw [e4]; exact hz.size, w504 ▸ w96, ⟨hL1, hL2⟩, ⟨hr1, hr2⟩, hsm, by rw [e4]; exact hsz, rbx, rbp, r13, r15, by rw [e4]; exact r8, hlt⟩
    simp only [commitWords, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals refine ⟨Nat.ble_eq.mp rfl, ?_⟩
    exacts [w224, w752, w784, w40, hz.size, hz.log, hz.lz, hz.domain, hz.next]
  rcases hway with ⟨hpc1, hplan, r14⟩ | ⟨hpc1, hplan, rax, r12⟩
  · exact encode_rows hE hI htb hp halloc hrows hsink hSr hP (commitWords_clear (by decide)) hqc hc hq.2 hplan r14 hpc1 hre stop fun st2 σ2 l2 f nf w n h1 h2 h3 ↦ cont st2 σ2 l2 ev tb' np up ups f nf w n h1 hL1 hL2 h2 h3
  · exact encode_message hE hI htb hp halloc hcopy hmsg hsink hSr hP (commitWords_clear (by decide)) hqc hc hq.2 hplan rax (by rw [r12, Nat.add_sub_cancel]) hpc1 hre stop
      fun st2 σ2 l2 f nf w n h1 h2 h3 ↦ cont st2 σ2 l2 ev tb' np up ups f nf w n h1 hL1 hL2 h2 h3

/-- **From the level's rounds to the new commitment.** -/
theorem commit_root (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb) (hp : Placed recCode k) (hpl : Placed log2Code kl) (hpd : Placed spanCode kd)
    (hstd : ∀ σ dim, SpecOrAbort (Kraken.label! standardLabel) (StandardPre rt Sr σ dim) (StandardPost rt Sr σ dim))
    (hnew : ∀ σ nl rw dw lw, SpecOrAbort (Kraken.label! newLabel) (NewPre rt Sr σ nl rw dw lw) (NewPostAligned rt Sr σ lanes nl rw dw lw)) (halloc : RustAllocSpec rt Sr) (hcopy : MemcpySpec rt Sr)
    (hfin : ∀ σ st np up ups fp, SpecOrAbort (Kraken.label! finishLabel) (fun m ↦ FinishPre rt Sr lanes σ st np up ups fp m ∧ FlagsSet m.dmem fp) fun m m' ↦ FinishPostCap rt Sr σ st np up ups fp m m' ∧ m'.df = false)
    (hmsg : WithMessageSpecTo MemoryAbort StpS InHole rt Sr Ss cell tb sc.off) (hrows : TransformRowsSpecOnceTo MemoryAbort StpS InHole rt Sr Ss cell tb sc.off)
    (hsink : RecSink StpS rt S Sr Ss lanes σ T pool wp tb cell sc taken a.ps m0) (hSr : Sr + (recFrame + 8) ≤ S) (hS4 : 40 + (recFrame + 8) ≤ S)
    (hv : a.levels[i]? = some level) (hn : a.levels[i + 1]? = some next) (hs : roundsAt keccakF1600 a.levels (recStart a W) i = some s) (hsz : s.p.size = 2 ^ s.mu)
    (hC : AtCommit rt S σ T pool wp tb cell sc a m0 σ' own i level before s st.data) (hpc : st.pc = Host.addrOf (k + 2456)) (hr : Reaches s0 st) {R : MachineState → Prop} (stop : ∀ st', StageStop (recStage k) s0 st' → R st')
    (cont : ∀ st' σ'' lines' (w ev tb' nodes : BitVec 64) (n cap : Nat), let own' := (nodes, 32 * cap) :: (w, 8 * n) :: (tabBlocks ev tb' (s.mu - next.fold + next.logInvRate) ++ own)
      Mid rt S σ T pool wp tb cell sc taken a.ps m0 st.data.dmem own recFrame σ'' lines' own' (frsF ++ frsG ++ frsR) st'.data → st'.pc = Host.addrOf (k + 2818) → reg st'.data .r15 = fr m0 3136 →
      CommitmentHeld own' (fr m0 2688) ⟨ev, tb', nodes⟩ s.p (s.mu - next.fold) next st'.data → CodewordBuf st'.data.dmem (fr m0 2688) = some (w, 8 * n) → NewRows m0 s next st'.data → RecSizes m0 i level s st'.data →
      Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hl : Whir.ladder a.μ a.ρ = some a.levels := hE.pre.2.2.2.2.2.2.2.1
  obtain ⟨⟨-, h4, -⟩, -⟩ := sizes_ok (start := recStart a W) hl hs hn hsz
  have mem : ∀ {o v : Nat} {m : MachineData}, FrWords m0 (commitWords i level next s) m → (o, v) ∈ commitWords i level next s → FrWord m0 o v m := fun h hm ↦ (h _ hm).2
  refine encode_all hE hI htb hp hpl hstd hnew halloc hcopy hmsg hrows hsink hSr hS4 hv hn hs hsz hC hpc hr stop fun st1 σ1 l1 ev tb' np up ups f nf w n hN hL1 hL2 hpc1 hr1 ↦ ?_
  refine root_all (home_of hE hI htb) (args_of hE hI) hp hpd hcopy hfin hSr hS4 hN hL2 h4 rfl (by simp [commitWords]) (by simp [commitWords]) (by simp [commitWords]) (by simp [commitWords]) (commitWords_clear (by decide)) hpc1 hr1 stop
    fun st2 σ2 nodes cap hM hpc2 r15 hcom hcb w1 w2 hw hr2 ↦ ?_
  have cont := cont st2 σ2 l1 w ev tb' nodes n cap
  unfold NewRows at cont
  simp only [h4] at cont
  exact cont hM hpc2 r15 hcom hcb ⟨w1, w2⟩ ⟨mem hw (by simp [commitWords]), mem hw (by simp [commitWords]), mem hw (by simp [commitWords]), mem hw (by simp [commitWords]), mem hw (by simp [commitWords])⟩ hr2

end

end

#guard_axioms ladder_small
#guard_axioms encode_all
#guard_axioms commit_root

end ProverAsm.Whir.Rec.Commit
