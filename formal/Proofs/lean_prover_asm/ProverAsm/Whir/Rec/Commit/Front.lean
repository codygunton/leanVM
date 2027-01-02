module

public import ProverAsm.Whir.Rec.Commit.Part1
public import ProverAsm.Whir.Rec.Commit.Std
public import ProverAsm.Whir.Rec.Commit.New
public import ProverAsm.Whir.Rec.Commit.EncodePlan
public import ProverAsm.Whir.Rec.Grind.Levels
public import ProverAsm.Commit.X64.Keep.Builder
public import ProverAsm.Whir.X64.RecDrain.Facts
import ProverAsm.Heavy

/-!
# A level's next commitment: from the level's rounds to the plan of the encode (directives 2456 to 2604 or 2719, x86-64)

`commit_front`: the sizes, the tables of the encode, the Merkle builder and the plan, as one theorem. It ends at one of two blocks: 2604 if the plan has a gathered pass, 2719 if every layer is deep.

- `sizes_ok`: what the model gives of the sizes. The ladder gives one more folded variable, at least, and a rate of at least one.
- `tab_align`: the shuffle `.LCPI677_0`, which the out-of-domain value's job loads, is 16-aligned. `RecEntry` has it: the shuffle is one of the tables that the prover reads.
-/

namespace ProverAsm.Whir.Rec.Commit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Whir.Rec.Kit ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64 ProverAsm.Contract.Commit.Merkle ProverAsm.Model.Merkle
open ProverX64V3Clmul.Runtime (SpecOrAbort AllocAbort)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Prover LeanVM.Protocol.KeccakHash
open ProverAsm.Model.Whir.Recursive (LevelState roundsAt)
open ProverAsm.Whir.X64.RecDrain (tabA)

set_option linter.unusedSectionVars false

@[expose] public section

/-- The ranges of the frame that the stretch writes. -/
def frsF : List (Nat × Nat) := (frOf limC ++ [(1504, 1552)]) ++ (frsN ++ [(136, 144)])

/-- The blocks of the encode's tables. -/
def tabBlocks (ev tb : BitVec 64) (N : Nat) : List (BitVec 64 × Nat) := [(ev, 8 * (nttEvals N).length), (tb, tableBytes * N)]

end

public section

/-- **The sizes of the level's next commitment.** -/
theorem sizes_ok {levels : List Whir.Level} {start s : LevelState} {ρ i : Nat} {next : Whir.Level} {π : KeccakState → KeccakState} (hl : Whir.ladder start.mu ρ = some levels) (hs : roundsAt π levels start i = some s)
    (hn : levels[i + 1]? = some next) (hsz : s.p.size = 2 ^ s.mu) : SizesOk s next ∧ 5 ≤ s.mu := by
  obtain ⟨h4, h1, h24, -⟩ := ProverAsm.Model.Whir.Recursive.level_ok hl (by omega) hn
  have h0 := (Grind.ladder_sizes hl hn).1
  have hm := Grind.roundsAt_mu hs
  have h31 := (ProverAsm.Model.Whir.Recursive.ladder_range hl).1
  rw [Grind.muAfter_eq] at h0 hm
  rw [List.take_add_one, hn] at h0
  simp only [Option.toList_some, List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, h4] at h0
  exact ⟨⟨hsz, h4, by omega, by omega, h1, h24⟩, by omega⟩

/-- The rows of the stack's codeword, from the ladder's first level. -/
theorem first_rows {levels : List Whir.Level} {start s : LevelState} {ρ : Nat} {level : Whir.Level} {π : KeccakState → KeccakState} (hl : Whir.ladder start.mu ρ = some levels) (hs : roundsAt π levels start 0 = some s)
    (hv : levels[0]? = some level) : s.mu + level.logInvRate = (levels.map (·.logInvRate)).headD 0 + start.mu - (levels.map (·.fold)).headD 0 := by
  have h0 := (Grind.ladder_sizes hl hv).1
  have hm := Grind.roundsAt_mu hs
  cases levels with
  | nil => cases hv
  | cons x xs =>
    obtain rfl := Option.some.inj hv
    simp only [Grind.muAfter_eq, Nat.zero_add, List.take_succ_cons, List.take_zero, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at h0 hm
    simp only [List.map_cons, List.headD_cons]
    omega

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W : Array E}
  {m0 : MachineData} {own : List (BitVec 64 × Nat)} {k kl i lanes : Nat} {level next : Whir.Level} {before s : LevelState} {st s0 : MachineState}

local notation "taken" => a.owned ++ a.psBufs.blocks

omit [Host] in
/-- **The shuffle of the out-of-domain value's job is aligned.** -/
theorem tab_align [Kraken.Labels] (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) : (tabA : BitVec 64).toNat % 16 = 0 := by
  obtain ⟨-, -, -, -, ⟨-, -, htab, -⟩, -⟩ := hE.pre
  exact (htab (".LCPI677_0", shuffleA) (List.mem_append_left _ (by decide +kernel))).1.2

/-- The tables in a later state of the stretch. -/
theorem ntt_kept {f : Nat} {σ' : RtState} {lines' : Nat → BitVec 64 × Nat} {own' : List (BitVec 64 × Nat)} {L : List (Nat × Nat)} {m m' : MachineData} (h : Mid rt S σ T pool wp tb cell sc taken a.ps m0 m.dmem own f σ' lines' own' L m')
    (hc : clear L 1504 48 = true) {ev tb' : BitVec 64} {N : Nat} (hn : NttAt m.dmem (fr m0 1504) ev tb' N) (ho : ∀ b ∈ tabBlocks ev tb' N, b ∈ own) : NttAt m'.dmem (fr m0 1504) ev tb' N :=
  (h.frame.fr hc (by decide)).ntt (Eqs.ofOwn h.same (.inr ⟨_, ho _ List.mem_cons_self, rfl, Nat.le_refl _⟩))
    (Eqs.ofOwn h.same (.inr ⟨_, ho _ (List.mem_cons_of_mem _ List.mem_cons_self), rfl, Nat.le_refl _⟩)) hn

/-- **The new builder in a later state**: its record and its blocks are the same. -/
theorem builder_kept {f : Nat} {σ' : RtState} {lines' : Nat → BitVec 64 × Nat} {own' : List (BitVec 64 × Nat)} {L : List (Nat × Nat)} {m m' : MachineData} (h : Mid rt S σ T pool wp tb cell sc taken a.ps m0 m.dmem own f σ' lines' own' L m')
    (hc : clear L 1168 328 = true) {n lanes : Nat} {np up : BitVec 64} {ups : List (BitVec 64)} (hB : BuilderAt m.dmem (fr m0 1168) lanes (Builder.new n 48 48 48 lanes) np up ups none)
    (ho : ∀ b ∈ builderBlocks (fr m0 1168) np up ups (Builder.new n 48 48 48 lanes), b ∈ own) : BuilderAt m'.dmem (fr m0 1168) lanes (Builder.new n 48 48 48 lanes) np up ups none := by
  refine ProverAsm.Commit.X64.Keep.builderAt_agree hB (fun q ⟨r, hr, hq⟩ ↦ ?_) fun j q v _ _ _ hv ↦ by simp [Builder.new] at hv
  have hr : r ∈ (fr m0 1168, builderBytes) :: (builderRegions (fr m0 1168) np up ups none (Builder.new n 48 48 48 lanes)).tail := hr
  rcases List.mem_cons.mp hr with rfl | hr
  · obtain ⟨j, hj, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hq
    exact h.frame.fr hc (by decide) j hj
  · exact h.same r (ho r (List.mem_filter.mpr ⟨hr, decide_eq_true (Nat.lt_of_le_of_lt (Nat.zero_le _) hq)⟩)) q hq

theorem recSizes_kept {L : List (Nat × Nat)} {m m' : MachineData} (h : FrSame m0 recFrame frN L m.dmem m'.dmem) (hc : ([88, 160, 720, 656, 2576].all fun o ↦ clear L o) = true) (hz : RecSizes m0 i level s m) : RecSizes m0 i level s m' := by
  have c := List.all_eq_true.mp hc
  exact ⟨h.frWord hz.size (c 88 (by decide)) (by decide), h.frWord hz.log (c 160 (by decide)) (by decide), h.frWord hz.lz (c 720 (by decide)) (by decide), h.frWord hz.domain (c 656 (by decide)) (by decide),
    h.frWord hz.next (c 2576 (by decide)) (by decide)⟩

/-- **From the level's rounds to the plan of the encode**: the tables `ev`, `tb'`, the builder at 1168, the address of the builder at 136, and the plan in registers. -/
theorem commit_front (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb) (hp : Placed recCode k) (hpl : Placed log2Code kl)
    (hstd : ∀ σ dim, SpecOrAbort (Kraken.label! standardLabel) (StandardPre rt Sr σ dim) (StandardPost rt Sr σ dim))
    (hnew : ∀ σ nl rw dw lw, SpecOrAbort (Kraken.label! newLabel) (NewPre rt Sr σ nl rw dw lw) (NewPostAligned rt Sr σ lanes nl rw dw lw)) (hSr : Sr + (recFrame + 8) ≤ S) (hS2 : 24 + (recFrame + 8) ≤ S)
    (hv : a.levels[i]? = some level) (hn : a.levels[i + 1]? = some next) (hs : roundsAt keccakF1600 a.levels (recStart a W) i = some s) (hsz : s.p.size = 2 ^ s.mu)
    (hC : AtCommit rt S σ T pool wp tb cell sc a m0 σ' own i level before s st.data) (hpc : st.pc = Host.addrOf (k + 2456)) (hr : Reaches s0 st) {R : MachineState → Prop} (stop : ∀ st', StageStop (recStage k) s0 st' → R st')
    (cont : ∀ (st' : MachineState) (σ'' : RtState) (lines' : Nat → BitVec 64 × Nat) (ev tb' np up : BitVec 64) (ups : List (BitVec 64)),
      let L := s.mu - 4
      let rate := next.logInvRate
      let B := Builder.new (2 ^ (L + rate)) 48 48 48 lanes
      Mid rt S σ T pool wp tb cell sc taken a.ps m0 st.data.dmem own recFrame σ'' lines' (builderBlocks (fr m0 1168) np up ups B ++ (tabBlocks ev tb' (L + rate) ++ own)) frsF st'.data →
      NttAt st'.data.dmem (fr m0 1504) ev tb' (L + rate) → BuilderAt st'.data.dmem (fr m0 1168) lanes B np up ups none →
      (builderRegions (fr m0 1168) np up ups none B).Pairwise (fun r r' ↦ Apart r.1 r.2 r'.1 r'.2) → (∀ u ∈ ups, u.toNat % 8 = 0) → RecSizes m0 i level s st'.data →
      FrWord m0 136 (fr m0 1168).toNat st'.data → FrWord m0 16 rate st'.data → FrWord m0 224 16 st'.data → FrWord m0 40 (2 ^ (L + rate)) st'.data → FrWord m0 752 2 st'.data → FrWord m0 784 0 st'.data →
      FrWord m0 96 (wordOf st.data.dmem (fr m0 504) 8) st'.data → 1 ≤ L → L ≤ 26 → 1 ≤ rate → rate ≤ 24 →
      reg st'.data .rbx = BitVec.ofNat 64 (L + rate) → reg st'.data .rbp = BitVec.ofNat 64 2730 → reg st'.data .r13 = BitVec.ofNat 64 48 → reg st'.data .r15 = BitVec.ofNat 64 (planDeepStart T (L + rate) 48 rate) →
      reg st'.data .r8 = BitVec.ofNat 64 (3 * 2 ^ s.mu) → planDeepStart T (L + rate) 48 rate < L + rate →
      (st'.pc = Host.addrOf (k + 2604) ∧ rate < planDeepStart T (L + rate) 48 rate ∧ reg st'.data .r14 = BitVec.ofNat 64 rate ∨
        st'.pc = Host.addrOf (k + 2719) ∧ planDeepStart T (L + rate) 48 rate = rate ∧ reg st'.data .rax = BitVec.ofNat 64 (planParLog T (L + rate)) ∧ reg st'.data .r12 = BitVec.ofNat 64 (L + rate - rate)) →
      Reaches s0 st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hl : Whir.ladder a.μ a.ρ = some a.levels := hE.pre.2.2.2.2.2.2.2.1
  have H := home_of hE hI htb
  have hAr := args_of hE hI
  have R0 := ro_of hE hI
  have hT : T < 2 ^ 56 := hE.few.2.2
  obtain ⟨hO, h5⟩ := sizes_ok (start := recStart a W) hl hs hn hsz
  obtain ⟨-, h4, hle, h30, h1r, h24⟩ := id hO
  have hS : recFrame + 8 ≤ S := by omega
  refine sizes_walk hE H hAr hS hp hC hpc hn hO (fun hi ↦ by subst hi; exact first_rows (start := recStart a W) hl hs hv) hr fun st1 lines' hM1 hpc1 hret1 hr1 hdi hsi rbx1 r14 r15 r13 w16 hz1 w752 w784 w96 ↦ ?_
  have hk1 := hM1.kept
  refine standard_call hE H hAr R0 hstd hSr (Mid.start hk1) hpc1 hr1 hdi (N := s.mu - 4 + next.logInvRate) (hsi.trans (Nat.add_comm _ _)) (by omega) (by omega) stop fun st2 σ2 ev tb' hM2 hpc2 hsv hN2 hr2 ↦ ?_
  have w2 : ∀ {o v : Nat}, FrWord m0 o v st1.data → clear ([] ++ [(1504, 1552)]) o = true → o + 8 ≤ frN → FrWord m0 o v st2.data := fun h h1 h2 ↦ hM2.word h h1 h2
  refine new_call hE H hAr R0 hp hnew hSr hM2.kept (hpc2.trans hret1) hr2 (by omega) h30 h24 (by rw [hsv _ rfl]; exact rbx1) (by rw [hsv _ rfl]; exact r14) (by rw [hsv _ rfl]; exact r15) (by rw [hsv _ rfl]; exact r13)
    (w2 w16 (by decide) (by decide)) stop fun st3 σ3 np up ups hM3 hpc3 hB3 hap hal rbx3 r143 r153 r133 w224 _ w40 hr3 ↦ ?_
  have w3 : ∀ {o v : Nat}, FrWord m0 o v st1.data → (clear ([] ++ [(1504, 1552)]) o && clear frsN o) = true → o + 8 ≤ frN → FrWord m0 o v st3.data := fun h h1 h2 ↦
    hM3.word (w2 h (Bool.and_eq_true _ _ ▸ h1).1 h2) (Bool.and_eq_true _ _ ▸ h1).2 h2
  have hz3 : RecSizes m0 i level s st3.data := recSizes_kept hM3.frame (by decide) (recSizes_kept hM2.frame (by decide) hz1)
  have e4 : s.mu - 4 + 4 = s.mu := by omega
  refine plan_all H hAr hS hp hpl hS2 (L := s.mu - 4) (rate := next.logInvRate) hM3.kept hT (by omega) (by omega) h1r h24 (reg_nat rbx3) (reg_nat r133) (reg_nat r143) r153 (by rw [e4]; exact hz3.size)
    (w3 w16 (by decide) (by decide)) hpc3 hr3 fun st4 hM4 w136 rbx4 rbp4 r134 r154 r8 hlt hway hr4 ↦ ?_
  have w4 : ∀ {o v : Nat}, FrWord m0 o v st3.data → clear [(136, 144)] o = true → o + 8 ≤ frN → FrWord m0 o v st4.data := fun h h1 h2 ↦ hM4.word h h1 h2
  have ht : ∀ b ∈ tabBlocks ev tb' (s.mu - 4 + next.logInvRate), b ∈ (ev, 8 * (nttEvals (s.mu - 4 + next.logInvRate)).length) :: (tb', tableBytes * (s.mu - 4 + next.logInvRate)) :: own := fun b hb ↦
    List.mem_append_left own hb
  rw [e4] at r8
  exact cont st4 σ3 lines' ev tb' np up ups ((hM1.trans hM2).trans (hM3.trans hM4)) (ntt_kept hM4 (by decide) (ntt_kept hM3 (by decide) hN2 ht) fun b hb ↦ List.mem_append_right _ (ht b hb))
    (builder_kept hM4 (by decide) hB3 fun b hb ↦ List.mem_append_left _ hb) hap hal (recSizes_kept hM4.frame (by decide) hz3) w136 (w4 (w3 w16 (by decide) (by decide)) (by decide) (by decide)) (w4 w224 (by decide) (by decide))
    (w4 w40 (by decide) (by decide)) (w4 (w3 w752 (by decide) (by decide)) (by decide) (by decide)) (w4 (w3 w784 (by decide) (by decide)) (by decide) (by decide)) (w4 (w3 w96 (by decide) (by decide)) (by decide) (by decide))
    (by omega) (by omega) h1r h24 rbx4 rbp4 r134 r154 r8 hlt hway hr4

end

end

#guard_axioms sizes_ok
#guard_axioms tab_align
#guard_axioms commit_front

end ProverAsm.Whir.Rec.Commit
