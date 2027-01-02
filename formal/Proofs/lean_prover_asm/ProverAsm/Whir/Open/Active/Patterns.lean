module

public import ProverAsm.Whir.Open.Active.Marks
public import ProverAsm.Whir.Open.Active.RangeTurn
public import ProverAsm.Whir.Open.Claims.NewLast
import all ProverAsm.Whir.Open.Active.Walks
import ProverAsm.Whir.Open.Blocks.Spec
import ProverAsm.Heavy

/-!
# The patterns' active blocks (x86-64)

`patterns_all`: from directive 2997, where the claims have their ranges, to 3172, where each pattern has its active blocks (`AtActive`). `active_all`: from 2986. Or the run ends at a refused allocation of this stage.

- `patterns_enter`: from 2997. `block_taken`: a pattern's new block, from 3110 to 3134. `pattern_marked`: from 3165, the pattern gets the block, and its old one is freed where it has one.
- `AtPat.set_active`: the terms after that step.
-/

namespace ProverAsm.Whir.Open.Active

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64
open ProverAsm.Contract.Whir ProverAsm.Contract.Prove.Cut ProverAsm.Whir.Rec.Kit ProverAsm.Model.Whir.StackOpen
open ProverAsm.Whir.Open.Claims (go_reg go_word go_word' eqN ultN range_ex off_inj word_of mid_of_built vecBlock_one vecBlock_none go_malloc)
open ProverX64V3Clmul.Runtime (GrowOneAbortFor)
open ProverAsm.Bus.X64 (wordAt_of_usizeAt usizeAt_of_wordAt)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Verifier

set_option linter.unusedSectionVars false
set_option Elab.async false

attribute [local irreducible] openClaims openPowers equalBlocks patList

public section

variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' σ2 : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : OpenArgs} {m0 m m' : MachineData} {k j : Nat}
  {lines : Nat → BitVec 64 × Nat} {own own' x : List (BitVec 64 × Nat)} {e pt pw : BitVec 64 × Nat} {ct cw : Nat} {s0 st : MachineState} {gp pp q : BitVec 64} {calls : List LibSite} {L more' : List (Nat × Nat)}

local notation "Pat'" => fun σ' own ↦ AtPat rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ' own
local notation "Mark'" => fun σ' own ↦ AtMark rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ' own
local notation "Active'" => fun σ' own m ↦ AtActive rt S σ T pool wp tb cell sc a m0 σ' own m lines e pt pw ct cw
local notation "Ranged'" => AtRanged rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw

/-- The cut at 3172 from the loop's state. -/
theorem active_of (E : OpenEnv rt S σ T pool wp tb cell sc a m0 k) (B : Built rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ' own [] (patTerms a (patCount a)) (openClaims a).2.1.toList more' m)
    (hw : ∀ w ∈ (64, openLane a - 10) :: (varWords a ++ (midWords a pw).drop 2), w ∈ more') (r15 : reg m .r15 = a.stackVec) : Active' σ' own m := by
  rw [patTerms_all (Blocks.stack_facts E.pre).1] at B
  exact ⟨mid_of_built (B.sub hw) rfl rfl, B.terms, B.lanes, r15⟩

theorem eq63 : ∀ n : Fin 64, CmpOp.eq.apply .W32 (BitVec.ofNat 64 n.val) (BitVec.ofNat 64 63) = decide (n.val = 63) := by decide +kernel

/-- **The patterns' loop starts**, from directive 2997: the first pattern at 3110, or no pattern and 3172. -/
theorem patterns_enter (E : OpenEnv rt S σ T pool wp tb cell sc a m0 k) (hn : a.rest.length + 1 ≤ maxStackedClaims) (h : Ranged' σ' own st.data) (hpc : st.pc = Host.addrOf (k + 2997)) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun z ↦ Reaches s0 z ∧ ((z.pc = Host.addrOf (k + 3172) ∧ Active' σ' own z.data) ∨ (z.pc = Host.addrOf (k + 3110) ∧ ∃ gp pp, Pat' σ' own [] 0 gp pp z.data))) st := by
  obtain ⟨hb63, hbp, hbl, hrl, hrb, hnp⟩ := sizes E hn
  have hb20 : openLane a - 10 ≤ 20 := by
    have := (Blocks.stack_facts E.pre).2.1
    unfold openLane
    omega
  have B := h.built
  rw [← patTerms_zero] at B
  obtain ⟨⟨gp, hg⟩, -, ⟨pp, hp⟩, -⟩ := B.terms
  rw [ofr_off] at hp
  have g1 := wordAt_of_usizeAt hg.2.1
  have g2 := wordAt_of_usizeAt hg.2.2.1
  have p1 := wordAt_of_usizeAt hp.2.1
  have p2 := wordAt_of_usizeAt hp.2.2.1
  rw [ofr_off] at g1 g2 p1 p2
  have hlp : (patTerms a 0).patterns.length = patCount a := patList_length a 0
  have hlg : (patTerms a 0).gamma.toList.length = a.rest.length * blocks a := by rw [Array.length_toList]; exact h.size
  rw [hlp] at p2
  rw [hlg] at g2
  let g := ghosts m0 openFrame [BitVec.ofNat 64 (openLane a - 10), a.stackVec, BitVec.ofNat 64 (patCount a), pp, gp, BitVec.ofNat 64 (a.rest.length * blocks a)]
  have hrs : atQ.regions g = frameReg m0 openFrame 16 :: [] := rfl
  have c0 : CmpOp.eq.apply .W64 (BinOp.and.apply .W64 (BitVec.ofNat 64 (patCount a)) (BitVec.ofNat 64 (patCount a))) (BitVec.ofNat 64 0) = decide (patCount a = 0) := by rw [andW, eqN (by omega) (by decide)]
  have c1 : CmpOp.eq.apply .W32 (BitVec.ofNat 64 (openLane a - 10)) (BitVec.ofNat 64 63) = false := (eq63 ⟨_, hb63⟩).trans (decide_eq_false (by simp only; omega))
  have hend : BinOp.add.apply .W64 pp (BinOp.mul.apply .W64 (BitVec.ofNat 64 (patCount a)) (BitVec.ofNat 64 120)) = off pp (120 * patCount a) := by rw [mulW, ← BitVec.ofNat_mul, addW, Nat.mul_comm]
  refine built_go E B [] (fun _ hb ↦ (nomatch hb)) wQ hrs trivial .nil hpc rfl ⟨h.rbp, h.r15, trivial⟩
    ⟨word_in (n := 16) (o := 5312) p2 (natW (by omega)), word_in (n := 16) (o := 5304) p1 rfl, word_in (n := 16) (o := 5256) g1 rfl, word_in (n := 16) (o := 5264) g2 (natW (by omega)), trivial⟩ trivial trivial trivial trivial ⟨trivial, trivial, rfl, trivial⟩ hr
    ⟨fun z hl hz hK ↦ ?_, fun z hl hz hK ↦ ?_, fun z hl _ _ ↦ ?_, trivial⟩
  · have hz0 := of_decide_eq_true (c0.symm.trans hl.2.1.1)
    have B2 := B.leaf (more' := (64, openLane a - 10) :: (varWords a ++ (midWords a pw).drop 2)) hK (fun _ hb ↦ (nomatch hb)) [] (by decide +kernel) (by decide +kernel) (fun _ h ↦ (nomatch h)) (by decide +kernel) rfl (fun _ h ↦ List.mem_cons_of_mem _ h)
    exact .done _ ⟨hz, .inl ⟨hl.2.2, active_of E (hz0.symm ▸ B2) (fun _ h ↦ h) (go_reg hl .r15 (.var 19) (by decide +kernel) rfl)⟩⟩
  · have hz0 := of_decide_eq_false (c0.symm.trans hl.2.1.2.1)
    have B2 := B.leaf (more' := (24, blocks a) :: (64, openLane a - 10) :: (varWords a ++ (midWords a pw).drop 2)) hK (fun _ hb ↦ (nomatch hb)) [(0, 40, 48), (0, 64, 72)] (by decide +kernel) (by decide +kernel) (frame_writes (by decide +kernel)) (by decide +kernel) rfl
      (fun _ h ↦ h)
    obtain ⟨-, k2, -⟩ := hK (o := 8) (f' := openFrame) [(0, 40, 48), (0, 64, 72)] (by decide +kernel) (Nat.add_comm _ _) (by decide +kernel) (frame_writes (by decide +kernel))
    have w32 := go_word hrs hl 32 (.var 22) (n := gp.toNat) (by decide +kernel) rfl
    have w56 := go_word hrs hl 56 (.bin .add .W64 (.var 21) (.bin .mul .W64 (.var 20) (.lit 120))) (n := (off pp (120 * patCount a)).toNat) (by decide +kernel) (congrArg _ hend)
    have g1' : OfrWord m0 5256 gp.toNat z.data := k2.word (by decide) (by decide) g1
    have p1' : OfrWord m0 5304 pp.toNat z.data := k2.word (by decide) (by decide) p1
    refine .done _ ⟨hz, .inr ⟨hl.2.2, gp, pp, (((B2.add w32).add w56).add g1' |>.add p1').sub fun w hw ↦ by
      simp only [patWords, List.mem_cons] at hw ⊢
      tauto, h.size, by omega, (go_reg hl .r12 (.var 21) (by decide +kernel) rfl).trans (by rw [Nat.mul_zero, off_zero]; rfl), go_reg hl .rbp (.var 18) (by decide +kernel) rfl, go_reg hl .r14 (.var 23) (by decide +kernel) rfl, go_reg hl .r15 (.var 19) (by decide +kernel) rfl⟩⟩
  · have h1 : ¬ (!CmpOp.eq.apply .W32 (BitVec.ofNat 64 (openLane a - 10)) (BitVec.ofNat 64 63)) = false := by rw [c1]; decide
    exact absurd hl.2.1.1 h1

/-- **The block of pattern `j`**, from directive 3110 to 3134, or a refused `malloc`. -/
theorem block_taken (E : OpenEnv rt S σ T pool wp tb cell sc a m0 k) (hmal : MallocSpec rt Sr) (hSr : Sr + (openFrame + 8) ≤ S) (hn : a.rest.length + 1 ≤ maxStackedClaims) (H : Pat' σ' own [] j gp pp st.data) (hpc : st.pc = Host.addrOf (k + 3110))
    (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun z ↦ StageStop (openStage k calls) s0 z ∨ (Reaches s0 z ∧ z.pc = Host.addrOf (k + 3134) ∧ reg z.data .rax = BitVec.ofNat 64 (blocks a) ∧ ∃ σ2 own2 q, Mark' σ2 own2 j gp pp q 0 z.data)) st := by
  obtain ⟨hb63, hbp, hbl, -⟩ := sizes E hn
  have hS := E.stack
  have hF : openFrame = 18056 := rfl
  have B := H.built
  have hms : "malloc" ∈ runtimeSyms := by simp [runtimeSyms]
  have hgot := clr_got E (kept_clr E.home (by omega) B.mid.kept) hms
  let g := ghosts m0 openFrame [gotAddr "malloc", off pp (120 * j), BitVec.ofNat 64 (openLane a - 10), BitVec.ofNat 64 (a.rest.length * blocks a), a.stackVec, BitVec.ofNat 64 (blocks a)]
  have hrs : atM.regions g = frameReg m0 openFrame 16 :: [(gotAddr "malloc", 8)] := rfl
  refine built_go E B [] (fun _ hb ↦ (nomatch hb)) wM hrs ⟨hgot.1, trivial⟩ (List.pairwise_singleton _ _) hpc rfl ⟨H.r12, H.rbp, H.r14, H.r15, trivial⟩
    ⟨word_in (n := 16) (B.word (o := 24) (v := blocks a) (by simp [patWords])) (natW (by omega)), (by show WordAt _ (gotAddr "malloc" + 0#64) 8 _; rw [BitVec.add_zero]; exact hgot.2), trivial⟩ ⟨rfl, trivial⟩ trivial trivial trivial ⟨rfl, trivial⟩ hr
    ⟨fun z hl hz hK ↦ ?_, trivial⟩
  have hc := leaf_call hK [(0, 0, 8)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hdi : (reg z.data .rdi).toNat = blocks a := by rw [go_reg hl .rdi (.var 23) (by decide +kernel) rfl]; exact natW (by omega)
  refine go_malloc (calls := calls) (more' := patWords a pw gp pp) E hmal hSr B hc (by decide +kernel) rfl (fun _ h ↦ h) hl.2.2.1 (i := 3113) hl.2.2.2 (malloc_site (by decide +kernel)) hdi hbp hz fun r σ2 hpc2 hsv _ _ hr2 hx ↦ ?_
  have sv : ∀ (g' : Reg64) (v : Sym) {x : BitVec 64}, calleeSaved g' = true → wM.S0.reg g' = some v → v.eval (atM.envAt k g st.data) = x → reg r.data g' = x := fun g' v _ hg h hx ↦ (hsv g' hg).trans (go_reg hl g' v h hx)
  have r12 := sv .r12 (.var 19) rfl (by decide +kernel) rfl
  have rbp := sv .rbp (.var 20) rfl (by decide +kernel) rfl
  have r14 := sv .r14 (.var 21) rfl (by decide +kernel) rfl
  have r15 := sv .r15 (.var 22) rfl (by decide +kernel) rfl
  have zax : CmpOp.eq.apply .W64 (BinOp.and.apply .W64 (reg r.data .rax) (reg r.data .rax)) (BitVec.ofNat 64 0) = decide (reg r.data .rax = 0) := by rw [andW, eqW]; rfl
  let g2 := ghosts m0 openFrame [reg r.data .rax, off pp (120 * j), BitVec.ofNat 64 (openLane a - 10), BitVec.ofNat 64 (a.rest.length * blocks a), a.stackVec, BitVec.ofNat 64 (blocks a), gp]
  have hrs2 : atN.regions g2 = frameReg m0 openFrame 16 :: [] := rfl
  rcases hx with ⟨h0, hstop, B2⟩ | ⟨h0, -, -, B2⟩
  · refine built_go (s0 := r) E B2 [] (fun _ hb ↦ (nomatch hb)) wN hrs2 trivial .nil hpc2 rfl ⟨rfl, r12, rbp, r14, r15, trivial⟩
      ⟨word_in (n := 16) (B2.word (o := 24) (v := blocks a) (by simp [patWords])) (natW (by omega)), word_in (n := 16) (B2.word (o := 32) (v := gp.toNat) (by simp [patWords])) rfl, trivial⟩
      trivial trivial trivial trivial ⟨rfl, trivial, trivial⟩ (.refl _) ⟨fun z2 hl2 hz2 _ ↦ .done _ (.inl (hstop z2 hz2 (.inl ⟨hl2.2.2.1, ?_⟩))), fun z2 hl2 _ _ ↦ ?_, trivial⟩
    · rw [go_reg hl2 .rdi (.lit 1) (by decide +kernel) rfl]; show BitVec.ofNat 64 1 ≠ 0; decide
    · exact absurd h0 (of_decide_eq_false (zax.symm.trans hl2.2.1.1))
  · refine built_go E B2 [] (fun _ hb ↦ (nomatch hb)) wN hrs2 trivial .nil hpc2 rfl ⟨rfl, r12, rbp, r14, r15, trivial⟩
      ⟨word_in (n := 16) (B2.word (o := 24) (v := blocks a) (by simp [patWords])) (natW (by omega)), word_in (n := 16) (B2.word (o := 32) (v := gp.toNat) (by simp [patWords])) rfl, trivial⟩
      trivial trivial trivial trivial ⟨rfl, trivial, trivial⟩ hr2 ⟨fun z2 hl2 _ _ ↦ absurd (of_decide_eq_true (zax.symm.trans hl2.2.1.1)) h0, fun z2 hl2 hz2 hK2 ↦ ?_, trivial⟩
    have B3 := B2.leaf (more' := patWords a pw gp pp) hK2 (fun _ hb ↦ (nomatch hb)) [] (by decide +kernel) (by decide +kernel) (fun _ h ↦ (nomatch h)) (by decide +kernel) rfl (fun _ h ↦ h)
    exact .done _ (.inr ⟨hz2, hl2.2.2, go_reg hl2 .rax (.var 23) (by decide +kernel) rfl, σ2, _, reg r.data .rax, ⟨B3, H.size, H.count, go_reg hl2 .r12 (.var 19) (by decide +kernel) rfl, go_reg hl2 .rbp (.var 20) (by decide +kernel) rfl, go_reg hl2 .r14 (.var 21) (by decide +kernel) rfl,
      go_reg hl2 .r15 (.var 22) (by decide +kernel) rfl⟩, fun _ h ↦ absurd h (Nat.not_lt_zero _), go_reg hl2 .rbx (.var 18) (by decide +kernel) rfl, go_reg hl2 .rdi (.lit 0) (by decide +kernel) rfl, go_reg hl2 .r10 (.var 24) (by decide +kernel) rfl,
      go_reg hl2 .r11 (.bin .add .W64 (.var 19) (.lit 120)) (by decide +kernel) ((addW _ _).trans (off_off _ _ _))⟩)

/-- **The terms with pattern `j`'s active blocks** in the block `q`: after a step that writes the three words of the pattern's `Vec`, and frees its old block. -/
theorem AtPat.set_active (H : Pat' σ' own [(q, blocks a)] j gp pp m) (hk : CallKept rt S σ T pool wp tb cell sc openFrame (a.owned ++ a.psBufs.blocks) a.ps m0 σ2 lines own' m')
    (hs : Same m0 a.ps L (own.filter (· ∉ vecBlock m.dmem (ofr m0 5296) 120 ++ vecBlock m.dmem (off (off pp (120 * j)) 96) 1)) m.dmem m'.dmem) (hL : keepsBut L 48 72 = true) (hc : clear L 5296 24 = true)
    (hh : Hole m.dmem m'.dmem pp (120 * patCount a) (120 * j + 96) (120 * j + 120)) (ho : ∀ b ∈ own, b ∉ vecBlock m.dmem (off (off pp (120 * j)) 96) 1 → b ∈ own')
    (marks : ∀ i < blocks a, BoolAt m.dmem (off q i) (anyOn a (claimsOf a j) i)) (u0 : UsizeAt m'.dmem (off (off pp (120 * j)) 96) (blocks a)) (u1 : UsizeAt m'.dmem (off (off pp (120 * j)) 104) q.toNat)
    (u2 : UsizeAt m'.dmem (off (off pp (120 * j)) 112) (blocks a)) (hm : ∀ w ∈ more', OfrWord m0 w.1 w.2 m') :
    Built rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ2 own' [] (patTerms a (j + 1)) (openClaims a).2.1.toList more' m' := by
  have B := H.built
  have hv := H.pats
  have hj := H.lt
  have hlen : (patTerms a j).patterns.length = patCount a := patList_length a j
  have hb := hv.base j rfl
  have he : Eqs m.dmem m'.dmem (ofr m0 5296) 24 := Eqs.ofFrame hs.frame hc (by decide)
  have hb' : elemAt m'.dmem (ofr m0 5296) j = off pp (120 * j) := (elemAt_same he j).trans hb
  have hnd : ([(q, blocks a)] ++ patternsBlocks m.dmem (ofr m0 5296) (patTerms a j).patterns.length).Nodup := B.pats_nodup
  have hp : (patternsBlocks m.dmem (ofr m0 5296) (patTerms a j).patterns.length).Perm ((vecBlock m.dmem (ofr m0 5296) 120 ++ vecBlock m.dmem (off (off pp (120 * j)) 96) 1) ++ activeRest m.dmem (ofr m0 5296) j (patTerms a j).patterns.length) := by
    rw [List.append_assoc]
    exact hb ▸ active_perm m.dmem (ofr m0 5296) hj
  have hnd2 := ((hp.append_left [(q, blocks a)]).nodup_iff).mp hnd
  have hqo : (q, blocks a) ∈ own := B.mid.held _ (List.mem_append_left _ List.mem_cons_self)
  have hlq := own_live B.mid.kept hqo
  simp only at hlq
  have hin : ∀ b ∈ patternsBlocks m.dmem (ofr m0 5296) (patTerms a j).patterns.length, b ∈ own := fun b hb ↦ (B.pats b hb).1
  have hR : OwnSame (activeRest m.dmem (ofr m0 5296) j (patTerms a j).patterns.length) m.dmem m'.dmem := hs.held.sub fun c hc ↦ by
    refine List.mem_filter.mpr ⟨hin c (hp.mem_iff.mpr (List.mem_append_right _ hc)), decide_eq_true fun hx ↦ ?_⟩
    exact (List.nodup_append.mp (List.nodup_append.mp hnd2).2.1).2.2 c hx c hc rfl
  have hqx : (q, blocks a) ∉ vecBlock m.dmem (ofr m0 5296) 120 ++ vecBlock m.dmem (off (off pp (120 * j)) 96) 1 := fun hx ↦ (List.nodup_append.mp hnd2).2.2 _ List.mem_cons_self _ (List.mem_append_left _ hx) rfl
  have hqs : Eqs m.dmem m'.dmem q (blocks a) := fun t ht ↦ hs.held (q, blocks a) (List.mem_filter.mpr ⟨hqo, decide_eq_true hqx⟩) _ (inRange_lt' ht)
  have hsz : (actOf a (claimsOf a j)).toList.length = blocks a := by rw [Array.length_toList]; exact Array.size_ofFn
  have hact : VecOfAt m'.dmem (off (elemAt m.dmem (ofr m0 5296) j) 96) q 1 1 (BoolAt m'.dmem) (actOf a (claimsOf a j)).toList := by
    rw [hb]
    refine ⟨⟨blocks a, u0, Nat.le_of_eq hsz, Nat.lt_trans hlq.2.2.2.1 (by decide)⟩, by rw [off_off]; exact u1, by rw [off_off, hsz]; exact u2, hlq.2.2.1, Nat.mod_one _, by rw [hsz, Nat.one_mul]; exact hlq.2.1, fun i hi ↦ ?_⟩
    have hi' : i < blocks a := hsz ▸ hi
    rw [Nat.one_mul]
    have e : (actOf a (claimsOf a j)).toList[i] = anyOn a (claimsOf a j) i := by simp [actOf]
    rw [e]
    exact boolAt_keep (hqs.sub (o := i) (k := 1) (by omega)) (marks i hi')
  obtain ⟨t1, t2⟩ := patterns_active hv hj he (hlen.symm ▸ hh) hR ⟨q, hact⟩
  have hV : vecBlock m'.dmem (ofr m0 5296) 120 = vecBlock m.dmem (ofr m0 5296) 120 := vecBlock_same he _
  have hA : vecBlock m'.dmem (off (off pp (120 * j)) 96) 1 = [(q, blocks a)] := by
    rw [vecBlock_one u0 (p := q) (by rw [off_off]; exact u1) (by omega), Nat.one_mul]
  have hnd3 := (List.nodup_append.mp hnd2)
  have hnd4 := List.nodup_append.mp (List.nodup_append.mp hnd3.2.1).1
  have hVA : ∀ b ∈ vecBlock m.dmem (ofr m0 5296) 120, b ∈ own ∧ b ∉ vecBlock m.dmem (off (off pp (120 * j)) 96) 1 := fun b hb ↦
    ⟨hin b (hp.mem_iff.mpr (List.mem_append_left _ (List.mem_append_left _ hb))), fun hx ↦ hnd4.2.2 b hb b hx rfl⟩
  have hr := patTerms_succ hj
  rw [← hr]
  refine B.set_patterns (old := vecBlock m.dmem (ofr m0 5296) 120 ++ vecBlock m.dmem (off (off pp (120 * j)) 96) 1) (new := vecBlock m.dmem (ofr m0 5296) 120 ++ [(q, blocks a)]) (Q := activeRest m.dmem (ofr m0 5296) j (patTerms a j).patterns.length) hk
    ⟨hs.frame, hs.held.sub fun b hb ↦ ?_, hs.state⟩ hL ⟨fun b hb hx ↦ ho b hb fun h ↦ hx (List.mem_append_right _ (List.mem_append_right _ h)), fun b hb ↦ ?_, ?_, fun b hb ↦ ?_⟩ hp ?_ ⟨pp, t1⟩ hm
  · obtain ⟨y1, y2⟩ := List.mem_filter.mp hb
    exact List.mem_filter.mpr ⟨y1, decide_eq_true fun h ↦ of_decide_eq_true y2 (List.mem_append_right _ h)⟩
  · rw [List.nil_append] at hb
    rcases List.mem_append.mp hb with hb | hb
    · exact ho b (hVA b hb).1 (hVA b hb).2
    · rw [List.mem_singleton.mp hb]
      exact ho _ hqo fun h ↦ hqx (List.mem_append_right _ h)
  · rw [List.nil_append]
    refine List.nodup_append.mpr ⟨hnd4.1, List.nodup_singleton _, fun b hb c hc he ↦ ?_⟩
    rw [List.mem_singleton.mp hc] at he
    exact hqx (List.mem_append_left _ (he ▸ hb))
  · rw [List.nil_append] at hb
    rcases List.mem_append.mp hb with hb | hb
    · exact .inl (List.mem_append_right _ (List.mem_append_left _ hb))
    · exact .inl (List.mem_append_left _ hb)
  · rw [List.length_set, ← t2, List.append_assoc, ← hA, ← hV, ← hb']
    exact active_perm m'.dmem (ofr m0 5296) hj

/-- **Pattern `j`'s place** in the patterns' buffer, which has room for `pcap`, and its old active blocks at `ap`, with the capacity `cap`. -/
structure Place (a : OpenArgs) (m0 : MachineData) (own : List (BitVec 64 × Nat)) (j : Nat) (pp : BitVec 64) (d : DataMem) (pcap cap : Nat) (ap : BitVec 64) : Prop where
  count : j < patCount a ∧ patCount a ≤ pcap ∧ pp.toNat + 120 * pcap < 2 ^ 64 ∧ cap < 2 ^ 63
  buf : vecBlock d (ofr m0 5296) 120 = [(pp, 120 * pcap)]
  held : (pp, 120 * pcap) ∈ own
  size : UsizeAt d (off (off pp (120 * j)) 96) cap
  start : UsizeAt d (off (off (off pp (120 * j)) 96) 8) ap.toNat
  old : cap ≠ 0 → (ap, 1 * cap) ∈ own ∧ (pp, 120 * pcap) ≠ (ap, 1 * cap)

theorem AtMark.place (H : Mark' σ' own j gp pp q (blocks a) m) : ∃ pcap cap ap, Place a m0 own j pp m.dmem pcap cap ap := by
  have B := H.pat.built
  have hv := H.pat.pats
  have hj := H.pat.lt
  have hjc := H.pat.count
  have hlen : (patTerms a j).patterns.length = patCount a := patList_length a j
  obtain ⟨⟨pcap, c0, c1, c2⟩, c3, -⟩ := id hv
  rw [hlen] at c1
  have hV : vecBlock m.dmem (ofr m0 5296) 120 = [(pp, 120 * pcap)] := vecBlock_one c0 c3 (by omega)
  have hin : ∀ b ∈ patternsBlocks m.dmem (ofr m0 5296) (patTerms a j).patterns.length, b ∈ own := fun b hb ↦ (B.pats b hb).1
  have hpo : (pp, 120 * pcap) ∈ own := hin _ (Claims.vec_block (hV ▸ List.mem_cons_self))
  obtain ⟨-, -, -, -, ⟨ap, hap⟩⟩ := hv.2.2.2.2.2.2 j hj
  obtain ⟨⟨cap, d0, -, d2⟩, d3, -⟩ := id hap
  refine ⟨pcap, cap, ap, ⟨hjc, c1, (own_live B.mid.kept hpo).2.2.2.2.2, d2⟩, hV, hpo, d0, d3, fun h0 ↦ ?_⟩
  have hA : vecBlock m.dmem (off (off pp (120 * j)) 96) 1 = [(ap, 1 * cap)] := vecBlock_one d0 d3 h0
  have hnd := ((active_perm m.dmem (ofr m0 5296) hj).nodup_iff.mp (List.nodup_append.mp B.pats_nodup).2.1)
  rw [hv.base j rfl, hV, hA] at hnd
  refine ⟨hin _ ((active_perm m.dmem (ofr m0 5296) hj).mem_iff.mpr (List.mem_append_right _ (List.mem_append_left _ (by rw [hv.base j rfl, hA]; exact List.mem_cons_self)))), fun h ↦ ?_⟩
  exact (List.nodup_append.mp hnd).2.2 _ List.mem_cons_self _ (List.mem_append_left _ List.mem_cons_self) h

section
variable {pcap cap : Nat} {ap : BitVec 64} {d d0 d' : DataMem} {A : Cut2} {g : Nat → BitVec 64} {rs : List (BitVec 64 × Nat)}

/-- The code's test for the last pattern. -/
theorem Place.end (P : Place a m0 own j pp d pcap cap ap) : CmpOp.eq.apply .W64 (off pp (120 * j) + BitVec.ofInt 64 120) (off pp (120 * patCount a)) = decide (j + 1 = patCount a) := by
  obtain ⟨⟨p1, p2, p3, p4⟩, -⟩ := P
  rw [eqW]
  refine decide_eq_decide.mpr ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h : pp + BitVec.ofNat 64 (120 * j) + BitVec.ofNat 64 120 = pp + BitVec.ofNat 64 (120 * patCount a) := h
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h
    have := off_inj h (by omega) (by omega)
    omega
  · show off (off pp (120 * j)) 120 = _
    rw [off_off, ← h, Nat.mul_succ]

theorem Place.writes (P : Place a m0 own j pp d pcap cap ap) (hrs : A.regions g = frameReg m0 openFrame 16 :: (off pp (120 * j), 120) :: rs) : WritesIn A g [(pp, 120 * pcap)] [(1, 96, 120)] := fun p hp ↦ by
  obtain ⟨⟨p1, p2, p3, p4⟩, -⟩ := P
  obtain rfl := List.mem_singleton.mp hp
  refine .inr ⟨by decide, fun b' n hb' ↦ ?_⟩
  rw [hrs] at hb'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
  refine ⟨by decide, _, List.mem_cons_self, fun q' hq ↦ ?_⟩
  obtain ⟨t, ht, rfl⟩ := range_ex hq
  show InRange pp (120 * pcap) (off pp (120 * j) + BitVec.ofNat 64 t)
  rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact inRange_lt' (by omega)

/-- **What a write of the pattern's last three words leaves.** -/
theorem Place.hole (E : OpenEnv rt S σ T pool wp tb cell sc a m0 k) (P : Place a m0 own j pp d pcap cap ap) (hk' : CallKept rt S σ T pool wp tb cell sc openFrame (a.owned ++ a.psBufs.blocks) a.ps m0 σ2 lines own' m') (hpo : (pp, 120 * pcap) ∈ own')
    (hrs : A.regions g = frameReg m0 openFrame 16 :: (off pp (120 * j), 120) :: rs)
    (hk : ∀ q, ¬ scratchRet m0 S q → (∀ p ∈ [((1 : Nat), (96 : Nat), (120 : Nat))], p.1 ≠ 0 → ∀ b n, (A.regions g)[p.1]? = some (b, n) → ¬ InRange b n q) → d'.get? q = d0.get? q) (he : Eqs d0 d' (off pp (120 * j)) 96) :
    Hole d0 d' pp (120 * patCount a) (120 * j + 96) (120 * j + 120) := fun o ho hn ↦ by
  obtain ⟨⟨p1, p2, p3, p4⟩, -⟩ := P
  by_cases hx : 120 * j ≤ o ∧ o < 120 * j + 120
  · have := he (o - 120 * j) (by omega)
    rwa [off, BitVec.add_assoc, ← BitVec.ofNat_add, show 120 * j + (o - 120 * j) = o by omega] at this
  refine hk _ (hk'.own_stk E.home hpo (inRange_lt' (by simp only; omega))) fun p hp _ b' n hb' hx ↦ ?_
  obtain rfl := List.mem_singleton.mp hp
  rw [hrs] at hb'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
  obtain ⟨u, hu, hy⟩ := range_ex hx
  have hy : pp + BitVec.ofNat 64 o = pp + BitVec.ofNat 64 (120 * j) + BitVec.ofNat 64 u := hy
  rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hy
  have := off_inj hy (by omega) (by omega)
  omega

/-- The pattern's place, as a region. -/
theorem Place.seen (E : OpenEnv rt S σ T pool wp tb cell sc a m0 k) (P : Place a m0 own j pp d pcap cap ap) (hk : CallKept rt S σ T pool wp tb cell sc openFrame (a.owned ++ a.psBufs.blocks) a.ps m0 σ2 lines own' m') (h : (pp, 120 * pcap) ∈ own') :
    Seen S m0 16 m'.dmem (off pp (120 * j), 120) := by
  have hS := E.stack
  have hF : openFrame = 18056 := rfl
  exact clr_own E (kept_clr E.home (by omega) hk) h (o := 120 * j) (n := 120) (by have := P.count; simp only; omega) (by decide)

end

/-- **The result**, from a state `z` where the three words are written. `w`: where the run is. -/
theorem AtMark.closed (E : OpenEnv rt S σ T pool wp tb cell sc a m0 k) (hn : a.rest.length + 1 ≤ maxStackedClaims) (H : Mark' σ' own j gp pp q (blocks a) m) {z : MachineState} {own3 : List (BitVec 64 × Nat)} {σ3 : RtState} {w : Nat} (hz : Reaches s0 z) (hpz : z.pc = Host.addrOf (k + w))
    (hw : w = 3172 ∧ j + 1 = patCount a ∨ w = 3110 ∧ j + 1 < patCount a) (hk : CallKept rt S σ T pool wp tb cell sc openFrame (a.owned ++ a.psBufs.blocks) a.ps m0 σ3 lines own3 z.data)
    (hs : Same m0 a.ps L (own.filter (· ∉ vecBlock m.dmem (ofr m0 5296) 120 ++ vecBlock m.dmem (off (off pp (120 * j)) 96) 1)) m.dmem z.data.dmem) (hL : keepsBut L 48 72 = true) (hc : clear L 5296 24 = true) (hkw : keepsWords L (patWords a pw gp pp) = true)
    (hh : Hole m.dmem z.data.dmem pp (120 * patCount a) (120 * j + 96) (120 * j + 120)) (ho : ∀ b ∈ own, b ∉ vecBlock m.dmem (off (off pp (120 * j)) 96) 1 → b ∈ own3)
    (hu : WordAt z.data.dmem (off (off pp (120 * j)) 96) 8 (BitVec.ofNat 64 (blocks a)).toNat ∧ WordAt z.data.dmem (off (off pp (120 * j)) 104) 8 q.toNat ∧ WordAt z.data.dmem (off (off pp (120 * j)) 112) 8 (BitVec.ofNat 64 (blocks a)).toNat)
    (hr : reg z.data .r12 = off (off pp (120 * j)) 120 ∧ reg z.data .rbp = BitVec.ofNat 64 (openLane a - 10) ∧ reg z.data .r14 = BitVec.ofNat 64 (a.rest.length * blocks a) ∧ reg z.data .r15 = a.stackVec) :
    Reaches s0 z ∧ ∃ σ2 own2, (z.pc = Host.addrOf (k + 3172) ∧ Active' σ2 own2 z.data) ∨ (z.pc = Host.addrOf (k + 3110) ∧ Pat' σ2 own2 [] (j + 1) gp pp z.data) := by
  obtain ⟨-, hbp, hbl, -⟩ := sizes E hn
  obtain ⟨u0, u1, u2⟩ := hu
  obtain ⟨r12, rbp, r14, r15⟩ := hr
  rw [natW (by omega)] at u0 u2
  have B2 := H.pat.set_active hk hs hL hc hh ho H.marks (usizeAt_of_wordAt u0 (by omega)) (usizeAt_of_wordAt u1 (BitVec.isLt _)) (usizeAt_of_wordAt u2 (by omega)) (hs.words hkw fun w hw ↦ H.pat.built.mid.more w hw)
  refine ⟨hz, σ3, own3, ?_⟩
  rcases hw with ⟨rfl, hx⟩ | ⟨rfl, hx⟩
  · rw [hx] at B2
    exact .inl ⟨hpz, active_of E B2 (fun w hw ↦ by
      simp only [patWords, List.mem_cons] at hw ⊢
      tauto) r15⟩
  · exact .inr ⟨hpz, B2, H.pat.size, hx, r12.trans (by rw [off_off, Nat.mul_succ]), rbp, r14, r15⟩

/-- The template at 3165. -/
def markG (a : OpenArgs) (m0 : MachineData) (j : Nat) (pp q : BitVec 64) (cap : Nat) (ap : BitVec 64) [Kraken.Labels] : Nat → BitVec 64 :=
  ghosts m0 openFrame [off pp (120 * j), gotAddr "free", q, BitVec.ofNat 64 (openLane a - 10), BitVec.ofNat 64 (a.rest.length * blocks a), a.stackVec, BitVec.ofNat 64 (blocks a), off pp (120 * patCount a), BitVec.ofNat 64 cap, ap]

/-- The facts of the template at 3165. -/
theorem mark_facts {pcap cap : Nat} {ap : BitVec 64} (E : OpenEnv rt S σ T pool wp tb cell sc a m0 k) (hn : a.rest.length + 1 ≤ maxStackedClaims) (H : Mark' σ' own j gp pp q (blocks a) st.data) (P : Place a m0 own j pp st.data.dmem pcap cap ap) :
    AllOf (Seen S m0 16 st.data.dmem) [(off pp (120 * j), 120), (gotAddr "free", 8)] ∧ Apart (off pp (120 * j)) 120 (gotAddr "free") 8 ∧
      AllOf (fun p ↦ reg st.data p.1 = p.2.eval (atE.envAt k (markG a m0 j pp q cap ap) st.data)) (atE.regs.drop 1) ∧
      AllOf (fun w ↦ WordAt st.data.dmem ((atE.envAt k (markG a m0 j pp q cap ap) st.data).base w.r + BitVec.ofNat 64 w.off) w.n (w.v.eval (atE.envAt k (markG a m0 j pp q cap ap) st.data)).toNat) atE.words := by
  obtain ⟨-, hbp, hbl, -⟩ := sizes E hn
  have hS := E.stack
  have hF : openFrame = 18056 := rfl
  have B := H.pat.built
  have hf := clr_got E (kept_clr E.home (by omega) B.mid.kept) (l := "free") (by simp [runtimeSyms])
  have hs := P.seen E B.mid.kept P.held
  have hpo := P.held
  have d0 := P.size
  obtain ⟨p1, p2, p3, p4⟩ := P.count
  have d3w := wordAt_of_usizeAt P.start
  rw [show off (off (off pp (120 * j)) 96) 8 = off (off pp (120 * j)) 104 from off_off _ _ _] at d3w
  refine ⟨⟨hs, hf.1, trivial⟩, ?_, ⟨H.rbx, H.pat.r12.trans (int0 _).symm, H.r11.trans (off_off _ _ _).symm, H.pat.rbp, H.pat.r14, H.pat.r15, trivial⟩,
    ⟨word_in (n := 16) (B.word (o := 24) (v := blocks a) List.mem_cons_self) (natW (by omega)), word_in (n := 16) (B.word (o := 56) (v := (off pp (120 * patCount a)).toNat) (List.mem_of_getElem? (i := 2) rfl)) rfl, word_of (natW (by omega)) (wordAt_of_usizeAt d0), d3w,
      (by show WordAt _ (gotAddr "free" + 0#64) 8 _; rw [BitVec.add_zero]; exact hf.2), trivial⟩⟩
  have h1 := got_own_apart B.mid.kept (l := "free") (by simp [runtimeSyms]) hpo (Nat.le_refl _) (own_live B.mid.kept hpo).2.2.2.2.1
  have e1 : (off pp (120 * j)).toNat = pp.toNat + 120 * j := toNat_add_ofNat _ _ (by omega)
  unfold Apart at h1 ⊢
  simp only at h1
  omega

theorem cap_test {cap : Nat} (h : cap < 2 ^ 63) : CmpOp.eq.apply .W64 (BitVec.ofNat 64 cap) (BitVec.ofNat 64 0) = decide (cap = 0) := eqN (by omega) (by decide)

/-- A pattern without an old block. -/
theorem marked_new {pcap cap : Nat} {ap : BitVec 64} (E : OpenEnv rt S σ T pool wp tb cell sc a m0 k) (hn : a.rest.length + 1 ≤ maxStackedClaims) (H : Mark' σ' own j gp pp q (blocks a) st.data) (P : Place a m0 own j pp st.data.dmem pcap cap ap) (h0 : cap = 0)
    (hpc : st.pc = Host.addrOf (k + 3165)) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun z ↦ Reaches s0 z ∧ ∃ σ2 own2, (z.pc = Host.addrOf (k + 3172) ∧ Active' σ2 own2 z.data) ∨ (z.pc = Host.addrOf (k + 3110) ∧ Pat' σ2 own2 [] (j + 1) gp pp z.data)) st := by
  obtain ⟨hseen, hgap, hregs, words⟩ := mark_facts E hn H P
  obtain ⟨p1, p2, p3, p4⟩ := P.count
  obtain ⟨-, hbp, hbl, -⟩ := sizes E hn
  have hpo := P.held
  have hV := P.buf
  have d0 := P.size
  have B := H.pat.built
  have cz := cap_test p4
  have cend := P.end
  let g := markG a m0 j pp q cap ap
  have hrs : atE.regions g = frameReg m0 openFrame 16 :: [(off pp (120 * j), 120), (gotAddr "free", 8)] := rfl
  have hA : vecBlock st.data.dmem (off (off pp (120 * j)) 96) 1 = [] := vecBlock_none (h0 ▸ d0)
  have key : ∀ (z : MachineState) (cs : List (SBool × Bool)) (stp : Stop) (w : Nat), (⟨cs, wE.S0, stp⟩ : Leaf).Holds (atE.envAt k g st.data) k z → Reaches s0 z → LeafKeeps rt S σ T pool wp tb cell sc a m0 lines σ' own [(pp, 120 * pcap)] atE g ⟨cs, wE.S0, stp⟩ st.data z.data →
      z.pc = Host.addrOf (k + w) → (w = 3172 ∧ j + 1 = patCount a ∨ w = 3110 ∧ j + 1 < patCount a) → Reaches s0 z ∧ ∃ σ2 own2, (z.pc = Host.addrOf (k + 3172) ∧ Active' σ2 own2 z.data) ∨ (z.pc = Host.addrOf (k + 3110) ∧ Pat' σ2 own2 [] (j + 1) gp pp z.data) :=
    fun z cs stp w hl hz hK hpz hw ↦ by
      obtain ⟨k1, k2, k3⟩ := hK (o := 8) (f' := openFrame) [(1, 96, 120)] (by dsimp only; decide +kernel) (Nat.add_comm _ _) (by dsimp only; decide +kernel) (P.writes hrs)
      have e0 : Eqs st.data.dmem z.data.dmem (off pp (120 * j)) 96 := by
        have h := Claims.go_same hl (r := 1) (o := 0) (t := 96) (n := 120) rfl (by decide) (by dsimp only; decide +kernel)
        rwa [off_zero] at h
      exact H.closed E hn (L := []) hz hpz hw k1 (by rw [hV, hA]; exact k2) (by decide +kernel) (by decide +kernel) rfl (P.hole E B.mid.kept hpo hrs k3 e0) (fun _ hb _ ↦ hb)
        ⟨go_word' hl (r := 1) (o := 96) rfl (.var 24) (by dsimp only; decide +kernel) rfl, go_word' hl (r := 1) (o := 104) rfl (.var 20) (by dsimp only; decide +kernel) rfl, go_word' hl (r := 1) (o := 112) rfl (.var 24) (by dsimp only; decide +kernel) rfl⟩
        ⟨go_reg hl .r12 (.ptr 1 120) (by dsimp only; decide +kernel) rfl, go_reg hl .rbp (.var 21) (by dsimp only; decide +kernel) rfl, go_reg hl .r14 (.var 22) (by dsimp only; decide +kernel) rfl, go_reg hl .r15 (.var 23) (by dsimp only; decide +kernel) rfl⟩
  refine built_go E B [(pp, 120 * pcap)] (fun c hc ↦ List.mem_singleton.mp hc ▸ hpo) wE hrs hseen (List.pairwise_pair.mpr hgap) hpc rfl hregs words ⟨rfl, trivial⟩ trivial trivial trivial
    ⟨trivial, trivial, rfl, trivial⟩ hr ⟨fun z hl hz hK ↦ .done _ (key z _ _ 3172 hl hz hK hl.2.2 (.inl ⟨rfl, of_decide_eq_true (cend.symm.trans hl.2.1.1)⟩)),
      fun z hl hz hK ↦ .done _ (key z _ _ 3110 hl hz hK hl.2.2 (.inr ⟨rfl, by have := of_decide_eq_false (cend.symm.trans hl.2.1.1); omega⟩)), fun z hl _ _ ↦ absurd h0 (of_decide_eq_false (cz.symm.trans hl.2.1.1)), trivial⟩

/-- The same after a step that leaves the patterns' buffer. -/
theorem _root_.ProverAsm.Whir.Open.Hole.after {d d1 d2 : DataMem} {n pcap lo hi : Nat} (h : Hole d1 d2 pp (120 * n) lo hi) (hn : n ≤ pcap) (he : ∀ o < 120 * pcap, d1.get? (pp + BitVec.ofNat 64 o) = d.get? (pp + BitVec.ofNat 64 o)) :
    Hole d d2 pp (120 * n) lo hi := fun o ho hx ↦ (h o ho hx).trans (he o (by omega))

/-- A pattern with an old block: it is freed. -/
theorem marked_old {pcap cap : Nat} {ap : BitVec 64} (E : OpenEnv rt S σ T pool wp tb cell sc a m0 k) (hfree : FreeSpec rt Sr) (hSr : Sr + (openFrame + 8) ≤ S) (hn : a.rest.length + 1 ≤ maxStackedClaims) (H : Mark' σ' own j gp pp q (blocks a) st.data) (P : Place a m0 own j pp st.data.dmem pcap cap ap) (h0 : cap ≠ 0)
    (hpc : st.pc = Host.addrOf (k + 3165)) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun z ↦ Reaches s0 z ∧ ∃ σ2 own2, (z.pc = Host.addrOf (k + 3172) ∧ Active' σ2 own2 z.data) ∨ (z.pc = Host.addrOf (k + 3110) ∧ Pat' σ2 own2 [] (j + 1) gp pp z.data)) st := by
  obtain ⟨hseen, hgap, hregs, words⟩ := mark_facts E hn H P
  obtain ⟨p1, p2, p3, p4⟩ := P.count
  obtain ⟨-, hbp, hbl, -⟩ := sizes E hn
  have hpo := P.held
  have hV := P.buf
  have d0 := P.size
  have B := H.pat.built
  have cz := cap_test p4
  have cend := P.end
  let g := markG a m0 j pp q cap ap
  have hrs : atE.regions g = frameReg m0 openFrame 16 :: [(off pp (120 * j), 120), (gotAddr "free", 8)] := rfl
  have hA : vecBlock st.data.dmem (off (off pp (120 * j)) 96) 1 = [(ap, 1 * cap)] := vecBlock_one d0 P.start h0
  obtain ⟨hab, hne⟩ := P.old h0
  have mf : ∀ {b'}, b' ∈ own.filter (· ≠ (ap, 1 * cap)) ↔ b' ∈ own ∧ b' ≠ (ap, 1 * cap) := fun {b'} ↦ by simp [List.mem_filter]
  have hpo2 : (pp, 120 * pcap) ∈ own.filter (· ≠ (ap, 1 * cap)) := mf.mpr ⟨hpo, hne⟩
  refine built_go E B [] (fun _ hb ↦ (nomatch hb)) wE hrs hseen (List.pairwise_pair.mpr hgap) hpc rfl hregs words ⟨rfl, trivial⟩ trivial trivial trivial
    ⟨trivial, trivial, rfl, trivial⟩ hr ⟨fun z hl _ _ ↦ absurd (of_decide_eq_true (cz.symm.trans hl.2.1.2.1)) h0, fun z hl _ _ ↦ absurd (of_decide_eq_true (cz.symm.trans hl.2.1.2.1)) h0, fun c hl hz hK ↦ ?_, trivial⟩
  obtain ⟨k1, s1⟩ := leaf_call hK [(0, 0, 8)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine (eventually_reaches (free_step E.home E.args hfree hSr (by decide) (by decide) k1 hab hl.2.2.1 (go_reg hl .rdi (.var 27) (by decide +kernel) rfl) (R := fun r ↦ r.pc = Host.addrOf (k + 3170) ∧ (∀ g, calleeSaved g = true → reg r.data g = reg c.data g) ∧
    ∃ σ2, CallKept rt S σ T pool wp tb cell sc openFrame (a.owned ++ a.psBufs.blocks) a.ps m0 σ2 lines (own.filter (· ≠ (ap, 1 * cap))) r.data ∧ Same m0 a.ps [] (own.filter (· ≠ (ap, 1 * cap))) c.data.dmem r.data.dmem)
      fun r σ2 hpc2 hk2 hsv hfr how hps ↦ .done _ ⟨hpc2.trans hl.2.2.2, hsv, σ2, hk2, hfr, how, hps⟩)).bind fun r ⟨⟨hpc2, hsv, σ2, hk2, s2⟩, hr2⟩ ↦ ?_
  have sv : ∀ (g' : Reg64) (v : Sym) {x : BitVec 64}, calleeSaved g' = true → wE.S1.reg g' = some v → v.eval (atE.envAt k g st.data) = x → reg r.data g' = x := fun g' v _ hg h hx ↦ (hsv g' hg).trans (go_reg hl g' v h hx)
  have s12 : Same m0 a.ps [(0, 0)] (own.filter (· ≠ (ap, 1 * cap))) st.data.dmem r.data.dmem := (Same.trans ⟨s1.frame, s1.held.sub fun b hb ↦ (mf.mp hb).1, s1.state⟩ s2 fun _ h ↦ h)
  have w24 := s12.word (by decide) (by decide) (B.word (o := 24) (v := blocks a) List.mem_cons_self)
  have w56 := s12.word (by decide) (by decide) (B.word (o := 56) (v := (off pp (120 * patCount a)).toNat) (List.mem_of_getElem? (i := 2) rfl))
  let g2 := ghosts m0 openFrame [off pp (120 * j), 0, q, BitVec.ofNat 64 (openLane a - 10), BitVec.ofNat 64 (a.rest.length * blocks a), a.stackVec, BitVec.ofNat 64 (blocks a), off pp (120 * patCount a)]
  have hrs2 : atD.regions g2 = frameReg m0 openFrame 16 :: [(off pp (120 * j), 120)] := rfl
  have key : ∀ (z : MachineState) (cs : List (SBool × Bool)) (stp : Stop) (w : Nat), (⟨cs, wD.S0, stp⟩ : Leaf).Holds (atD.envAt k g2 r.data) k z → Reaches s0 z →
      LeafKeeps rt S σ T pool wp tb cell sc a m0 lines σ2 (own.filter (· ≠ (ap, 1 * cap))) [(pp, 120 * pcap)] atD g2 ⟨cs, wD.S0, stp⟩ r.data z.data →
      z.pc = Host.addrOf (k + w) → (w = 3172 ∧ j + 1 = patCount a ∨ w = 3110 ∧ j + 1 < patCount a) → Reaches s0 z ∧ ∃ σ2 own2, (z.pc = Host.addrOf (k + 3172) ∧ Active' σ2 own2 z.data) ∨ (z.pc = Host.addrOf (k + 3110) ∧ Pat' σ2 own2 [] (j + 1) gp pp z.data) :=
    fun z cs stp w hl hz hK hpz hw ↦ by
      obtain ⟨k1, k2, k3⟩ := hK (o := 8) (f' := openFrame) [(1, 96, 120)] (by dsimp only; decide +kernel) (Nat.add_comm _ _) (by dsimp only; decide +kernel) (P.writes hrs2)
      have e0 : Eqs r.data.dmem z.data.dmem (off pp (120 * j)) 96 := by
        have h := Claims.go_same hl (r := 1) (o := 0) (t := 96) (n := 120) rfl (by decide) (by dsimp only; decide +kernel)
        rwa [off_zero] at h
      refine H.closed E hn (L := [(0, 0)]) hz hpz hw k1 ?_ (by decide +kernel) (by decide +kernel) rfl ((P.hole E hk2 hpo2 hrs2 k3 e0).after p2 fun o ho ↦ s12.held (pp, 120 * pcap) hpo2 _ (inRange_lt' ho)) (fun b hb hx ↦ mf.mpr ⟨hb, fun e ↦ hx (by rw [hA]; exact e ▸ List.mem_cons_self)⟩)
        ⟨go_word' hl (r := 1) (o := 96) rfl (.var 24) (by dsimp only; decide +kernel) rfl, go_word' hl (r := 1) (o := 104) rfl (.var 20) (by dsimp only; decide +kernel) rfl, go_word' hl (r := 1) (o := 112) rfl (.var 24) (by dsimp only; decide +kernel) rfl⟩
        ⟨go_reg hl .r12 (.ptr 1 120) (by dsimp only; decide +kernel) rfl, go_reg hl .rbp (.var 21) (by dsimp only; decide +kernel) rfl, go_reg hl .r14 (.var 22) (by dsimp only; decide +kernel) rfl, go_reg hl .r15 (.var 23) (by dsimp only; decide +kernel) rfl⟩
      · rw [hV, hA]
        refine Same.trans (L' := []) ⟨s12.frame, s12.held.sub fun b hb ↦ ?_, s12.state⟩ k2 fun b hb ↦ ?_
        · obtain ⟨y1, y2⟩ := List.mem_filter.mp hb
          exact mf.mpr ⟨y1, fun e ↦ of_decide_eq_true y2 (by simp [e])⟩
        · obtain ⟨y1, y2⟩ := List.mem_filter.mp hb
          have y2 := of_decide_eq_true y2
          exact List.mem_filter.mpr ⟨mf.mpr ⟨y1, fun e ↦ y2 (by simp [e])⟩, decide_eq_true fun h ↦ y2 (List.mem_append_left _ h)⟩
  exact kept_go E hk2 [(pp, 120 * pcap)] (fun c hc ↦ List.mem_singleton.mp hc ▸ hpo2) wD hrs2 ⟨P.seen E hk2 hpo2, trivial⟩ (List.pairwise_singleton _ _) hpc2 rfl
    ⟨sv .rbx (.var 20) rfl (by decide +kernel) rfl, sv .r12 (.ptr 1 0) rfl (by decide +kernel) rfl, sv .rbp (.var 21) rfl (by decide +kernel) rfl, sv .r14 (.var 22) rfl (by decide +kernel) rfl, sv .r15 (.var 23) rfl (by decide +kernel) rfl, trivial⟩
    ⟨word_in (n := 16) (o := 24) w24 (natW (by omega)), word_in (n := 16) (o := 56) w56 rfl, trivial⟩ trivial trivial trivial trivial ⟨trivial, trivial, trivial⟩ (hz.trans hr2)
    ⟨fun z hl hz hK ↦ .done _ (key z _ _ 3172 hl hz hK hl.2.2 (.inl ⟨rfl, of_decide_eq_true (cend.symm.trans hl.2.1.1)⟩)),
      fun z hl hz hK ↦ .done _ (key z _ _ 3110 hl hz hK hl.2.2 (.inr ⟨rfl, by have := of_decide_eq_false (cend.symm.trans hl.2.1.1); omega⟩)), trivial⟩

/-- **Pattern `j` gets its active blocks**, from directive 3165 to the next pattern at 3110, or to 3172. -/
theorem pattern_marked (E : OpenEnv rt S σ T pool wp tb cell sc a m0 k) (hfree : FreeSpec rt Sr) (hSr : Sr + (openFrame + 8) ≤ S) (hn : a.rest.length + 1 ≤ maxStackedClaims) (H : Mark' σ' own j gp pp q (blocks a) st.data) (hpc : st.pc = Host.addrOf (k + 3165))
    (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun z ↦ Reaches s0 z ∧ ∃ σ2 own2, (z.pc = Host.addrOf (k + 3172) ∧ Active' σ2 own2 z.data) ∨ (z.pc = Host.addrOf (k + 3110) ∧ Pat' σ2 own2 [] (j + 1) gp pp z.data)) st := by
  obtain ⟨pcap, cap, ap, P⟩ := H.place
  by_cases h0 : cap = 0
  · exact marked_new E hn H P h0 hpc hr
  · exact marked_old E hfree hSr hn H P h0 hpc hr

/-- **The patterns' loop**, from directive 2997 to 3172. -/
theorem patterns_all (E : OpenEnv rt S σ T pool wp tb cell sc a m0 k) (hmal : MallocSpec rt Sr) (hfree : FreeSpec rt Sr) (hSr : Sr + (openFrame + 8) ≤ S) (hn : a.rest.length + 1 ≤ maxStackedClaims) (h : Ranged' σ' own st.data)
    (hpc : st.pc = Host.addrOf (k + 2997)) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun z ↦ StageStop (openStage k calls) s0 z ∨ (Reaches s0 z ∧ z.pc = Host.addrOf (k + 3172) ∧ ∃ σ2 own2, Active' σ2 own2 z.data)) st := by
  have hbp := blocks_pos a
  have loop : ∀ l j gp pp σ' own, patCount a - j = l → ∀ y, Reaches s0 y → y.pc = Host.addrOf (k + 3110) → Pat' σ' own [] j gp pp y.data →
      Eventually (step1 Host.exe) (fun z ↦ StageStop (openStage k calls) s0 z ∨ (Reaches s0 z ∧ z.pc = Host.addrOf (k + 3172) ∧ ∃ σ2 own2, Active' σ2 own2 z.data)) y := fun l ↦ by
    induction l with
    | zero => exact fun j _ _ _ _ h1 _ _ _ h ↦ absurd h.count (by omega)
    | succ l ih =>
      intro j gp pp σ' own h1 y hy hpy h
      refine (block_taken (calls := calls) E hmal hSr hn h hpy hy).bind fun z hz ↦ ?_
      rcases hz with hz | ⟨r1, p1, rax, σ1, own1, q, h1'⟩
      · exact .done _ (.inl hz)
      refine (marks_all E hn _ 0 rfl hbp z h1' rax p1 r1).bind fun z ⟨r2, p2, h2⟩ ↦ ?_
      refine (pattern_marked E hfree hSr hn h2 p2 r2).bind fun z ⟨r3, σ3, own3, hx⟩ ↦ ?_
      rcases hx with ⟨p3, h3⟩ | ⟨p3, h3⟩
      · exact .done _ (.inr ⟨r3, p3, σ3, own3, h3⟩)
      · exact ih (j + 1) gp pp σ3 own3 (by omega) z r3 p3 h3
  refine (patterns_enter E hn h hpc hr).bind fun z ⟨r1, hx⟩ ↦ ?_
  rcases hx with ⟨p1, h1⟩ | ⟨p1, gp, pp, h1⟩
  · exact .done _ (.inr ⟨r1, p1, σ', own, h1⟩)
  · exact loop _ 0 gp pp σ' own rfl z r1 p1 h1

/-- **The claims' ranges and the patterns' active blocks**, from directive 2986 to 3172. -/
theorem active_all (E : OpenEnv rt S σ T pool wp tb cell sc a m0 k) (hmal : MallocSpec rt Sr) (hfree : FreeSpec rt Sr) (hg : GrowOneAbortFor ProverX64V3Clmul.Std.RawVecGrowOne3.entryLabel 16 8 rt Sr) (hSr : Sr + (openFrame + 8) ≤ S)
    (hn : a.rest.length + 1 ≤ maxStackedClaims) (h : AtClaims rt S σ T pool wp tb cell sc a m0 σ' own st.data lines e pt pw ct cw) (hpc : st.pc = Host.addrOf (k + 2986)) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun z ↦ StageStop (openStage k calls) s0 z ∨ (Reaches s0 z ∧ z.pc = Host.addrOf (k + 3172) ∧ ∃ σ2 own2, Active' σ2 own2 z.data)) st := by
  refine (ranges_all (calls := calls) E hg hSr hn h hpc hr).bind fun z hz ↦ ?_
  rcases hz with hz | ⟨r1, p1, σ1, own1, h1⟩
  · exact .done _ (.inl hz)
  · exact patterns_all E hmal hfree hSr hn h1 p1 r1

end

#guard_axioms active_all

end ProverAsm.Whir.Open.Active
