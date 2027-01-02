module

public import ProverAsm.Whir.Open.RingTerms.Place
public import ProverAsm.Whir.Open.Active.Patterns
import all ProverAsm.Whir.Open.RingTerms.Walks
import ProverAsm.Whir.Open.Blocks.Spec
import ProverAsm.Heavy

/-!
# The ring's stretch, whole (x86-64)

`lanes_grown`: from directive 3381 to 3390, the products of the ring's lanes go to the lanes' factors. `ring_done`: to 3438, its factors are freed. `ring_all`: all of the stretch, from 3172 (`AtActive`) to 3438 (`AtRingTerms`).
-/

namespace ProverAsm.Whir.Open.RingTerms

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64
open ProverAsm.Contract.Whir ProverAsm.Contract.Prove.Cut ProverAsm.Whir.Rec.Kit ProverAsm.Model.Whir.StackOpen
open ProverX64V3Clmul.Whir.ExtendTable (ExtendSpec)
open ProverX64V3Clmul.Runtime (GrowOneAbortFor)
open ProverAsm.Whir.Open.Claims (go_reg go_word go_free go_extend eqN after_sizes claimsAfter_all)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Verifier

set_option linter.unusedSectionVars false
set_option Elab.async false

attribute [local irreducible] openClaims openPowers equalBlocks activeTerms

@[expose] public section

/-- **Directive 3390**: the lanes' factors are whole. -/
structure AtLanes [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (a : OpenArgs) (m0 : MachineData) (lines : Nat → BitVec 64 × Nat)
    (e pt pw : BitVec 64 × Nat) (ct cw : Nat) (σ' : RtState) (own : List (BitVec 64 × Nat)) (b : BitVec 64) (m : MachineData) : Prop where
  built : Built rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ' own [(b, 32 * a.μ)] (ringedTerms a) (openLanes a).toList ((56, 1) :: restWords a e b) m
  rbx : reg m .rbx = b
  r15 : reg m .r15 = a.stackVec
  rbp : reg m .rbp = BitVec.ofNat 64 a.μ

end

public section

variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : OpenArgs} {m0 m : MachineData} {k ke kb cap hcap rcap : Nat}
  {lines : Nat → BitVec 64 × Nat} {own x : List (BitVec 64 × Nat)} {e pt pw : BitVec 64 × Nat} {ct cw : Nat} {s0 st : MachineState} {calls : List LibSite} {b : BitVec 64}

theorem ringLane_length (h : 16 ≤ a.μ) : (ringLane a).length = 6 := by rw [ringLane, List.length_drop, List.length_drop, ringFacs_length]; unfold openLane; omega

theorem ringLane_get (h : 16 ≤ a.μ) {j : Nat} (hj : j < (ringLane a).length) : ∃ h' : openLane a + j < (ringFacs a).length, (ringLane a)[j] = (ringFacs a)[openLane a + j] := by
  rw [ringLane_length h] at hj
  have hl : openLane a = a.μ - 6 := rfl
  refine ⟨by rw [ringFacs_length]; omega, ?_⟩
  simp only [ringLane, List.getElem_drop]
  congr 1
  omega

/-- **The products of the ring's lanes**, from directive 3381 to 3390. -/
theorem lanes_grown (E : OpenEnv rt S σ T pool wp tb cell sc a m0 k) (hx : ExtendSpec ke rt Sr) (hSr : Sr + (openFrame + 8) ≤ S) (hn : a.rest.length + 1 ≤ maxStackedClaims)
    (h : AtRinged rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ' own b [] [] st.data) (r15 : reg st.data .r15 = a.stackVec) (rbp : reg st.data .rbp = BitVec.ofNat 64 a.μ) (hpc : st.pc = Host.addrOf (k + 3381)) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun z ↦ StageStop (openStage k calls) s0 z ∨ (Reaches s0 z ∧ z.pc = Host.addrOf (k + 3390) ∧ ∃ σ2 own2, AtLanes rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ2 own2 b z.data)) st := by
  have hF : openFrame = 18056 := rfl
  have hm : maxStackedClaims = 512 := rfl
  have hl6 : openLane a = a.μ - 6 := rfl
  obtain ⟨b1, b2, -⟩ := Blocks.stack_facts E.pre
  have B : Built rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ' own [(b, 32 * a.μ)] (ringedTerms a) (openClaims a).2.1.toList (restWords a e b) st.data := h.built
  have hsz : (openClaims a).2.1.size = a.rest.length * 64 := by
    have := (after_sizes (a := a) b1 (Nat.le_refl _)).lanes
    rwa [claimsAfter_all] at this
  have hml := ringLane_length b1
  let g := ghosts m0 openFrame [1, a.stackVec, b, BitVec.ofNat 64 (32 * openLane a), BitVec.ofNat 64 a.μ, BitVec.ofNat 64 6]
  have hrs : rL.regions g = frameReg m0 openFrame 16 :: [] := rfl
  refine built_go E B [] (fun _ hb ↦ (nomatch hb)) yL hrs trivial .nil hpc rfl ⟨h.rbx, r15, rbp, trivial⟩
    ⟨word_in (n := 16) (B.word (o := 120) (v := 32 * openLane a) (List.mem_of_getElem? (i := 3) rfl)) (natW (by omega)), word_in (n := 16) (B.word (o := 32) (v := b.toNat) List.mem_cons_self) rfl, word_in (n := 16) (B.word (o := 408) (v := 6) (List.mem_of_getElem? (i := 1) rfl)) rfl, trivial⟩
    trivial trivial trivial trivial ⟨rfl, trivial⟩ hr ⟨fun c hl hz hK ↦ ?_, trivial⟩
  have hc := leaf_call hK [(0, 0, 8), (0, 64, 72)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hold : ∀ b' ∈ vecBlock st.data.dmem (ofr m0 11864) 24, b' ∈ own ∧ b' ∉ [(b, 32 * a.μ)] := fun b hb ↦ B.held (List.mem_append_right _ hb)
  have w56 := go_word hrs hl 56 (.var 18) (n := 1) (by decide +kernel) rfl
  refine go_extend (calls := calls) (o := 11864) (q := 32 * openLane a) (b := (b, 32 * a.μ)) (fs := ringLane a) (out := (openClaims a).2.1.toList) E hx hSr (by omega) B hc (by decide +kernel) B.lanes hold
    List.mem_cons_self (by rw [hml]; simp only; omega) (fun j hj ↦ ?_) (by omega) (by rw [hml, Array.length_toList, hsz]; omega) hl.2.2.1
    (go_reg hl .rdi (.ptr 0 11872) (by decide +kernel) (Blocks.ofr_ptr 11864)) (go_reg hl .rsi (.bin .add .W64 (.var 20) (.var 21)) (by decide +kernel) (addW _ _))
    (by rw [hml]; exact go_reg hl .rdx (.var 23) (by decide +kernel) rfl) hz (fun r σ2 own2 hpc2 hsv hr2 hk2 hs2 hf2 hw2 hv2 ↦ ?_) fun z hz ↦ .inl hz
  · obtain ⟨h', e1⟩ := ringLane_get b1 hj
    rw [e1, show 32 * openLane a + 32 * j = 32 * (openLane a + j) by omega]
    exact h.facs _ h'
  have B2 := B.set_lanes (F' := (openLanes a).toList) (more' := restWords a e b) hk2 (hs2.weaken (L' := [(0, 0), (56, 64), (11864, 11888)]) (fun b hb ↦ by
      obtain ⟨h1, h2⟩ := List.mem_filter.mp hb
      exact List.mem_filter.mpr ⟨h1, decide_eq_true fun hx ↦ of_decide_eq_true h2 (List.mem_append_right _ hx)⟩) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hw2 (by rw [openLanes_eq]; exact hv2) (hs2.words rfl fun w hw ↦ B.mid.more w hw)
  exact .done _ (.inr ⟨hr2, hpc2.trans hl.2.2.2, σ2, own2, B2.add (hf2.word (by decide) (by decide) w56), (hsv .rbx rfl).trans (go_reg hl .rbx (.var 20) (by decide +kernel) rfl), (hsv .r15 rfl).trans (go_reg hl .r15 (.var 19) (by decide +kernel) rfl),
    (hsv .rbp rfl).trans (go_reg hl .rbp (.var 22) (by decide +kernel) rfl)⟩)

/-- The cut at 3438 from the terms with the ring. -/
theorem _root_.ProverAsm.Whir.Open.Built.ring_terms (b1 : 16 ≤ a.μ) (B : Built rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ' own [] (ringedTerms a) (openLanes a).toList [(192, 6)] m) (h1 : reg m .r15 = a.stackVec) (h2 : (reg m .rbp).toNat = a.μ)
    (h3 : reg m .rdx = 1) : AtRingTerms rt S σ T pool wp tb cell sc a m0 σ' own m lines e pt pw ct cw := by
  have hl : (ringedTerms a).rings.length = 1 := rfl
  obtain ⟨hm, ht, hlanes⟩ := B
  rw [hl, List.nil_append] at hm
  rw [ringed_all b1] at hm ht
  exact ⟨hm, ht, hlanes, h1, h2, h3⟩

/-- **The ring's factors are freed**, and there is no other ring claim: from directive 3390 to 3438. -/
theorem ring_done (E : OpenEnv rt S σ T pool wp tb cell sc a m0 k) (hfree : FreeSpec rt Sr) (hSr : Sr + (openFrame + 8) ≤ S) (h : AtLanes rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ' own b st.data) (hpc : st.pc = Host.addrOf (k + 3390)) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun z ↦ Reaches s0 z ∧ z.pc = Host.addrOf (k + 3438) ∧ ∃ σ2 own2, AtRingTerms rt S σ T pool wp tb cell sc a m0 σ2 own2 z.data lines e pt pw ct cw) st := by
  have hF : openFrame = 18056 := rfl
  have hS := E.stack
  obtain ⟨b1, b2, -⟩ := Blocks.stack_facts E.pre
  have B := h.built
  have hfs : "free" ∈ runtimeSyms := by simp [runtimeSyms]
  have hgot := clr_got E (kept_clr E.home (by omega) B.mid.kept) hfs
  let g := ghosts m0 openFrame [gotAddr "free", b, a.stackVec, BitVec.ofNat 64 a.μ, e.1, BitVec.ofNat 64 0]
  have hrs : rM.regions g = frameReg m0 openFrame 16 :: [(gotAddr "free", 8)] := rfl
  refine built_go E B [] (fun _ hb ↦ (nomatch hb)) yM hrs ⟨hgot.1, trivial⟩ (List.pairwise_singleton _ _) hpc rfl ⟨h.rbx, h.r15, h.rbp, trivial⟩
    ⟨word_in (n := 16) (B.word (o := 160) (v := e.1.toNat) (List.mem_of_getElem? (i := 6) rfl)) rfl, word_in (n := 16) (B.word (o := 80) (v := 0) (List.mem_of_getElem? (i := 5) rfl)) rfl, (by show WordAt _ (gotAddr "free" + 0#64) 8 _; rw [BitVec.add_zero]; exact hgot.2), trivial⟩
    ⟨rfl, trivial⟩ trivial trivial trivial ⟨rfl, trivial⟩ hr ⟨fun c hl hz hK ↦ ?_, trivial⟩
  have hc := leaf_call hK [(0, 0, 8), (0, 88, 96)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine go_free (b := (b, 32 * a.μ)) (x := []) (more' := [(184, (off e.1 4632).toNat), (56, 1), (192, 6)]) E hfree hSr B hc (by decide +kernel) rfl (fun w hw ↦ by
      simp only [restWords, List.mem_cons, List.not_mem_nil, or_false] at hw ⊢
      tauto) hl.2.2.1 (go_reg hl .rdi (.var 19) (by decide +kernel) rfl) hz fun r σ2 hpc2 hsv _ _ hr2 B2 ↦ ?_
  have e12 : BinOp.add.apply .W64 (BitVec.ofNat 64 4632) e.1 = off e.1 4632 := by rw [addW, BitVec.add_comm, off]
  have r12 : reg r.data .r12 = off e.1 4632 := (hsv .r12 rfl).trans (go_reg hl .r12 (.bin .add .W64 (.lit 4632) (.var 22)) (by decide +kernel) e12)
  obtain ⟨ep, hep⟩ : ∃ p, off e.1 4632 = p := ⟨_, rfl⟩
  rw [hep] at r12 B2
  let g2 := ghosts m0 openFrame [ep, a.stackVec, BitVec.ofNat 64 a.μ, ep, 1]
  have hrs2 : rN.regions g2 = frameReg m0 openFrame 16 :: [] := rfl
  have hc1 : (!CmpOp.eq.apply .W64 ep ep) = false := by rw [eqW, decide_eq_true rfl]; rfl
  refine built_go E B2 [] (fun _ hb ↦ (nomatch hb)) yN hrs2 trivial .nil (hpc2.trans hl.2.2.2) rfl
    ⟨r12, (hsv .r15 rfl).trans (go_reg hl .r15 (.var 20) (by decide +kernel) rfl), (hsv .rbp rfl).trans (go_reg hl .rbp (.var 21) (by decide +kernel) rfl), trivial⟩
    ⟨word_in (n := 16) (B2.word (o := 184) (v := ep.toNat) List.mem_cons_self) rfl, word_in (n := 16) (B2.word (o := 56) (v := 1) (List.mem_of_getElem? (i := 1) rfl)) rfl, trivial⟩ trivial trivial trivial trivial ⟨trivial, trivial, trivial⟩ hr2
    ⟨fun z hl2 _ _ ↦ absurd (hc1.symm.trans hl2.2.1.1) (by decide), fun z hl2 hz2 hK2 ↦ ?_, trivial⟩
  have B3 := B2.leaf (more' := [(192, 6)]) hK2 (fun _ hb ↦ (nomatch hb)) [] (by decide +kernel) (by decide +kernel) (fun _ h ↦ (nomatch h)) (by decide +kernel) rfl (fun w hw ↦ by rw [List.mem_singleton.mp hw]; simp)
  exact .done _ ⟨hz2, hl2.2.2, σ2, _, B3.ring_terms b1 (go_reg hl2 .r15 (.var 19) (by decide +kernel) rfl) ((congrArg BitVec.toNat (go_reg hl2 .rbp (.var 20) (by decide +kernel) rfl)).trans (natW (by omega))) (go_reg hl2 .rdx (.var 22) (by decide +kernel) rfl)⟩

/-- **The ring has its terms**: from directive 3172 to 3438. -/
theorem ring_all (E : OpenEnv rt S σ T pool wp tb cell sc a m0 k) (hp : Placed ProverX64V3Clmul.Field.BitFoldNew.code kb) (hmal : MallocSpec rt Sr) (hset : MemsetSpec rt Sr) (hcpy : MemcpySpec rt Sr) (hfree : FreeSpec rt Sr) (hx : ExtendSpec ke rt Sr)
    (hg : GrowOneAbortFor ProverX64V3Clmul.Whir.BasisRingGrowOne.entryLabel 120 8 rt Sr) (hSr : ProverX64V3Clmul.BitFold.newStack Sr + (openFrame + 8) ≤ S) (hn : a.rest.length + 1 ≤ maxStackedClaims)
    (h : AtActive rt S σ T pool wp tb cell sc a m0 σ' own st.data lines e pt pw ct cw) (hpc : st.pc = Host.addrOf (k + 3172)) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun z ↦ StageStop (openStage k calls) s0 z ∨ (Reaches s0 z ∧ z.pc = Host.addrOf (k + 3438) ∧ ∃ σ2 own2, AtRingTerms rt S σ T pool wp tb cell sc a m0 σ2 own2 z.data lines e pt pw ct cw)) st := by
  have hSr' : Sr + (openFrame + 8) ≤ S := by
    have : ProverX64V3Clmul.BitFold.newStack Sr = 6560 + Sr := rfl
    omega
  refine (ring_factors (calls := calls) E hmal hSr' h hpc hr).bind fun z hz ↦ ?_
  rcases hz with hz | ⟨r1, c1, σ1, own1, b, -, h1⟩
  · exact .done _ (.inl hz)
  refine (low_table (calls := calls) E hx hSr' h1 c1 r1).bind fun z hz ↦ ?_
  rcases hz with hz | ⟨r2, c2, σ2, own2, tp, cap, h2⟩
  · exact .done _ (.inl hz)
  refine (fold_made (calls := calls) E hp hmal hset hcpy hSr h2 c2 r2).bind fun z hz ↦ ?_
  rcases hz with hz | ⟨r3, c3, σ3, own3, t, N, h3⟩
  · exact .done _ (.inl hz)
  refine (high_table (calls := calls) E hx hSr' h3 c3 r3).bind fun z hz ↦ ?_
  rcases hz with hz | ⟨r4, c4, σ4, own4, hp', hcap, h4⟩
  · exact .done _ (.inl hz)
  refine (point_made (calls := calls) E hmal hcpy hSr' h4 c4 r4).bind fun z hz ↦ ?_
  rcases hz with hz | ⟨r5, c5, σ5, own5, zp, h5⟩
  · exact .done _ (.inl hz)
  refine (ring_framed (calls := calls) E hg hSr' h5 c5 r5).bind fun z hz ↦ ?_
  rcases hz with hz | ⟨r6, c6, σ6, own6, q, rcap, h6⟩
  · exact .done _ (.inl hz)
  refine (ring_placed E h6 c6 r6).bind fun z ⟨r7, c7, h7⟩ ↦ ?_
  refine (low_freed E hfree hSr' h6.room h7 c7 r7).bind fun z ⟨r8, c8, ⟨σ8, own8, h8⟩, r15, rbp⟩ ↦ ?_
  refine (lanes_grown (calls := calls) E hx hSr' hn h8 r15 rbp c8 r8).bind fun z hz ↦ ?_
  rcases hz with hz | ⟨r9, c9, σ9, own9, h9⟩
  · exact .done _ (.inl hz)
  exact (ring_done E hfree hSr' h9 c9 r9).mono fun _ h ↦ .inr h

end

#guard_axioms ring_all

end ProverAsm.Whir.Open.RingTerms
