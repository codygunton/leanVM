module

public import ProverAsm.Whir.Open.Claims.NewBlocks
public import ProverAsm.Whir.Open.Calls.GrowCopies
import all ProverAsm.Whir.Open.Claims.Walks
public meta import ProverAsm.Whir.Open.Claims.Walks
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.Whir.StackOpenOpenBatchMixedWhirStacked
import ProverAsm.Whir.Open.Blocks.Spec
import ProverAsm.Whir.Open.Ring.Pre
import ProverAsm.Whir.Open.Target.Calls
import ProverAsm.Heavy

/-!
# A new pattern: its factors, its claim, and its place (x86-64)

`factors_made`: from directive 2921 to 2934, the low factors in a block of their own. `claim_made`: to 2936, a block for the claim. `pattern_framed`: to 2961, the pattern in the frame, and room for it in the `Vec` of the
patterns. `pattern_placed`: to 2575, the pattern in its place. `new_pattern`: all of it from 2785.
-/

namespace ProverAsm.Whir.Open.Claims

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64
open ProverAsm.Contract.Whir ProverAsm.Contract.Prove.Cut ProverAsm.Whir.Rec.Kit ProverAsm.Model.Whir.StackOpen
open ProverX64V3Clmul.Whir.ExtendTable (ExtendSpec)
open ProverX64V3Clmul.Runtime (GrowOneAbortFor)
open ProverX64V3Clmul.Whir.StackOpenOpenBatchMixedWhirStacked (code)
open ProverAsm.Bus.X64 (wordAt_of_usizeAt usizeAt_of_wordAt)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Verifier

set_option linter.unusedSectionVars false
set_option Elab.async false

attribute [local irreducible] claimsAfter openClaims openPowers equalBlocks table

@[expose] public section

/-- **2936**, where the block for the claim was refused: RAX is 0. -/
def tCr : Cut2 := tmpl 2936 [(.rax, .var 18)] []

sym_walk wCr := run code jt cuts tCr.i tCr.S

/-- **The parts of the new pattern** are in their blocks: the factors at `fb`, the two packed forms at `p1` and `p2`. -/
structure Parts (a : OpenArgs) (i : Nat) (fb p1 p2 : BitVec 64) (d : DataMem) : Prop where
  factors : ∀ j (h : j < (lowF a i).length), FactorAt d (off fb (32 * j)) (lowF a i)[j]
  pairs : BytesAt d p1 (pairs8 (lowTable a i))
  planar : BytesAt d p2 (planar8 (lowTable a i))
  align : fb.toNat % 8 = 0 ∧ p1.toNat % 64 = 0 ∧ p2.toNat % 64 = 0

/-- The words with the pattern in the frame. -/
def slotWords (a : OpenArgs) (pw : BitVec 64 × Nat) (i : Nat) (cb fb p1 p2 : BitVec 64) : List (Nat × Nat) :=
  (640, 10) :: (648, fb.toNat) :: (656, 10) :: (664, 1) :: (672, cb.toNat) :: (680, 1) :: (688, 128) :: (696, p2.toNat) :: (704, 128) :: (712, 128) :: (720, p1.toNat) :: (728, 128) :: (736, 0) :: (744, 1) :: (752, 0) :: claimWords a pw i

end

public section

theorem factorAt_move {d d' : DataMem} {p q : BitVec 64} {f : Factor} (h : Moves d d' p q 32) (hx : FactorAt d p f) : FactorAt d' q f := by
  cases f with
  | fixed b => exact ⟨(h.mono (k := 1) (by omega)).bytes (Nat.le_refl _) hx.1, (h.sub (o := 1) (k := 1) (by omega)).bytes (Nat.le_refl _) hx.2⟩
  | eq p => exact ⟨(h.mono (k := 1) (by omega)).bytes (Nat.le_refl _) hx.1, (h.sub (o := 8) (k := 24) (by omega)).bytes (Nat.le_of_eq (NativeProver.Transcript.length_toBytes _)) hx.2⟩

theorem Parts.keep [Host] {a : OpenArgs} {i : Nat} {fb p1 p2 : BitVec 64} {d d' : DataMem} {bs : List (BitVec 64 × Nat)} (hm : 16 ≤ a.μ) (h : Parts a i fb p1 p2 d) (hs : OwnSame bs d d') (h0 : (fb, 320) ∈ bs) (h1 : (p1, 24576) ∈ bs)
    (h2 : (p2, 24576) ∈ bs) : Parts a i fb p1 p2 d' := by
  have hsz := low_size (i := i) hm
  refine ⟨fun j hj ↦ facs_same hs h0 (by rw [lowF_length hm] at hj; simp only; omega) (h.factors j hj), bytes_keep hs h1 (by rw [pairs8_length, hsz]) h.pairs, bytes_keep hs h2 (by rw [planar8_length, hsz]) h.planar, h.align⟩

variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : OpenArgs} {m0 m : MachineData} {k i ke : Nat}
  {lines : Nat → BitVec 64 × Nat} {own x x' : List (BitVec 64 × Nat)} {e pt pw : BitVec 64 × Nat} {ct cw : Nat} {s0 st : MachineState} {calls : List LibSite} {b fb cb p1 p2 q : BitVec 64}
  {Te : Model.Whir.StackOpen.Terms} {F : List E} {more : List (Nat × Nat)}

local notation "New'" => AtNew rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw i b
local notation "Built'" => Built rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw

theorem zero64 (x : BitVec 64) : CmpOp.eq.apply .W64 (BinOp.and.apply .W64 x x) (BitVec.ofNat 64 0) = decide (x = 0) := by rw [andW, eqW]; rfl

/-- **The low factors in a block of their own**, from directive 2921 to 2934. -/
theorem factors_made (E : OpenEnv rt S σ T pool wp tb cell sc a m0 k) (hmal : MallocSpec rt Sr) (hcpy : MemcpySpec rt Sr) (hSr : Sr + (openFrame + 8) ≤ S)
    (h : New' σ' own [(p2, 24576), (p1, 24576), (b, 32 * a.μ)] (formWords a pw i p1 p2) st.data) (hpb : BytesAt st.data.dmem p1 (pairs8 (lowTable a i))) (hpl : BytesAt st.data.dmem p2 (planar8 (lowTable a i)))
    (al : p1.toNat % 64 = 0 ∧ p2.toNat % 64 = 0) (r15 : reg st.data .r15 = a.stackVec) (hpc : st.pc = Host.addrOf (k + 2921)) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun z ↦ StageStop (openStage k calls) s0 z ∨ (Reaches s0 z ∧ z.pc = Host.addrOf (k + 2934) ∧ ∃ σ2 own2 fb,
      New' σ2 own2 [(fb, 320), (p2, 24576), (p1, 24576), (b, 32 * a.μ)] (formWords a pw i p1 p2) z.data ∧ Parts a i fb p1 p2 z.data.dmem ∧ reg z.data .r12 = fb ∧ reg z.data .r14 = (Kraken.Labels.label! "malloc").toBitVec ∧
      reg z.data .r15 = a.stackVec)) st := by
  have hF : openFrame = 18056 := rfl
  have hS := E.stack
  have b1 := (Blocks.stack_facts E.pre).1
  have hsz := low_size (i := i) b1
  have B := h.built
  have hms : "malloc" ∈ runtimeSyms := by simp [runtimeSyms]
  have hmc : "memcpy" ∈ runtimeSyms := by simp [runtimeSyms]
  have hgot := clr_got E (kept_clr E.home (by omega) B.mid.kept) hms
  let g := ghosts m0 openFrame [gotAddr "malloc", b, a.stackVec, BitVec.ofNat 64 320]
  have hrs : tJ.regions g = frameReg m0 openFrame 16 :: [(gotAddr "malloc", 8)] := rfl
  refine built_go E B [] (fun _ hb ↦ (nomatch hb)) wJ hrs ⟨hgot.1, trivial⟩ (List.pairwise_singleton _ _) hpc rfl ⟨h.rbx, r15, trivial⟩
    ⟨word_in (n := 16) (B.word (o := 56) (v := 320) (by simp [formWords, claimWords, loopWords])) rfl, (by show WordAt _ (gotAddr "malloc" + 0#64) 8 _; rw [BitVec.add_zero]; exact hgot.2), trivial⟩
    ⟨rfl, trivial⟩ trivial trivial trivial ⟨rfl, trivial⟩ hr ⟨fun z hl hz hK ↦ ?_, trivial⟩
  have hc := leaf_call hK [(0, 0, 8)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine go_malloc (calls := calls) (N := 320) (more' := formWords a pw i p1 p2) E hmal hSr B hc (by decide +kernel) rfl (fun _ h ↦ h) hl.2.2.1 (i := 2926) hl.2.2.2 (malloc_reg_site (by decide +kernel))
    (by rw [go_reg hl .rdi (.var 21) (by decide +kernel) rfl]; rfl) (by decide) hz fun r σ2 hpc2 hsv hsm _ hr2 hx ↦ ?_
  have rbx := (hsv .rbx rfl).trans (go_reg hl .rbx (.var 19) (by decide +kernel) rfl)
  have rbp := (hsv .rbp rfl).trans (go_reg hl .rbp (.var 21) (by decide +kernel) rfl)
  have r14 := (hsv .r14 rfl).trans (go_reg hl .r14 (.label "malloc") (by decide +kernel) rfl)
  have r15 := (hsv .r15 rfl).trans (go_reg hl .r15 (.var 20) (by decide +kernel) rfl)
  rcases hx with ⟨h0, hstop, B2⟩ | ⟨h0, hal, hnm, B2⟩
  · have hgot2 := clr_got E (kept_clr E.home (by omega) B2.mid.kept) hmc
    let g2 := ghosts m0 openFrame [gotAddr "memcpy", reg r.data .rax, b, BitVec.ofNat 64 320, a.stackVec]
    have hrs2 : tAA.regions g2 = frameReg m0 openFrame 16 :: [(gotAddr "memcpy", 8)] := rfl
    refine built_go (s0 := r) E B2 [] (fun _ hb ↦ (nomatch hb)) wAA hrs2 ⟨hgot2.1, trivial⟩ (List.pairwise_singleton _ _) hpc2 rfl ⟨rfl, rbx, rbp, r14, r15, trivial⟩
      ⟨(by show WordAt _ (gotAddr "memcpy" + 0#64) 8 _; rw [BitVec.add_zero]; exact hgot2.2), trivial⟩ ⟨rfl, trivial⟩ trivial trivial trivial ⟨trivial, rfl, trivial⟩ (.refl _)
      ⟨fun z2 hl2 hz2 hK2 ↦ ?_, fun z2 hl2 _ _ ↦ absurd h0 (of_decide_eq_false ((zero64 _).symm.trans hl2.2.1.1)), trivial⟩
    have B3 := B2.leaf (more' := []) hK2 (fun _ hb ↦ (nomatch hb)) [] (by decide +kernel) (by decide +kernel) (fun _ h ↦ (nomatch h)) (by decide +kernel) rfl (fun _ h ↦ (nomatch h))
    let g3 := ghosts m0 openFrame [BitVec.ofNat 64 320]
    have hrs3 : tR0.regions g3 = frameReg m0 openFrame 16 :: [] := rfl
    refine built_go (s0 := r) E B3 [] (fun _ hb ↦ (nomatch hb)) wR0 hrs3 trivial .nil hl2.2.2 rfl ⟨go_reg hl2 .rbp (.var 21) (by decide +kernel) rfl, trivial⟩ trivial trivial trivial trivial trivial ⟨rfl, trivial⟩ hz2
      ⟨fun z3 hl3 hz3 _ ↦ .done _ (.inl (hstop z3 hz3 (.inl ⟨hl3.2.2.1, ?_⟩))), trivial⟩
    rw [go_reg hl3 .rdi (.lit 8) (by decide +kernel) rfl]; show BitVec.ofNat 64 8 ≠ 0; decide
  obtain ⟨fb, hfb⟩ : ∃ p, reg r.data .rax = p := ⟨_, rfl⟩
  rw [hfb] at h0 hal hnm B2
  have hgot2 := clr_got E (kept_clr E.home (by omega) B2.mid.kept) hmc
  let g2 := ghosts m0 openFrame [gotAddr "memcpy", fb, b, BitVec.ofNat 64 320, a.stackVec]
  have hrs2 : tAA.regions g2 = frameReg m0 openFrame 16 :: [(gotAddr "memcpy", 8)] := rfl
  refine built_go E B2 [] (fun _ hb ↦ (nomatch hb)) wAA hrs2 ⟨hgot2.1, trivial⟩ (List.pairwise_singleton _ _) hpc2 rfl ⟨hfb, rbx, rbp, r14, r15, trivial⟩
    ⟨(by show WordAt _ (gotAddr "memcpy" + 0#64) 8 _; rw [BitVec.add_zero]; exact hgot2.2), trivial⟩ ⟨rfl, trivial⟩ trivial trivial trivial ⟨trivial, rfl, trivial⟩ hr2
    ⟨fun z2 hl2 _ _ ↦ absurd (of_decide_eq_true ((zero64 _).symm.trans hl2.2.1.1)) h0, fun z2 hl2 hz2 hK2 ↦ ?_, trivial⟩
  have hc2 := leaf_call hK2 [(0, 0, 8)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hxo : ∀ c ∈ [(p2, 24576), (p1, 24576), (b, 32 * a.μ)], c ∈ own := fun c hc ↦ B.mid.held _ (List.mem_append_left _ hc)
  have hbo : (b, 32 * a.μ) ∈ own := hxo _ h.mem
  have hnb : ∀ c ∈ own, c ≠ (fb, 320) := fun c hc e ↦ hnm (e ▸ hc)
  refine go_copy (b := (fb, 320)) (b' := (b, 32 * a.μ)) (n := 320) (more' := formWords a pw i p1 p2) E hcpy hSr B2 hc2 (by decide +kernel) rfl (fun _ h ↦ h) List.mem_cons_self (List.mem_cons_of_mem _ hbo) (Ne.symm (hnb _ hbo)) (by decide) (Nat.le_refl _)
    (by simp only; omega) hl2.2.2.1 (go_reg hl2 .rdi (.var 19) (by decide +kernel) rfl) (go_reg hl2 .rsi (.var 20) (by decide +kernel) rfl) (by rw [go_reg hl2 .rdx (.var 21) (by decide +kernel) rfl]; rfl) hz2
    fun y hpc3 hsv3 hcp hsm3 _ hr3 B3 ↦ .done _ (.inr ⟨hr3, hpc3.trans hl2.2.2.2, σ2, _, fb, ⟨B3, by simp, ?_, ?_⟩, ⟨fun j hj ↦ ?_, ?_, ?_, ?_, al⟩, ?_, ?_, ?_⟩)
  · exact low_keep b1 hsm3.held (List.mem_filter.mpr ⟨List.mem_cons_of_mem _ hbo, decide_eq_true (hnb _ hbo)⟩) (low_keep b1 hsm.held hbo h.low)
  · exact (hsv3 .rbx rfl).trans (go_reg hl2 .rbx (.var 20) (by decide +kernel) rfl)
  · have h1 := low_keep b1 hsm.held hbo h.low j hj
    rw [lowF_length b1] at hj
    refine factorAt_move (fun t ht ↦ ?_) h1
    have := hcp (32 * j + t) (by omega)
    simp only at this
    rwa [off, off, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add]
  · have hp : (p1, 24576) ∈ own := hxo _ (by simp)
    exact bytes_keep (b := (p1, 24576)) hsm3.held (List.mem_filter.mpr ⟨List.mem_cons_of_mem _ hp, decide_eq_true (hnb _ hp)⟩) (by rw [pairs8_length, hsz]) (bytes_keep (b := (p1, 24576)) hsm.held hp (by rw [pairs8_length, hsz]) hpb)
  · have hp : (p2, 24576) ∈ own := hxo _ (by simp)
    exact bytes_keep (b := (p2, 24576)) hsm3.held (List.mem_filter.mpr ⟨List.mem_cons_of_mem _ hp, decide_eq_true (hnb _ hp)⟩) (by rw [planar8_length, hsz]) (bytes_keep (b := (p2, 24576)) hsm.held hp (by rw [planar8_length, hsz]) hpl)
  · exact hal 3 (by decide) (by decide)
  · exact (hsv3 .r12 rfl).trans (go_reg hl2 .r12 (.var 19) (by decide +kernel) rfl)
  · exact (hsv3 .r14 rfl).trans (go_reg hl2 .r14 (.label "malloc") (by decide +kernel) rfl)
  · exact (hsv3 .r15 rfl).trans (go_reg hl2 .r15 (.var 22) (by decide +kernel) rfl)

/-- **A block for the claim**, from directive 2934 to 2936. -/
theorem claim_made (E : OpenEnv rt S σ T pool wp tb cell sc a m0 k) (hmal : MallocSpec rt Sr) (hSr : Sr + (openFrame + 8) ≤ S)
    (h : New' σ' own [(fb, 320), (p2, 24576), (p1, 24576), (b, 32 * a.μ)] (formWords a pw i p1 p2) st.data) (hp : Parts a i fb p1 p2 st.data.dmem) (r12 : reg st.data .r12 = fb)
    (r14 : reg st.data .r14 = (Kraken.Labels.label! "malloc").toBitVec) (r15 : reg st.data .r15 = a.stackVec) (hpc : st.pc = Host.addrOf (k + 2934)) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun z ↦ StageStop (openStage k calls) s0 z ∨ (Reaches s0 z ∧ z.pc = Host.addrOf (k + 2936) ∧ ∃ σ2 own2 cb,
      New' σ2 own2 [(cb, 8), (fb, 320), (p2, 24576), (p1, 24576), (b, 32 * a.μ)] (formWords a pw i p1 p2) z.data ∧ Parts a i fb p1 p2 z.data.dmem ∧ cb.toNat % 8 = 0 ∧ reg z.data .rax = cb ∧ reg z.data .r12 = fb ∧
      reg z.data .r15 = a.stackVec)) st := by
  have b1 := (Blocks.stack_facts E.pre).1
  have B := h.built
  let g := ghosts m0 openFrame [b, fb, a.stackVec]
  have hrs : tBB.regions g = frameReg m0 openFrame 16 :: [] := rfl
  refine built_go E B [] (fun _ hb ↦ (nomatch hb)) wBB hrs trivial .nil hpc rfl ⟨h.rbx, r12, r14, r15, trivial⟩ trivial trivial trivial trivial trivial ⟨rfl, trivial⟩ hr ⟨fun z hl hz hK ↦ ?_, trivial⟩
  have hc := leaf_call hK [(0, 0, 8)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine go_malloc (calls := calls) (N := 8) (more' := formWords a pw i p1 p2) E hmal hSr B hc (by decide +kernel) rfl (fun _ h ↦ h) hl.2.2.1 (i := 2935) hl.2.2.2 (malloc_reg_site (by decide +kernel))
    (by rw [go_reg hl .rdi (.lit 8) (by decide +kernel) rfl]; rfl) (by decide) hz fun r σ2 hpc2 hsv hsm _ hr2 hx ↦ ?_
  rcases hx with ⟨h0, hstop, B2⟩ | ⟨h0, hal, hnm, B2⟩
  · let g2 := ghosts m0 openFrame [reg r.data .rax]
    have hrs2 : tCr.regions g2 = frameReg m0 openFrame 16 :: [] := rfl
    refine built_go (s0 := r) E B2 [] (fun _ hb ↦ (nomatch hb)) wCr hrs2 trivial .nil hpc2 rfl ⟨rfl, trivial⟩ trivial trivial trivial trivial trivial ⟨trivial, trivial, trivial⟩ (.refl _)
      ⟨fun z2 hl2 hz2 hK2 ↦ ?_, fun z2 hl2 _ _ ↦ absurd h0 (of_decide_eq_false ((zero64 _).symm.trans hl2.2.1.1)), trivial⟩
    have B3 := B2.leaf (more' := []) hK2 (fun _ hb ↦ (nomatch hb)) [] (by decide +kernel) (by decide +kernel) (fun _ h ↦ (nomatch h)) (by decide +kernel) rfl (fun _ h ↦ (nomatch h))
    let g3 := ghosts m0 openFrame []
    have hrs3 : tC0.regions g3 = frameReg m0 openFrame 16 :: [] := rfl
    exact built_go (s0 := r) E B3 [] (fun _ hb ↦ (nomatch hb)) wC0 hrs3 trivial .nil hl2.2.2 rfl trivial trivial trivial trivial trivial trivial ⟨rfl, trivial⟩ hz2
      ⟨fun z3 hl3 hz3 _ ↦ .done _ (.inl (hstop z3 hz3 (.inr hl3.2.2.1))), trivial⟩
  have hxo : ∀ c ∈ [(fb, 320), (p2, 24576), (p1, 24576), (b, 32 * a.μ)], c ∈ own := fun c hc ↦ B.mid.held _ (List.mem_append_left _ hc)
  exact .done _ (.inr ⟨hr2, hpc2, σ2, _, reg r.data .rax, ⟨B2, by simp, low_keep b1 hsm.held (hxo _ h.mem) h.low, (hsv .rbx rfl).trans (go_reg hl .rbx (.var 18) (by decide +kernel) rfl)⟩,
    hp.keep b1 hsm.held (hxo _ (by simp)) (hxo _ (by simp)) (hxo _ (by simp)), hal 3 (by decide) (by decide), rfl, (hsv .r12 rfl).trans (go_reg hl .r12 (.var 19) (by decide +kernel) rfl), (hsv .r15 rfl).trans (go_reg hl .r15 (.var 20) (by decide +kernel) rfl)⟩)

end

#guard_axioms factors_made
#guard_axioms claim_made

end ProverAsm.Whir.Open.Claims
