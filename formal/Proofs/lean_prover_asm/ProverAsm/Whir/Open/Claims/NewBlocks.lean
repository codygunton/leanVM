module

public import ProverAsm.Whir.Open.Claims.Pack
import all ProverAsm.Whir.Open.Claims.Walks
import ProverAsm.Whir.Open.Blocks.Spec
import ProverAsm.Whir.Open.Ring.Pre
import ProverAsm.Whir.Open.Target.Calls
import ProverAsm.Heavy

/-!
# A new pattern: its tables (x86-64)

Where no pattern has the claim's low factors, the code makes one. `table_made`: from directive 2785 to 2793, the table of the low factors. `pairs_made`: to 2849, its form `pairs8` in a block of its own.
`planar_made`: to 2907, the form `planar8`. `table_freed`: to 2921. Each comes there or to a refused allocation. `AtNew`: the state in between.
-/

namespace ProverAsm.Whir.Open.Claims

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64
open ProverAsm.Contract.Whir ProverAsm.Contract.Prove.Cut ProverAsm.Whir.Rec.Kit ProverAsm.Model.Whir.StackOpen
open ProverX64V3Clmul.Whir.ExtendTable (ExtendSpec)
open ProverX64V3Clmul.Whir.StackOpenOpenBatchMixedWhirStacked (code)
open ProverAsm.Bus.X64 (wordAt_of_usizeAt usizeAt_of_wordAt)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Verifier

set_option linter.unusedSectionVars false
set_option Elab.async false

attribute [local irreducible] claimsAfter openClaims openPowers equalBlocks table

@[expose] public section

/-- **A new pattern is being made for claim `i`**, whose factors are in the block `b`. `x`: the body's other blocks, `b` and those of the pattern. `ws`: the words of the frame. -/
structure AtNew [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (a : OpenArgs) (m0 : MachineData) (lines : Nat → BitVec 64 × Nat)
    (e pt pw : BitVec 64 × Nat) (ct cw : Nat) (i : Nat) (b : BitVec 64) (σ' : RtState) (own x : List (BitVec 64 × Nat)) (ws : List (Nat × Nat)) (m : MachineData) : Prop where
  built : Built rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ' own x (midTerms a i) (claimsAfter a (i + 1)).2.1.toList ws m
  mem : (b, 32 * a.μ) ∈ x
  low : ∀ j (h : j < (lowF a i).length), FactorAt m.dmem (off b (32 * j)) (lowF a i)[j]
  rbx : reg m .rbx = b

/-- The table of claim `i`'s low factors. -/
def lowTable (a : OpenArgs) (i : Nat) : Array E := table (lowF a i)

/-- The words while the packed forms are made. -/
def packWords (a : OpenArgs) (pw : BitVec 64 × Nat) (i cap : Nat) (p1 : BitVec 64) : List (Nat × Nat) := (176, p1.toNat) :: (48, cap) :: (160, 24576) :: claimWords a pw i

/-- The words with the headers of the two packed forms, in their places of a `Pattern` in the frame before it. -/
def formWords (a : OpenArgs) (pw : BitVec 64 × Nat) (i : Nat) (p1 p2 : BitVec 64) : List (Nat × Nat) :=
  (10280, 128) :: (10288, p2.toNat) :: (10296, 128) :: (10304, 128) :: (10312, p1.toNat) :: (10320, 128) :: claimWords a pw i

end

public section

section
variable {d d' : DataMem} {bs : List (BitVec 64 × Nat)} {b : BitVec 64 × Nat}

theorem bytes_keep (h : OwnSame bs d d') (hb : b ∈ bs) {l : List UInt8} (hl : l.length ≤ b.2) (hx : BytesAt d b.1 l) : BytesAt d' b.1 l := fun i hi ↦ (h b hb _ (inRange_lt' (by omega))).trans (hx i hi)

theorem tab_keep {tp : BitVec 64} {cap : Nat} {t : Array E} (h : OwnSame bs d d') (hb : (tp, 24 * cap) ∈ bs) (hr : 1024 ≤ cap) (hx : ∀ j < 1024, EAt d (off tp (24 * j)) (t.getD j 0)) :
    ∀ j < 1024, EAt d' (off tp (24 * j)) (t.getD j 0) := fun j hj ↦ eAt_keep (fun u hu ↦ by
  rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact h _ hb _ (inRange_lt' (by simp only; omega))) (hx j hj)

theorem low_keep [Host] {a : OpenArgs} {i : Nat} {q : BitVec 64} (hm : 16 ≤ a.μ) (h : OwnSame bs d d') (hb : (q, 32 * a.μ) ∈ bs) (hx : ∀ j (h : j < (lowF a i).length), FactorAt d (off q (32 * j)) (lowF a i)[j]) :
    ∀ j (h : j < (lowF a i).length), FactorAt d' (off q (32 * j)) (lowF a i)[j] := fun j hj ↦ facs_same h hb (by rw [lowF_length hm] at hj; simp only; omega) (hx j hj)

theorem low_size {a : OpenArgs} {i : Nat} (hm : 16 ≤ a.μ) : (lowTable a i).size = 1024 := by
  unfold lowTable table
  rw [(extendTable_getD _ _).1, lowF_length hm]
  rfl

theorem zero32 (x : BitVec 64) : CmpOp.eq.apply .W32 (BinOp.and.apply .W32 x x) (BitVec.ofNat 64 0) = decide (x.setWidth 32 = 0) := by
  have h : NativeRustcX64.Sym.low .W32 (BinOp.and.apply .W32 x x) = x.setWidth 32 := by
    show BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 x &&& BitVec.setWidth 32 x)) = _
    rw [BitVec.and_self]
    exact BitVec.setWidth_setWidth_of_le _ (by decide)
  show (NativeRustcX64.Sym.low .W32 (BinOp.and.apply .W32 x x) == NativeRustcX64.Sym.low .W32 (BitVec.ofNat 64 0)) = _
  rw [h, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
  rfl

/-- The pointer that the code takes from `posix_memalign`: none where the answer is not `0`. -/
theorem taken_zero (x v : BitVec 64) : CmpOp.eq.apply .W64 (BinOp.and.apply .W64 (if CmpOp.eq.apply .W32 (BinOp.and.apply .W32 x x) (BitVec.ofNat 64 0) = true then v else BitVec.ofNat 64 0)
    (if CmpOp.eq.apply .W32 (BinOp.and.apply .W32 x x) (BitVec.ofNat 64 0) = true then v else BitVec.ofNat 64 0)) (BitVec.ofNat 64 0) = decide (x.setWidth 32 ≠ 0 ∨ v = 0) := by
  rw [andW, eqW, zero32]
  refine decide_eq_decide.mpr ?_
  by_cases h : x.setWidth 32 = 0
  · rw [decide_eq_true h]
    exact ⟨fun hv ↦ .inr hv, fun hv ↦ hv.elim (absurd h) id⟩
  · rw [decide_eq_false h]
    exact ⟨fun _ ↦ .inl h, fun _ ↦ rfl⟩

end

variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : OpenArgs} {m0 m : MachineData} {k i ke cap : Nat}
  {lines : Nat → BitVec 64 × Nat} {own x x' : List (BitVec 64 × Nat)} {e pt pw : BitVec 64 × Nat} {ct cw : Nat} {s0 st : MachineState} {calls : List LibSite} {b tp p1 p2 : BitVec 64}
  {Te : Model.Whir.StackOpen.Terms} {F : List E} {more : List (Nat × Nat)}

local notation "New'" => AtNew rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw i b
local notation "Built'" => Built rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw

/-- Some value is in each word of the frame. -/
theorem _root_.ProverAsm.Whir.Open.Built.some_word (E : OpenEnv rt S σ T pool wp tb cell sc a m0 k) (B : Built' σ' own x Te F more m) {o : Nat} (ho : o + 8 ≤ openFrame) : ∃ v : BitVec 64, OfrWord m0 o v.toNat m := by
  have hS := E.stack
  have hF : openFrame = 18056 := rfl
  refine ⟨BitVec.ofNat 64 (wordOf m.dmem (ofr m0 o) 8), word_self (fun t ht ↦ ?_) (by decide)⟩
  have := frameReg_map E.home E.args B.mid.kept (F := openFrame) (by omega) (o + 8 + t) (by unfold frameReg; simp only; omega)
  rwa [BitVec.ofNat_add, ← BitVec.add_assoc, frame_slot] at this

/-- The body's other blocks in another order. -/
theorem _root_.ProverAsm.Whir.Open.Built.order (B : Built' σ' own x Te F more m) (h : x.Perm x') : Built' σ' own x' Te F more m :=
  B.quiet (L := []) B.mid.kept .refl rfl (fun _ hb _ ↦ hb) (fun b hb ↦ B.mid.held b (List.mem_append_left _ (h.mem_iff.mpr hb))) (h.nodup_iff.mp (List.nodup_append.mp B.busy_nodup).1) (fun _ hb ↦ .inl (h.mem_iff.mpr hb)) B.mid.more

/-- **The table of the low factors**, from directive 2785 to 2793. -/
theorem table_made (E : OpenEnv rt S σ T pool wp tb cell sc a m0 k) (hx : ExtendSpec ke rt Sr) (hSr : Sr + (openFrame + 8) ≤ S)
    (h : AtPart rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ' own i b (midTerms a i) (claimsAfter a (i + 1)).2.1.toList st.data) (rbp : reg st.data .rbp = BitVec.ofNat 64 10) (hpc : st.pc = Host.addrOf (k + 2785)) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun z ↦ StageStop (openStage k calls) s0 z ∨ (Reaches s0 z ∧ z.pc = Host.addrOf (k + 2793) ∧ ∃ σ2 own2 tp cap,
      New' σ2 own2 [(tp, 24 * cap), (b, 32 * a.μ)] ((10280, cap) :: (10288, tp.toNat) :: (10296, 1024) :: claimWords a pw i) z.data ∧ 1024 ≤ cap ∧ cap < 2 ^ 63 ∧ ∀ j < 1024, EAt z.data.dmem (off tp (24 * j)) ((lowTable a i).getD j 0))) st := by
  have hF : openFrame = 18056 := rfl
  have b1 := (Blocks.stack_facts E.pre).1
  have hlen := lowF_length (i := i) b1
  have hsz := low_size (i := i) b1
  have B := h.built
  have hbo : (b, 32 * a.μ) ∈ own := B.mid.held _ (List.mem_append_left _ List.mem_cons_self)
  have hlow : ∀ j (h : j < (lowF a i).length), FactorAt st.data.dmem (off b (32 * j)) (lowF a i)[j] := fun j hj ↦ by
    have := h.facs j (by rw [facs_length]; omega)
    simpa only [lowF, List.getElem_take] using this
  obtain ⟨t1, t2, t3⟩ := ext_tables E
  let g := ghosts m0 openFrame [b, BitVec.ofNat 64 10, a.stackVec]
  have hrs : tA.regions g = frameReg m0 openFrame 16 :: [] := rfl
  refine built_go E B [] (fun _ hb ↦ (nomatch hb)) wA hrs trivial .nil hpc rfl ⟨h.rbx, rbp, h.r15, trivial⟩ trivial trivial trivial trivial trivial ⟨rfl, trivial⟩ hr ⟨fun z hl hz hK ↦ ?_, trivial⟩
  obtain ⟨hk1, hs1⟩ := leaf_call hK [(0, 0, 8), (0, 10288, 10312)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have w0 := go_word hrs hl 10280 (.lit 0) (n := 0) (by decide +kernel) rfl
  have w1 := go_word hrs hl 10288 (.lit 8) (n := 8) (by decide +kernel) rfl
  have w2 := go_word hrs hl 10296 (.lit 0) (n := 0) (by decide +kernel) rfl
  have u0 : UsizeAt z.data.dmem (ofr m0 10280) 0 := usizeAt_of_wordAt w0 (by decide)
  have hv0 : VecOfAt z.data.dmem (ofr m0 10280) 8#64 24 8 (EAt z.data.dmem) ([] : List LeanVM.Parameters.E) := by
    refine ⟨⟨0, u0, Nat.le_refl _, by decide⟩, ?_, ?_, by decide, by decide, by unfold NoWrap; decide, fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩
    · rw [ofr_off]; exact usizeAt_of_wordAt w1 (by decide)
    · rw [ofr_off]; exact usizeAt_of_wordAt w2 (by decide)
  have hb0 : vecBlock z.data.dmem (ofr m0 10280) 24 = [] := by unfold vecBlock; rw [usize_word u0]; rfl
  have hold : ∀ b ∈ vecBlock z.data.dmem (ofr m0 10280) 24, b ∈ own := fun b hb ↦ by rw [hb0] at hb; cases hb
  have hsl := slot_lent E.home hk1 (by omega) hSr (o := 10280) (k := 24) (by omega)
  have hoff : ∀ b ∈ own, ∀ q, InRange b.1 b.2 q → ¬ InRange (ofr m0 10280) 24 q := fun b hb q h1 h2 ↦ hk1.own_stk E.home hb h1 (hsl.2 q h2)
  refine extend_step (L := [(10280, 10304)]) (v := ofr m0 10280) (o := 0) (b := (b, 32 * a.μ)) (fs := lowF a i) E.home E.args hx t1 t2 t3 hSr (by omega) (by decide) hk1 hl.2.2.1 (go_reg hl .rdi (.ptr 0 10288) (by decide +kernel) (Blocks.ofr_ptr 10280))
    (go_reg hl .rsi (.var 18) (by decide +kernel) (off_zero b).symm) (by rw [hlen]; exact go_reg hl .rdx (.var 19) (by decide +kernel) rfl) hv0 hold (spot_slot (o := 10280) (k := 24) E.home E.args hk1 (by omega) hSr hold (by decide)) hbo
    (fun h ↦ by rw [hb0] at h; cases h) (fun q h1 h2 ↦ hoff _ hbo q h2 h1) (by rw [hlen]; simp only; omega) (fun j hj ↦ ?_) (by omega) (by rw [hlen, List.length_nil]; omega) hz (fun r σ2 new hpc2 _ hst hr2 hk2 hn hfr hv2 ↦ ?_)
    fun y hy ha ↦ .inl (.sub (d := SubSite.place _ ProverX64V3Clmul.Runtime.AllocAbort) (by rw [Target.open_subs]; exact Target.stage_sub ext_label) hz hl.2.2.1 ⟨hy, ha⟩)
  · rw [off_zero]
    exact facs_same (b := (b, 32 * a.μ)) hs1.held hbo (by simp only; omega) (hlow j hj)
  rw [hb0] at hk2 hst hfr
  obtain ⟨tp, hv2⟩ := hv2
  have hv2 : VecOfAt r.data.dmem (ofr m0 10280) tp 24 8 (EAt r.data.dmem) (lowTable a i).toList := by unfold lowTable table; exact hv2
  obtain ⟨⟨cap, c0, c1, c2⟩, c3, c4, -, -, -, c8⟩ := id hv2
  rw [Array.length_toList, hsz] at c1 c4
  have hnew : new = [(tp, 24 * cap)] := hn.trans (by unfold vecBlock; rw [usize_word c0, usize_word c3, ofNat_toNat', ite_eq_right (by omega)])
  subst hnew
  have hS := (show Same m0 a.ps _ own z.data.dmem r.data.dmem from ⟨hst.fr, fun b hb q hq ↦ hst.own b hb List.not_mem_nil q hq (hoff b hb q hq), hst.ps⟩)
  have hS := hs1.trans hS fun _ h ↦ h
  have hnm := (hfr _ List.mem_cons_self).resolve_right List.not_mem_nil
  have hin : ∀ c ∈ own, c ∈ swapped own [] [(tp, 24 * cap)] := fun c hc ↦ mem_swapped.mpr (.inr ⟨hc, List.not_mem_nil⟩)
  have B2 := B.quiet (x' := [(tp, 24 * cap), (b, 32 * a.μ)]) (more' := claimWords a pw i) hk2 ⟨hS.frame, hS.held.sub fun b hb ↦ (List.mem_filter.mp hb).1, hS.state⟩ (by decide +kernel) (fun b hb _ ↦ hin b hb)
    (fun c hc ↦ ?_) (List.nodup_cons.mpr ⟨fun hx ↦ hnm (List.mem_singleton.mp hx ▸ hbo), List.nodup_singleton _⟩) (fun c hc ↦ ?_) (hS.words rfl fun w hw ↦ B.mid.more w hw)
  · have v0 : OfrWord m0 10280 cap r.data := wordAt_of_usizeAt c0
    have v1 := wordAt_of_usizeAt c3
    have v2 := wordAt_of_usizeAt c4
    rw [ofr_off] at v1 v2
    refine .done _ (.inr ⟨hr2, hpc2.trans hl.2.2.2, σ2, _, tp, cap, ⟨((B2.add v2).add v1).add v0, by simp, low_keep b1 hS.held hbo hlow, (hst.saved .rbx rfl).trans (go_reg hl .rbx (.var 18) (by decide +kernel) rfl)⟩, c1, c2, fun j hj ↦ ?_⟩)
    have := c8 j (by rw [Array.length_toList, hsz]; exact hj)
    rwa [show (lowTable a i).getD j 0 = (lowTable a i).toList[j]'(by rw [Array.length_toList, hsz]; exact hj) by simp [Array.getD_eq_getD_getElem?, hsz, hj]]
  · rcases List.mem_cons.mp hc with rfl | hc
    · exact mem_swapped.mpr (.inl List.mem_cons_self)
    · exact List.mem_singleton.mp hc ▸ hin _ hbo
  · rcases List.mem_cons.mp hc with rfl | hc
    · exact .inr hnm
    · exact .inl hc

/-- **The form `pairs8`**, from directive 2793 to 2849. -/
theorem pairs_made (E : OpenEnv rt S σ T pool wp tb cell sc a m0 k) (hmem : PosixMemalignSpec rt Sr) (hSr : Sr + (openFrame + 8) ≤ S)
    (h : New' σ' own [(tp, 24 * cap), (b, 32 * a.μ)] ((10280, cap) :: (10288, tp.toNat) :: (10296, 1024) :: claimWords a pw i) st.data) (hr1 : 1024 ≤ cap) (hr2 : cap < 2 ^ 63)
    (tab : ∀ j < 1024, EAt st.data.dmem (off tp (24 * j)) ((lowTable a i).getD j 0)) (hpc : st.pc = Host.addrOf (k + 2793)) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun z ↦ StageStop (openStage k calls) s0 z ∨ (Reaches s0 z ∧ z.pc = Host.addrOf (k + 2849) ∧ ∃ σ2 own2 p1,
      New' σ2 own2 [(p1, 24576), (tp, 24 * cap), (b, 32 * a.μ)] (packWords a pw i cap p1) z.data ∧ (∀ j < 1024, EAt z.data.dmem (off tp (24 * j)) ((lowTable a i).getD j 0)) ∧ BytesAt z.data.dmem p1 (pairs8 (lowTable a i)) ∧
      p1.toNat % 64 = 0 ∧ reg z.data .rbp = tp ∧ reg z.data .r14 = BitVec.ofNat 64 128)) st := by
  have hF : openFrame = 18056 := rfl
  have hS := E.stack
  have b1 := (Blocks.stack_facts E.pre).1
  have hsz := low_size (i := i) b1
  have B := h.built
  have hms : "posix_memalign" ∈ runtimeSyms := by simp [runtimeSyms]
  have hgot := clr_got E (kept_clr E.home (by omega) B.mid.kept) hms
  let g := ghosts m0 openFrame [gotAddr "posix_memalign", b, BitVec.ofNat 64 cap, tp, BitVec.ofNat 64 1024]
  have hrs : tB.regions g = frameReg m0 openFrame 16 :: [(gotAddr "posix_memalign", 8)] := rfl
  have h128 : ¬ CmpOp.eq.apply .W64 (BinOp.shr.apply .W64 (BitVec.ofNat 64 1024) (BitVec.ofNat 64 3)) (BitVec.ofNat 64 0) = true := by decide
  refine built_go E B [] (fun _ hb ↦ (nomatch hb)) wB hrs ⟨hgot.1, trivial⟩ (List.pairwise_singleton _ _) hpc rfl ⟨h.rbx, trivial⟩
    ⟨word_in (n := 16) (B.word (o := 10280) (v := cap) (by simp)) (natW (by omega)), word_in (n := 16) (B.word (o := 10288) (v := tp.toNat) (by simp)) rfl, word_in (n := 16) (B.word (o := 10296) (v := 1024) (by simp)) rfl,
      (by show WordAt _ (gotAddr "posix_memalign" + 0#64) 8 _; rw [BitVec.add_zero]; exact hgot.2), trivial⟩
    ⟨rfl, trivial⟩ trivial trivial trivial ⟨trivial, trivial, rfl, trivial⟩ hr ⟨fun z hl _ _ ↦ absurd hl.2.1.2.1 h128, fun z hl _ _ ↦ absurd hl.2.1.2.1 h128, fun z hl hz hK ↦ ?_, trivial⟩
  have hc := leaf_call hK [(0, 0, 8), (0, 56, 64), (0, 168, 176), (0, 10288, 10296)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have e24 : ∀ v : BitVec 64, v = BitVec.ofNat 64 1024 → BinOp.add.apply .W64 (BinOp.shl.apply .W64 (BinOp.shr.apply .W64 v (BitVec.ofNat 64 3)) (BitVec.ofNat 64 6))
      (BinOp.mul.apply .W64 (BinOp.shl.apply .W64 (BinOp.shr.apply .W64 v (BitVec.ofNat 64 3)) (BitVec.ofNat 64 6)) (BitVec.ofNat 64 2)) = BitVec.ofNat 64 24576 := by rintro v rfl; decide
  have rdx := go_reg hl .rdx (.bin .add .W64 (.bin .shl .W64 (.bin .shr .W64 (.var 22) (.lit 3)) (.lit 6)) (.bin .mul .W64 (.bin .shl .W64 (.bin .shr .W64 (.var 22) (.lit 3)) (.lit 6)) (.lit 2))) (by decide +kernel) (e24 _ rfl)
  have w48 := go_word hrs hl 48 (.var 20) (n := cap) (by decide +kernel) (natW (by omega))
  have w160 := go_word hrs hl 160 (.bin .add .W64 (.bin .shl .W64 (.bin .shr .W64 (.var 22) (.lit 3)) (.lit 6)) (.bin .mul .W64 (.bin .shl .W64 (.bin .shr .W64 (.var 22) (.lit 3)) (.lit 6)) (.lit 2))) (n := 24576) (by decide +kernel)
    (congrArg BitVec.toNat (e24 _ rfl))
  refine go_memalign (calls := calls) (o := 10280) (i := 2806) (N := 24576) (more' := claimWords a pw i) E hmem hSr B hc (by decide) (by decide +kernel) rfl (fun _ h ↦ by simp [h]) hl.2.2.1 hl.2.2.2 (by decide +kernel)
    (go_reg hl .rdi (.ptr 0 10288) (by decide +kernel) (Blocks.ofr_ptr 10280)) (go_reg hl .rsi (.lit 64) (by decide +kernel) rfl) (by rw [rdx]; rfl) (by decide) hz fun r σ2 hpc2 hsv hsm hs2 hr2 hx ↦ ?_
  have w48' := hs2.word (by decide) (by decide) w48
  have w160' := hs2.word (by decide) (by decide) w160
  have rbx := (hsv .rbx rfl).trans (go_reg hl .rbx (.var 19) (by decide +kernel) rfl)
  have rbp := (hsv .rbp rfl).trans (go_reg hl .rbp (.var 21) (by decide +kernel) rfl)
  have r14 := (hsv .r14 rfl).trans (go_reg hl .r14 (.bin .shr .W64 (.var 22) (.lit 3)) (by decide +kernel) (x := BitVec.ofNat 64 128) ((by decide : BinOp.shr.apply .W64 (BitVec.ofNat 64 1024) (BitVec.ofNat 64 3) = BitVec.ofNat 64 128)))
  rcases hx with ⟨h0, hstop, B2⟩ | ⟨h0, p1, hp, hal, hnm, B2⟩
  · obtain ⟨v, hv⟩ := B2.some_word E (o := 10280) (by decide)
    let g2 := ghosts m0 openFrame [reg r.data .rax, b, tp, BitVec.ofNat 64 128, v]
    have hrs2 : tC.regions g2 = frameReg m0 openFrame 16 :: [] := rfl
    refine built_go (s0 := r) E B2 [] (fun _ hb ↦ (nomatch hb)) wC hrs2 trivial .nil hpc2 rfl ⟨rfl, rbx, rbp, r14, trivial⟩ ⟨word_in (n := 16) hv rfl, trivial⟩ trivial trivial trivial trivial ⟨rfl, trivial, trivial⟩ (.refl _)
      ⟨fun z2 hl2 hz2 _ ↦ .done _ (.inl (hstop z2 hz2 ⟨hl2.2.2.1, ?_⟩)), fun z2 hl2 _ _ ↦ ?_, trivial⟩
    · rw [go_reg hl2 .rdi (.lit 64) (by decide +kernel) rfl]; show BitVec.ofNat 64 64 ≠ 0; decide
    · exact absurd (.inl h0) (of_decide_eq_false ((taken_zero _ _).symm.trans hl2.2.1.1))
  have hp1 : (p1, 24576) ∈ (p1, 24576) :: own := List.mem_cons_self
  have hlp := own_live B2.mid.kept hp1
  let g2 := ghosts m0 openFrame [reg r.data .rax, b, tp, BitVec.ofNat 64 128, p1]
  have hrs2 : tC.regions g2 = frameReg m0 openFrame 16 :: [] := rfl
  refine built_go E B2 [] (fun _ hb ↦ (nomatch hb)) wC hrs2 trivial .nil hpc2 rfl ⟨rfl, rbx, rbp, r14, trivial⟩ ⟨word_in (n := 16) hp rfl, trivial⟩ trivial trivial trivial trivial ⟨rfl, trivial, trivial⟩ hr2
    ⟨fun z2 hl2 _ _ ↦ (of_decide_eq_true ((taken_zero _ _).symm.trans hl2.2.1.1)).elim (fun h ↦ absurd h0 h) fun h ↦ absurd h hlp.2.2.1, fun z2 hl2 hz2 hK2 ↦ ?_, trivial⟩
  have B3 := B2.leaf (more' := claimWords a pw i) hK2 (fun _ hb ↦ (nomatch hb)) [(0, 184, 192)] (by decide +kernel) (by decide +kernel) (frame_writes (by decide +kernel)) (by decide +kernel) rfl (fun _ h ↦ h)
  obtain ⟨-, k2, -⟩ := hK2 (o := 8) (f' := openFrame) [(0, 184, 192)] (by decide +kernel) (Nat.add_comm _ _) (by decide +kernel) (frame_writes (by decide +kernel))
  have w176 := go_word hrs2 hl2 176 (.ite (.cmp .eq .W32 (.bin .and .W32 (.var 18) (.var 18)) (.lit 0)) (.var 22) (.lit 0)) (n := p1.toNat) (by decide +kernel) (congrArg BitVec.toNat (by
    show (if CmpOp.eq.apply .W32 (BinOp.and.apply .W32 (reg r.data .rax) (reg r.data .rax)) (BitVec.ofNat 64 0) = true then p1 else BitVec.ofNat 64 0) = p1
    rw [zero32, decide_eq_true h0]
    rfl))
  have hsame : OwnSame own st.data.dmem z2.data.dmem := hsm.held.trans (k2.held.sub fun b hb ↦ List.mem_filter.mpr ⟨List.mem_cons_of_mem _ hb, rfl⟩)
  have hto : (tp, 24 * cap) ∈ own := B.mid.held _ (List.mem_append_left _ List.mem_cons_self)
  have hbo : (b, 32 * a.μ) ∈ own := B.mid.held _ (List.mem_append_left _ h.mem)
  have P0 : AtPack rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ2 ((p1, 24576) :: own) [(p1, 24576), (tp, 24 * cap), (b, 32 * a.μ)] (midTerms a i) (claimsAfter a (i + 1)).2.1.toList (packWords a pw i cap p1) (lowTable a i) tp p1 b cap
      pairSrc 0 z2.data 0 z2.data :=
    ⟨((B3.add (k2.word (by decide) (by decide) w160')).add (k2.word (by decide) (by decide) w48')).add w176, rfl, List.mem_cons_self, List.mem_cons_of_mem _ hto, fun e ↦ hnm (e ▸ hto), hr1, hal, tab_keep hsame hto hr1 tab, .refl,
      fun _ h ↦ absurd h (Nat.not_lt_zero _), go_reg hl2 .rax (.var 22) (by decide +kernel) rfl, go_reg hl2 .rcx (.lit 0) (by decide +kernel) rfl, go_reg hl2 .rdx (.var 21) (by decide +kernel) rfl, go_reg hl2 .rbx (.var 19) (by decide +kernel) rfl,
      go_reg hl2 .rbp (.var 20) (by decide +kernel) rfl, go_reg hl2 .r14 (.var 21) (by decide +kernel) rfl⟩
  refine (pairs_loop E P0 hl2.2.2 hz2).mono fun z3 ⟨r3, pc3, P⟩ ↦ .inr ⟨r3, pc3, σ2, _, p1, ⟨P.built, by simp, ?_, P.rbx⟩, P.tab, ?_, hal, P.rbp, P.r14⟩
  · exact low_keep b1 P.same.held (List.mem_filter.mpr ⟨List.mem_cons_of_mem _ hbo, decide_eq_true fun hx ↦ hnm (List.mem_singleton.mp hx ▸ hbo)⟩) (low_keep b1 hsame hbo h.low)
  · rw [pairs8_eq, hsz]
    exact packed_bytes P.done

/-- **The form `planar8`**, from directive 2849 to 2907. -/
theorem planar_made (E : OpenEnv rt S σ T pool wp tb cell sc a m0 k) (hmem : PosixMemalignSpec rt Sr) (hSr : Sr + (openFrame + 8) ≤ S)
    (h : New' σ' own [(p1, 24576), (tp, 24 * cap), (b, 32 * a.μ)] (packWords a pw i cap p1) st.data) (hr1 : 1024 ≤ cap)
    (tab : ∀ j < 1024, EAt st.data.dmem (off tp (24 * j)) ((lowTable a i).getD j 0)) (hpb : BytesAt st.data.dmem p1 (pairs8 (lowTable a i))) (rbp : reg st.data .rbp = tp) (r14 : reg st.data .r14 = BitVec.ofNat 64 128)
    (hpc : st.pc = Host.addrOf (k + 2849)) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun z ↦ StageStop (openStage k calls) s0 z ∨ (Reaches s0 z ∧ z.pc = Host.addrOf (k + 2907) ∧ ∃ σ2 own2 p2,
      New' σ2 own2 [(p2, 24576), (p1, 24576), (tp, 24 * cap), (b, 32 * a.μ)] (packWords a pw i cap p1) z.data ∧ BytesAt z.data.dmem p1 (pairs8 (lowTable a i)) ∧ BytesAt z.data.dmem p2 (planar8 (lowTable a i)) ∧
      p2.toNat % 64 = 0 ∧ reg z.data .rax = p2 ∧ reg z.data .rbp = tp ∧ reg z.data .r14 = BitVec.ofNat 64 128 ∧ reg z.data .r15 = a.stackVec)) st := by
  have hF : openFrame = 18056 := rfl
  have hS := E.stack
  have b1 := (Blocks.stack_facts E.pre).1
  have hsz := low_size (i := i) b1
  have B := h.built
  have hms : "posix_memalign" ∈ runtimeSyms := by simp [runtimeSyms]
  have hgot := clr_got E (kept_clr E.home (by omega) B.mid.kept) hms
  let g := ghosts m0 openFrame [gotAddr "posix_memalign", b, tp, BitVec.ofNat 64 128, BitVec.ofNat 64 24576]
  have hrs : tK.regions g = frameReg m0 openFrame 16 :: [(gotAddr "posix_memalign", 8)] := rfl
  refine built_go E B [] (fun _ hb ↦ (nomatch hb)) wK hrs ⟨hgot.1, trivial⟩ (List.pairwise_singleton _ _) hpc rfl ⟨h.rbx, rbp, r14, trivial⟩
    ⟨word_in (n := 16) (B.word (o := 160) (v := 24576) (by simp [packWords])) rfl, (by show WordAt _ (gotAddr "posix_memalign" + 0#64) 8 _; rw [BitVec.add_zero]; exact hgot.2), trivial⟩
    ⟨rfl, trivial⟩ trivial trivial trivial ⟨rfl, trivial⟩ hr ⟨fun z hl hz hK ↦ ?_, trivial⟩
  have hc := leaf_call hK [(0, 0, 8), (0, 10288, 10296)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine go_memalign (calls := calls) (o := 10280) (i := 2855) (N := 24576) (more' := packWords a pw i cap p1) E hmem hSr B hc (by decide) (by decide +kernel) rfl (fun _ h ↦ h) hl.2.2.1 hl.2.2.2 (by decide +kernel)
    (go_reg hl .rdi (.ptr 0 10288) (by decide +kernel) (Blocks.ofr_ptr 10280)) (go_reg hl .rsi (.lit 64) (by decide +kernel) rfl) (by rw [go_reg hl .rdx (.var 22) (by decide +kernel) rfl]; rfl) (by decide) hz fun r σ2 hpc2 hsv hsm _ hr2 hx ↦ ?_
  have rbx := (hsv .rbx rfl).trans (go_reg hl .rbx (.var 19) (by decide +kernel) rfl)
  have rbp := (hsv .rbp rfl).trans (go_reg hl .rbp (.var 20) (by decide +kernel) rfl)
  have r14 := (hsv .r14 rfl).trans (go_reg hl .r14 (.var 21) (by decide +kernel) rfl)
  rcases hx with ⟨h0, hstop, B2⟩ | ⟨h0, p2, hp, hal, hnm, B2⟩
  · obtain ⟨v, hv⟩ := B2.some_word E (o := 10280) (by decide)
    let g2 := ghosts m0 openFrame [reg r.data .rax, b, tp, BitVec.ofNat 64 128, v, a.stackVec]
    have hrs2 : tL.regions g2 = frameReg m0 openFrame 16 :: [] := rfl
    have z0 : (!CmpOp.eq.apply .W32 (BinOp.and.apply .W32 (reg r.data .rax) (reg r.data .rax)) (BitVec.ofNat 64 0)) = true := by rw [zero32, decide_eq_false h0]; rfl
    refine built_go (s0 := r) E B2 [] (fun _ hb ↦ (nomatch hb)) wL hrs2 trivial .nil hpc2 rfl ⟨rfl, rbx, rbp, r14, trivial⟩ ⟨word_in (n := 16) hv rfl, word_in (n := 16) (B2.late (o := 16) (v := a.stackVec.toNat) (by simp [openLate])) rfl, trivial⟩
      trivial trivial trivial trivial ⟨rfl, rfl, trivial, trivial⟩ (.refl _) ⟨fun z2 hl2 hz2 _ ↦ .done _ (.inl (hstop z2 hz2 ⟨hl2.2.2.1, ?_⟩)), fun z2 hl2 _ _ ↦ absurd (z0.symm.trans hl2.2.1.2.1) (by decide), fun z2 hl2 _ _ ↦ absurd (z0.symm.trans hl2.2.1.2.1) (by decide), trivial⟩
    rw [go_reg hl2 .rdi (.lit 64) (by decide +kernel) rfl]; show BitVec.ofNat 64 64 ≠ 0; decide
  have hp2 : (p2, 24576) ∈ (p2, 24576) :: own := List.mem_cons_self
  have hlp := own_live B2.mid.kept hp2
  let g2 := ghosts m0 openFrame [reg r.data .rax, b, tp, BitVec.ofNat 64 128, p2, a.stackVec]
  have hrs2 : tL.regions g2 = frameReg m0 openFrame 16 :: [] := rfl
  have z0 : (!CmpOp.eq.apply .W32 (BinOp.and.apply .W32 (reg r.data .rax) (reg r.data .rax)) (BitVec.ofNat 64 0)) = false := by rw [zero32, decide_eq_true h0]; rfl
  have z1 : CmpOp.eq.apply .W64 (BinOp.and.apply .W64 p2 p2) (BitVec.ofNat 64 0) = false := by rw [andW, eqW]; exact decide_eq_false hlp.2.2.1
  refine built_go E B2 [] (fun _ hb ↦ (nomatch hb)) wL hrs2 trivial .nil hpc2 rfl ⟨rfl, rbx, rbp, r14, trivial⟩ ⟨word_in (n := 16) hp rfl, word_in (n := 16) (B2.late (o := 16) (v := a.stackVec.toNat) (by simp [openLate])) rfl, trivial⟩
    trivial trivial trivial trivial ⟨rfl, rfl, trivial, trivial⟩ hr2 ⟨fun z2 hl2 _ _ ↦ absurd (z0.symm.trans hl2.2.1.1) (by decide), fun z2 hl2 _ _ ↦ absurd (z1.symm.trans hl2.2.1.1) (by decide), fun z2 hl2 hz2 hK2 ↦ ?_, trivial⟩
  have B3 := B2.leaf (more' := packWords a pw i cap p1) hK2 (fun _ hb ↦ (nomatch hb)) [] (by decide +kernel) (by decide +kernel) (fun _ h ↦ (nomatch h)) (by decide +kernel) rfl (fun _ h ↦ h)
  obtain ⟨-, k2, -⟩ := hK2 (o := 8) (f' := openFrame) [] (by decide +kernel) (Nat.add_comm _ _) (by decide +kernel) (fun _ h ↦ (nomatch h))
  have hsame : OwnSame own st.data.dmem z2.data.dmem := hsm.held.trans (k2.held.sub fun b hb ↦ List.mem_filter.mpr ⟨List.mem_cons_of_mem _ hb, rfl⟩)
  have hxo : ∀ c ∈ [(p1, 24576), (tp, 24 * cap), (b, 32 * a.μ)], c ∈ own := fun c hc ↦ B.mid.held _ (List.mem_append_left _ hc)
  have hto : (tp, 24 * cap) ∈ own := hxo _ (by simp)
  have hpo : (p1, 24576) ∈ own := hxo _ (by simp)
  have hbo : (b, 32 * a.μ) ∈ own := hxo _ h.mem
  have hpl : (pairs8 (lowTable a i)).length ≤ 24576 := by rw [pairs8_length, hsz]
  have P0 : AtPack rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ2 ((p2, 24576) :: own) [(p2, 24576), (p1, 24576), (tp, 24 * cap), (b, 32 * a.μ)] (midTerms a i) (claimsAfter a (i + 1)).2.1.toList (packWords a pw i cap p1) (lowTable a i) tp p2 b cap
      planarSrc 160 z2.data 0 z2.data :=
    ⟨B3, rfl, List.mem_cons_self, List.mem_cons_of_mem _ hto, fun e ↦ hnm (e ▸ hto), hr1, hal, tab_keep hsame hto hr1 tab, .refl,
      fun _ h ↦ absurd h (Nat.not_lt_zero _), go_reg hl2 .rax (.var 22) (by decide +kernel) rfl, go_reg hl2 .rcx (.lit 160) (by decide +kernel) rfl, go_reg hl2 .rdx (.var 21) (by decide +kernel) rfl, go_reg hl2 .rbx (.var 19) (by decide +kernel) rfl,
      go_reg hl2 .rbp (.var 20) (by decide +kernel) rfl, go_reg hl2 .r14 (.var 21) (by decide +kernel) rfl⟩
  have hkeep : ∀ c ∈ own, c ∈ ((p2, 24576) :: own).filter (· ∉ [(p2, 24576)]) := fun c hc ↦ List.mem_filter.mpr ⟨List.mem_cons_of_mem _ hc, decide_eq_true fun hx ↦ hnm (List.mem_singleton.mp hx ▸ hc)⟩
  refine (planar_loop E P0 (go_reg hl2 .r15 (.var 23) (by decide +kernel) rfl) hl2.2.2 hz2).mono fun z3 ⟨r3, pc3, P, r15⟩ ↦ .inr ⟨r3, pc3, σ2, _, p2, ⟨P.built, by simp, ?_, P.rbx⟩, ?_, ?_, hal, P.rax, P.rbp, P.r14, r15⟩
  · exact low_keep b1 P.same.held (hkeep _ hbo) (low_keep b1 hsame hbo h.low)
  · exact bytes_keep (b := (p1, 24576)) P.same.held (hkeep _ hpo) hpl (bytes_keep (b := (p1, 24576)) hsame hpo hpl hpb)
  · rw [planar8_eq, hsz]
    exact packed_bytes P.done

/-- **The table is freed**, from directive 2907 to 2921. -/
theorem table_freed (E : OpenEnv rt S σ T pool wp tb cell sc a m0 k) (hfree : FreeSpec rt Sr) (hSr : Sr + (openFrame + 8) ≤ S)
    (h : New' σ' own [(p2, 24576), (p1, 24576), (tp, 24 * cap), (b, 32 * a.μ)] (packWords a pw i cap p1) st.data) (hr1 : 1024 ≤ cap) (hr2 : cap < 2 ^ 63) (hpb : BytesAt st.data.dmem p1 (pairs8 (lowTable a i)))
    (hpl : BytesAt st.data.dmem p2 (planar8 (lowTable a i))) (rax : reg st.data .rax = p2) (rbp : reg st.data .rbp = tp) (r14 : reg st.data .r14 = BitVec.ofNat 64 128) (r15 : reg st.data .r15 = a.stackVec)
    (hpc : st.pc = Host.addrOf (k + 2907)) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun z ↦ Reaches s0 z ∧ z.pc = Host.addrOf (k + 2921) ∧ ∃ σ2 own2,
      New' σ2 own2 [(p2, 24576), (p1, 24576), (b, 32 * a.μ)] (formWords a pw i p1 p2) z.data ∧ BytesAt z.data.dmem p1 (pairs8 (lowTable a i)) ∧ BytesAt z.data.dmem p2 (planar8 (lowTable a i)) ∧ reg z.data .r15 = a.stackVec) st := by
  have hF : openFrame = 18056 := rfl
  have hS := E.stack
  have b1 := (Blocks.stack_facts E.pre).1
  have hsz := low_size (i := i) b1
  have B := h.built
  have hms : "free" ∈ runtimeSyms := by simp [runtimeSyms]
  have hgot := clr_got E (kept_clr E.home (by omega) B.mid.kept) hms
  have hnd := (List.nodup_append.mp B.busy_nodup).1
  let g := ghosts m0 openFrame [gotAddr "free", p2, b, tp, BitVec.ofNat 64 128, a.stackVec, BitVec.ofNat 64 cap, p1]
  have hrs : tI.regions g = frameReg m0 openFrame 16 :: [(gotAddr "free", 8)] := rfl
  have z0 : CmpOp.eq.apply .W64 (BinOp.and.apply .W64 (BitVec.ofNat 64 cap) (BitVec.ofNat 64 cap)) (BitVec.ofNat 64 0) = false := by rw [andW, eqN (by omega) (by decide)]; exact decide_eq_false (by omega)
  refine built_go E B [] (fun _ hb ↦ (nomatch hb)) wI hrs ⟨hgot.1, trivial⟩ (List.pairwise_singleton _ _) hpc rfl ⟨rax, h.rbx, rbp, r14, r15, trivial⟩
    ⟨word_in (n := 16) (B.word (o := 48) (v := cap) (by simp [packWords])) (natW (by omega)), word_in (n := 16) (B.word (o := 176) (v := p1.toNat) (by simp [packWords])) rfl,
      (by show WordAt _ (gotAddr "free" + 0#64) 8 _; rw [BitVec.add_zero]; exact hgot.2), trivial⟩
    ⟨rfl, trivial⟩ trivial trivial trivial ⟨trivial, rfl, trivial⟩ hr ⟨fun z hl _ _ ↦ absurd (z0.symm.trans hl.2.1.1) (by decide), fun z hl hz hK ↦ ?_, trivial⟩
  have hc := leaf_call hK [(0, 0, 8), (0, 10288, 10336)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have w0 := go_word hrs hl 10280 (.var 22) (n := 128) (by decide +kernel) rfl
  have w1 := go_word hrs hl 10288 (.var 19) (n := p2.toNat) (by decide +kernel) rfl
  have w2 := go_word hrs hl 10296 (.var 22) (n := 128) (by decide +kernel) rfl
  have w3 := go_word hrs hl 10304 (.var 22) (n := 128) (by decide +kernel) rfl
  have w4 := go_word hrs hl 10312 (.var 25) (n := p1.toNat) (by decide +kernel) rfl
  have w5 := go_word hrs hl 10320 (.var 22) (n := 128) (by decide +kernel) rfl
  have hp : [(p2, 24576), (p1, 24576), (tp, 24 * cap), (b, 32 * a.μ)].Perm ((tp, 24 * cap) :: [(p2, 24576), (p1, 24576), (b, 32 * a.μ)]) :=
    (((List.Perm.swap _ _ _).cons _).trans (List.Perm.swap _ _ _))
  have hnt := (List.nodup_cons.mp (hp.nodup_iff.mp hnd)).1
  have hxo : ∀ c ∈ [(p2, 24576), (p1, 24576), (b, 32 * a.μ)], c ∈ own.filter (· ≠ (tp, 24 * cap)) := fun c hc ↦
    List.mem_filter.mpr ⟨B.mid.held _ (List.mem_append_left _ (hp.mem_iff.mpr (List.mem_cons_of_mem _ hc))), by simpa using fun e : c = (tp, 24 * cap) ↦ hnt (e ▸ hc)⟩
  refine go_free (b := (tp, 24 * cap)) (x := [(p2, 24576), (p1, 24576), (b, 32 * a.μ)]) (more' := claimWords a pw i) E hfree hSr (B.order hp) hc (by decide +kernel) rfl (fun _ h ↦ by simp [packWords, h]) hl.2.2.1
    (go_reg hl .rdi (.var 21) (by decide +kernel) rfl) hz fun r σ2 hpc2 hsv hsm hs2 hr2 B2 ↦ .done _ ⟨hr2, hpc2.trans hl.2.2.2, σ2, own.filter (· ≠ (tp, 24 * cap)), ⟨?_, by simp, ?_, ?_⟩, ?_, ?_, ?_⟩
  · have s := fun {o v : Nat} (hc : clear [] o = true) (ho : o + 8 ≤ openFrame + 24) (hw : OfrWord m0 o v z.data) ↦ (hs2.word hc ho hw : OfrWord m0 o v r.data)
    exact (((((B2.add (s rfl (by decide) w5)).add (s rfl (by decide) w4)).add (s rfl (by decide) w3)).add (s rfl (by decide) w2)).add (s rfl (by decide) w1)).add (s rfl (by decide) w0)
  · exact low_keep b1 hsm.held (hxo _ (by simp)) h.low
  · exact (hsv .rbx rfl).trans (go_reg hl .rbx (.var 20) (by decide +kernel) rfl)
  · exact bytes_keep (b := (p1, 24576)) hsm.held (hxo _ (by simp)) (by rw [pairs8_length, hsz]) hpb
  · exact bytes_keep (b := (p2, 24576)) hsm.held (hxo _ (by simp)) (by rw [planar8_length, hsz]) hpl
  · exact (hsv .r15 rfl).trans (go_reg hl .r15 (.var 23) (by decide +kernel) rfl)

end

#guard_axioms table_made
#guard_axioms pairs_made
#guard_axioms planar_made
#guard_axioms table_freed

end ProverAsm.Whir.Open.Claims
