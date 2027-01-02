module

public import ProverAsm.Whir.Open.Claims.Append
import all ProverAsm.Whir.Open.Claims.Walks
import ProverAsm.Whir.Open.Blocks.Spec
import ProverAsm.Runtime.Fragment
import ProverAsm.Whir.X64.FoldRows.Loop
import ProverAsm.Model.Witness.Tables.Address
import ProverAsm.Heavy

/-!
# The search for a pattern (x86-64)

`search`: from directive 2731 the code compares the low factors of claim `i` with those of each pattern. It comes to 2777 at the first pattern that has them, or to 2785 where none has.

The code writes nothing on the way. So each fact on the memory is one of the memory `m1` at 2731 (`AtSearch.same`).
-/

namespace ProverAsm.Whir.Open.Claims

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64
open ProverAsm.Contract.Whir ProverAsm.Contract.Prove.Cut ProverAsm.Whir.Rec.Kit ProverAsm.Model.Whir.StackOpen
open ProverAsm.Bus.X64 (wordAt_of_usizeAt usizeAt_of_wordAt)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Verifier

set_option linter.unusedSectionVars false
set_option Elab.async false

attribute [local irreducible] claimsAfter openClaims openPowers equalBlocks

@[expose] public section

/-- The patterns before claim `i`. -/
def pats (a : OpenArgs) (i : Nat) : List Pattern := (claimsAfter a i).2.2

/-- **Within the search**, the memory as it was at `m1`. -/
structure AtSearch [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (a : OpenArgs) (m0 : MachineData) (lines : Nat → BitVec 64 × Nat)
    (e pt pw : BitVec 64 × Nat) (ct cw : Nat) (σ' : RtState) (own : List (BitVec 64 × Nat)) (i : Nat) (b : BitVec 64) (F : List E) (m1 m : MachineData) : Prop where
  part : AtPart rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ' own i b (midTerms a i) F m
  same : Same m0 a.ps [] own m1.dmem m.dmem
  rbp : reg m .rbp = BitVec.ofNat 64 10

end

public section

theorem midTerms_pats {a : OpenArgs} {i : Nat} : (midTerms a i).patterns = pats a i := rfl

/-! ## Two factors compared -/

theorem word_self {d : DataMem} {p : BitVec 64} {n : Nat} (h : Mapped d p n) (hn : n ≤ 8) : WordAt d p n (BitVec.ofNat 64 (wordOf d p n)).toNat := by
  have h1 : wordOf d p n < 2 ^ (8 * n) := by rw [Nat.pow_mul]; exact wordOf_lt_pow _ _ n
  have h2 : 2 ^ (8 * n) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by omega)
  rw [natW (by omega)]
  exact ⟨h, rfl⟩

theorem byte_word {d : DataMem} {p : BitVec 64} {v : UInt8} (h : BytesAt d p [v]) : wordOf d p 1 = v.toNat := by
  have h0 : d.get? (p + BitVec.ofNat 64 0) = some v := h 0 (Nat.zero_lt_succ _)
  refine (wordAt_of_digits (d := d) (a := p) (n := 1) (v := v.toNat) (by have := v.toNat_lt; omega) fun i hi ↦ ?_).2
  obtain rfl : i = 0 := by omega
  rw [h0]
  simp

/-- **What the comparison of two factors reads**: their tags, and then the bits or the words. -/
theorem fac_cmp {d : DataMem} {p p' : BitVec 64} {f f' : Factor} (h : FactorAt d p f) (h' : FactorAt d p' f') :
    (wordOf d p 1 < 2 ∧ wordOf d p' 1 < 2) ∧ (wordOf d p 1 = 0 → wordOf d p' 1 = 0 → wordOf d (off p 1) 1 < 2 ∧ wordOf d (off p' 1) 1 < 2) ∧
      (f = f' ↔ wordOf d p 1 = wordOf d p' 1 ∧ (wordOf d p 1 = 0 → wordOf d (off p 1) 1 = wordOf d (off p' 1) 1) ∧
        (wordOf d p 1 ≠ 0 → wordOf d (off p 8) 8 = wordOf d (off p' 8) 8 ∧ wordOf d (off p 16) 8 = wordOf d (off p' 16) 8 ∧ wordOf d (off p 24) 8 = wordOf d (off p' 24) 8)) := by
  have bt : ∀ {q : BitVec 64} {b : Bool}, BoolAt d q b → wordOf d q 1 = b.toNat := fun {q b} h ↦ (byte_word h).trans (by cases b <;> rfl)
  have lt : ∀ {q : BitVec 64} {x : E}, EAt d (off q 8) x → ∀ l : Fin 3, wordOf d (off q (8 + 8 * l.val)) 8 = (x.limb l).lane.toNat := fun {q x} h l ↦ by
    have this : wordOf d (off (off q 8) (8 * l.val)) 8 = _ := (wordAt_of_usizeAt (ProverAsm.Whir.X64.FoldRows.eAt_limb h l)).2
    rwa [off_off] at this
  cases f with
  | fixed b => cases f' with
    | fixed b' =>
      have h1 := byte_word h.1; have h2 := byte_word h'.1; have h3 := bt h.2; have h4 := bt h'.2
      have h1 : wordOf d p 1 = 0 := h1
      have h2 : wordOf d p' 1 = 0 := h2
      rw [h1, h2, h3, h4]
      refine ⟨by decide, fun _ _ ↦ by cases b <;> cases b' <;> decide, ?_⟩
      cases b <;> cases b' <;> simp
    | eq x' =>
      have h1 : wordOf d p 1 = 0 := byte_word h.1
      have h2 : wordOf d p' 1 = 1 := byte_word h'.1
      rw [h1, h2]
      exact ⟨by decide, fun _ h ↦ absurd h (by decide), fun h ↦ (nomatch h), fun h ↦ absurd h.1 (by decide)⟩
  | eq x => cases f' with
    | fixed b' =>
      have h1 : wordOf d p 1 = 1 := byte_word h.1
      have h2 : wordOf d p' 1 = 0 := byte_word h'.1
      rw [h1, h2]
      exact ⟨by decide, fun h ↦ absurd h (by decide), fun h ↦ (nomatch h), fun h ↦ absurd h.1 (by decide)⟩
    | eq x' =>
      have h1 : wordOf d p 1 = 1 := byte_word h.1
      have h2 : wordOf d p' 1 = 1 := byte_word h'.1
      have l := lt h.2
      have l' := lt h'.2
      rw [h1, h2, show wordOf d (off p 8) 8 = _ from l 0, show wordOf d (off p 16) 8 = _ from l 1, show wordOf d (off p 24) 8 = _ from l 2, show wordOf d (off p' 8) 8 = _ from l' 0,
        show wordOf d (off p' 16) 8 = _ from l' 1, show wordOf d (off p' 24) 8 = _ from l' 2]
      refine ⟨by decide, fun h ↦ absurd h (by decide), fun h ↦ ?_, fun h ↦ ?_⟩
      · cases h
        exact ⟨rfl, fun h ↦ absurd h (by decide), fun _ ↦ ⟨rfl, rfl, rfl⟩⟩
      · obtain ⟨h3, h4, h5⟩ := h.2.2 (by decide)
        have k0 : x.c0 = x'.c0 := ProverAsm.Model.Witness.Tables.lane_inj (UInt64.toNat_inj.mp h3)
        have k1 : x.c1 = x'.c1 := ProverAsm.Model.Witness.Tables.lane_inj (UInt64.toNat_inj.mp h4)
        have k2 : x.c2 = x'.c2 := ProverAsm.Model.Witness.Tables.lane_inj (UInt64.toNat_inj.mp h5)
        cases x
        cases x'
        simp only at k0 k1 k2
        rw [k0, k1, k2]

/-- The test of two bytes, as the walk has it, for bytes below 2. -/
theorem test8 : ∀ x y : Fin 2, CmpOp.eq.apply .W8 (UnOp.apply (.zext .W8) .W32 (UnOp.apply (.bytes 0 1) .W64 (BitVec.ofNat 64 x.val))) (UnOp.apply (.bytes 0 1) .W64 (BitVec.ofNat 64 y.val)) = decide (x.val = y.val) := by decide

theorem testz : ∀ x : Fin 2, CmpOp.eq.apply .W8 (BinOp.and.apply .W8 (UnOp.apply (.zext .W8) .W32 (UnOp.apply (.bytes 0 1) .W64 (BitVec.ofNat 64 x.val))) (UnOp.apply (.zext .W8) .W32 (UnOp.apply (.bytes 0 1) .W64 (BitVec.ofNat 64 x.val))))
    (BitVec.ofNat 64 0) = decide (x.val = 0) := by decide

/-! ## The search on the model -/

/-- Pattern `j` is the first with the factors `low`. -/
@[expose] def FirstAt (ps : List Pattern) (low : List Factor) (j : Nat) : Prop := ∃ h : j < ps.length, ps[j].factors = low ∧ ∀ j' (h' : j' < j), ps[j'].factors ≠ low

theorem find_first {ps : List Pattern} {low : List Factor} {j : Nat} (h : FirstAt ps low j) : ps.findIdx? (·.factors == low) = some j := by
  obtain ⟨h1, h2, h3⟩ := h
  rw [List.findIdx?_eq_some_iff_getElem]
  exact ⟨h1, by simp [h2], fun j' hj ↦ by simp [h3 j' hj]⟩

theorem find_none {ps : List Pattern} {low : List Factor} (h : ∀ j (h : j < ps.length), ps[j].factors ≠ low) : ps.findIdx? (·.factors == low) = none := by
  rw [List.findIdx?_eq_none_iff]
  intro p hp
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
  simp [h j hj]

variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : OpenArgs} {m0 m m1 m' : MachineData} {k i : Nat}
  {lines : Nat → BitVec 64 × Nat} {own x : List (BitVec 64 × Nat)} {e pt pw : BitVec 64 × Nat} {ct cw : Nat} {s0 st : MachineState} {b q : BitVec 64}
  {Te : Model.Whir.StackOpen.Terms} {F : List E} {more : List (Nat × Nat)}

local notation "Built'" => Built rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw
local notation "Search'" => AtSearch rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ' own i b F

/-- **The blocks of the patterns** are held, and are none of `x`. -/
theorem _root_.ProverAsm.Whir.Open.Built.pats (B : Built' σ' own x Te F more m) : ∀ b ∈ patternsBlocks m.dmem (ofr m0 5296) Te.patterns.length, b ∈ own ∧ b ∉ x := fun b hb ↦ by
  refine B.held (List.mem_append_left _ ((patterns_perm _ _ _ _).mem_iff.mpr (List.mem_append_left _ ?_)))
  rwa [ofr_off]

theorem pat_block {d : DataMem} {v p : BitVec 64} {ps : List Pattern} (hv : VecOfAt d v p 120 8 (PatternAt d) ps) {j n : Nat} (hj : j < n) {b : BitVec 64 × Nat} (hb : b ∈ patternBlocks d (off p (120 * j))) : b ∈ patternsBlocks d v n :=
  List.mem_append_right _ (List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj, by rwa [hv.base j rfl]⟩)

theorem vec_block {d : DataMem} {v : BitVec 64} {n : Nat} {b : BitVec 64 × Nat} (hb : b ∈ vecBlock d v 120) : b ∈ patternsBlocks d v n := by
  unfold patternsBlocks
  exact List.mem_append_left _ hb

theorem factors_block {d : DataMem} {p : BitVec 64} {b : BitVec 64 × Nat} (hb : b ∈ vecBlock d p 32) : b ∈ patternBlocks d p := by
  unfold patternBlocks
  simp only [List.mem_append]
  exact .inl (.inl (.inl (.inl hb)))

/-- Places in two different held blocks are apart. -/
theorem own_apart {f : Nat} {bs : List (BitVec 64 × Nat)} (h : CallKept rt S σ T pool wp tb cell sc f bs a.ps m0 σ' lines own m) {b b' : BitVec 64 × Nat} (hb : b ∈ own) (hb' : b' ∈ own) (hn : b ≠ b') {o n o' n' : Nat} (ho : o + n ≤ b.2) (ho' : o' + n' ≤ b'.2)
    (h0 : 0 < n) (h0' : 0 < n') : Apart (off b.1 o) n (off b'.1 o') n' := by
  have h1 := own_live h hb
  have h2 := own_live h hb'
  have e1 : (off b.1 o).toNat = b.1.toNat + o := toNat_add_ofNat _ _ (by have := h1.2.2.2.2.2; omega)
  have e2 : (off b'.1 o').toNat = b'.1.toNat + o' := toNat_add_ofNat _ _ (by have := h2.2.2.2.2.2; omega)
  refine Fragment.apart_of_disjoint h0 h0' (by unfold NoWrap; have := h1.2.2.2.2.2; omega) (by unfold NoWrap; have := h2.2.2.2.2.2; omega) fun q hq hq' ↦ hn (own_eq h hb hb' (q := q) ?_ ?_)
  · obtain ⟨t, ht, rfl⟩ := range_ex hq
    rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact inRange_lt' (by omega)
  · obtain ⟨t, ht, rfl⟩ := range_ex hq'
    rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact inRange_lt' (by omega)

/-- Bytes of a held block, as they were. -/
theorem same_bytes {L : List (Nat × Nat)} {d d' : DataMem} (h : Same m0 a.ps L own d d') {b : BitVec 64 × Nat} (hb : b ∈ own) {o n : Nat} (ho : o + n ≤ b.2) : Eqs d d' (off b.1 o) n := fun t ht ↦ by
  rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact h.held b hb _ (inRange_lt' (by omega))

/-- **A step of the search**: a walk that writes nothing. -/
theorem AtSearch.next (h : Search' m1 m) {A : Cut2} {g : Nat → BitVec 64} {lf : Leaf} (hK : LeafKeeps rt S σ T pool wp tb cell sc a m0 lines σ' own [] A g lf m m') (hsp : lf.S.reg .rsp = some (.ptr 0 ((8 : Nat) : Int)))
    (hw : writesWithin lf.S [] = true) (rbx : reg m' .rbx = b) (r15 : reg m' .r15 = a.stackVec) (rbp : reg m' .rbp = BitVec.ofNat 64 10) : Search' m1 m' := by
  have B := h.part.built
  have B2 := B.leaf (more' := claimWords a pw i) hK (fun _ hb ↦ (nomatch hb)) [] hsp hw (fun _ h ↦ (nomatch h)) (by decide +kernel) rfl (fun _ h ↦ h)
  obtain ⟨-, k2, -⟩ := hK (o := 8) (f' := openFrame) [] hsp (Nat.add_comm _ _) hw (fun _ h ↦ (nomatch h))
  have k3 : Same m0 a.ps [] own m.dmem m'.dmem := ⟨k2.frame, k2.held.sub fun b hb ↦ List.mem_filter.mpr ⟨hb, by simp⟩, k2.state⟩
  have hbo : (b, 32 * a.μ) ∈ own := B.mid.held _ (List.mem_append_left _ List.mem_cons_self)
  exact ⟨⟨B2, fun j hj ↦ facs_same (b := (b, 32 * a.μ)) k3.held hbo (by rw [facs_length] at hj; simp only; omega) (h.part.facs j hj), h.part.align, rbx, r15⟩, h.same.trans k3 fun _ h ↦ h, rbp⟩

/-- The blocks of the patterns, within the search. -/
theorem AtSearch.pats_held (h : Search' m1 m) : ∀ c ∈ patternsBlocks m.dmem (ofr m0 5296) (pats a i).length, c ∈ own ∧ c ∉ [(b, 32 * a.μ)] := by
  have h2 := h.part.built.pats
  rw [midTerms_pats] at h2
  intro c hc
  exact h2 c hc

/-- The pattern after `j`. -/
theorem next_ptr (q : BitVec 64) (j : Nat) : BinOp.add.apply .W64 (BitVec.ofNat 64 120) (off q (120 * j)) = off q (120 * (j + 1)) := by
  rw [addW, off, off, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_comm, BitVec.add_assoc]

theorem elem_inj {q : BitVec 64} {j n : Nat} (h : 120 * n < 2 ^ 64) (hj : j ≤ n) (he : off q (120 * j) = off q (120 * n)) : j = n := by
  have := congrArg (fun x : BitVec 64 ↦ (x - q).toNat) he
  simp only [off, BitVec.add_comm q, BitVec.add_sub_cancel] at this
  rw [natW (by omega), natW (by omega)] at this
  omega

/-- The end of the search, at directive `2777` or `2785`. -/
@[expose] def Found (k : Nat) (a : OpenArgs) (i : Nat) (q : BitVec 64) (z : MachineState) : Prop :=
  (z.pc = Host.addrOf (k + 2785) ∧ ∀ j (h : j < (pats a i).length), (pats a i)[j].factors ≠ lowF a i) ∨
    (z.pc = Host.addrOf (k + 2777) ∧ ∃ j, FirstAt (pats a i) (lowF a i) j ∧ reg z.data .r14 = off q (120 * j))

/-- **A pattern is another**, from directive 2740: the next one at 2744, or the end. -/
theorem search_other (hE : OpenEnv rt S σ T pool wp tb cell sc a m0 k) (hn : a.rest.length + 1 ≤ maxStackedClaims) (hi : i < a.rest.length) 
    {j : Nat} (hj : j < (pats a i).length) (h : Search' m1 st.data) (r14 : reg st.data .r14 = off q (120 * j)) (rax : reg st.data .rax = off q (120 * (pats a i).length)) (hpc : st.pc = Host.addrOf (k + 2740)) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun z ↦ Reaches s0 z ∧ Search' m1 z.data ∧ ((z.pc = Host.addrOf (k + 2785) ∧ j + 1 = (pats a i).length) ∨
      (z.pc = Host.addrOf (k + 2744) ∧ j + 1 < (pats a i).length ∧ reg z.data .r14 = off q (120 * (j + 1)) ∧ reg z.data .rax = off q (120 * (pats a i).length)))) st := by
  have hm : maxStackedClaims = 512 := rfl
  have hc := (after_sizes (a := a) (Blocks.stack_facts hE.pre).1 (Nat.le_of_lt hi)).count
  have hc : (pats a i).length ≤ i := hc
  let g := ghosts m0 openFrame [off q (120 * j), off q (120 * (pats a i).length), b, BitVec.ofNat 64 10, a.stackVec]
  have hrs : tN.regions g = frameReg m0 openFrame 16 :: [] := rfl
  have ec : CmpOp.eq.apply .W64 (BinOp.add.apply .W64 (BitVec.ofNat 64 120) (off q (120 * j))) (off q (120 * (pats a i).length)) = decide (j + 1 = (pats a i).length) := by
    rw [next_ptr, eqW]
    exact decide_eq_decide.mpr ⟨elem_inj (by omega) (by omega), fun h ↦ by rw [h]⟩
  refine built_go hE h.part.built [] (fun _ hb ↦ (nomatch hb)) wN hrs trivial .nil hpc rfl ⟨r14, rax, h.part.rbx, h.rbp, h.part.r15, trivial⟩ trivial trivial trivial trivial trivial ⟨trivial, trivial, trivial⟩ hr
    ⟨fun z hl hz hK ↦ .done _ ⟨hz, ?_, .inl ⟨hl.2.2, of_decide_eq_true (ec.symm.trans hl.2.1.1)⟩⟩, fun z hl hz hK ↦ .done _ ⟨hz, ?_, .inr ⟨hl.2.2, ?_, ?_, ?_⟩⟩, trivial⟩
  · exact h.next hK (by decide +kernel) (by decide +kernel) (go_reg hl .rbx (.var 20) (by decide +kernel) rfl) (go_reg hl .r15 (.var 22) (by decide +kernel) rfl) (go_reg hl .rbp (.var 21) (by decide +kernel) rfl)
  · exact h.next hK (by decide +kernel) (by decide +kernel) (go_reg hl .rbx (.var 20) (by decide +kernel) rfl) (go_reg hl .r15 (.var 22) (by decide +kernel) rfl) (go_reg hl .rbp (.var 21) (by decide +kernel) rfl)
  · have := of_decide_eq_false (ec.symm.trans hl.2.1.1)
    omega
  · exact go_reg hl .r14 (.bin .add .W64 (.lit 120) (.var 18)) (by decide +kernel) (next_ptr q j)
  · exact go_reg hl .rax (.var 19) (by decide +kernel) rfl

/-- **One factor of pattern `j`** compared, from directive 2760: to 2756 where the two are the same, else to 2740. `fp`: the pattern's factors. -/
theorem search_factor (hE : OpenEnv rt S σ T pool wp tb cell sc a m0 k) (h1 : Search' m1 m1) (hv : VecOfAt m1.dmem (ofr m0 5296) q 120 8 (PatternAt m1.dmem) (pats a i))
    {j t : Nat} {fp : BitVec 64} (hj : j < (pats a i).length) (hf : VecOfAt m1.dmem (off q (120 * j)) fp 32 8 (FactorAt m1.dmem) (pats a i)[j].factors) (ht : t < 10) (hl10 : (pats a i)[j].factors.length = 10)
    (h : Search' m1 st.data) (rcx : reg st.data .rcx = fp) (rsi : reg st.data .rsi = BitVec.ofNat 64 (32 * t)) (rdx : reg st.data .rdx = BitVec.ofNat 64 (10 - t)) (r14 : reg st.data .r14 = off q (120 * j))
    (rax : reg st.data .rax = off q (120 * (pats a i).length)) (hpc : st.pc = Host.addrOf (k + 2760)) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun z ↦ Reaches s0 z ∧ Search' m1 z.data ∧ reg z.data .r14 = off q (120 * j) ∧ reg z.data .rax = off q (120 * (pats a i).length) ∧
      ((z.pc = Host.addrOf (k + 2740) ∧ (pats a i)[j].factors[t]? ≠ (lowF a i)[t]?) ∨
        (z.pc = Host.addrOf (k + 2756) ∧ (pats a i)[j].factors[t]? = (lowF a i)[t]? ∧ reg z.data .rcx = fp ∧ reg z.data .rsi = BitVec.ofNat 64 (32 * t) ∧ reg z.data .rdx = BitVec.ofNat 64 (10 - t)))) st := by
  have hF : openFrame = 18056 := rfl
  have hS := hE.stack
  have b1 := (Blocks.stack_facts hE.pre).1
  have B1 := h1.part.built
  have hpp := h1.pats_held
  have hpo : ∀ b' ∈ vecBlock m1.dmem (off q (120 * j)) 32, b' ∈ own ∧ b' ∉ [(b, 32 * a.μ)] := by
    intro b' hb'
    have k1 := factors_block hb'
    have k2 := pat_block (n := (pats a i).length) hv hj k1
    have k3 := hpp b'
    exact k3 k2
  have ht' : t < (pats a i)[j].factors.length := by omega
  obtain ⟨b', hb', e1, hb2, -⟩ := elem_seen hE B1.mid.kept hf (fun b hb ↦ (hpo b hb).1) ht' (by decide)
  have hb3 : (b, 32 * a.μ) ∈ own := B1.mid.held _ (List.mem_append_left _ List.mem_cons_self)
  have hne : b' ≠ (b, 32 * a.μ) := fun e ↦ (hpo b' hb').2 (e ▸ List.mem_cons_self)
  have hfl : t < (facs a i).length := by rw [facs_length]; omega
  have x1 := hf.2.2.2.2.2.2 t ht'
  have x2 := h1.part.facs t hfl
  have hlow : (lowF a i)[t]? = some (facs a i)[t] := by rw [lowF, List.getElem?_take_of_lt ht, List.getElem?_eq_getElem hfl]
  rw [List.getElem?_eq_getElem ht', hlow]
  simp only [ne_eq, Option.some.injEq]
  have hsB := kept_clr hE.home (by omega) h.part.built.mid.kept
  have s1 : Seen S m0 16 st.data.dmem (off fp (32 * t), 32) := e1 ▸ clr_own hE hsB (hpo b' hb').1 hb2 (by decide)
  have s2 : Seen S m0 16 st.data.dmem (off b (32 * t), 32) := clr_own hE hsB hb3 (by simp only; omega) (by decide)
  have y1 : FactorAt st.data.dmem (off fp (32 * t)) (pats a i)[j].factors[t] := by
    rw [← e1] at x1 ⊢
    exact factorAt_keep (same_bytes h.same (hpo b' hb').1 hb2) x1
  have y2 := facs_same (b := (b, 32 * a.μ)) h.same.held hb3 (by simp only; omega) x2
  have hap : Apart (off fp (32 * t)) 32 (off b (32 * t)) 32 := e1 ▸ own_apart (a := a) h.part.built.mid.kept (hpo b' hb').1 hb3 hne hb2 (by simp only; omega) (by decide) (by decide)
  obtain ⟨p, hp⟩ : ∃ p, off fp (32 * t) = p := ⟨_, rfl⟩
  obtain ⟨p', hp'⟩ : ∃ p, off b (32 * t) = p := ⟨_, rfl⟩
  rw [hp] at s1 y1 hap
  rw [hp'] at s2 y2 hap
  obtain ⟨⟨c1, c2⟩, c3, c4⟩ := fac_cmp y1 y2
  have mp : ∀ {p : BitVec 64} {o n : Nat}, Seen S m0 16 st.data.dmem (p, 32) → o + n ≤ 32 → Mapped st.data.dmem (off p o) n := fun {p o n} hs ho t ht ↦ by
    rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hs.map _ (by simp only; omega)
  let W := fun (p : BitVec 64) (o n : Nat) ↦ BitVec.ofNat 64 (wordOf st.data.dmem (off p o) n)
  let g := ghosts m0 openFrame [p, p', fp, BitVec.ofNat 64 (32 * t), BitVec.ofNat 64 (10 - t), off q (120 * (pats a i).length), b, BitVec.ofNat 64 10, off q (120 * j), a.stackVec,
    W p 0 1, W p 1 1, W p 8 8, W p 16 8, W p 24 8, W p' 0 1, W p' 1 1, W p' 8 8, W p' 16 8, W p' 24 8]
  have hrs : tE.regions g = frameReg m0 openFrame 16 :: [(p, 32), (p', 32)] := rfl
  have w : ∀ {p : BitVec 64} {o n : Nat}, Seen S m0 16 st.data.dmem (p, 32) → o + n ≤ 32 → n ≤ 8 → WordAt st.data.dmem (p + BitVec.ofNat 64 o) n (W p o n).toNat := fun hs ho hn ↦ word_self (mp hs ho) hn
  have W0 : ∀ q : BitVec 64, W q 0 1 = BitVec.ofNat 64 (wordOf st.data.dmem q 1) := fun q ↦ by simp only [W, off_zero]
  have eA : ∀ c, (!CmpOp.eq.apply .W8 (UnOp.apply (.zext .W8) .W32 (UnOp.apply (.bytes 0 1) .W64 (W p 0 1))) (UnOp.apply (.bytes 0 1) .W64 (W p' 0 1))) = c → (!decide (wordOf st.data.dmem p 1 = wordOf st.data.dmem p' 1)) = c := fun c h ↦ by
    rw [W0, W0] at h
    rwa [test8 ⟨_, c1⟩ ⟨_, c2⟩] at h
  have eZ : ∀ c, CmpOp.eq.apply .W8 (BinOp.and.apply .W8 (UnOp.apply (.zext .W8) .W32 (UnOp.apply (.bytes 0 1) .W64 (W p 0 1))) (UnOp.apply (.zext .W8) .W32 (UnOp.apply (.bytes 0 1) .W64 (W p 0 1)))) (BitVec.ofNat 64 0) = c →
      decide (wordOf st.data.dmem p 1 = 0) = c := fun c h ↦ by
    rw [W0] at h
    rwa [testz ⟨_, c1⟩] at h
  have eL : ∀ o, CmpOp.eq.apply .W64 (W p o 8) (W p' o 8) = decide (wordOf st.data.dmem (off p o) 8 = wordOf st.data.dmem (off p' o) 8) := fun o ↦ eqN (wordOf_lt_pow _ _ 8) (wordOf_lt_pow _ _ 8)
  have nt : ∀ {P : Prop} [Decidable P], (!decide P) = true → ¬ P := fun h ↦ by simpa using h
  have nf : ∀ {P : Prop} [Decidable P], (!decide P) = false → P := fun h ↦ by simpa using h
  refine built_go hE h.part.built [] (fun _ hb ↦ (nomatch hb)) wE hrs ⟨s1, s2, trivial⟩ (List.pairwise_pair.mpr hap) hpc rfl ⟨rcx, rsi, rdx, rax, h.part.rbx, h.rbp, r14, h.part.r15, trivial⟩
    ⟨w s1 (by decide) (by decide), w s1 (by decide) (by decide), w s1 (by decide) (by decide), w s1 (by decide) (by decide), w s1 (by decide) (by decide), w s2 (by decide) (by decide), w s2 (by decide) (by decide), w s2 (by decide) (by decide),
      w s2 (by decide) (by decide), w s2 (by decide) (by decide), trivial⟩ trivial ⟨?_, ?_, trivial⟩ trivial trivial ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩ hr
    ⟨fun z hl hz hK ↦ .done _ ⟨hz, ?_, ?_, ?_, .inl ⟨hl.2.2, ?_⟩⟩, fun z hl hz hK ↦ .done _ ⟨hz, ?_, ?_, ?_, .inl ⟨hl.2.2, ?_⟩⟩, fun z hl hz hK ↦ .done _ ⟨hz, ?_, ?_, ?_, .inr ⟨hl.2.2, ?_, ?_, ?_, ?_⟩⟩,
      fun z hl hz hK ↦ .done _ ⟨hz, ?_, ?_, ?_, .inl ⟨hl.2.2, ?_⟩⟩, fun z hl hz hK ↦ .done _ ⟨hz, ?_, ?_, ?_, .inl ⟨hl.2.2, ?_⟩⟩, fun z hl hz hK ↦ .done _ ⟨hz, ?_, ?_, ?_, .inr ⟨hl.2.2, ?_, ?_, ?_, ?_⟩⟩,
      fun z hl hz hK ↦ .done _ ⟨hz, ?_, ?_, ?_, .inl ⟨hl.2.2, ?_⟩⟩, trivial⟩
  any_goals exact h.next hK (by decide +kernel) (by decide +kernel) (go_reg hl .rbx (.var 24) (by decide +kernel) rfl) (go_reg hl .r15 (.var 27) (by decide +kernel) rfl) (go_reg hl .rbp (.var 25) (by decide +kernel) rfl)
  any_goals exact go_reg hl .r14 (.var 26) (by decide +kernel) rfl
  any_goals exact go_reg hl .rax (.var 23) (by decide +kernel) rfl
  any_goals exact go_reg hl .rcx (.var 20) (by decide +kernel) rfl
  any_goals exact go_reg hl .rsi (.var 21) (by decide +kernel) rfl
  any_goals exact go_reg hl .rdx (.var 22) (by decide +kernel) rfl
  · exact (addW _ _).trans (hp.trans (int0 _).symm)
  · exact (addW _ _).trans (hp'.trans (int0 _).symm)
  · exact fun e ↦ nt (eA _ hl.2.1.1) (c4.mp e).1
  · have z := of_decide_eq_true (eZ _ hl.2.1.2.1)
    have t := nf (eA _ hl.2.1.2.2.1)
    obtain ⟨d1, d2⟩ := c3 z (t ▸ z)
    have hb : (!CmpOp.eq.apply .W8 (UnOp.apply (.zext .W8) .W32 (UnOp.apply (.bytes 0 1) .W64 (W p 1 1))) (UnOp.apply (.bytes 0 1) .W64 (W p' 1 1))) = true := hl.2.1.1
    rw [show W p 1 1 = BitVec.ofNat 64 (⟨_, d1⟩ : Fin 2).val from rfl, show W p' 1 1 = BitVec.ofNat 64 (⟨_, d2⟩ : Fin 2).val from rfl, test8] at hb
    exact fun e ↦ nt hb ((c4.mp e).2.1 z)
  · have z := of_decide_eq_true (eZ _ hl.2.1.2.1)
    have t := nf (eA _ hl.2.1.2.2.1)
    obtain ⟨d1, d2⟩ := c3 z (t ▸ z)
    have hb : (!CmpOp.eq.apply .W8 (UnOp.apply (.zext .W8) .W32 (UnOp.apply (.bytes 0 1) .W64 (W p 1 1))) (UnOp.apply (.bytes 0 1) .W64 (W p' 1 1))) = false := hl.2.1.1
    rw [show W p 1 1 = BitVec.ofNat 64 (⟨_, d1⟩ : Fin 2).val from rfl, show W p' 1 1 = BitVec.ofNat 64 (⟨_, d2⟩ : Fin 2).val from rfl, test8] at hb
    exact c4.mpr ⟨t, fun _ ↦ nf hb, fun h ↦ absurd z h⟩
  · have z := of_decide_eq_false (eZ _ hl.2.1.2.1)
    have l0 : (!CmpOp.eq.apply .W64 (W p 8 8) (W p' 8 8)) = true := hl.2.1.1
    rw [eL] at l0
    exact fun e ↦ nt l0 ((c4.mp e).2.2 z).1
  · have z := of_decide_eq_false (eZ _ hl.2.1.2.2.1)
    have l1 : (!CmpOp.eq.apply .W64 (W p 16 8) (W p' 16 8)) = true := hl.2.1.1
    rw [eL] at l1
    exact fun e ↦ nt l1 ((c4.mp e).2.2 z).2.1
  · have t := nf (eA _ hl.2.1.2.2.2.2.1)
    have z := of_decide_eq_false (eZ _ hl.2.1.2.2.2.1)
    have l0 : (!CmpOp.eq.apply .W64 (W p 8 8) (W p' 8 8)) = false := hl.2.1.2.2.1
    have l1 : (!CmpOp.eq.apply .W64 (W p 16 8) (W p' 16 8)) = false := hl.2.1.2.1
    have l2 : CmpOp.eq.apply .W64 (W p 24 8) (W p' 24 8) = true := hl.2.1.1
    rw [eL] at l0 l1 l2
    exact c4.mpr ⟨t, fun h ↦ absurd h z, fun _ ↦ ⟨nf l0, nf l1, of_decide_eq_true l2⟩⟩
  · have z := of_decide_eq_false (eZ _ hl.2.1.2.2.2.1)
    have l2 : CmpOp.eq.apply .W64 (W p 24 8) (W p' 24 8) = false := hl.2.1.1
    rw [eL] at l2
    exact fun e ↦ of_decide_eq_false l2 ((c4.mp e).2.2 z).2.2

/-- **All factors of pattern `j`**, from directive 2760 with the first `t` the same: to 2777, or to 2740. -/
theorem search_factors (hE : OpenEnv rt S σ T pool wp tb cell sc a m0 k) (h1 : Search' m1 m1) (hv : VecOfAt m1.dmem (ofr m0 5296) q 120 8 (PatternAt m1.dmem) (pats a i))
    {j : Nat} {fp : BitVec 64} (hj : j < (pats a i).length) (hf : VecOfAt m1.dmem (off q (120 * j)) fp 32 8 (FactorAt m1.dmem) (pats a i)[j].factors) (hl10 : (pats a i)[j].factors.length = 10) :
    ∀ n t (st : MachineState), 10 - t = n → t < 10 → (∀ l < t, (pats a i)[j].factors[l]? = (lowF a i)[l]?) → Search' m1 st.data → reg st.data .rcx = fp → reg st.data .rsi = BitVec.ofNat 64 (32 * t) → reg st.data .rdx = BitVec.ofNat 64 (10 - t) →
      reg st.data .r14 = off q (120 * j) → reg st.data .rax = off q (120 * (pats a i).length) → st.pc = Host.addrOf (k + 2760) → Reaches s0 st →
      Eventually (step1 Host.exe) (fun z ↦ Reaches s0 z ∧ Search' m1 z.data ∧ reg z.data .r14 = off q (120 * j) ∧ ((z.pc = Host.addrOf (k + 2777) ∧ (pats a i)[j].factors = lowF a i) ∨
        (z.pc = Host.addrOf (k + 2740) ∧ (pats a i)[j].factors ≠ lowF a i ∧ reg z.data .rax = off q (120 * (pats a i).length)))) st := by
  intro n
  induction n with
  | zero => exact fun t st h1 h2 ↦ absurd h1 (by omega)
  | succ n ih =>
    intro t st h2 ht hall h rcx rsi rdx r14 rax hpc hr
    refine (search_factor hE h1 hv hj hf ht hl10 h rcx rsi rdx r14 rax hpc hr).bind fun y ⟨y1, y2, y3, y4, hy⟩ ↦ ?_
    rcases hy with ⟨y5, y6⟩ | ⟨y5, y6, y7, y8, y9⟩
    · exact .done _ ⟨y1, y2, y3, .inr ⟨y5, fun e ↦ y6 (by rw [e]), y4⟩⟩
    have hall' : ∀ l < t + 1, (pats a i)[j].factors[l]? = (lowF a i)[l]? := fun l hl ↦ by
      by_cases h : l < t
      · exact hall l h
      · rw [show l = t by omega]; exact y6
    let g := ghosts m0 openFrame [fp, BitVec.ofNat 64 (32 * t), BitVec.ofNat 64 (10 - t), off q (120 * (pats a i).length), b, BitVec.ofNat 64 10, off q (120 * j), a.stackVec]
    have hrs : tG.regions g = frameReg m0 openFrame 16 :: [] := rfl
    have e1 : BinOp.sub.apply .W64 (BitVec.ofNat 64 (10 - t)) (BitVec.ofNat 64 1) = BitVec.ofNat 64 (10 - (t + 1)) := by rw [Blocks.sub_num (by omega) (by omega)]; congr 1
    have ec : CmpOp.eq.apply .W64 (BinOp.sub.apply .W64 (BitVec.ofNat 64 (10 - t)) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0) = decide (10 - (t + 1) = 0) := by rw [e1, eqN (by omega) (by decide)]
    refine built_go hE y2.part.built [] (fun _ hb ↦ (nomatch hb)) wG hrs trivial .nil y5 rfl ⟨y7, y8, y9, y4, y2.part.rbx, y2.rbp, y3, y2.part.r15, trivial⟩ trivial trivial trivial trivial trivial ⟨trivial, trivial, trivial⟩ y1
      ⟨fun z hl hz hK ↦ .done _ ⟨hz, ?_, go_reg hl .r14 (.var 24) (by decide +kernel) rfl, .inl ⟨hl.2.2, ?_⟩⟩, fun z hl hz hK ↦ ?_, trivial⟩
    · exact y2.next hK (by decide +kernel) (by decide +kernel) (go_reg hl .rbx (.var 22) (by decide +kernel) rfl) (go_reg hl .r15 (.var 25) (by decide +kernel) rfl) (go_reg hl .rbp (.var 23) (by decide +kernel) rfl)
    · have h0 := of_decide_eq_true (ec.symm.trans hl.2.1.1)
      refine List.ext_getElem? fun l ↦ ?_
      by_cases h : l < t + 1
      · exact hall' l h
      · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by rw [lowF_length (Blocks.stack_facts hE.pre).1]; omega)]
    · have h0 := of_decide_eq_false (ec.symm.trans hl.2.1.1)
      refine ih (t + 1) z (by omega) (by omega) hall' ?_ (go_reg hl .rcx (.var 18) (by decide +kernel) rfl) (go_reg hl .rsi (.bin .add .W64 (.lit 32) (.var 19)) (by decide +kernel) ?_) (go_reg hl .rdx (.bin .sub .W64 (.var 20) (.lit 1)) (by decide +kernel) e1)
        (go_reg hl .r14 (.var 24) (by decide +kernel) rfl) (go_reg hl .rax (.var 21) (by decide +kernel) rfl) hl.2.2 hz
      · exact y2.next hK (by decide +kernel) (by decide +kernel) (go_reg hl .rbx (.var 22) (by decide +kernel) rfl) (go_reg hl .r15 (.var 25) (by decide +kernel) rfl) (go_reg hl .rbp (.var 23) (by decide +kernel) rfl)
      · show BinOp.add.apply .W64 (BitVec.ofNat 64 32) (BitVec.ofNat 64 (32 * t)) = _
        rw [addW, ← BitVec.ofNat_add, Nat.mul_succ, Nat.add_comm]

/-- **The patterns from `j` on**, from directive 2744. -/
theorem search_from (hE : OpenEnv rt S σ T pool wp tb cell sc a m0 k) (hn : a.rest.length + 1 ≤ maxStackedClaims) (hi : i < a.rest.length) (h1 : Search' m1 m1) (hv : VecOfAt m1.dmem (ofr m0 5296) q 120 8 (PatternAt m1.dmem) (pats a i))
    : ∀ n j (st : MachineState), (pats a i).length - j = n → j < (pats a i).length → (∀ j' (_ : j' < j) (h : j' < (pats a i).length), (pats a i)[j'].factors ≠ lowF a i) → Search' m1 st.data → reg st.data .r14 = off q (120 * j) →
    reg st.data .rax = off q (120 * (pats a i).length) → st.pc = Host.addrOf (k + 2744) → Reaches s0 st → Eventually (step1 Host.exe) (fun z ↦ Reaches s0 z ∧ Search' m1 z.data ∧ Found k a i q z) st := by
  intro n
  induction n with
  | zero => exact fun j st h1 h2 ↦ absurd h1 (by omega)
  | succ n ih =>
    intro j st h2 hj hall h r14 rax hpc hr
    have hF : openFrame = 18056 := rfl
    have hS := hE.stack
    have B1 := h1.part.built
    have hpp := h1.pats_held
    have hl10 := ((after_sizes (a := a) (Blocks.stack_facts hE.pre).1 (Nat.le_of_lt hi)).each _ (List.getElem_mem hj)).1
    have hl10 : (pats a i)[j].factors.length = 10 := hl10
    have hx := hv.2.2.2.2.2.2 j hj
    obtain ⟨⟨fp, hf⟩, -⟩ := hx
    have hpo : ∀ b' ∈ vecBlock m1.dmem (ofr m0 5296) 120, b' ∈ own := by
      intro b' hb'
      have k1 := vec_block (n := (pats a i).length) hb'
      have k3 := hpp b'
      have k4 := k3 k1
      exact k4.1
    obtain ⟨b', hb', e1, hb2, -⟩ := elem_seen hE B1.mid.kept hv hpo hj (by decide)
    have s1 : Seen S m0 16 st.data.dmem (off q (120 * j), 120) := e1 ▸ clr_own hE (kept_clr hE.home (by omega) h.part.built.mid.kept) (hpo b' hb') hb2 (by decide)
    have hby : Eqs m1.dmem st.data.dmem (off q (120 * j)) 120 := e1 ▸ same_bytes h.same (hpo b' hb') hb2
    have w16 := wordAt_of_usizeAt ((hby.sub (o := 16) (k := 8) (by decide)).usize hf.2.2.1)
    have w8 := wordAt_of_usizeAt ((hby.sub (o := 8) (k := 8) (by decide)).usize hf.2.1)
    rw [hl10] at w16
    let g := ghosts m0 openFrame [off q (120 * j), off q (120 * (pats a i).length), b, BitVec.ofNat 64 10, a.stackVec, BitVec.ofNat 64 10, fp]
    have hrs : tQ.regions g = frameReg m0 openFrame 16 :: [(off q (120 * j), 120)] := rfl
    refine built_go hE h.part.built [] (fun _ hb ↦ (nomatch hb)) wQ hrs ⟨s1, trivial⟩ (List.pairwise_singleton _ _) hpc rfl ⟨r14.trans (int0 _).symm, rax, h.part.rbx, h.rbp, h.part.r15, trivial⟩ ⟨w16, w8, trivial⟩ trivial trivial trivial trivial
      ⟨trivial, trivial, trivial⟩ hr ⟨fun z hl _ _ ↦ ?_, fun z hl hz hK ↦ ?_, trivial⟩
    · have hc : (!CmpOp.eq.apply .W64 (BitVec.ofNat 64 10) (BitVec.ofNat 64 10)) = true := hl.2.1.1
      exact absurd hc (by decide)
    have y2 := h.next hK (by decide +kernel) (by decide +kernel) (go_reg hl .rbx (.var 20) (by decide +kernel) rfl) (go_reg hl .r15 (.var 22) (by decide +kernel) rfl) (go_reg hl .rbp (.var 21) (by decide +kernel) rfl)
    refine (search_factors hE h1 hv hj hf hl10 10 0 z rfl (by decide) (fun _ h ↦ absurd h (Nat.not_lt_zero _)) y2 (go_reg hl .rcx (.var 24) (by decide +kernel) rfl) (go_reg hl .rsi (.lit 0) (by decide +kernel) rfl)
      (go_reg hl .rdx (.var 21) (by decide +kernel) rfl) (go_reg hl .r14 (.ptr 1 0) (by decide +kernel) (int0 _)) (go_reg hl .rax (.var 19) (by decide +kernel) rfl) hl.2.2 hz).bind fun u ⟨u1, u2, u3, hu⟩ ↦ ?_
    rcases hu with ⟨u4, u5⟩ | ⟨u4, u5, u6⟩
    · exact .done _ ⟨u1, u2, .inr ⟨u4, j, ⟨hj, u5, fun j' hj' ↦ hall j' hj' (by omega)⟩, u3⟩⟩
    have hall' : ∀ j' (_ : j' < j + 1) (h : j' < (pats a i).length), (pats a i)[j'].factors ≠ lowF a i := fun j' h3 h4 ↦ by
      by_cases h5 : j' < j
      · exact hall j' h5 h4
      · obtain rfl : j' = j := by omega
        exact u5
    refine (search_other hE hn hi hj u2 u3 u6 u4 u1).bind fun v ⟨v1, v2, hv'⟩ ↦ ?_
    rcases hv' with ⟨v3, v4⟩ | ⟨v3, v4, v5, v6⟩
    · exact .done _ ⟨v1, v2, .inl ⟨v3, fun j' h ↦ hall' j' (by omega) h⟩⟩
    · exact ih (j + 1) v (by omega) v4 hall' v2 v5 v6 v3 v1


/-- **The search**, from directive 2731. -/
theorem search (E : OpenEnv rt S σ T pool wp tb cell sc a m0 k) (hn : a.rest.length + 1 ≤ maxStackedClaims) (hi : i < a.rest.length)
    (h : AtPart rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ' own i b (midTerms a i) F st.data) (rbp : reg st.data .rbp = BitVec.ofNat 64 10) (hpc : st.pc = Host.addrOf (k + 2731)) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun z ↦ Reaches s0 z ∧ AtPart rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ' own i b (midTerms a i) F z.data ∧ reg z.data .rbp = BitVec.ofNat 64 10 ∧
      ∃ q, VecOfAt z.data.dmem (ofr m0 5296) q 120 8 (PatternAt z.data.dmem) (pats a i) ∧ Found k a i q z) st := by
  have hm : maxStackedClaims = 512 := rfl
  have hc := (after_sizes (a := a) (Blocks.stack_facts E.pre).1 (Nat.le_of_lt hi)).count
  have hc : (pats a i).length ≤ i := hc
  have B := h.built
  obtain ⟨q, hv⟩ := B.terms.2.2.1
  rw [ofr_off] at hv
  have hv : VecOfAt st.data.dmem (ofr m0 5296) q 120 8 (PatternAt st.data.dmem) (pats a i) := hv
  have h1 : Search' st.data st.data := ⟨h, .refl, rbp⟩
  have fin : ∀ z : MachineState, Search' st.data z.data → VecOfAt z.data.dmem (ofr m0 5296) q 120 8 (PatternAt z.data.dmem) (pats a i) := fun z hz ↦
    (patterns_keep hv (Eqs.ofFrame hz.same.frame (by decide) (by decide)) (hz.same.held.sub fun b hb ↦ (B.pats b hb).1)).1
  have w1 := wordAt_of_usizeAt hv.2.1
  have w2 := wordAt_of_usizeAt hv.2.2.1
  rw [ofr_off] at w1 w2
  let g := ghosts m0 openFrame [b, BitVec.ofNat 64 10, a.stackVec, BitVec.ofNat 64 (pats a i).length, q]
  have hrs : tP.regions g = frameReg m0 openFrame 16 :: [] := rfl
  have ec : CmpOp.eq.apply .W64 (BinOp.and.apply .W64 (BitVec.ofNat 64 (pats a i).length) (BitVec.ofNat 64 (pats a i).length)) (BitVec.ofNat 64 0) = decide ((pats a i).length = 0) := by rw [andW, eqN (by omega) (by decide)]
  refine built_go E B [] (fun _ hb ↦ (nomatch hb)) wP hrs trivial .nil hpc rfl ⟨h.rbx, rbp, h.r15, trivial⟩ ⟨word_in (n := 16) (o := 5312) w2 (natW (by omega)), word_in (n := 16) (o := 5304) w1 rfl, trivial⟩ trivial trivial trivial trivial
    ⟨trivial, trivial, trivial⟩ hr ⟨fun z hl hz hK ↦ ?_, fun z hl hz hK ↦ ?_, trivial⟩
  · have h0 := of_decide_eq_true (ec.symm.trans hl.2.1.1)
    have y2 := h1.next hK (by decide +kernel) (by decide +kernel) (go_reg hl .rbx (.var 18) (by decide +kernel) rfl) (go_reg hl .r15 (.var 20) (by decide +kernel) rfl) (go_reg hl .rbp (.var 19) (by decide +kernel) rfl)
    exact .done _ ⟨hz, y2.part, y2.rbp, q, fin z y2, .inl ⟨hl.2.2, fun j hj ↦ absurd hj (by omega)⟩⟩
  · have h0 := of_decide_eq_false (ec.symm.trans hl.2.1.1)
    have y2 := h1.next hK (by decide +kernel) (by decide +kernel) (go_reg hl .rbx (.var 18) (by decide +kernel) rfl) (go_reg hl .r15 (.var 20) (by decide +kernel) rfl) (go_reg hl .rbp (.var 19) (by decide +kernel) rfl)
    refine (search_from E hn hi h1 hv _ 0 z rfl (by omega) (fun _ h ↦ absurd h (Nat.not_lt_zero _)) y2 (go_reg hl .r14 (.var 22) (by decide +kernel) (by rw [Nat.mul_zero, off_zero]; rfl))
      (go_reg hl .rax (.bin .add .W64 (.var 22) (.bin .mul .W64 (.var 21) (.lit 120))) (by decide +kernel) ?_) hl.2.2 hz).mono fun u ⟨u1, u2, u3⟩ ↦ ⟨u1, u2.part, u2.rbp, q, fin u u2, u3⟩
    show BinOp.add.apply .W64 q (BinOp.mul.apply .W64 (BitVec.ofNat 64 (pats a i).length) (BitVec.ofNat 64 120)) = _
    rw [addW, mulW, ← BitVec.ofNat_mul, Nat.mul_comm]

end

#guard_axioms search

end ProverAsm.Whir.Open.Claims
