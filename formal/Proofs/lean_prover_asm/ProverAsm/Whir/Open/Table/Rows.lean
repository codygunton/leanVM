module

public import ProverAsm.Whir.Open.Table.Elem
import all ProverAsm.Whir.Open.Table.RowWalks
import ProverAsm.Whir.Open.Claims.NewPattern
import ProverAsm.Whir.Open.Claims.Scale
import ProverAsm.Whir.Open.Blocks.Spec
import ProverAsm.Whir.Open.Target.Transpose
import ProverAsm.Model.Whir.StackOpen.Weight
import ProverAsm.Bus.X64.TableInputs.Powers
import ProverAsm.Heavy

/-!
# The rows of the basis's table (x86-64)

`rows_done`: from directive 3658 (`AtRow`) to 3542 (`AtTable`): the table is the model's. `ring_row` is the ring's part of a row: where its factor is 0 the code leaves the elements, which are 0. `row_end` is the step to the next row.
-/

namespace ProverAsm.Whir.Open.Table

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64
open ProverAsm.Contract.Whir ProverAsm.Contract.Prove.Cut ProverAsm.Whir.Rec.Kit ProverAsm.Model.Whir.StackOpen ProverAsm.Whir.Open.RingTerms
open ProverX64V3Clmul.Whir.StackOpenOpenBatchMixedWhirStacked (code)
open ProverAsm.Whir.Open.Claims (tab_now zero64 go_reg go_word go_word' eqN ultN range_ex off_inj)
open ProverAsm.Field.Lanes
open ProverAsm.Whir.X64.FoldRows (xor64 clmul64 clmulhi64 add64 shr64 cl ch xo zS nibS shr60)
open ProverAsm.Whir.X64.Ring (redS redS_eval shuf_nib tabVecOk)
open ProverAsm.Whir.Open.Target (Lanes vec_two align_ok bits_all ctz_off blsr_eval not_eq_test eq_test')
open ProverAsm.Bus.X64 (wordAt_of_usizeAt usizeAt_of_wordAt)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Verifier

set_option linter.unusedSectionVars false
set_option Elab.async false

attribute [local irreducible] openClaims openPowers equalBlocks openBasis openLanes

@[expose] public section

/-- **Directive 3688**: row `l` is done. -/
structure RowEnd [Host] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (a : OpenArgs) (m0 : MachineData) (lines : Nat → BitVec 64 × Nat)
    (e pt pw : BitVec 64 × Nat) (ct cw : Nat) (σ' : RtState) (own : List (BitVec 64 × Nat)) (tp q lp : BitVec 64) (l : Nat) (m : MachineData) : Prop where
  rows : Rows rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ' own tp (ringW a tp q lp l) (rowLen a * l + rowLen a) m
  r8 : reg m .r8 = BitVec.ofNat 64 l
  rbp : reg m .rbp = 0
  r15 : reg m .r15 = a.stackVec

end

public section

variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : OpenArgs} {m0 m m' : MachineData} {k : Nat}
  {lines : Nat → BitVec 64 × Nat} {own x : List (BitVec 64 × Nat)} {e pt pw : BitVec 64 × Nat} {ct cw : Nat} {s0 st : MachineState} {tp q lp : BitVec 64}
  {Te : Model.Whir.StackOpen.Terms} {F : List E} {ws ws' : List (Nat × Nat)} {l u u' w : Nat} {A : Cut2} {g : Nat → BitVec 64} {lf : Leaf}

local notation "Rows'" => Rows rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ' own tp
local notation "InRow'" => InRow rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ' own tp q lp
local notation "AtElem'" => AtElem rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ' own tp q lp
local notation "RowEnd'" => RowEnd rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ' own tp q lp

/-- Elements that are 0 in the model are there already. -/
theorem Rows.skip (R : Rows' ws u m) (h : ∀ i, u ≤ i → i < u' → (openBasis a).a.getD i 0 = 0) (hu : u ≤ u') : Rows' ws u' m :=
  ⟨R.built, fun i hi ↦ by
      have := R.cells i hi
      by_cases h1 : i < u
      · rw [ite_eq_left h1] at this
        rwa [ite_eq_left (Nat.lt_of_lt_of_le h1 hu)]
      · rw [ite_eq_right h1] at this
        by_cases h2 : i < u'
        · rwa [ite_eq_left h2, h i (by omega) h2]
        · rwa [ite_eq_right h2], R.align, R.r12, R.mm0⟩

theorem Rows.add (R : Rows' ws u m) {o v : Nat} (h : OfrWord m0 o v m) : Rows' ((o, v) :: ws) u m := { R with built := R.built.add h }

/-- **The ring**, as a region with its last word, and off the block of the lanes' factors. -/
theorem ring_slot (E : OpenEnv rt S σ T pool wp tb cell sc a m0 k) (B : Built rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ' own x (openBasis a).terms F ws m) (h : OfrWord m0 5328 q.toNat m) :
    Seen S m0 16 m.dmem (q, 120) ∧ WordAt m.dmem (q + BitVec.ofNat 64 112) 8 a.rest.length ∧
      ∀ b ∈ vecBlock m.dmem (ofr m0 11864) 24, ∀ r n, 0 < n → NoWrap r n → (∀ p, InRange r n p → InRange b.1 b.2 p) → Apart r n q 120 := by
  have b1 := (Blocks.stack_facts E.pre).1
  have hv := rings_at B h
  have hr1 : (openBasis a).terms.rings = [RingTerms.ringOf a] := by rw [← ringed_all b1]; rfl
  have hel := hv.2.2.2.2.2.2
  rw [hr1] at hv hel
  have hel := hel 0 (Nat.zero_lt_succ _)
  have hin : ∀ b ∈ vecBlock m.dmem (ofr m0 5320) 120, b ∈ termsBlocks m.dmem (ofr m0 5248) (openBasis a).terms.patterns.length (openBasis a).terms.rings.length := fun b hb ↦
    mem_termsBlocks.mpr (.inr (.inr (.inr (.inl (List.mem_append_left _ (by rw [ofr_off]; exact hb))))))
  obtain ⟨b', hb', h1, h2, hs⟩ := elem_seen E B.mid.kept hv (fun b hb ↦ (B.held (List.mem_append_left _ (hin b hb))).1) (i := 0) (Nat.zero_lt_succ _) (by decide)
  rw [Nat.mul_zero, off_zero] at hs hel
  refine ⟨hs, wordAt_of_usizeAt hel.2.2.2.2, fun b hb r n h0 hw hr ↦ Fragment.apart_of_disjoint h0 (by decide) hw hs.noWrap fun p h3 h4 ↦ ?_⟩
  have h5 : InRange b'.1 b'.2 p := by rw [h1]; exact Nat.lt_of_lt_of_le h4 (by omega)
  have he := own_eq B.mid.kept (B.held (List.mem_append_right _ hb)).1 (B.held (List.mem_append_left _ (hin b' hb'))).1 (hr p h3) h5
  have hnd := (List.nodup_append.mp B.busy_nodup).2.1
  exact (List.nodup_append.mp hnd).2.2 b' (hin b' hb') b hb he.symm

/-- The code's test of an element: two flags, joined as bytes. -/
theorem flags_test (r r' : BitVec 64) (x y : Bool) : (!CmpOp.eq.apply .W8 (BinOp.and.apply .W8 (BinOp.merge.apply .W8 r (if x then BitVec.ofNat 64 1 else BitVec.ofNat 64 0)) (BinOp.merge.apply .W8 r' (if y then BitVec.ofNat 64 1 else BitVec.ofNat 64 0))) (BitVec.ofNat 64 0)) = (x && y) := by
  have h : ∀ r z : BitVec 64, NativeRustcX64.Sym.low .W8 (BinOp.merge.apply .W8 r z) = NativeRustcX64.Sym.low .W8 z := fun r z ↦ by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hi : i < 8 := hi
    show (BitVec.setWidth 8 (r.replaceLow (BitVec.setWidth 8 z))).getLsbD i = (BitVec.setWidth 8 z).getLsbD i
    simp only [BitVec.replaceLow, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
    show (_ && (BitVec.append _ _).getLsbD i) = _
    rw [show (BitVec.append (r.drop 8) (BitVec.setWidth 8 z)) = r.drop 8 ++ BitVec.setWidth 8 z from rfl, BitVec.getLsbD_append]
    simp [hi, show i < 64 by omega]
  show (!(NativeRustcX64.Sym.low .W8 (NativeRustcX64.Sym.ext .W8 (NativeRustcX64.Sym.low .W8 _ &&& NativeRustcX64.Sym.low .W8 _)) == _)) = _
  rw [h, h]
  cases x <;> cases y <;> decide

/-- An element is 0 where its words are. -/
theorem zero_words (s : LeanVM.Parameters.E) : (decide (lw0 s = 0) && (decide (lw1 s = 0) && true) && decide (lw2 s = 0)) = decide (s = 0) := by
  have h : (lw0 s = 0 ∧ lw1 s = 0 ∧ lw2 s = 0) ↔ s = 0 := by
    constructor
    · rintro ⟨h0, h1, h2⟩
      have hk : ∀ x : K, x.lane.toBitVec = 0 → x = 0 := fun x h ↦ K.ext h
      exact E.ext_c (hk _ h0) (hk _ h1) (hk _ h2)
    · rintro rfl
      exact ⟨rfl, rfl, rfl⟩
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq, and_true]
  rw [and_assoc]
  exact h

/-- **The ring's elements of row `l`**, from directive 3680 to 3688. -/
theorem ring_row (E : OpenEnv rt S σ T pool wp tb cell sc a m0 k) (hn : a.rest.length + 1 ≤ maxStackedClaims) (h64 : l < 64) (h : InRow' l (rowLen a * l + a.rest.length) st.data) (hpc : st.pc = Host.addrOf (k + 3680)) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun z ↦ Reaches s0 z ∧ z.pc = Host.addrOf (k + 3688) ∧ RowEnd' l z.data) st := by
  have hm : maxStackedClaims = 512 := rfl
  have b1 := (Blocks.stack_facts E.pre).1
  have hsz := lanes_size b1
  have hrl : rowLen a = a.rest.length + 192 := rfl
  have he : rowLen a * l + a.rest.length + 192 = rowLen a * l + rowLen a := by rw [hrl, Nat.add_assoc]
  have R := h.rows
  have B := R.built
  have hi : 64 * a.rest.length + l < (openLanes a).size := by rw [hsz]; omega
  have V := fun {o v : Nat} (i : Nat) (h : (loopW a tp q lp)[i]? = some (o, v)) ↦ B.word (o := o) (v := v) (List.mem_of_getElem? h)
  obtain ⟨L1, L2, b, hb, hbx, hbr, hbv⟩ := lane_word E B (V (o := 11872) (v := lp.toNat) 0 rfl) hi
  obtain ⟨Q1, Q2, Q3⟩ := ring_slot E B (V (o := 5328) (v := q.toNat) 1 rfl)
  change ∀ j : Fin 3, ProverAsm.Runtime.WordAt _ _ 8 ((ringFactor a l).limb j).lane.toBitVec.toNat at L2
  obtain ⟨n0, x0, y0, u0, u0a, u0b⟩ := R.mm0
  let g := ghosts m0 openFrame [off lp (24 * (64 * a.rest.length + l)), q, BitVec.ofNat 64 ((64 - l) * rowLen a), BitVec.ofNat 64 (openLanes a).size, lp, BitVec.ofNat 64 l, off tp (24 * (rowLen a * l)), BitVec.ofNat 64 a.rest.length, q, BitVec.ofNat 64 (rowLen a), e.1,
    lw0 (ringFactor a l), lw1 (ringFactor a l), lw2 (ringFactor a l), BitVec.ofNat 64 a.rest.length]
  have hrs : pC.regions g = frameReg m0 openFrame 16 :: [(off lp (24 * (64 * a.rest.length + l)), 24), (q, 120)] := rfl
  have hbig : (64 - l) * rowLen a < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.sub_le 64 l)) (by omega)
  have t1 : (!CmpOp.ult.apply .W64 (BinOp.add.apply .W64 (BitVec.ofNat 64 l) (BinOp.shl.apply .W64 (BitVec.ofNat 64 a.rest.length) (BitVec.ofNat 64 6))) (BitVec.ofNat 64 (openLanes a).size)) = false := by
    rw [lane_index, ultN (by omega) (by omega), decide_eq_true hi]; rfl
  have t2 : ∀ r : BitVec 64, (!CmpOp.eq.apply .W8 (BinOp.and.apply .W8 (BinOp.merge.apply .W8 (BitVec.ofNat 64 6) (if CmpOp.eq.apply .W64 (BinOp.and.apply .W64 (lw0 (ringFactor a l)) (lw0 (ringFactor a l))) (BitVec.ofNat 64 0) &&
      (CmpOp.eq.apply .W64 (BinOp.and.apply .W64 (lw1 (ringFactor a l)) (lw1 (ringFactor a l))) (BitVec.ofNat 64 0) && true) then BitVec.ofNat 64 1 else BitVec.ofNat 64 0))
      (BinOp.merge.apply .W8 r (if CmpOp.eq.apply .W64 (BinOp.and.apply .W64 (lw2 (ringFactor a l)) (lw2 (ringFactor a l))) (BitVec.ofNat 64 0) then BitVec.ofNat 64 1 else BitVec.ofNat 64 0))) (BitVec.ofNat 64 0)) = decide (ringFactor a l = 0) := fun r ↦ by
    rw [flags_test, zero64, zero64, zero64, zero_words]
  have t3 : (!CmpOp.ult.apply .W64 (BitVec.ofNat 64 a.rest.length) (BitVec.ofNat 64 18446744073709551423) && !CmpOp.eq.apply .W64 (BitVec.ofNat 64 a.rest.length) (BitVec.ofNat 64 18446744073709551423)) = false := by
    rw [ultN (by omega) (by decide), decide_eq_true (by omega)]; rfl
  have t4 : (!CmpOp.ult.apply .W64 (BinOp.add.apply .W64 (BitVec.ofNat 64 a.rest.length) (BitVec.ofNat 64 192)) (BitVec.ofNat 64 (rowLen a)) && !CmpOp.eq.apply .W64 (BinOp.add.apply .W64 (BitVec.ofNat 64 a.rest.length) (BitVec.ofNat 64 192)) (BitVec.ofNat 64 (rowLen a))) = false := by
    rw [addW, ← BitVec.ofNat_add, eqN (by omega) (by omega), decide_eq_true hrl.symm, Bool.not_true, Bool.and_false]
  refine built_go E B [] (fun _ hb ↦ (nomatch hb)) tC hrs ⟨L1, Q1, trivial⟩ (List.pairwise_pair.mpr (Q3 b hbv _ _ (Nat.zero_lt_succ 23) L1.noWrap hbr)) hpc rfl ⟨h.rbx, h.r9, h.r10, h.r11, h.r14, trivial⟩
    ⟨word_in (n := 16) (V (o := 24) (v := 1) 3 rfl) rfl, word_in (n := 16) (V (o := 192) (v := 6) 12 rfl) rfl, word_in (n := 16) (B.late (o := 18064) (v := a.rest.length) (by simp [openLate])) (natW (by omega)), word_in (n := 16) (V (o := 64) (v := q.toNat) 2 rfl) rfl,
      word_in (n := 16) (V (o := 96) (v := rowLen a) 8 rfl) (natW (by omega)), word_in (n := 16) (o := 40) B.mid.frees.claims rfl, L2 0, L2 1, L2 2, (by show ProverAsm.Runtime.WordAt _ _ 8 (BitVec.ofNat 64 a.rest.length).toNat; rw [natW (by omega)]; exact Q2), trivial⟩
    trivial ⟨(elem_eval (pC.envAt k g st.data) (.var 22) (.bin .add .W64 (.var 23) (.bin .shl .W64 (.var 25) (.lit 6))) (lane_index l a.rest.length)).trans (int0 _).symm, (int0 _).symm, trivial⟩ ⟨vec_two u0 u0a.symm u0b.symm, trivial⟩ trivial
    ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩ hr ⟨fun z hl _ _ ↦ absurd (t1.symm.trans hl.2.1.1) (by decide), fun z hl hz hK ↦ ?_, fun z hl _ _ ↦ absurd (t3.symm.trans hl.2.1.1) (by decide), fun z hl _ _ ↦ absurd (t4.symm.trans hl.2.1.1) (by decide), fun z hl hz hK ↦ ?_, trivial⟩
  · have hs0 : ringFactor a l = 0 := of_decide_eq_true ((t2 _).symm.trans hl.2.1.1)
    have R2 := (((R.stay (ws' := loopW a tp q lp) hK [(0, 96, 104), (0, 136, 144)] (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) rfl (fun _ h ↦ h) (go_reg hl .r12 (.reg .r12) (by decide +kernel) R.r12) (zeros_mm hl (by decide +kernel))).add
      (go_word hrs hl 128 (.var 24) (n := (off tp (24 * (rowLen a * l))).toNat) (by decide +kernel) rfl)).add (go_word hrs hl 88 (.var 20) (n := (64 - l) * rowLen a) (by decide +kernel) (natW hbig))).skip (u' := rowLen a * l + rowLen a) (fun i h1 h2 ↦ by
        have := table_ring_zero b1 (w := i - (rowLen a * l + a.rest.length)) h64 (by omega) hs0
        rwa [Nat.add_sub_cancel' h1] at this) (by omega)
    exact .done _ ⟨hz, hl.2.2, R2, go_reg hl .r8 (.var 23) (by decide +kernel) rfl, go_reg hl .rbp (.lit 0) (by decide +kernel) rfl, go_reg hl .r15 (.reg .r15) (by decide +kernel) h.r15⟩
  · have R2 := ((R.stay (ws' := loopW a tp q lp) hK [(0, 96, 104), (0, 136, 144)] (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) rfl (fun _ h ↦ h) (go_reg hl .r12 (.reg .r12) (by decide +kernel) R.r12) (zeros_mm hl (by decide +kernel))).add
      (go_word hrs hl 128 (.var 24) (n := (off tp (24 * (rowLen a * l))).toNat) (by decide +kernel) rfl)).add (go_word hrs hl 88 (.var 20) (n := (64 - l) * rowLen a) (by decide +kernel) (natW hbig))
    have h0 : AtElem' l 0 z.data := ⟨R2, go_reg hl .rax (.lit 0) (by decide +kernel) rfl, go_reg hl .rcx (.lit 0) (by decide +kernel) rfl,
      go_reg hl .rdi (elemOf (.var 24) (.var 32)) (by decide +kernel) ((elem_eval (pC.envAt k g st.data) (.var 24) (.var 32) (n := a.rest.length) rfl).trans (by rw [Nat.mul_add]; exact off_off _ _ _)), go_reg hl .r8 (.var 23) (by decide +kernel) rfl,
      go_reg hl .r11 (.bin .add .W64 (.lit 24) (.var 28)) (by decide +kernel) ((addW _ _).trans (BitVec.add_comm _ _)), go_reg hl .rbp (.lit 0) (by decide +kernel) rfl, go_reg hl .r15 (.reg .r15) (by decide +kernel) h.r15,
      two_mm hl .mm1 (.var 29) (.var 30) (by decide +kernel) rfl rfl, two_mm hl .mm2 (.var 31) (xo (.var 30) (.var 29)) (by decide +kernel) rfl (xor64 _ _), two_mm hl .mm3 (xo (.var 31) (.var 29)) (xo (.var 31) (.var 30)) (by decide +kernel) (xor64 _ _) (xor64 _ _)⟩
    exact (elems_done E h64 h0 hl.2.2 hz).mono fun y ⟨y1, y2, y3⟩ ↦ ⟨y1, y2, he ▸ y3.rows, y3.r8, y3.rbp, y3.r15⟩

/-- **The next row**, from directive 3688 to 3658, or to 3542 after the last one. -/
theorem row_end (E : OpenEnv rt S σ T pool wp tb cell sc a m0 k) (hn : a.rest.length + 1 ≤ maxStackedClaims) (hl : l < 64) (h : RowEnd' l st.data) (hpc : st.pc = Host.addrOf (k + 3688)) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun z ↦ Reaches s0 z ∧ Rows' (loopW a tp q lp) (rowLen a * (l + 1)) z.data ∧ reg z.data .r15 = a.stackVec ∧ ((l + 1 = 64 ∧ z.pc = Host.addrOf (k + 3542) ∧ reg z.data .rbp = BitVec.ofNat 64 a.μ) ∨
      (l + 1 < 64 ∧ z.pc = Host.addrOf (k + 3658) ∧ InRow' (l + 1) (rowLen a * (l + 1)) z.data ∧ reg z.data .rax = BitVec.ofNat 64 a.rest.length ∧ reg z.data .r8 = BitVec.ofNat 64 (24 * a.rest.length)))) st := by
  have hm : maxStackedClaims = 512 := rfl
  obtain ⟨b1, b2, -⟩ := Blocks.stack_facts E.pre
  have hsz := lanes_size b1
  have hrl : rowLen a = a.rest.length + 192 := rfl
  have R := h.rows
  have B := R.built
  have V := fun {o v : Nat} (i : Nat) (h : (ringW a tp q lp l)[i]? = some (o, v)) ↦ B.word (o := o) (v := v) (List.mem_of_getElem? h)
  obtain ⟨n0, x0, y0, u0, u0a, u0b⟩ := R.mm0
  have hbig : (64 - l) * rowLen a < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.sub_le 64 l)) (by omega)
  have hsub : (64 - l) * rowLen a = (64 - (l + 1)) * rowLen a + rowLen a := by rw [← Nat.succ_mul]; congr 1; omega
  let g := ghosts m0 openFrame [BitVec.ofNat 64 l, BitVec.ofNat 64 (openLanes a).size, lp, off tp (24 * (rowLen a * l)), BitVec.ofNat 64 (24 * rowLen a), BitVec.ofNat 64 (rowLen a), BitVec.ofNat 64 ((64 - l) * rowLen a), BitVec.ofNat 64 a.μ, BitVec.ofNat 64 a.rest.length, BitVec.ofNat 64 (24 * a.rest.length)]
  have hrs : pH.regions g = frameReg m0 openFrame 16 :: [] := rfl
  have es : BinOp.sub.apply .W64 (BitVec.ofNat 64 ((64 - l) * rowLen a)) (BitVec.ofNat 64 (rowLen a)) = BitVec.ofNat 64 ((64 - (l + 1)) * rowLen a) := by
    rw [sub_lit (by omega)]
    exact congrArg _ (by omega)
  have t1 : (!CmpOp.ult.apply .W64 (BitVec.ofNat 64 (rowLen a)) (BinOp.sub.apply .W64 (BitVec.ofNat 64 ((64 - l) * rowLen a)) (BitVec.ofNat 64 (rowLen a))) &&
      !CmpOp.eq.apply .W64 (BitVec.ofNat 64 (rowLen a)) (BinOp.sub.apply .W64 (BitVec.ofNat 64 ((64 - l) * rowLen a)) (BitVec.ofNat 64 (rowLen a)))) = decide (l + 1 = 64) := by
    rw [es, ultN (by omega) (by omega), eqN (by omega) (by omega)]
    by_cases h1 : l + 1 = 64
    · rw [h1, decide_eq_false (by omega), decide_eq_false (by omega)]; rfl
    · have h2 : rowLen a ≤ (64 - (l + 1)) * rowLen a := Nat.le_mul_of_pos_left _ (by omega)
      rw [decide_eq_false h1]
      by_cases h3 : rowLen a < (64 - (l + 1)) * rowLen a
      · rw [decide_eq_true h3]; rfl
      · rw [decide_eq_true (show rowLen a = (64 - (l + 1)) * rowLen a by omega), Bool.not_true, Bool.and_false]
  have hst : ∀ z cs stp, (⟨cs, tH.S0, stp⟩ : Leaf).Holds (pH.envAt k g st.data) k z → LeafKeeps rt S σ T pool wp tb cell sc a m0 lines σ' own [] pH g ⟨cs, tH.S0, stp⟩ st.data z.data → Rows' (loopW a tp q lp) (rowLen a * (l + 1)) z.data := fun z cs stp hl hK ↦ by
    rw [Nat.mul_succ]
    exact R.stay hK [] (by dsimp only; decide +kernel) (by dsimp only; decide +kernel) rfl (by decide +kernel) rfl (fun _ h ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)) (go_reg hl .r12 (.reg .r12) (by dsimp only; decide +kernel) R.r12) (zeros_mm hl (by dsimp only; decide +kernel))
  refine built_go E B [] (fun _ hb ↦ (nomatch hb)) tH hrs trivial .nil hpc rfl ⟨h.rbp, h.r8, trivial⟩
    ⟨word_in (n := 16) (V (o := 24) (v := 1) 5 rfl) rfl, word_in (n := 16) (V (o := 32) (v := (openLanes a).size) 9 rfl) (natW (by omega)), word_in (n := 16) (V (o := 56) (v := lp.toNat) 8 rfl) rfl, word_in (n := 16) (V (o := 128) (v := (off tp (24 * (rowLen a * l))).toNat) 1 rfl) rfl,
      word_in (n := 16) (V (o := 168) (v := 24 * rowLen a) 6 rfl) (natW (by omega)), word_in (n := 16) (V (o := 96) (v := rowLen a) 10 rfl) (natW (by omega)), word_in (n := 16) (V (o := 88) (v := (64 - l) * rowLen a) 0 rfl) (natW hbig), word_in (n := 16) (B.late (o := 72) (v := a.μ) (by simp [openLate])) (natW (by omega)),
      word_in (n := 16) (B.late (o := 18064) (v := a.rest.length) (by simp [openLate])) (natW (by omega)), word_in (n := 16) (V (o := 152) (v := 24 * a.rest.length) 7 rfl) (natW (by omega)), trivial⟩
    trivial trivial ⟨vec_two u0 u0a.symm u0b.symm, trivial⟩ trivial ⟨trivial, trivial, trivial⟩ hr
    ⟨fun z hl hz hK ↦ .done _ ⟨hz, hst z _ _ hl hK, go_reg hl .r15 (.reg .r15) (by decide +kernel) h.r15, .inl ⟨of_decide_eq_true (t1.symm.trans hl.2.1.1), hl.2.2, go_reg hl .rbp (.var 25) (by decide +kernel) rfl⟩⟩,
      fun z hl hz hK ↦ .done _ ⟨hz, hst z _ _ hl hK, go_reg hl .r15 (.reg .r15) (by decide +kernel) h.r15, .inr ⟨?_, hl.2.2, ⟨hst z _ _ hl hK, go_reg hl .rbx (.bin .sub .W64 (.var 24) (.var 23)) (by decide +kernel) es, go_reg hl .r9 (.var 19) (by decide +kernel) rfl, go_reg hl .r10 (.var 20) (by decide +kernel) rfl,
        go_reg hl .r11 (.bin .add .W64 (.var 18) (.lit 1)) (by decide +kernel) ((addW _ _).trans (BitVec.ofNat_add _ _).symm), go_reg hl .r14 (.bin .add .W64 (.var 22) (.var 21)) (by decide +kernel) ?_, go_reg hl .r15 (.reg .r15) (by decide +kernel) h.r15⟩,
        go_reg hl .rax (.var 26) (by decide +kernel) rfl, go_reg hl .r8 (.var 27) (by decide +kernel) rfl⟩⟩, trivial⟩
  · have := of_decide_eq_false (t1.symm.trans hl.2.1.1)
    omega
  · rw [Nat.mul_succ, Nat.mul_add, ← off_off]
    exact (addW _ _).trans (BitVec.add_comm _ _)

/-- The table when all its elements are there. -/
theorem table_whole (E : OpenEnv rt S σ T pool wp tb cell sc a m0 k) (R : Rows' (loopW a tp q lp) (cellCount a) m) (h15 : reg m .r15 = a.stackVec) (hbp : reg m .rbp = BitVec.ofNat 64 a.μ) :
    AtTable rt S σ T pool wp tb cell sc a m0 σ' own m lines e pt pw ct cw (tp, 24 * cellCount a) := by
  obtain ⟨b1, b2, -⟩ := Blocks.stack_facts E.pre
  have hs := (table_cells b1).1
  have hr1 : (openBasis a).terms.rings.length = 1 := by rw [← ringed_all b1]; rfl
  have hto : (tp, 24 * cellCount a) ∈ own := R.built.mid.held _ (List.mem_append_left _ List.mem_cons_self)
  have hlt := own_live R.built.mid.kept hto
  simp only at hlt
  have hM := (R.built.sub (more' := [(160, cellCount a), (80, tp.toNat), (48, cellCount a)]) fun w hw ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact List.mem_of_getElem? (i := 10) rfl
    · exact List.mem_of_getElem? (i := 9) rfl
    · exact List.mem_of_getElem? (i := 11) rfl).mid
  rw [hr1, List.singleton_append] at hM
  have hnw : NoWrap tp (24 * (openBasis a).a.toList.length) := by
    rw [Array.length_toList, hs]
    unfold NoWrap
    omega
  refine ⟨by rw [hs]; exact hM, R.built.terms, R.built.lanes, ?_, ⟨by rw [hs], R.align⟩, h15, by rw [hbp, natW (by omega)]⟩
  refine ProverAsm.Bus.X64.TableInputs.esAt_of_elems hnw fun i hi ↦ ?_
  have hi' : i < cellCount a := by rwa [Array.length_toList, hs] at hi
  have hc := R.cells i hi'
  rw [ite_eq_left hi', show (openBasis a).a.getD i 0 = (openBasis a).a.toList[i] by simp [Array.getD_eq_getD_getElem?, show i < (openBasis a).a.size from hs ▸ hi']] at hc
  refine ⟨?_, by rw [List.flatMap_cons, List.flatMap_nil, List.append_nil]; exact hc⟩
  have h1 : (off tp (24 * i)).toNat = tp.toNat + 24 * i := toNat_add_ofNat _ _ (by omega)
  show NoWrap (off tp (24 * i)) _
  unfold NoWrap
  rw [h1, List.length_singleton]
  omega

/-- **The table of the basis is the model's**, from directive 3658 to 3542. -/
theorem rows_done (E : OpenEnv rt S σ T pool wp tb cell sc a m0 k) (hn : a.rest.length + 1 ≤ maxStackedClaims) (h : AtRow rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ' own tp q lp 0 st.data) (hpc : st.pc = Host.addrOf (k + 3658)) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun z ↦ Reaches s0 z ∧ z.pc = Host.addrOf (k + 3542) ∧ AtTable rt S σ T pool wp tb cell sc a m0 σ' own z.data lines e pt pw ct cw (tp, 24 * cellCount a)) st := by
  have loop : ∀ n l, 64 - l = n → l < 64 → ∀ y, Reaches s0 y → y.pc = Host.addrOf (k + 3658) → InRow' l (rowLen a * l) y.data → reg y.data .rax = BitVec.ofNat 64 a.rest.length → reg y.data .r8 = BitVec.ofNat 64 (24 * a.rest.length) →
      Eventually (step1 Host.exe) (fun z ↦ Reaches s0 z ∧ z.pc = Host.addrOf (k + 3542) ∧ AtTable rt S σ T pool wp tb cell sc a m0 σ' own z.data lines e pt pw ct cw (tp, 24 * cellCount a)) y := fun n ↦ by
    induction n with
    | zero => exact fun l h1 h2 ↦ absurd h1 (by omega)
    | succ n ih =>
      intro l h1 h2 y hy hpy h hax h8
      refine (claims_row E hn h2 h hax h8 hpy hy).bind fun z ⟨z1, z2, z3⟩ ↦ (ring_row E hn h2 z3 z2 z1).bind fun u ⟨u1, u2, u3⟩ ↦ (row_end E hn h2 u3 u2 u1).bind fun v ⟨v1, v2, v3, v4⟩ ↦ ?_
      rcases v4 with ⟨he, hp, hbp⟩ | ⟨hlt, hp, h', v5, v6⟩
      · rw [he, Nat.mul_comm] at v2
        exact .done _ ⟨v1, hp, table_whole E v2 v3 hbp⟩
      · exact ih (l + 1) (by omega) hlt v v1 hp h' v5 v6
  have w1 := wordAt_of_usizeAt h.lanes.2.1
  have w2 := wordAt_of_usizeAt h.rings.2.1
  rw [ofr_off] at w1 w2
  exact loop _ 0 rfl (by decide) st hr hpc ⟨⟨(h.built.add w2).add w1, h.cells, h.align, h.r12, h.mm0⟩, h.rbx, h.r9, h.r10, h.r11, h.r14, h.r15⟩ h.rax h.r8

end

#guard_axioms rows_done

end ProverAsm.Whir.Open.Table
