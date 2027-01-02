module

public import ProverAsm.Whir.Open.Claims.Calls
public import ProverAsm.Whir.Open.Claims.Factors
public import ProverAsm.Whir.Open.Claims.PushKit
public import ProverAsm.Whir.Open.Active.Math
public import ProverAsm.Whir.Open.RingTerms.Walks
import all ProverAsm.Whir.Open.RingTerms.Walks
import ProverAsm.Whir.Open.Blocks.Spec
import ProverAsm.Whir.Open.Target.Middle
import ProverAsm.Heavy

/-!
# The factors of the ring's claim (x86-64)

`ring_factors`: from directive 3172 (`AtActive`) to 3278, the factors of the ring's offset and point in a block of their own (`AtFac` with all of them), or to a refused allocation. `factor_step` writes one factor, at directive 3270.
-/

namespace ProverAsm.Whir.Open.RingTerms

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64
open ProverAsm.Contract.Whir ProverAsm.Contract.Prove.Cut ProverAsm.Whir.Rec.Kit ProverAsm.Model.Whir.StackOpen
open ProverAsm.Whir.Open.Claims (go_reg go_word go_word' go_byte go_dig eqN ultN range_ex off_inj word_of built_of_mid go_malloc own_apart merge_byte bit_lit)
open ProverAsm.Bus.X64 (wordAt_of_usizeAt usizeAt_of_wordAt)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Verifier

set_option linter.unusedSectionVars false
set_option Elab.async false

attribute [local irreducible] openClaims openPowers equalBlocks activeTerms

@[expose] public section

/-- The factors of the ring's offset and point. -/
def ringFacs (a : OpenArgs) : List Factor := pointFactors a.point (ringBlock a.μ a.layout) a.μ

/-- The words of the frame that the ring's stretch keeps. -/
def ringWords (a : OpenArgs) (e pt : BitVec 64 × Nat) : List (Nat × Nat) :=
  [(24, 32 * a.μ), (184, (off e.1 4632).toNat), (408, 6), (144, ringBlock a.μ a.layout % 2 ^ openLane a), (120, 32 * openLane a), (168, 384307168202282325), (80, 0), (400, 320), (128, pt.1.toNat), (160, e.1.toNat), (96, 10), (64, openLane a - 10), (192, 6),
    (272, ringBlock a.μ a.layout)]

/-- Those words while the factors are in the block `b`. -/
def factorWords (a : OpenArgs) (e pt : BitVec 64 × Nat) (b : BitVec 64) : List (Nat × Nat) := (32, b.toNat) :: (48, a.μ) :: ringWords a e pt

/-- **Directive 3270**: the first `j` factors are in the block `b`. -/
structure AtFac [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (a : OpenArgs) (m0 : MachineData) (lines : Nat → BitVec 64 × Nat)
    (e pt pw : BitVec 64 × Nat) (ct cw : Nat) (σ' : RtState) (own : List (BitVec 64 × Nat)) (b : BitVec 64) (j : Nat) (m : MachineData) : Prop where
  built : Built rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ' own [(b, 32 * a.μ)] (activeTerms a) (openClaims a).2.1.toList (factorWords a e pt b) m
  facs : ∀ l (h : l < (ringFacs a).length), l < j → FactorAt m.dmem (off b (32 * l)) (ringFacs a)[l]
  rax : reg m .rax = off b (32 * j + 2)
  rdx : reg m .rdx = BitVec.ofNat 64 j
  r14 : reg m .r14 = ofr m0 646
  r12 : reg m .r12 = e.1
  rbp : reg m .rbp = BitVec.ofNat 64 a.point.length
  rcx : j < a.point.length → reg m .rcx = off pt.1 (24 * j)
  rbx : reg m .rbx = BitVec.ofNat 64 320

end

public section

variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : OpenArgs} {m0 m : MachineData} {k : Nat}
  {lines : Nat → BitVec 64 × Nat} {own x : List (BitVec 64 × Nat)} {e pt pw : BitVec 64 × Nat} {ct cw : Nat} {s0 st : MachineState} {calls : List LibSite} {b : BitVec 64}
  {Te : Model.Whir.StackOpen.Terms} {F : List E} {more : List (Nat × Nat)}

theorem _root_.ProverAsm.Contract.Whir.OfrWord.lt {o v : Nat} (h : OfrWord m0 o v m) : v < 2 ^ 64 := h.2 ▸ Nat.lt_of_lt_of_eq (wordOf_lt_pow _ _ 8) rfl

theorem ringFacs_length (a : OpenArgs) : (ringFacs a).length = a.μ := by simp [ringFacs, pointFactors]

/-- **The blocks of the ring claim** are held, and the body did not take them for itself. -/
theorem freed_block (B : Built rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ' own x Te F more m) {b : BitVec 64 × Nat} (hb : b ∈ openFreed e pt pw ct cw) : b ∈ own ∧ b ∉ x := by
  refine ⟨B.mid.frees.held b hb, fun hx ↦ ?_⟩
  obtain ⟨_, _, -, -, -, hn⟩ := B.mid.transcript
  exact (List.nodup_append.mp (List.nodup_append.mp hn).2.1).2.2 b hb b (List.mem_append_left _ hx) rfl

/-- **The ring claim's point**: its `Vec` is at the start of the block `e`, with its length, and its elements are in the block `pt`. -/
theorem ring_vec (B : Built rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ' own x Te F more m) : VecOfAt m.dmem e.1 pt.1 24 8 (EAt m.dmem) a.point := by
  obtain ⟨p, hp⟩ := B.mid.ring.1
  have e1 : p = pt.1 := BitVec.eq_of_toNat_eq ((wordAt_of_usizeAt hp.2.1).2.symm.trans B.mid.frees.point.2.2)
  exact e1 ▸ hp

/-- **Coordinate `j` of the point**, in a block that is not one of the body's. -/
theorem ring_point (E : OpenEnv rt S σ T pool wp tb cell sc a m0 k) (B : Built rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ' own x Te F more m) {j : Nat} (hj : j < a.point.length) {b' : BitVec 64 × Nat} (hb : b' ∈ own) (hx : b' ∈ x) :
    Seen S m0 16 m.dmem (off pt.1 (24 * j), 24) ∧ EAt m.dmem (off pt.1 (24 * j)) a.point[j] ∧ ∀ q, InRange (off pt.1 (24 * j)) 24 q → ¬ InRange b'.1 b'.2 q := by
  have hF : openFrame = 18056 := rfl
  have hS := E.stack
  obtain ⟨-, h1, -, h2, -⟩ := B.mid.room
  have h0 : ct ≠ 0 := by omega
  have hp : pt ∈ openFreed e pt pw ct cw := by simp [openFreed, h0]
  obtain ⟨hpo, hpx⟩ := freed_block B hp
  have h2 := h2 h0
  refine ⟨clr_own E (kept_clr E.home (by omega) B.mid.kept) hpo (by omega) (by decide), (ring_vec B).2.2.2.2.2.2 j hj, fun q hq hq' ↦ hpx ?_⟩
  obtain ⟨t, ht, rfl⟩ := range_ex hq
  have : pt = b' := own_eq B.mid.kept hpo hb (q := off pt.1 (24 * j) + BitVec.ofNat 64 t) (by
    rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact inRange_lt' (by omega)) hq'
  exact this ▸ hx

/-- **One factor**, from directive 3270 to the next one at 3270, or to 3278. -/
theorem factor_step (E : OpenEnv rt S σ T pool wp tb cell sc a m0 k) {j : Nat} (hj : j < a.μ)
    (h : AtFac rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ' own b j st.data) (hpc : st.pc = Host.addrOf (k + 3270)) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun z ↦ Reaches s0 z ∧ ((z.pc = Host.addrOf (k + 3278) ∧ j + 1 = a.μ) ∨ (z.pc = Host.addrOf (k + 3270) ∧ j + 1 < a.μ)) ∧
      AtFac rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ' own b (j + 1) z.data) st := by
  have hF : openFrame = 18056 := rfl
  have hS := E.stack
  obtain ⟨b1, b2, -⟩ := Blocks.stack_facts E.pre
  have B := h.built
  have hb : (b, 32 * a.μ) ∈ own := B.mid.held _ (List.mem_append_left _ List.mem_cons_self)
  have hB := kept_clr E.home (by omega) B.mid.kept
  have hsb : Seen S m0 16 st.data.dmem (off b (32 * j), 32) := clr_own E hB hb (by simp only; omega) (by decide)
  have hbw := (own_live B.mid.kept hb).2.2.2.2.2
  simp only at hbw
  have inB : ∀ q, InRange (off b (32 * j)) 32 q → InRange b (32 * a.μ) q := fun q hq ↦ by
    obtain ⟨t, ht, rfl⟩ := range_ex hq
    rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact inRange_lt' (by omega)
  have hlen := ringFacs_length a
  have hoff : ringBlock a.μ a.layout < 2 ^ 64 := (B.word (o := 272) (v := ringBlock a.μ a.layout) (List.mem_of_getElem? (i := 15) rfl)).lt
  have hget : ∀ h, (ringFacs a)[j]'h = match a.point[j]? with | some p => .eq p | none => .fixed ((ringBlock a.μ a.layout).testBit j) := fun h ↦ by
    simp only [ringFacs, pointFactors, List.getElem_map, List.getElem_range]
    rfl
  have ed : BinOp.add.apply .W64 (BitVec.ofNat 64 j) (BitVec.ofNat 64 1) = BitVec.ofNat 64 (j + 1) := by rw [addW, ← BitVec.ofNat_add]
  have e25 : CmpOp.eq.apply .W64 (BitVec.ofNat 64 a.μ) (BinOp.add.apply .W64 (BitVec.ofNat 64 j) (BitVec.ofNat 64 1)) = decide (j + 1 = a.μ) := by
    rw [ed, eqN (by omega) (by omega)]
    exact decide_eq_decide.mpr eq_comm
  have e2 : off (off b (32 * j)) 34 = off b (32 * (j + 1) + 2) := by rw [off_off, show 32 * j + 34 = 32 * (j + 1) + 2 by omega]
  -- What the two ways share: the block's other factors and the state.
  have fin : ∀ {A : Cut2} {g : Nat → BitVec 64} {rs : List (BitVec 64 × Nat)} {lf : Leaf} {z : MachineState} (hrs : A.regions g = frameReg m0 openFrame 16 :: (off b (32 * j), 32) :: rs)
      (_ : lf.Holds (A.envAt k g st.data) k z) (_ : LeafKeeps rt S σ T pool wp tb cell sc a m0 lines σ' own [(b, 32 * a.μ)] A g lf st.data z.data) (_ : lf.S.reg .rsp = some (.ptr 0 ((8 : Nat) : Int)))
      (_ : writesWithin lf.S [(1, 0, 32), (0, 654, 678)] = true),
      Built rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ' own [(b, 32 * a.μ)] (activeTerms a) (openClaims a).2.1.toList (factorWords a e pt b) z.data ∧
        ∀ l (h : l < (ringFacs a).length), l < j → FactorAt z.data.dmem (off b (32 * l)) (ringFacs a)[l] := fun {A g rs lf z} hrs hl hK hsp hw ↦ by
    have hwr : WritesIn A g [(b, 32 * a.μ)] [(1, 0, 32), (0, 654, 678)] := fun p hp ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · refine .inr ⟨by decide, fun b' n hb' ↦ ?_⟩
        rw [hrs] at hb'
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
        exact ⟨Nat.le_refl _, _, List.mem_cons_self, inB⟩
      · exact .inl ⟨rfl, by decide⟩
    refine ⟨B.leaf hK (fun _ h ↦ h) _ hsp hw hwr (by decide +kernel) rfl (fun _ h ↦ h), fun l hl' hlj ↦ factorAt_keep (fun t ht ↦ ?_) (h.facs l hl' hlj)⟩
    obtain ⟨-, -, k3⟩ := hK (o := 8) (f' := openFrame) _ hsp (Nat.add_comm _ _) hw hwr
    rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
    refine k3 _ (B.mid.kept.own_stk E.home hb (inRange_lt' (by simp only; omega))) fun p hp h0 b' n hb' hx ↦ ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · rw [hrs] at hb'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
      obtain ⟨t', ht', he⟩ := range_ex hx
      rw [off, BitVec.add_assoc, ← BitVec.ofNat_add] at he
      have := congrArg (fun x : BitVec 64 ↦ (x - b).toNat) he
      simp only [BitVec.add_comm b, BitVec.add_sub_cancel] at this
      rw [natW (by omega), natW (by omega)] at this
      omega
    · exact h0 rfl
  have hpl : a.point.length < 2 ^ 63 := by
    obtain ⟨⟨c, -, h1, h2⟩, -⟩ := ring_vec B
    omega
  by_cases hc : j < a.point.length
  · obtain ⟨hsp, hpt, hap⟩ := ring_point E B hc hb List.mem_cons_self
    generalize hx : a.point[j] = x at hpt
    have hpe : EsAt st.data.dmem (off pt.1 (24 * j)) [x] := ⟨hsp.noWrap, by rw [List.flatMap_cons, List.flatMap_nil, List.append_nil]; exact hpt⟩
    have hw := fun l ↦ Target.es_word hpe (i := 0) (by simp) l
    let g := ghosts m0 openFrame [off b (32 * j), off pt.1 (24 * j), BitVec.ofNat 64 j, e.1, BitVec.ofNat 64 a.point.length, BitVec.ofNat 64 a.μ, (x.limb 0).lane, (x.limb 1).lane, (x.limb 2).lane]
    have hrs : rE.regions g = frameReg m0 openFrame 16 :: [(off b (32 * j), 32), (off pt.1 (24 * j), 24)] := rfl
    have hcl : CmpOp.ult.apply .W64 (BitVec.ofNat 64 j) (BitVec.ofNat 64 a.point.length) = true := by rw [ultW, natW (by omega), natW (by omega)]; exact decide_eq_true hc
    refine built_go E B [(b, 32 * a.μ)] (fun _ h ↦ List.mem_singleton.mp h ▸ hb) yE hrs ⟨hsb, hsp, trivial⟩ (List.pairwise_pair.mpr (Fragment.apart_of_disjoint (Nat.zero_lt_succ _) (Nat.zero_lt_succ _) hsb.noWrap hsp.noWrap fun q h1 h2 ↦ hap q h2 (inB q h1)))
      hpc rfl ⟨h.rax.trans (by rw [← off_off]; rfl), h.rdx, h.r12, h.rbp, h.r14.trans (Blocks.ofr_ptr 646).symm, (h.rcx hc).trans (int0 _).symm, h.rbx, trivial⟩
      ⟨word_in (n := 16) (B.late (o := 72) (v := a.μ) (by simp [openLate])) (natW (by omega)), hw 0, hw 1, hw 2, trivial⟩ trivial trivial trivial trivial ⟨trivial, trivial, trivial, trivial, trivial⟩ hr
      ⟨fun z hl hz hK ↦ ?_, fun z hl hz hK ↦ ?_, fun z hl _ _ ↦ ?_, fun z hl _ _ ↦ ?_, trivial⟩
    rotate_left 2
    · exact absurd (hcl.symm.trans hl.2.1.2.1) (by decide)
    · exact absurd (hcl.symm.trans hl.2.1.2.1) (by decide)
    all_goals
      obtain ⟨h1, h2⟩ := fin hrs hl hK (by decide +kernel) (by decide +kernel)
      have h3 := e25.symm.trans hl.2.1.1
      refine .done _ ⟨hz, ?_, h1, fun l hl' hlj ↦ ?_, go_reg hl .rax (.ptr 1 34) (by decide +kernel) e2, go_reg hl .rdx (.bin .add .W64 (.var 20) (.lit 1)) (by decide +kernel) ed, go_reg hl .r14 (.ptr 0 654) (by decide +kernel) (Blocks.ofr_ptr 646), go_reg hl .r12 (.var 21) (by decide +kernel) rfl, go_reg hl .rbp (.var 22) (by decide +kernel) rfl,
        fun _ ↦ go_reg hl .rcx (.ptr 2 24) (by decide +kernel) (off_off _ _ _), go_reg hl .rbx (.lit 320) (by decide +kernel) rfl⟩
      · first | exact .inl ⟨hl.2.2, of_decide_eq_true h3⟩ | exact .inr ⟨hl.2.2, by have := of_decide_eq_false h3; omega⟩
      · by_cases hlj' : l < j
        · exact h2 l hl' hlj'
        · obtain rfl : l = j := by omega
          rw [hget, List.getElem?_eq_getElem hc, hx]
          refine ⟨fun t ht ↦ ?_, ?_⟩
          · obtain rfl : t = 0 := by simpa using ht
            exact (go_byte hl (r := 1) (o := 0) rfl (by decide) (v := .un .trunc .W8 (.bin .merge .W8 (.reg .rdi) (.lit 1))) (i := 0) (by decide +kernel)).trans (congrArg some ((merge_byte _ _).trans (show Sym.byteOf (BitVec.ofNat 64 1) 0 = 1 by decide)))
          · have w0 := go_dig hl (r := 1) (o := 8) rfl (.var 24) (by decide +kernel) (x := (x.limb 0).lane) rfl
            have w1 := go_dig hl (r := 1) (o := 16) rfl (.var 25) (by decide +kernel) (x := (x.limb 1).lane) rfl
            have w2 := go_dig hl (r := 1) (o := 24) rfl (.var 26) (by decide +kernel) (x := (x.limb 2).lane) rfl
            refine ProverAsm.Whir.X64.FoldRows.eAt_of_limbs fun l ↦ ?_
            rw [off, off, BitVec.add_assoc, ← BitVec.ofNat_add]
            match l with
            | 0 => exact usizeAt_of_wordAt w0 (BitVec.isLt _)
            | 1 => exact usizeAt_of_wordAt w1 (BitVec.isLt _)
            | 2 => exact usizeAt_of_wordAt w2 (BitVec.isLt _)
  · have hcl : CmpOp.ult.apply .W64 (BitVec.ofNat 64 j) (BitVec.ofNat 64 a.point.length) = false := by rw [ultW, natW (by omega), natW (by omega)]; exact decide_eq_false hc
    let g := ghosts m0 openFrame [off b (32 * j), reg st.data .rcx, BitVec.ofNat 64 j, e.1, BitVec.ofNat 64 a.point.length, BitVec.ofNat 64 a.μ, BitVec.ofNat 64 (ringBlock a.μ a.layout)]
    have hrs : rX.regions g = frameReg m0 openFrame 16 :: [(off b (32 * j), 32)] := rfl
    refine built_go E B [(b, 32 * a.μ)] (fun _ h ↦ List.mem_singleton.mp h ▸ hb) yX hrs ⟨hsb, trivial⟩ (List.pairwise_singleton _ _)
      hpc rfl ⟨h.rax.trans (by rw [← off_off]; rfl), h.rdx, h.r12, h.rbp, h.r14.trans (Blocks.ofr_ptr 646).symm, rfl, h.rbx, trivial⟩
      ⟨word_in (n := 16) (B.late (o := 72) (v := a.μ) (by simp [openLate])) (natW (by omega)), word_in (n := 16) (B.word (o := 272) (v := ringBlock a.μ a.layout) (List.mem_of_getElem? (i := 15) rfl)) (natW hoff), trivial⟩ trivial trivial trivial trivial ⟨trivial, trivial, trivial, trivial⟩ hr
      ⟨fun z hl _ _ ↦ absurd (hcl.symm.trans hl.2.1.1) (by decide), fun z hl hz hK ↦ ?_, fun z hl hz hK ↦ ?_, trivial⟩
    all_goals
      obtain ⟨h1, h2⟩ := fin hrs hl hK (by decide +kernel) (by decide +kernel)
      have h3 := e25.symm.trans hl.2.1.1
      refine .done _ ⟨hz, ?_, h1, fun l hl' hlj ↦ ?_, go_reg hl .rax (.ptr 1 34) (by decide +kernel) e2, go_reg hl .rdx (.bin .add .W64 (.var 20) (.lit 1)) (by decide +kernel) ed, go_reg hl .r14 (.ptr 0 654) (by decide +kernel) (Blocks.ofr_ptr 646), go_reg hl .r12 (.var 21) (by decide +kernel) rfl, go_reg hl .rbp (.var 22) (by decide +kernel) rfl, fun h ↦ absurd h (by omega),
        go_reg hl .rbx (.lit 320) (by decide +kernel) rfl⟩
      · first | exact .inl ⟨hl.2.2, of_decide_eq_true h3⟩ | exact .inr ⟨hl.2.2, by have := of_decide_eq_false h3; omega⟩
      · by_cases hlj' : l < j
        · exact h2 l hl' hlj'
        · obtain rfl : l = j := by omega
          rw [hget, List.getElem?_eq_none (by omega)]
          refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
          · obtain rfl : t = 0 := by simpa using ht
            exact (go_byte hl (r := 1) (o := 0) rfl (by decide) (v := .lit 0) (i := 0) (by decide +kernel)).trans (congrArg some (show Sym.byteOf (BitVec.ofNat 64 0) 0 = 0 by decide))
          · obtain rfl : t = 0 := by simpa using ht
            refine (congrArg _ (BitVec.add_zero _)).trans ((go_byte hl (r := 1) (o := 1) rfl (by decide) (v := .un .trunc .W8 (.bin .merge .W8 (.var 24) (.ite (.cmp .bit .W64 (.var 24) (.var 20)) (.lit 1) (.lit 0)))) (i := 0) (by decide +kernel)).trans ?_)
            show some (Sym.byteOf (UnOp.trunc.apply .W8 (BinOp.merge.apply .W8 _ (if CmpOp.bit.apply .W64 (BitVec.ofNat 64 (ringBlock a.μ a.layout)) (BitVec.ofNat 64 l) then BitVec.ofNat 64 1 else BitVec.ofNat 64 0))) 0) = _
            rw [merge_byte, bit_lit hoff (by omega)]
            cases (ringBlock a.μ a.layout).testBit l <;> rfl

/-- The code's test of the block's size. -/
@[expose] def badSize (x : BitVec 64) : Bool := CmpOp.eq.apply .W8 (BinOp.or.apply .W8
  (BinOp.merge.apply .W8 (BitVec.ofNat 64 9223372036854775800) (if (!CmpOp.ult.apply .W64 (BinOp.shl.apply .W64 x (BitVec.ofNat 64 5)) (BitVec.ofNat 64 9223372036854775800) &&
    !CmpOp.eq.apply .W64 (BinOp.shl.apply .W64 x (BitVec.ofNat 64 5)) (BitVec.ofNat 64 9223372036854775800)) then BitVec.ofNat 64 1 else BitVec.ofNat 64 0))
  (BinOp.merge.apply .W8 (BitVec.ofNat 64 576460752303423487) (if (!CmpOp.ult.apply .W64 x (BitVec.ofNat 64 576460752303423487) && !CmpOp.eq.apply .W64 x (BitVec.ofNat 64 576460752303423487)) then BitVec.ofNat 64 1 else BitVec.ofNat 64 0))) (BitVec.ofNat 64 0)

theorem size_ok : ∀ n : Fin 31, badSize (BitVec.ofNat 64 n.val) = true := by decide +kernel

/-- The low `n` bits, by the code's mask. -/
theorem low_bits {x n : Nat} (hn : n < 64) : BinOp.and.apply .W64 (UnOp.not.apply .W64 (BinOp.shl.apply .W64 (BitVec.ofNat 64 18446744073709551615) (BitVec.ofNat 64 n))) (BitVec.ofNat 64 x) = BitVec.ofNat 64 (x % 2 ^ n) := by
  rw [shlW _ hn]
  show NativeRustcX64.Sym.ext .W64 (NativeRustcX64.Sym.low .W64 (NativeRustcX64.Sym.ext .W64 (~~~NativeRustcX64.Sym.low .W64 _)) &&& NativeRustcX64.Sym.low .W64 _) = _
  rw [ext64', low64', low64', ext64', low64']
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hi : i < 64 := hi
  have h1 : (BitVec.ofNat 64 18446744073709551615).getLsbD (i - n) = true := (show ∀ i : Fin 64, (BitVec.ofNat 64 18446744073709551615).getLsbD i.val = true by decide +kernel) ⟨i - n, by omega⟩
  rw [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft, h1, BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat, Nat.testBit_mod_two_pow]
  by_cases h : i < n <;> simp [h, hi]

/-- **The ring claim's factors**, from directive 3172 to 3278, or a refused `malloc`. -/
theorem ring_factors (E : OpenEnv rt S σ T pool wp tb cell sc a m0 k) (hmal : MallocSpec rt Sr) (hSr : Sr + (openFrame + 8) ≤ S) (h : AtActive rt S σ T pool wp tb cell sc a m0 σ' own st.data lines e pt pw ct cw)
    (hpc : st.pc = Host.addrOf (k + 3172)) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun z ↦ StageStop (openStage k calls) s0 z ∨ (Reaches s0 z ∧ z.pc = Host.addrOf (k + 3278) ∧ ∃ σ2 own2 b, b.toNat % 8 = 0 ∧ AtFac rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ2 own2 b a.μ z.data)) st := by
  have hF : openFrame = 18056 := rfl
  have hS := E.stack
  obtain ⟨b1, b2, -⟩ := Blocks.stack_facts E.pre
  have hl : openLane a = a.μ - 6 := rfl
  have hn0 : (activeTerms a).rings.length = 0 := by unfold activeTerms; rfl
  have B : Built rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ' own [] (activeTerms a) (openClaims a).2.1.toList _ st.data := built_of_mid h.mid rfl hn0 h.terms h.lanes
  have hv := ring_vec B
  have hpl : a.point.length < 2 ^ 63 := by
    obtain ⟨⟨c, -, h1, h2⟩, -⟩ := hv
    omega
  obtain ⟨-, hcap, hsz, hcnt, ⟨x, y, hxy, hwx, hwy⟩, hpt, -, hheld, -⟩ := id B.mid.frees
  have h40 : OfrWord m0 40 e.1.toNat st.data := B.mid.frees.claims
  have heo : e ∈ own := hheld e List.mem_cons_self
  have hms : "malloc" ∈ runtimeSyms := by simp [runtimeSyms]
  have hB := kept_clr E.home (by omega) B.mid.kept
  have hgot := clr_got E hB hms
  have hse : Seen S m0 16 st.data.dmem (e.1, 24) := (own_seen E.home E.args B.mid.kept heo (k := 24) (by have : 4632 ≤ e.2 := B.mid.room.1; omega) (by decide))
  have hap : Apart e.1 24 (gotAddr "malloc") 8 := by
    have h1 := got_own_apart B.mid.kept (l := "malloc") hms heo (k := 24) (by have : 4632 ≤ e.2 := B.mid.room.1; omega) (by decide)
    unfold Apart at h1 ⊢
    omega
  have hoff : OfrWord m0 272 (ringBlock a.μ a.layout) st.data := B.word (by simp [midWords])
  have w1 := wordAt_of_usizeAt hv.2.1
  have w2 := wordAt_of_usizeAt hv.2.2.1
  let g := ghosts m0 openFrame [e.1, gotAddr "malloc", a.stackVec, BitVec.ofNat 64 x, BitVec.ofNat 64 y, BitVec.ofNat 64 a.μ, BitVec.ofNat 64 (openLane a), BitVec.ofNat 64 (openLane a - 10), BitVec.ofNat 64 (ringBlock a.μ a.layout), pt.1, BitVec.ofNat 64 a.point.length]
  have hrs : rA.regions g = frameReg m0 openFrame 16 :: [(e.1, 24), (gotAddr "malloc", 8)] := rfl
  have c0 : CmpOp.eq.apply .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 y) = false := by rw [eqN hwx.lt hwy.lt]; exact decide_eq_false hxy
  have c1 := size_ok ⟨a.μ, by omega⟩
  have c2 : CmpOp.ult.apply .W64 (BitVec.ofNat 64 a.μ) (BitVec.ofNat 64 10) = false := by rw [ultN (by omega) (by decide)]; exact decide_eq_false (by omega)
  have es : BinOp.sub.apply .W64 (BitVec.ofNat 64 a.μ) (BitVec.ofNat 64 10) = BitVec.ofNat 64 (a.μ - 10) := sub_lit (by omega)
  have c3 : CmpOp.ult.apply .W64 (BinOp.sub.apply .W64 (BitVec.ofNat 64 a.μ) (BitVec.ofNat 64 10)) (BitVec.ofNat 64 (openLane a - 10)) = false := by rw [es, ultN (by omega) (by omega)]; exact decide_eq_false (by omega)
  have e6 : BinOp.sub.apply .W64 (BinOp.sub.apply .W64 (BitVec.ofNat 64 a.μ) (BitVec.ofNat 64 10)) (BitVec.ofNat 64 (openLane a - 10)) = BitVec.ofNat 64 6 := by rw [es, sub_lit (by omega)]; congr 1; omega
  have e5 : BinOp.shl.apply .W64 (BitVec.ofNat 64 a.μ) (BitVec.ofNat 64 5) = BitVec.ofNat 64 (32 * a.μ) := (shl_lit _ (by decide)).trans (by rw [Nat.mul_comm]; rfl)
  have el : BinOp.shl.apply .W64 (BitVec.ofNat 64 (openLane a)) (BitVec.ofNat 64 5) = BitVec.ofNat 64 (32 * openLane a) := (shl_lit _ (by decide)).trans (by rw [Nat.mul_comm]; rfl)
  have c4 : CmpOp.eq.apply .W64 (BinOp.and.apply .W64 (BinOp.shl.apply .W64 (BitVec.ofNat 64 a.μ) (BitVec.ofNat 64 5)) (BinOp.shl.apply .W64 (BitVec.ofNat 64 a.μ) (BitVec.ofNat 64 5))) (BitVec.ofNat 64 0) = false := by
    rw [andW, e5, eqN (by omega) (by decide)]; exact decide_eq_false (by omega)
  refine built_go E B [] (fun _ hb ↦ (nomatch hb)) yA hrs ⟨hse, hgot.1, trivial⟩ (List.pairwise_pair.mpr hap) hpc rfl ⟨h.r15, trivial⟩
    ⟨word_in (n := 16) (o := 208) hwx (natW hwx.lt), word_in (n := 16) (o := 104) hwy (natW hwy.lt), word_in (n := 16) (B.late (o := 72) (v := a.μ) (by simp [openLate])) (natW (by omega)), word_in (n := 16) (B.word (o := 120) (v := openLane a) (by simp [varWords])) (natW (by omega)),
      word_in (n := 16) (B.word (o := 96) (v := 10) (by simp [varWords, lowVarsMax])) rfl, word_in (n := 16) (B.word (o := 64) (v := openLane a - 10) (by simp [lowVarsMax])) (natW (by omega)), word_in (n := 16) hoff (natW hoff.lt), word_in (n := 16) h40 (congrArg BitVec.toNat (int0 _)),
      word_in (n := 16) (B.word (o := 184) (v := 4632) (by simp [midWords])) rfl, w1, word_of (natW (by omega)) w2, (by show WordAt _ (gotAddr "malloc" + 0#64) 8 _; rw [BitVec.add_zero]; exact hgot.2), trivial⟩
    ⟨rfl, trivial⟩ trivial trivial trivial ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, rfl, trivial⟩ hr
    ⟨fun z hl _ _ ↦ absurd (c0.symm.trans hl.2.1.1) (by decide), fun z hl _ _ ↦ ?_, fun z hl _ _ ↦ absurd (c2.symm.trans hl.2.1.2.1) (by decide), fun z hl _ _ ↦ absurd (c2.symm.trans hl.2.1.2.1) (by decide), fun z hl _ _ ↦ absurd (c3.symm.trans hl.2.1.2.1) (by decide),
      fun z hl _ _ ↦ absurd (c3.symm.trans hl.2.1.2.1) (by decide), fun z hl _ _ ↦ absurd (c4.symm.trans hl.2.1.2.1) (by decide), fun z hl _ _ ↦ absurd (c4.symm.trans hl.2.1.2.1) (by decide), fun c hl hz hK ↦ ?_, trivial⟩
  · have h1 : (!badSize (BitVec.ofNat 64 a.μ)) = true := hl.2.1.1
    rw [c1] at h1
    exact absurd h1 (by decide)
  have hc := leaf_call hK [(0, 0, 8), (0, 168, 176), (0, 136, 144), (0, 408, 416), (0, 88, 96), (0, 176, 184), (0, 128, 136), (0, 152, 160), (0, 416, 424), (0, 192, 200), (0, 32, 40)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have ws : ∀ w ∈ ringWords a e pt, OfrWord m0 w.1 w.2 c.data := fun w hw ↦ by
    have f := fun (o : Nat) (v : Sym) (n : Nat) (hh : hasWord rA yA.S8 0 (o + 8) v = true) (hx : v.eval (rA.envAt k g st.data) = BitVec.ofNat 64 n) (hn : n < 2 ^ 64) ↦ go_word hrs hl o v (n := n) hh ((congrArg BitVec.toNat hx).trans (natW hn))
    simp only [ringWords, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact f 24 (.bin .shl .W64 (.var 23) (.lit 5)) _ (by decide +kernel) e5 (by omega)
    · exact go_word hrs hl 184 (.ptr 1 4632) (by decide +kernel) rfl
    · exact f 408 (.bin .sub .W64 (.bin .sub .W64 (.var 23) (.lit 10)) (.var 25)) _ (by decide +kernel) e6 (by decide)
    · exact f 144 (.bin .and .W64 (.un .not .W64 (.bin .shl .W64 (.lit 18446744073709551615) (.var 24))) (.var 26)) _ (by decide +kernel) (low_bits (by omega)) (Nat.lt_of_le_of_lt (Nat.mod_le _ _) hoff.lt)
    · exact f 120 (.bin .shl .W64 (.var 24) (.lit 5)) _ (by decide +kernel) el (by omega)
    · exact f 168 (.lit 384307168202282325) _ (by decide +kernel) rfl (by decide)
    · exact f 80 (.lit 0) _ (by decide +kernel) rfl (by decide)
    · exact f 400 (.lit 320) _ (by decide +kernel) rfl (by decide)
    · exact go_word hrs hl 128 (.var 27) (by decide +kernel) rfl
    · exact go_word hrs hl 160 (.ptr 1 0) (by decide +kernel) (congrArg BitVec.toNat (int0 _))
    · exact hc.2.word (o := 96) (by decide) (by decide) (B.word (o := 96) (v := 10) (by simp [varWords, lowVarsMax]))
    · exact hc.2.word (o := 64) (by decide) (by decide) (B.word (o := 64) (v := openLane a - 10) (by simp [lowVarsMax]))
    · exact hc.2.word (o := 192) (by decide) (by decide) (B.word (o := 192) (v := 6) (by simp [midWords]))
    · exact hc.2.word (o := 272) (by decide) (by decide) hoff
  have hdi : (reg c.data .rdi).toNat = 32 * a.μ := by rw [go_reg hl .rdi (.bin .shl .W64 (.var 23) (.lit 5)) (by decide +kernel) e5]; exact natW (by omega)
  refine go_malloc (calls := calls) (more' := []) E hmal hSr B hc (by decide +kernel) rfl (fun _ h ↦ (nomatch h)) hl.2.2.1 (i := 3227) hl.2.2.2 (malloc_site (by decide +kernel)) hdi (by omega) hz fun r σ2 hpc2 hsv _ hs2 hr2 hx ↦ ?_
  have ws2 : ∀ w ∈ ringWords a e pt, OfrWord m0 w.1 w.2 r.data := hs2.words (by rfl) ws
  have sv : ∀ (g' : Reg64) (v : Sym) {x : BitVec 64}, calleeSaved g' = true → yA.S8.reg g' = some v → v.eval (rA.envAt k g st.data) = x → reg r.data g' = x := fun g' v _ hg h hx ↦ (hsv g' hg).trans (go_reg hl g' v h hx)
  have r14 := sv .r14 (.ptr 0 654) rfl (by decide +kernel) rfl
  have r12 := sv .r12 (.ptr 1 0) rfl (by decide +kernel) (int0 _)
  have rbp := sv .rbp (.var 28) rfl (by decide +kernel) rfl
  have rbx := sv .rbx (.lit 320) rfl (by decide +kernel) rfl
  have z21 : CmpOp.eq.apply .W64 (BinOp.and.apply .W64 (BitVec.ofNat 64 a.μ) (BitVec.ofNat 64 a.μ)) (BitVec.ofNat 64 0) = false := by
    rw [andW, eqN (by omega) (by decide)]; exact decide_eq_false (by omega)
  have zax : CmpOp.eq.apply .W64 (BinOp.and.apply .W64 (reg r.data .rax) (reg r.data .rax)) (BitVec.ofNat 64 0) = decide (reg r.data .rax = 0) := by rw [andW, eqW]; rfl
  let g2 := ghosts m0 openFrame [reg r.data .rax, e.1, BitVec.ofNat 64 a.point.length, BitVec.ofNat 64 a.μ, pt.1, BitVec.ofNat 64 (32 * a.μ)]
  have hrs2 : rB.regions g2 = frameReg m0 openFrame 16 :: [] := rfl
  have words : ∀ {own : List (BitVec 64 × Nat)} {x : List (BitVec 64 × Nat)}, Built rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ2 own x (activeTerms a) (openClaims a).2.1.toList [] r.data →
      AllOf (fun w ↦ WordAt r.data.dmem ((rB.envAt k g2 r.data).base w.r + BitVec.ofNat 64 w.off) w.n (w.v.eval (rB.envAt k g2 r.data)).toNat) rB.words := fun B2 ↦
    ⟨word_in (n := 16) (B2.late (o := 72) (v := a.μ) (by simp [openLate])) (natW (by omega)), word_in (n := 16) (ws2 (128, pt.1.toNat) (List.mem_of_getElem? (i := 8) rfl)) rfl, word_in (n := 16) (ws2 (24, 32 * a.μ) List.mem_cons_self) (natW (by omega)), trivial⟩
  rcases hx with ⟨h0, hstop, B2⟩ | ⟨h0, hal, -, B2⟩
  · refine built_go (s0 := r) E B2 [] (fun _ hb ↦ (nomatch hb)) yB hrs2 trivial .nil hpc2 rfl ⟨rfl, r14, r12, rbp, rbx, trivial⟩ (words B2)
      trivial trivial trivial trivial ⟨rfl, trivial, trivial, trivial⟩ (.refl _) ⟨fun z2 hl2 hz2 _ ↦ .done _ (.inl (hstop z2 hz2 (.inl ⟨hl2.2.2.1, ?_⟩))), fun z2 hl2 _ _ ↦ ?_, fun z2 hl2 _ _ ↦ ?_, trivial⟩
    · rw [go_reg hl2 .rdi (.lit 8) (by decide +kernel) rfl]; show BitVec.ofNat 64 8 ≠ 0; decide
    · exact absurd h0 (of_decide_eq_false (zax.symm.trans hl2.2.1.2.1))
    · exact absurd h0 (of_decide_eq_false (zax.symm.trans hl2.2.1.2.1))
  · refine built_go E B2 [] (fun _ hb ↦ (nomatch hb)) yB hrs2 trivial .nil hpc2 rfl ⟨rfl, r14, r12, rbp, rbx, trivial⟩ (words B2)
      trivial trivial trivial trivial ⟨rfl, trivial, trivial, trivial⟩ hr2 ⟨fun z2 hl2 _ _ ↦ absurd (of_decide_eq_true (zax.symm.trans hl2.2.1.1)) h0, fun z2 hl2 hz2 hK2 ↦ ?_, fun z2 hl2 _ _ ↦ ?_, trivial⟩
    · obtain ⟨-, k2, -⟩ := hK2 (o := 8) (f' := openFrame) [(0, 56, 64), (0, 40, 48)] (by decide +kernel) (Nat.add_comm _ _) (by decide +kernel) (frame_writes (by decide +kernel))
      have B3 := B2.leaf (more' := []) hK2 (fun _ hb ↦ (nomatch hb)) [(0, 56, 64), (0, 40, 48)] (by decide +kernel) (by decide +kernel) (frame_writes (by decide +kernel)) (by decide +kernel) rfl (fun _ h ↦ h)
      have w32 := go_word hrs2 hl2 32 (.var 18) (n := (reg r.data .rax).toNat) (by decide +kernel) rfl
      have w48 := go_word hrs2 hl2 48 (.var 21) (n := a.μ) (by decide +kernel) (natW (by omega))
      have ws3 : ∀ w ∈ ringWords a e pt, OfrWord m0 w.1 w.2 z2.data := k2.words (by rfl) ws2
      have B4 : Built rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ2 ((reg r.data .rax, 32 * a.μ) :: own) [(reg r.data .rax, 32 * a.μ)] (activeTerms a) (openClaims a).2.1.toList (factorWords a e pt (reg r.data .rax)) z2.data :=
        ⟨{ B3.mid with more := fun w hw ↦ (List.mem_cons.mp hw).elim (fun e ↦ e ▸ w32) fun hw ↦ (List.mem_cons.mp hw).elim (fun e ↦ e ▸ w48) (ws3 w) }, B3.terms, B3.lanes⟩
      have h1 : AtFac rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ2 ((reg r.data .rax, 32 * a.μ) :: own) (reg r.data .rax) 0 z2.data :=
        ⟨B4, fun _ _ h ↦ absurd h (Nat.not_lt_zero _), go_reg hl2 .rax (.bin .add .W64 (.lit 2) (.var 18)) (by decide +kernel) ((addW _ _).trans (BitVec.add_comm _ _)), go_reg hl2 .rdx (.lit 0) (by decide +kernel) rfl, go_reg hl2 .r14 (.ptr 0 654) (by decide +kernel) (Blocks.ofr_ptr 646),
          go_reg hl2 .r12 (.var 19) (by decide +kernel) rfl, go_reg hl2 .rbp (.var 20) (by decide +kernel) rfl, fun _ ↦ go_reg hl2 .rcx (.var 22) (by decide +kernel) (by rw [Nat.mul_zero, off_zero]; rfl), go_reg hl2 .rbx (.lit 320) (by decide +kernel) rfl⟩
      have loop : ∀ n j, a.μ - j = n → j < a.μ → ∀ y, Reaches s0 y → y.pc = Host.addrOf (k + 3270) → AtFac rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ2 ((reg r.data .rax, 32 * a.μ) :: own) (reg r.data .rax) j y.data →
          Eventually (step1 Host.exe) (fun z ↦ Reaches s0 z ∧ z.pc = Host.addrOf (k + 3278) ∧ AtFac rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ2 ((reg r.data .rax, 32 * a.μ) :: own) (reg r.data .rax) a.μ z.data) y := fun n ↦ by
        induction n with
        | zero => exact fun j h1 h2 ↦ absurd h1 (by omega)
        | succ n ih =>
          intro j h1 h2 y hy hpy h
          refine (factor_step E h2 h hpy hy).bind fun z ⟨hz, hx, h'⟩ ↦ ?_
          rcases hx with ⟨hpz, he⟩ | ⟨hpz, hlt⟩
          · exact .done _ ⟨hz, hpz, he ▸ h'⟩
          · exact ih (j + 1) (by omega) hlt z hz hpz h'
      exact (loop _ 0 rfl (by omega) z2 hz2 hl2.2.2 h1).mono fun z ⟨hz, hpz, h⟩ ↦ .inr ⟨hz, hpz, σ2, _, _, hal 3 (by decide) (by omega), h⟩
    · exact absurd hl2.2.1.1 (by
        show (!CmpOp.eq.apply .W64 (BinOp.and.apply .W64 (BitVec.ofNat 64 a.μ) (BitVec.ofNat 64 a.μ)) (BitVec.ofNat 64 0)) ≠ false
        rw [z21]
        decide)

end

#guard_axioms ring_factors

end ProverAsm.Whir.Open.RingTerms
