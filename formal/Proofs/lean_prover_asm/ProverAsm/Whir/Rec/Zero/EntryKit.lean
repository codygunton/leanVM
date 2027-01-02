module

public import ProverAsm.Whir.Rec.Zero.States
public import ProverAsm.Whir.Rec.Zero.SetupKit
public import ProverAsm.Whir.Open.Entry
public import ProverAsm.Whir.Open.Walk
public import Elf.X64.Sym.Div
import ProverAsm.Whir.Rec.Kit.Arg
import ProverAsm.Whir.Rec.Kit.OpenedZero
import ProverAsm.Whir.Rec.Rounds.State
import ProverAsm.Model.Whir.Recursive.LevelFacts
import ProverAsm.Model.Whir.StackOpen.Weight
import ProverAsm.Model.Whir.StackOpen.OpenEq
import ProverAsm.Bus.X64.Kit
import ProverAsm.Heavy

/-!
# What the recursive prover's entry finds (x86-64)

- `Nums`: the sizes of the call, from `RecEntry` and `RecShape`.
- `args_read`, `args_apart`: the regions of the arguments that the code reads first. `arg_words`: their words.
- `own_entry`: the blocks that the cuts of level `0` follow are live at the entry, apart and the call's.
- `div_regs`: a division, which keeps all registers but RAX and RDX.
-/

namespace ProverAsm.Whir.Rec.Zero

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64 ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Rec.Commit ProverAsm.Whir.Rec.Weights
open ProverAsm.Bus.X64 (wordAt_of_usizeAt)
open LeanVM.Parameters LeanVM.Protocol.KeccakHash LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Prover

set_option linter.unusedSectionVars false

@[expose] public section

/-- **The sizes of the call.** -/
structure Nums (a : RecArgs) : Prop where
  mu : 16 ≤ a.μ ∧ a.μ < 31
  rate : 1 ≤ a.ρ ∧ a.ρ < 5
  head : ∃ q rest, a.levels = ⟨6, a.ρ, q⟩ :: rest
  levels : a.levels.length ≤ 64
  lanes : 1 ≤ a.nLanes ∧ a.nLanes < 65
  len : a.stack.length = a.nLanes * 2 ^ (a.μ - 6)
  laneVars : a.B.terms.laneVars = a.μ - 6
  lowVars : a.B.terms.lowVars = 10
  rings : a.B.terms.rings.length = 1
  terms : a.nTerms = a.B.terms.ranges.length + 192
  few : a.B.terms.ranges.length < 2 ^ 58
  rows : a.B.a.size = 64 * a.nTerms

/-- The regions of the arguments that the code reads before its frame is set up. -/
def argRegs (a : RecArgs) : List (BitVec 64 × Nat) := [(a.stackVec, 24), (a.basis, 160), (a.data, 168), (a.config, 64), (a.configBufs.rates, 8), (a.configBufs.folds, 8)]

end

public section

theorem off_off (p : BitVec 64) (x y : Nat) : off (off p x) y = off p (x + y) := by simp only [off, BitVec.add_assoc, ← BitVec.ofNat_add]

theorem off_zero (p : BitVec 64) : off p 0 = p := BitVec.add_zero p

/-- A part of each of two regions. -/
theorem apart_mono {p q : BitVec 64} {n n' k k' : Nat} (h : Apart p n q n') (hk : k ≤ n) (hk' : k' ≤ n') : Apart p k q k' := by unfold Apart at *; omega

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W : Array E} {m0 : MachineData}

theorem nums (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hB : RecShape a) : Nums a := by
  obtain ⟨-, -, -, -, -, -, -, hl, -, -, -, h1, h2, h3, -⟩ := hE.pre
  obtain ⟨r1, r2, r3⟩ := ProverAsm.Model.Whir.Recursive.ladder_range hl
  obtain ⟨q, rest, hh⟩ := ProverAsm.Model.Whir.StackOpen.ladder_head _ _ _ hl
  have h16 : 16 ≤ a.μ := by
    unfold Whir.ladder at hl
    split at hl
    · rename_i hadm
      exact hadm.1
    · cases hl
  obtain ⟨⟨s1, s2, -, -, -, ⟨r, s5, -⟩, -, s7⟩, layout, point, claims, ⟨lam, wts, hB, hlam, -, -⟩, -, -⟩ := hB
  obtain ⟨-, t2, t3⟩ := ProverAsm.Model.Whir.StackOpen.initialBasis_shape a.stack.toArray a.μ (a.μ - 6) (claims.map (ProverAsm.Model.Whir.StackOpen.toPoint a.μ)) lam
    (ProverAsm.Model.Whir.StackOpen.ringOffset a.μ layout) wts (Nat.sub_le _ _) (by rw [hlam, List.length_map])
  rw [← hB] at t2 t3
  have hr : a.B.terms.rings.length = 1 := by rw [s5]; rfl
  refine ⟨⟨h16, r1⟩, ⟨r2, r3⟩, ⟨q, rest, hh⟩, ProverAsm.Model.Whir.Recursive.ladder_length hl, ⟨h2, by omega⟩, h1, s2, s1, hr, ?_, s7, ?_⟩
  · show a.B.terms.ranges.length + 192 * a.B.terms.rings.length = _
    rw [hr]
  · rw [t3, ← t2, show a.μ - (a.μ - 6) = 6 by omega]
    rfl

/-- The entry's regions are regions of the arguments. -/
theorem argRegs_sub (hL : 0 < a.levels.length) : ∀ r ∈ argRegs a, ∃ r' ∈ a.regions.tail, r.1 = r'.1 ∧ r.2 ≤ r'.2 := fun r hr ↦ by
  simp only [argRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
  have h8 : 8 ≤ 8 * a.levels.length := by omega
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, by simp [RecArgs.regions], rfl, Nat.le_refl _⟩
  · exact ⟨(a.basis, basisBytes), by simp [RecArgs.regions], rfl, Nat.le_refl _⟩
  · exact ⟨(a.data, proverDataBytes), by simp [RecArgs.regions], rfl, Nat.le_refl _⟩
  · exact ⟨(a.config, whirConfigBytes), by simp [RecArgs.regions], rfl, Nat.le_refl _⟩
  · exact ⟨(a.configBufs.rates, 8 * a.levels.length), by simp [RecArgs.regions, ConfigBufs.regions], rfl, h8⟩
  · exact ⟨(a.configBufs.folds, 8 * a.levels.length), by simp [RecArgs.regions, ConfigBufs.regions], rfl, h8⟩

/-- **The entry's regions are pairwise apart.** -/
theorem args_apart (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hL : 0 < a.levels.length) : (argRegs a).Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hreg, -⟩ := hE.pre
  have h := hreg.2
  rw [List.append_assoc, List.pairwise_append] at h
  have h := h.1
  have h8 : 8 ≤ 8 * a.levels.length := by omega
  simp only [RecArgs.regions, ConfigBufs.regions, List.cons_append, List.nil_append, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h
  simp only [argRegs, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true]
  obtain ⟨-, ⟨a1, -, a3, a4, a5, a6, -⟩, ⟨b1, b2, b3, b4, b5, b6⟩, -, ⟨c1, c2, c3, c4⟩, ⟨d1, d2, d3⟩, ⟨e1, e2⟩, -⟩ := h
  have L := Nat.le_refl
  exact ⟨⟨a1, a3, a4, apart_mono a5 (L _) h8, apart_mono a6 (L _) h8⟩, ⟨b2, b3, apart_mono b4 (L _) h8, apart_mono b5 (L _) h8⟩, ⟨c1, apart_mono c2 (L _) h8, apart_mono c3 (L _) h8⟩,
    ⟨apart_mono d1 (L _) h8, apart_mono d2 (L _) h8⟩, apart_mono e1 h8 h8, fun _ h ↦ h.elim⟩

/-- **A region of the arguments that the code reads**: at the entry, and at each cut, where its words are those of the entry. -/
theorem args_read (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) {r r' : BitVec 64 × Nat} (hr : r' ∈ a.regions.tail) (h1 : r.1 = r'.1) (h2 : r.2 ≤ r'.2) (h0 : 0 < r.2)
    (hm : Mapped m0.dmem r.1 r.2) : ProverAsm.Whir.Open.Seen S m0 8 m0.dmem r ∧
      ∀ {m : MachineData} {σ' : RtState} {lines' : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} {f : Nat}, CallKept rt S σ T pool wp tb cell sc f (a.owned ++ a.psBufs.blocks) a.ps m0 σ' lines' own m →
        ReadOk S 8 m0 m.dmem r ∧ ∀ {o v : Nat}, o + 8 ≤ r.2 → WordAt m0.dmem (off r.1 o) 8 v → WordAt m.dmem (off r.1 o) 8 v := by
  obtain ⟨hrt, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hreg, -⟩ := hE.pre
  have hr' : r' ∈ a.regions ++ a.owned ++ a.psBufs.blocks := List.mem_append_left _ (List.mem_append_left _ (List.mem_of_mem_tail hr))
  have h3 := hreg.1 r' hr'
  have hw' := h3.1.1
  have hw : NoWrap r.1 r.2 := by unfold NoWrap at hw' ⊢; rw [h1]; omega
  have hin : ∀ q, InRange r.1 r.2 q → InRange r'.1 r'.2 q := fun q hq ↦ by rw [h1] at hq; exact Nat.lt_of_lt_of_le hq h2
  have hst : ∀ q, InRange r.1 r.2 q → ¬ scratchRet m0 S q := fun q hq ↦ Fragment.not_scratchRet_of_offStack hrt.1 h3.1 (hin q hq)
  have harg : ∀ q, InRange (off (rspOf m0) 8) 8 q → ¬ InRange r.1 r.2 q := fun q hq h ↦ (hE.arg.2.2 q hq).2.1 (by
    obtain ⟨r1, h4, h5⟩ : InRegions (a.regions ++ a.owned ++ a.psBufs.blocks) q := ⟨r', hr', hin q h⟩
    exact ⟨r1, by simp only [List.mem_append] at h4 ⊢; rcases h4 with (h4 | h4) | h4 <;> simp [h4], h5⟩)
  refine ⟨⟨h0, hw, hm, hst, fun i hi h ↦ harg _ (inRange_lt' hi) h⟩, fun {m σ' lines' own f} hk ↦ ⟨⟨h0, hw, fun i hi ↦ ?_, fun q hq ↦ ⟨hst q hq, fun h ↦ harg q h hq⟩⟩, fun {o v} ho hw ↦ hw.of_agree fun i hi ↦ ?_⟩⟩
  · rw [arg_keep hE hk hr (hm i hi) (hin _ (inRange_lt' hi))]
    exact hm i hi
  · refine arg_keep hE hk hr (hw.1 i hi) (hin _ ?_)
    rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact inRange_lt' (by omega)

omit [Kraken.Labels] in
/-- A word, as the number that is there. -/
theorem word_here {d : DataMem} {p : BitVec 64} (h : Mapped d p 8) : WordAt d p 8 (BitVec.ofNat 64 (wordOf d p 8)).toNat := by
  rw [nat64 (wordOf_lt _ _)]
  exact ⟨h, rfl⟩

omit [Kraken.Labels] in
theorem usize_w {d : DataMem} {p : BitVec 64} {n : Nat} (h : UsizeAt d p n) : WordAt d p 8 (BitVec.ofNat 64 n).toNat := by
  rw [nat64 h.1]
  exact wordAt_of_usizeAt h

omit [Kraken.Labels] in
theorem vecOf_words {α : Type} {d : DataMem} {p q : BitVec 64} {size align : Nat} {elem : BitVec 64 → α → Prop} {xs : List α} (h : VecOfAt d p q size align elem xs) : ∀ j < 3, Mapped d (off p (8 * j)) 8 := fun j hj ↦ by
  obtain ⟨⟨cap, h0, -⟩, h1, h2, -⟩ := h
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
  · rw [show off p (8 * 0) = p from off_zero p]; exact (wordAt_of_usizeAt h0).1
  · exact (wordAt_of_usizeAt h1).1
  · exact (wordAt_of_usizeAt h2).1

/-- **The words of the arguments** at the entry. -/
structure ArgWords (a : RecArgs) (d : DataMem) : Prop where
  rates : WordAt d (off a.config 8) 8 a.configBufs.rates.toNat
  lenR : WordAt d (off a.config 16) 8 (BitVec.ofNat 64 a.levels.length).toNat
  folds : WordAt d (off a.config 32) 8 a.configBufs.folds.toNat
  lenF : WordAt d (off a.config 40) 8 (BitVec.ofNat 64 a.levels.length).toNat
  rate : WordAt d a.configBufs.rates 8 (BitVec.ofNat 64 a.ρ).toNat
  fold : WordAt d a.configBufs.folds 8 (BitVec.ofNat 64 6).toNat
  cap : WordAt d a.stackVec 8 (BitVec.ofNat 64 (wordOf d a.stackVec 8)).toNat
  buf : WordAt d (off a.stackVec 8) 8 a.stackBuf.toNat
  len : WordAt d (off a.stackVec 16) 8 (BitVec.ofNat 64 a.stack.length).toNat
  tag : WordAt d a.data 8 (BitVec.ofNat 64 (wordOf d a.data 8)).toNat
  height : WordAt d (off a.data 8) 8 (BitVec.ofNat 64 (a.μ - 6 + a.ρ)).toNat
  row : WordAt d (off a.data 16) 8 (BitVec.ofNat 64 (ProverAsm.Statement.Commit.X64.rowWordsOf a.nLanes)).toNat
  row' : WordAt d (off a.data 160) 8 (BitVec.ofNat 64 (ProverAsm.Statement.Commit.X64.rowWordsOf a.nLanes)).toNat
  basis : ∀ j < 20, WordAt d (off a.basis (8 * j)) 8 (BitVec.ofNat 64 (wordOf d (off a.basis (8 * j)) 8)).toNat
  lenA : wordOf d (off a.basis 16) 8 = a.B.a.size ∧ a.B.a.size < 2 ^ 64
  ranges : wordOf d (off a.basis 64) 8 = a.B.terms.ranges.length
  rings : wordOf d (off a.basis 112) 8 = a.B.terms.rings.length
  lane : wordOf d (off a.basis 144) 8 = a.B.terms.laneVars
  low : wordOf d (off a.basis 152) 8 = a.B.terms.lowVars
  config : Mapped d a.config 64
  stack : Mapped d a.stackVec 24
  basisMap : Mapped d a.basis 160

/-- The argument on the stack. -/
theorem stack_word (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) : WordAt m0.dmem (off (rspOf m0) 8) 8 a.ps.toNat := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ha, -, hm, -⟩ := hE.pre
  exact ⟨hm, ha⟩

/-- **The transcript at the entry.** -/
theorem state_entry (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) : ProverStateAt m0.dmem a.ps a.sponge a.proof a.openings a.psBufs ∧ ProverAsm.Model.Transcript.Holds (transcriptState a.sponge a.proof a.openings).fs a.sponge := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := hE.pre
  obtain ⟨⟨_, hS, -⟩, -⟩ := id h
  exact ⟨h, rfl, rfl, hS.1, rfl⟩

theorem arg_words (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hN : Nums a) : ArgWords a m0.dmem := by
  obtain ⟨-, -, -, -, -, -, hc, -, -, -, hs, -, -, -, -, hb, -, -, -, hd, -⟩ := hE.pre
  obtain ⟨q, rest, hh⟩ := hN.head
  have hL : 0 < a.levels.length := by rw [hh]; exact Nat.succ_pos _
  obtain ⟨⟨⟨_, x1, x2, x3, -⟩, x4⟩, ⟨⟨_, y1, y2, y3, -⟩, y4⟩, z1, z2, -⟩ := hc
  rw [List.length_map] at x3 y3
  rw [off_off] at y2 y3
  have x5 := x4.2 0 (by rw [List.length_map]; exact hL)
  have y5 := y4.2 0 (by rw [List.length_map]; exact hL)
  simp only [hh, List.map_cons, List.getElem_cons_zero, Nat.mul_zero, off_zero] at x5 y5
  obtain ⟨⟨_, v1, v2, v3, -⟩, -⟩ := hs
  obtain ⟨⟨d1, d2, -⟩, -, -, d3⟩ := hd
  obtain ⟨⟨_, b1⟩, ⟨_, t1⟩, ⟨_, t2⟩, ⟨_, t3⟩, ⟨_, t4⟩, ⟨_, t5⟩, t6, t7⟩ := hb
  rw [off_off] at t2 t3 t4 t5 t6 t7
  have uw : ∀ {p : BitVec 64} {n : Nat}, UsizeAt m0.dmem p n → wordOf m0.dmem p 8 = n := fun h ↦ (wordAt_of_usizeAt h).2
  have hbm : ∀ j < 20, Mapped m0.dmem (off a.basis (8 * j)) 8 := fun j hj ↦ by
    have hv : ∀ {β : Type} {p q : BitVec 64} {size align : Nat} {elem : BitVec 64 → β → Prop} {xs : List β} (k : Nat), VecOfAt m0.dmem (off a.basis (8 * k)) q size align elem xs → k ≤ j → j < k + 3 → Mapped m0.dmem (off a.basis (8 * j)) 8 := fun k h h1 h2 ↦ by
      have := vecOf_words h (j - k) (by omega)
      rwa [off_off, show 8 * k + 8 * (j - k) = 8 * j by omega] at this
    rcases (by omega : j < 3 ∨ (3 ≤ j ∧ j < 6) ∨ (6 ≤ j ∧ j < 9) ∨ (9 ≤ j ∧ j < 12) ∨ (12 ≤ j ∧ j < 15) ∨ (15 ≤ j ∧ j < 18) ∨ j = 18 ∨ j = 19) with h | h | h | h | h | h | rfl | rfl
    · exact vecOf_words b1 j h
    · exact hv (p := 0) 3 t1 h.1 h.2
    · exact hv (p := 0) 6 t2 h.1 h.2
    · exact hv (p := 0) 9 t3 h.1 h.2
    · exact hv (p := 0) 12 t4 h.1 h.2
    · exact hv (p := 0) 15 t5 h.1 h.2
    · exact (wordAt_of_usizeAt t6).1
    · exact (wordAt_of_usizeAt t7).1
  have t22 := t2.2.2.1
  have t42 := t4.2.2.1
  rw [off_off] at t22 t42
  have mw : ∀ {p : BitVec 64} {n : Nat}, UsizeAt m0.dmem p n → Mapped m0.dmem p 8 := fun h ↦ (wordAt_of_usizeAt h).1
  refine ⟨wordAt_of_usizeAt x2, usize_w x3, wordAt_of_usizeAt y2, usize_w y3, usize_w x5, usize_w y5, word_here (mw v1), wordAt_of_usizeAt v2, usize_w v3, word_here ?_, usize_w d1, usize_w d2, usize_w d3, fun j hj ↦ word_here (hbm j hj),
    ⟨(uw b1.2.2.1).trans (Array.length_toList ..), by have := b1.2.2.1.1; rwa [Array.length_toList] at this⟩, uw t22, uw t42, uw t6, uw t7, ?_, ?_,
    mapped_words (n := 20) fun j hj ↦ ⟨_, ProverAsm.Bus.X64.usizeAt_of_wordAt (word_here (hbm j hj)) (BitVec.isLt _)⟩⟩
  · exact fun i hi ↦ hE.dataMap i (by show i < 168; omega)
  · refine mapped_words (n := 8) fun j hj ↦ ?_
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨_, by rw [off_zero]; exact x1⟩
    · exact ⟨_, x2⟩
    · exact ⟨_, x3⟩
    · exact ⟨_, y1⟩
    · exact ⟨_, y2⟩
    · exact ⟨_, y3⟩
    · exact ⟨_, z1⟩
    · exact ⟨_, z2⟩
  · refine mapped_words (n := 3) fun j hj ↦ ?_
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
    · exact ⟨_, by rw [off_zero]; exact v1⟩
    · exact ⟨_, v2⟩
    · exact ⟨_, v3⟩

/-- **The blocks that the cuts follow** are the call's, and no two are one. -/
theorem own_entry (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hT : BasisTaken a m0.dmem) :
    (∀ b ∈ blkAt m0.dmem a.basis 24 ++ (stayBlocks a m0.dmem ++ a.psBufs.blocks), b ∈ a.owned ++ a.psBufs.blocks) ∧ (blkAt m0.dmem a.basis 24 ++ (stayBlocks a m0.dmem ++ a.psBufs.blocks)).Nodup ∧
      (a.owned ++ a.psBufs.blocks).Pairwise fun b b' ↦ Apart b.1 b.2 b'.1 b'.2 := by
  obtain ⟨hrt, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hlo, hlp, hreg, -⟩ := hE.pre
  have hpw : (a.owned ++ a.psBufs.blocks).Pairwise fun b b' ↦ Apart b.1 b.2 b'.1 b'.2 := by
    have := hreg.2
    rw [List.append_assoc] at this
    exact (List.pairwise_append.mp this).2.1
  have hst : ∀ b ∈ blkAt m0.dmem a.basis 24 ++ stayBlocks a m0.dmem, b ∈ a.owned := fun b hb ↦ by
    rcases List.mem_append.mp hb with hb | hb
    · exact hT.owned b (List.mem_append_left _ hb)
    · rcases List.mem_append.mp hb with hb | hb
      · exact hE.taken b hb
      · exact hT.owned b (List.mem_append_right _ hb)
  have hpos : ∀ b ∈ a.owned ++ a.psBufs.blocks, 0 < b.2 ∧ NoWrap b.1 b.2 := fun b hb ↦ by
    have := hrt.2.2.1.2.2 b ((List.mem_append.mp hb).elim (hlo b) (hlp b))
    exact ⟨this.2.2.2.2.1, this.2.1⟩
  have hne : ∀ b b' : BitVec 64 × Nat, 0 < b.2 → NoWrap b.1 b.2 → Apart b.1 b.2 b'.1 b'.2 → b ≠ b' := fun b b' h1 h2 h3 h ↦ by subst h; unfold Apart at h3; omega
  refine ⟨fun b hb ↦ ?_, ?_, hpw⟩
  · rw [← List.append_assoc] at hb
    exact (List.mem_append.mp hb).elim (fun h ↦ List.mem_append_left _ (hst b h)) (List.mem_append_right _)
  · rw [← List.append_assoc]
    refine List.nodup_append.mpr ⟨List.Nodup.of_map _ hT.apart, ?_, fun b hb b' hb' ↦ ?_⟩
    · exact ((List.pairwise_append.mp hpw).2.1).imp_of_mem fun h1 _ h3 ↦ hne _ _ (hpos _ (List.mem_append_right _ h1)).1 (hpos _ (List.mem_append_right _ h1)).2 h3
    · have h1 := hpos _ (List.mem_append_left _ (hst b hb))
      exact hne _ _ h1.1 h1.2 ((List.pairwise_append.mp hpw).2.2 b (hst b hb) b' hb')

end

section
variable [Host] {k i : Nat} {s0 st : MachineState} {R : MachineState → Prop}

/-- **A division** of the code at directive `i`: RAX the quotient, RDX the rest, all else kept. -/
theorem div_regs (hp : Placed recCode k) {w : Width} (hw : w = .W32 ∨ w = .W64) {r : Reg64} (hi : recCode[i]? = some (divDir w r)) (hpc : st.pc = Host.addrOf (k + i)) (hdx : reg st.data .rdx = 0)
    (hne : low w (reg st.data r) ≠ 0) (hr : Reaches s0 st) (cont : ∀ st', st'.pc = Host.addrOf (k + (i + 1)) → st'.data.dmem = st.data.dmem → st'.data.df = st.data.df → (∀ r, r ≠ .rax → r ≠ .rdx → reg st'.data r = reg st.data r) →
      reg st'.data .rax = udivW w (reg st.data .rax) (reg st.data r) → reg st'.data .rdx = umodW w (reg st.data .rax) (reg st.data r) → Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  obtain ⟨m, pc⟩ := st
  change pc = _ at hpc
  subst hpc
  let qr : Nat → BitVec 64 := fun j ↦ if j = 0 then udivW w (reg m .rax) (reg m r) else umodW w (reg m .rax) (reg m r)
  have hm : Match (Env.ofMachine m [] qr 0) (init []) m := match_ofMachine trivial trivial trivial trivial trivial
  have h := step_div hw (i := 0) (j := 1) (placed_infix hp hi) hm (by rw [show m.regs.get64 .rdx = 0 from hdx]; rcases hw with rfl | rfl <;> rfl) hne rfl rfl
  refine (eventually_reaches h).bind fun s ⟨⟨h1, h2⟩, hr'⟩ ↦ ?_
  have hk : ∀ r, r ≠ .rax → r ≠ .rdx → (afterDiv 0 1 (init [])).reg r = some (.reg r) := by intro r; cases r <;> decide
  exact cont s h1 (h2.dmem_eq (Env.wf_nil _ _ _) rfl) h2.df (fun r h3 h4 ↦ h2.regs r _ (hk r h3 h4)) (h2.regs .rax (.var 0) rfl) (h2.regs .rdx (.var 1) rfl) (hr.trans hr')

end

#guard_axioms arg_words
#guard_axioms own_entry
#guard_axioms div_regs

end

end ProverAsm.Whir.Rec.Zero
