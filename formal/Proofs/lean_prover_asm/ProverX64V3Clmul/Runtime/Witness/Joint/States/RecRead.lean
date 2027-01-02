module

public import ProverX64V3Clmul.Runtime.Witness.Joint.States.More
public import ProverX64V3Clmul.Runtime.Witness.Joint.States.RecImage
public import ProverAsm.Whir.Rec.OpenFirst.ReadAt
import ProverAsm.Commit.X64.Rows.Whole
import ProverAsm.Model.Merkle.Complete.Groups
import ProverAsm.Bus.X64.Kit
import ProverAsm.Heavy

/-!
# The openings of level 0 after `rows`, at a state with two threads

`read_at_two`: `ReadAt`, the cut at directive 3293 of the recursive prover with what the code after it reads, holds at a state that follows the one of `RecTwo.lean`. The library gave out three more blocks, for the
queries, the positions and the rows, and the frame has the words that the cut names.

- The queries are `5`, `3` and `5`: one comes twice, and they are not in order. The tree has no cut, so the positions are `3` and `5`, and the rows are two rows of eight words of the codeword of any stack (`In`).
- The held blocks are the queries', those of the commitment but the stack's, which the rounds free, and the proof's.

The state at directive 3244, of which the cut keeps the frame and the held blocks, is taken to be this state too. That the cut `AtQueried` holds there is not shown. The state is built, not reached by a run.
-/

namespace ProverAsm.Witness.RecTwo

open NativeRustcX64 LeanVM.Parameters LeanVM.Semantics LeanVM.Prover LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier XmssAsm.Witness ProverAsm.Runtime
open ProverAsm.Runtime.LibcWitness (HeapInv)
open ProverAsm.Runtime.LibcWitness.Two (End tbE pE wE)
open ProverAsm.Contract.Prove.EntryImage ProverAsm.Witness.ImageWindows ProverAsm.Witness.EntryProve ProverAsm.Witness.WarmProve ProverAsm.Witness.TwoState ProverAsm.Witness.HeapState
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64 ProverAsm.Contract.Whir
open ProverAsm.Contract.Prove.Cut
open ProverAsm.Whir.Rec.OpenFirst
open ProverAsm.Witness.Commit (Ent w usizeAt_of noWrap_of LayOk)
open ProverAsm.Contract.Commit (length_flatMap_toBytes)
open ProverAsm.Witness.EntryLoaded (nat_ofNat nat_add)
open ProverX64V3Clmul.Runtime.Witness.Joint (blocksAt nexts)

set_option maxRecDepth 100000

@[expose] public section

abbrev hQ : BitVec 64 := 0x10199ec0
abbrev hPos : BitVec 64 := 0x10199ef0
abbrev hRows : BitVec 64 := 0x10199f10
/-- The frame's start, RSP in the body. -/
abbrev rspB : BitVec 64 := 0x212FE180

/-- The sizes of the new blocks, and the blocks. -/
def newSizes : List Nat := [24, 16, 128]
def newBlocks : List (BitVec 64 × Nat) := [(hQ, 24), (hPos, 16), (hRows, 128)]

/-- The held blocks at directive 3244. -/
def ownQ : List (BitVec 64 × Nat) := [(hQ, 24), (hEv, 528), (hTb, 67584), (hNodes, 131040), (hCode, 131072), (hProof, 64)]

/-- The words of the `ProverData`, in order. -/
def dataW : List Nat := [0, 11, 8, 1, 1, 14, 16384, hCode.toNat, 16384, 66, hEv.toNat, 66, 11, hTb.toNat, 11, 4095, hNodes.toNat, 4095, 0, 2048, 8]

/-- The kept words of the frame, for one lane and three levels. The last of `recFixed`, the argument at 7824, is above the frame. -/
def fixedHead : List (Nat × Nat) :=
  [(368, 1), (536, (2 ^ 63 - 1) / 24), (672, 1), (680, 8), (728, 2), (736, 64), (832, 63), (920, 2), (928, 3), (2016, 512), (2024, 0), (2032, 0), (2040, 3), (2048, 2), (2056, 2048), (2584, 88), (2592, 0), (2600, 0),
    (2608, 2 ^ 64 - 1), (2624, 62), (2632, 2 ^ 64 - 1), (2640, 0), (280, 0x20060008), (2072, aConfig.toNat), (2080, aFolds.toNat), (2616, aQueries.toNat), (2648, aRates.toNat)]
/-- With the vector constants. -/
def fixedW : List (Nat × Nat) := fixedHead ++ (List.range 4).flatMap fun i ↦ [(2976 + 8 * i, 4), (3008 + 8 * i, 63), (3040 + 8 * i, 12), (3072 + 8 * i, 8)]

/-- The words that the opening wrote: the spans, the queries, the moved tree, the positions' and the rows' `Vec`s. Then the registers to restore. -/
def openW : List (Nat × Nat) :=
  [(400, 2), (432, 0), (2560, 0), (40, hQ.toNat), (1640, 4095), (1648, 0), (1656, 2048), (48, 0), (336, 2), (344, hPos.toNat), (352, 2), (256, 16), (264, hRows.toNat), (272, 16),
    (7768, 0), (7776, 0), (7784, 0), (7792, 0), (7800, 0), (7808, 0)]

/-- All words written. -/
def wsS : List (BitVec 64 × Nat) :=
  (fixedW ++ recWitnessWords.map (fun p ↦ (p.1, dataW.getD (p.2 / 8) 0)) ++ openW).map (fun p ↦ (off rspB p.1, p.2)) ++
    [(off hQ (8 * 0), 5), (off hQ (8 * 1), 3), (off hQ (8 * 2), 5), (off hPos (8 * 0), 3), (off hPos (8 * 1), 5)]

/-- The queries. -/
def qs3 : List Nat := [5, 3, 5]

/-- The data. -/
def esS (x : In) : List Ent := wsS.map (fun p ↦ (p.1, 8, w p.2)) ++ [(hRows, 128, (groupWords (ra x) qs3).flatMap K.toBytes)]

def layS : List (BitVec 64 × Nat) := wsS.map (fun p ↦ (p.1, 8)) ++ [(hRows, 128)]

/-- **The state at directive 3293**, in the memory `d`. -/
def mS (d : DataMem) : MachineData where
  regs := { rsp := 0x212FE180, rbp := 3, r14 := 8, r15 := 0x10199ef0, r12 := 2 }
  dmem := d
  fsBase := ProverAsm.Runtime.LibcWitness.modelTp

end

public section

/-! ## Numbers -/

theorem new_eq : blocksAt (nexts bump0 sizes) newSizes = newBlocks := by decide +kernel
theorem new_ok : (∀ n ∈ newSizes, 0 < n) ∧ nexts (nexts bump0 sizes) newSizes ≤ 0x1fffff00 := by decide +kernel
theorem layS_ok : LayOk layS := by decide +kernel
theorem wsS_lt : ∀ p ∈ wsS, p.2 < 2 ^ 64 := by decide +kernel
theorem layS_place : ∀ r ∈ layS, (0x212FE180 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ 0x21300008) ∨ ∃ b ∈ newBlocks, Within r b := by
  unfold Within
  decide +kernel
theorem ownQ_ok : (∀ b ∈ newBlocks ++ ownQ, b.1.toNat + b.2 ≤ 0x20000000 ∧ 0 < b.2 ∧ b ∈ newBlocks ++ blocks) ∧
    ([(hRows, 128), (hPos, 16)] ++ ownQ : List (BitVec 64 × Nat)).Pairwise fun b b' ↦ Apart b.1 b.2 b'.1 b'.2 := by
  unfold Apart
  decide +kernel
theorem ownQ_old : ∀ b ∈ [(hRows, 128), (hPos, 16)] ++ ownQ, b ∈ newBlocks ∨ b ∈ (taken ++ ofBasis) ++ [(hProof, 64)] := by decide +kernel

variable {x : In}

theorem lanes_one : (ra x).nLanes = 1 := by
  show x.stack.length / 1024 = 1
  rw [x.stack_len]

theorem leaves_eq : leaves (ra x) qs3 = [3, 5] := by
  have h : ∀ f, (⟨2 ^ 11, 0, f⟩ : ProverAsm.Model.Merkle.CutTree).groupPositions [5, 3, 5] = [3, 5] := fun f ↦ by
    have e : (⟨2 ^ 11, 0, f⟩ : ProverAsm.Model.Merkle.CutTree).groups [5, 3, 5] = [3, 5] := by
      have hs := ProverAsm.Model.Merkle.CutTree.groups_sorted ⟨2 ^ 11, 0, f⟩ [5, 3, 5]
      have hm : ∀ g, g ∈ (⟨2 ^ 11, 0, f⟩ : ProverAsm.Model.Merkle.CutTree).groups [5, 3, 5] ↔ g = 3 ∨ g = 5 := fun g ↦ by
        rw [ProverAsm.Model.Merkle.CutTree.mem_groups]
        simp only [List.mem_cons, List.not_mem_nil, or_false, Nat.shiftRight_zero, exists_eq_or_imp, exists_eq_left]
        omega
      generalize (⟨2 ^ 11, 0, f⟩ : ProverAsm.Model.Merkle.CutTree).groups [5, 3, 5] = l at hs hm
      have h3 := (hm 3).mpr (.inl rfl)
      have h5 := (hm 5).mpr (.inr rfl)
      rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩
      · cases h3
      · simp at h3 h5
        omega
      · have ha := (hm a).mp (by simp)
        have hb := (hm b).mp (by simp)
        have hl : a < b := by simpa using hs
        obtain rfl : a = 3 := by omega
        obtain rfl : b = 5 := by omega
        rfl
      · have ha := (hm a).mp (by simp)
        have hb := (hm b).mp (by simp)
        have hc := (hm c).mp (by simp)
        simp only [List.pairwise_cons, List.mem_cons, forall_eq_or_imp] at hs
        omega
    unfold ProverAsm.Model.Merkle.CutTree.groupPositions
    rw [e]
    rfl
  exact h _

theorem rows_len : (groupWords (ra x) qs3).length = 16 := by
  unfold groupWords
  rw [ProverAsm.Commit.X64.Rows.length_rowsOut, leaves_eq, lanes_one]
  rfl

theorem fixed_of {a : RecArgs} (h1 : a.nLanes = 1) (h2 : a.levels = ProverAsm.Witness.WhirPre.levels) (h3 : a.μ = 16) (h4 : a.ps = aPs) (h5 : a.config = aConfig) (h6 : a.configBufs = ⟨aRates, aFolds, aQueries⟩) :
    recFixed a = (fixedHead ++ [(7824, aPs.toNat)]) ++ (List.range 4).flatMap fun i ↦ [(2976 + 8 * i, 4), (3008 + 8 * i, 63), (3040 + 8 * i, 12), (3072 + 8 * i, 8)] := by
  unfold recFixed
  rw [h1, h2, h3, h4, h5, h6]
  decide +kernel

theorem fixed_eq : ∀ p ∈ recFixed (ra x), p ∈ fixedW ∨ p = (7824, aPs.toNat) := fun p hp ↦ by
  rw [fixed_of lanes_one rfl rfl rfl rfl rfl] at hp
  rcases List.mem_append.mp hp with hp | hp
  · exact (List.mem_append.mp hp).imp (List.mem_append_left _) List.mem_singleton.mp
  · exact .inl (List.mem_append_right _ hp)

theorem witness_words {d : DataMem} (hd : ∀ e ∈ esR x, HoldsAt d e.1 e.2.2) : ∀ p ∈ recWitnessWords, wordOf d (off aData p.2) 8 = dataW.getD (p.2 / 8) 0 := by
  have h : ∀ p ∈ recWitnessWords, (off aData p.2, dataW.getD (p.2 / 8) 0) ∈ wsR := by decide +kernel
  exact fun p hp ↦ wordW hd (h p hp)

theorem fr_at (d : DataMem) (o : Nat) : fr (mR d) o = off rspB o := by
  have h : rspOf (mR d) = 0x21300008 := rfl
  unfold fr
  rw [h]
  rfl

theorem rsp_eq (d : DataMem) : rspOf (mS d) = rspOf (mR d) - BitVec.ofNat 64 recFrame := by
  show (0x212FE180 : BitVec 64) = 0x21300008 - BitVec.ofNat 64 7816
  decide

theorem layS_eq : (esS x).map (fun e ↦ (e.1, e.2.1)) = layS := by
  unfold esS layS
  rw [List.map_append, List.map_map]
  rfl

theorem esS_len : ∀ e ∈ esS x, e.2.2.length = e.2.1 := fun e he ↦ by
  rcases List.mem_append.mp he with he | he
  · obtain ⟨p, -, rfl⟩ := List.mem_map.mp he
    exact NativeRustc.length_wordBytes _
  · obtain rfl := List.mem_singleton.mp he
    dsimp only
    rw [length_flatMap_toBytes, rows_len]

/-! ## The state -/

section
variable [Host] [End] {G C : Label → Nat} {σ : RtState} {d : DataMem} {S : Nat}

/-- **The state after the three allocations.** -/
theorem state_read (hF : HostFacts G C) (H : Grown G C σ d blocks) (hi : HeapInv σ d (nexts bump0 sizes)) :
    ∃ σ' d', Grown G C σ' d' (newBlocks ++ blocks) ∧ HeapInv σ' d' (nexts (nexts bump0 sizes) newSizes) ∧ Later σ σ' d d' newBlocks (esS x) ∧ ∀ e ∈ esS x, HoldsAt d' e.1 e.2.2 := by
  have h := H.more hF hi (ns := newSizes) (es := esS x) new_ok.1 new_ok.2 esS_len (by rw [layS_eq]; exact layS_ok) fun e he ↦ by
    rcases layS_place (e.1, e.2.1) (layS_eq (x := x) ▸ List.mem_map.mpr ⟨e, he, rfl⟩) with h | ⟨b, hb, h⟩
    · exact .inl ⟨Nat.le_trans (by decide) h.1, Nat.le_trans h.2 (by decide)⟩
    · exact .inr ⟨b, List.mem_append_left _ (new_eq ▸ hb), h⟩
  rw [new_eq] at h
  exact h

/-- **The cut at directive 3293 holds there**, with two threads. -/
theorem read_at_two {rt : Runtime} {σ' : RtState} {d' : DataMem} (hF : HostFacts G C) (hT : ThreadFacts C) (H : Grown G C σ d blocks) (H' : Grown G C σ' d' (newBlocks ++ blocks)) (L : Later σ σ' d d' newBlocks (esS x))
    (hd : ∀ e ∈ esR x, HoldsAt d e.1 e.2.2) (hd' : ∀ e ∈ esS x, HoldsAt d' e.1 e.2.2) (hi : rt.Inv σ' d') (hS : S ≤ 0xF0000) (hS' : recFrame ≤ S) :
    ReadAt rt S σ 2 pE wE (tbE 0) cellW (scW C) (ra x) (mR d) (mS d') ownQ hQ 24 qs3 0 σ' (scW C).lines hPos hRows 2 16 (mS d') := by
  have hs : StackAt (mR d) S 0x21210008 0x21300008 := stack_at hS
  have hfr : recFrame = 7816 := rfl
  have uS : ∀ {a : BitVec 64} {n : Nat}, (a, n) ∈ wsS → UsizeAt d' a n := fun {a n} h ↦
    usizeAt_of (hd' (a, 8, w n) (List.mem_append_left _ (List.mem_map.mpr ⟨_, h, rfl⟩))) (wsS_lt _ h)
  have wS : ∀ {o n : Nat}, (off rspB o, n) ∈ wsS → FrWord (mR d) o n (mS d') := fun h ↦ by
    unfold FrWord
    rw [fr_at]
    exact ProverAsm.Bus.X64.wordAt_of_usizeAt (uS h)
  have fW : ∀ p ∈ fixedW ++ recWitnessWords.map (fun p ↦ (p.1, dataW.getD (p.2 / 8) 0)) ++ openW, FrWord (mR d) p.1 p.2 (mS d') := fun p hp ↦ wS (List.mem_append_left _ (List.mem_map.mpr ⟨p, hp, rfl⟩))
  have oW : ∀ p ∈ openW, FrWord (mR d) p.1 p.2 (mS d') := fun p hp ↦ fW p (List.mem_append_right _ hp)
  have sub : ∀ b ∈ [(hRows, 128), (hPos, 16)] ++ ownQ, b ∈ newBlocks ++ ownQ := by decide +kernel
  have rW : ∀ p ∈ fixedW ++ recWitnessWords.map (fun p ↦ (p.1, dataW.getD (p.2 / 8) 0)) ++ openW, ProverAsm.Runtime.WordAt d' (off rspB p.1) 8 p.2 := fun p hp ↦
    ProverAsm.Bus.X64.wordAt_of_usizeAt (uS (List.mem_append_left _ (List.mem_map.mpr ⟨p, hp, rfl⟩)))
  have hkept : CallKept rt S σ 2 pE wE (tbE 0) cellW (scW C) recFrame ((ra x).owned ++ (ra x).psBufs.blocks) (ra x).ps (mR d) σ' (scW C).lines ([(hRows, 128), (hPos, 16)] ++ ownQ) (mS d') := by
    refine L.kept_call hF hT H H' hi rfl rfl hs (fun e he ↦ ?_) (by decide) (rsp_eq d') rfl (fun r hr ↦ ?_) (fun b hb hl ↦ ?_) ⟨fun b hb ↦ ?_, ownQ_ok.2, fun b hb ↦ ?_⟩ fun b hb ↦ ?_
    · refine (layS_place (e.1, e.2.1) (layS_eq (x := x) ▸ List.mem_map.mpr ⟨e, he, rfl⟩)).imp_left fun h q hq ↦ ?_
      dsimp only at h
      have h1 := (NativeRustcX64.Sym.inRange_iff (by omega)).mp hq
      refine (NativeRustcX64.Sym.inRange_iff (by rw [hs.sub]; omega)).mpr ?_
      rw [hs.sub]
      omega
    · have hw : ∀ {y : BitVec 64} (o : Nat), y = off rspB o → (off rspB o, 0) ∈ wsS → ProverAsm.Runtime.WordAt d' y 8 0 := fun o e h ↦ by
        rw [e]
        exact ProverAsm.Bus.X64.wordAt_of_usizeAt (uS h)
      have key : ∀ r ∈ pushed (mR d), ProverAsm.Runtime.WordAt d' r.2 8 0 ∧ reg (mR d) r.1 = 0 := by
        have e : pushed (mR d) = [(.rbx, 0x21300008 - 48#64), (.r12, 0x21300008 - 40#64), (.r13, 0x21300008 - 32#64), (.r14, 0x21300008 - 24#64), (.r15, 0x21300008 - 16#64), (.rbp, 0x21300008 - 8#64)] := rfl
        rw [e]
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨⟨hw 7768 (by decide) (by decide +kernel), rfl⟩, ⟨hw 7776 (by decide) (by decide +kernel), rfl⟩, ⟨hw 7784 (by decide) (by decide +kernel), rfl⟩, ⟨hw 7792 (by decide) (by decide +kernel), rfl⟩,
          ⟨hw 7800 (by decide) (by decide +kernel), rfl⟩, ⟨hw 7808 (by decide) (by decide +kernel), rfl⟩⟩
      obtain ⟨k1, k2⟩ := key r hr
      rw [k2]
      exact k1
    · refine (ownQ_old b hb).resolve_left fun hn ↦ ?_
      have h2 := (ownQ_ok.1 b (List.mem_append_left _ hn)).2.1
      have h3 := H.apart.1 b hl 0 h2
      exact h3 (L.from' b hn _ (ProverAsm.Runtime.inRange_add h2))
    · exact (H'.live b).2 (.inl (ownQ_ok.1 b (sub b hb)).2.2)
    · have h1 := (ownQ_ok.1 b (sub b hb)).1
      exact hs.off (by unfold NoWrap; omega) (.inl (by omega))
    · exact (ownQ_ok.1 b (sub b hb)).2.1
  have hpos : VecUsizesAt d' (fr (mR d) 336) hPos [3, 5] := by
    rw [fr_at]
    refine ⟨⟨2, uS (a := off rspB 336) (n := 2) (by decide +kernel), uS (a := off (off rspB 336) 8) (n := hPos.toNat) (by decide +kernel), uS (a := off (off rspB 336) 16) (n := 2) (by decide +kernel), by decide, by decide, by decide, by decide⟩,
      noWrap_of (by decide), fun i hi ↦ ?_⟩
    have hi : i < 2 := hi
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    exacts [uS (n := 3) (by decide +kernel), uS (n := 5) (by decide +kernel)]
  have hrows : VecKAt d' (fr (mR d) 256) hRows (groupWords (ra x) qs3) := by
    rw [fr_at]
    exact ⟨⟨16, uS (a := off rspB 256) (n := 16) (by decide +kernel), uS (a := off (off rspB 256) 8) (n := hRows.toNat) (by decide +kernel), by rw [rows_len]; exact uS (a := off (off rspB 256) 16) (n := 16) (by decide +kernel), by rw [rows_len],
      by decide, by decide, by decide⟩, noWrap_of (by rw [rows_len]; decide), hd' (hRows, 128, _) (List.mem_append_right _ List.mem_cons_self)⟩
  have harg : ProverAsm.Runtime.WordAt d' (off rspB 7824) 8 aPs.toNat := by
    have h1 : ProverAsm.Runtime.WordAt d (off rspB 7824) 8 aPs.toNat := ProverAsm.Bus.X64.wordAt_of_usizeAt (uW hd (a := off rspR 8) (n := aPs.toNat) (by decide +kernel))
    refine h1.of_agree fun i hi ↦ ?_
    have e : (off rspB 7824 + BitVec.ofNat 64 i).toNat = 0x21300010 + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, show (off rspB 7824).toNat = 0x21300010 by decide]
      omega
    refine L.same _ (fun ho ↦ free_own hF (.inl ⟨by omega, by omega⟩) (H.own (by omega) ho)) fun e' he hq ↦ ?_
    rcases layS_place (e'.1, e'.2.1) (layS_eq (x := x) ▸ List.mem_map.mpr ⟨e', he, rfl⟩) with h | ⟨b, hb, h2, h3⟩
    · dsimp only at h
      have := (NativeRustcX64.Sym.inRange_iff (by omega)).mp hq
      omega
    · have h4 := (ownQ_ok.1 b (List.mem_append_left _ hb)).1
      dsimp only at h2 h3
      have := (NativeRustcX64.Sym.inRange_iff (by omega)).mp hq
      omega
  have hdom : dom (ra x) = 11 := rfl
  have hcut : cutOf (dom (ra x)) = 0 := by rw [hdom]; decide
  have hrw : rowWordsOf (ra x).nLanes = 8 := by rw [lanes_one]; rfl
  refine {
    read := {
      since := ⟨hkept, fun _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl⟩
      words := {
        span := ⟨oW (400, 2) (by decide +kernel), oW (432, 0) (by decide +kernel)⟩
        value2 := oW (2560, 0) (by decide +kernel)
        queries := oW (40, hQ.toNat) (by decide +kernel)
        nodes := by
          rw [show (cutNodes (dom (ra x)) (cutOf (dom (ra x))) (committedWord (ra x).μ (ra x).ρ (ra x).stack)).length = 4095 from nodes_len _]
          exact oW (1640, 4095) (by decide +kernel)
        cut := by rw [hcut]; exact oW (1648, 0) (by decide +kernel)
        leaves := oW (1656, 2048) (by decide +kernel) }
      word48 := by rw [hcut]; exact oW (48, 0) (by decide +kernel)
      positions := ⟨by rw [leaves_eq]; exact hpos, by rw [fr_at]; exact uS (n := 2) (by decide +kernel)⟩
      rows := ⟨hrows, by rw [fr_at]; exact uS (n := 16) (by decide +kernel)⟩
      rbp := rfl
      r14 := by rw [hrw]; rfl
      r15 := rfl
      r12 := by rw [leaves_eq]; rfl }
    fixed := {
      rsp := rsp_eq d'
      words := fun p hp ↦ (fixed_eq p hp).elim (fun h ↦ rW p (List.mem_append_left _ (List.mem_append_left _ h))) fun h ↦ h ▸ harg
      witness := fun p hp ↦ by
        have h : wordOf (mR d).dmem (off (ra x).data p.2) 8 = dataW.getD (p.2 / 8) 0 := witness_words hd p hp
        rw [h]
        exact rW (p.1, dataW.getD (p.2 / 8) 0) (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨p, hp, rfl⟩))) }
    queries := ⟨List.mem_cons_self, by decide, ⟨noWrap_of (by decide), fun i hi ↦ by
      have hi : i < 3 := hi
      obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      exacts [uS (n := 5) (by decide +kernel), uS (n := 3) (by decide +kernel), uS (n := 5) (by decide +kernel)]⟩, by decide⟩
    some := List.cons_ne_nil _ _
    few := by decide
    range := by rw [hdom]; decide
    opened := fun b hb ↦ ?_ }
  unfold RecArgs.openedBlocks at hb
  rw [show (ra x).taken (mR d).dmem = taken from taken_eq hd] at hb
  have h0 : wordOf (mR d).dmem (ra x).data 8 = 0 := wordW hd (a := aData) (by decide +kernel)
  rw [h0] at hb
  have h1 : ∀ b ∈ taken, b.1 ≠ hStack → b ∈ ownQ := by decide +kernel
  have h2 := List.mem_filter.mp hb
  have h3 : b.1 ≠ (ra x).stackBuf := by simpa using h2.2
  exact h1 b h2.1 h3

end

end

#guard_axioms state_read
#guard_axioms read_at_two

end ProverAsm.Witness.RecTwo
