module

public import ProverX64V3Clmul.Runtime.Witness.Joint.States.RecCut.Entry
public import ProverX64V3Clmul.Runtime.Witness.Joint.States.RecMid
public import ProverAsm.Whir.Rec.OpenFirst.Stay
import ProverAsm.Model.Merkle.Complete.Groups
import ProverAsm.Whir.Rec.OpenFirst.FillModel
import ProverAsm.Bus.X64.Kit
import ProverAsm.Heavy

/-!
# The openings of level 0 of a cut tree, before the local tree, at a state with two threads

`groups_at_cut`: `GroupsAt`, the cut at directive 3557 of the recursive prover, holds at a state that follows the one of `Entry.lean`, and with it `OpenCx`. The queries are `5`, `100` and `3`, so the opened groups are `0` and `6`, of
16 leaves each.

`Ok`, `mid_state`, `mid_kept`, `mid_word`, `mid_fixed` and `mid_cx` are for any cut in the middle, as in `RecMid.lean`. The state at directive 3244 is taken to be this state too. The state is built, not reached by a run.
-/

namespace ProverAsm.Witness.RecCut

open NativeRustcX64 LeanVM.Parameters LeanVM.Semantics LeanVM.Prover LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier XmssAsm.Witness ProverAsm.Runtime
open ProverAsm.Runtime.LibcWitness (HeapInv)
open ProverAsm.Runtime.LibcWitness.Two (End tbE pE wE)
open ProverAsm.Contract.Prove.EntryImage ProverAsm.Witness.ImageWindows ProverAsm.Witness.EntryProve ProverAsm.Witness.WarmProve ProverAsm.Witness.TwoState ProverAsm.Witness.HeapState
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64 ProverAsm.Contract.Whir
open ProverAsm.Contract.Prove.Cut
open ProverAsm.Whir.Rec.OpenFirst
open ProverAsm.Witness.Commit (Ent w usizeAt_of noWrap_of LayOk)
open ProverX64V3Clmul.Runtime.Witness.Joint (blocksAt nexts)

open ProverAsm.Contract.Commit (length_flatMap_toBytes)
open ProverAsm.Witness.RecTwo (In MidData aPs aStackVec aData aConfig aRates aFolds aQueries aBasis aTarget rspR mR rspB fr_at rsp_eq stack_at MidData.es_lay)

set_option maxRecDepth 100000
set_option linter.unusedSectionVars false

@[expose] public section

abbrev hQ : BitVec 64 := 0x1019f740
abbrev hPos : BitVec 64 := 0x1019f770
abbrev hRows : BitVec 64 := 0x1019f880
abbrev hVals : BitVec 64 := 0x101a0090
abbrev hGroups : BitVec 64 := 0x101a12a0

/-- The held blocks at directive 3244. -/
def ownQ : List (BitVec 64 × Nat) := [(hQ, 24), (hEv, 624), (hTb, 73728), (hNodes, 16352), (hCode, 262144), (hProof, 64)]

/-- The queries, the opened groups and their leaves. -/
def qs3 : List Nat := [5, 100, 3]
def gs3 : List Nat := [0, 6]
def ls3 : List Nat := List.range' 0 16 ++ List.range' 96 16

/-- The words of the `ProverData`, in order. -/
def dataW : List Nat := [0, 12, 8, 2, 2, 14, 32768, hCode.toNat, 32768, 78, hEv.toNat, 78, 12, hTb.toNat, 12, 511, hNodes.toNat, 511, 4, 4096, 8]

/-- The kept words of the frame, for one lane and three levels. The last of `recFixed`, the argument at 7824, is above the frame. -/
def fixedHead : List (Nat × Nat) :=
  [(368, 1), (536, (2 ^ 63 - 1) / 24), (672, 1), (680, 8), (728, 2), (736, 64), (832, 63), (920, 2), (928, 3), (2016, 512), (2024, 0), (2032, 0), (2040, 3), (2048, 2), (2056, 4096), (2584, 88), (2592, 0), (2600, 0),
    (2608, 2 ^ 64 - 1), (2624, 62), (2632, 2 ^ 64 - 1), (2640, 0), (280, 0x20060008), (2072, aConfig.toNat), (2080, aFolds.toNat), (2616, aQueries.toNat), (2648, aRates.toNat)]
/-- With the vector constants. -/
def fixedW : List (Nat × Nat) := fixedHead ++ (List.range 4).flatMap fun i ↦ [(2976 + 8 * i, 4), (3008 + 8 * i, 63), (3040 + 8 * i, 12), (3072 + 8 * i, 8)]

/-- The words of the frame besides. The last six are the registers to restore. -/
def groupsW : List (Nat × Nat) :=
  [(400, 2), (432, 0), (2560, 0), (1640, 511), (1656, 4096), (336, 32), (344, hPos.toNat), (352, 32), (256, 256), (264, hRows.toNat), (272, 256), (136, 192), (144, hVals.toNat), (152, 192), (80, 3),
    (792, 4), (200, hGroups.toNat), (248, 2), (48, 4), (40, hQ.toNat), (224, hRows.toNat), (560, 256), (16, 8), (440, 32), (7768, 0), (7776, 0), (7784, 0), (7792, 0), (7800, 0), (7808, 0)]

/-- A list of numbers at `p`. -/
def listAt (p : BitVec 64) (xs : List Nat) : List (BitVec 64 × Nat) := (List.range xs.length).map fun i ↦ (off p (8 * i), xs.getD i 0)

/-- What a kernel computation checks. -/
structure Ok (K : MidData) : Prop where
  blocks : blocksAt (nexts bump0 RecCut.sizes) K.sizes = K.blocks
  sizes : (∀ n ∈ K.sizes, 0 < n) ∧ nexts (nexts bump0 RecCut.sizes) K.sizes ≤ 0x1fffff00
  lay : LayOk K.lay
  lt : ∀ p ∈ K.ws, p.2 < 2 ^ 64
  place : ∀ r ∈ K.lay, (0x212FE180 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ 0x21300008) ∨ ∃ b ∈ K.blocks, r.1.toNat ≥ b.1.toNat ∧ r.1.toNat + r.2 ≤ b.1.toNat + b.2
  low : ∀ b ∈ K.blocks ++ K.held, b.1.toNat + b.2 ≤ 0x20000000 ∧ 0 < b.2
  live : ∀ b ∈ K.held, b ∈ K.blocks ++ RecCut.blocks
  apart : K.held.Pairwise fun b b' ↦ b.1.toNat + b.2 ≤ b'.1.toNat ∨ b'.1.toNat + b'.2 ≤ b.1.toNat
  old : ∀ b ∈ K.held, b ∈ K.blocks ∨ b ∈ (taken ++ ofBasis) ++ [(hProof, 64)]
  saved : ∀ o ∈ [7768, 7776, 7784, 7792, 7800, 7808], (o, 0) ∈ K.frame
  fixed : ∀ p ∈ fixedW ++ recWitnessWords.map (fun p ↦ (p.1, dataW.getD (p.2 / 8) 0)), p ∈ K.frame

/-- The data at directive 3557. -/
def groupsK : MidData where
  sizes := [24, 256, 2048, 4608, 32]
  blocks := [(hQ, 24), (hPos, 256), (hRows, 2048), (hVals, 4608), (hGroups, 32)]
  frame := fixedW ++ recWitnessWords.map (fun p ↦ (p.1, dataW.getD (p.2 / 8) 0)) ++ groupsW
  words := listAt hQ qs3 ++ listAt hPos ls3 ++ listAt hGroups gs3
  big := [(hRows, 2048), (hVals, 4608)]
  held := [(hGroups, 32), (hVals, 4608), (hRows, 2048), (hPos, 256)] ++ ownQ

def groupsB (x : In) : List (List UInt8) := [(groupWords (ra x) qs3).flatMap K.toBytes, (zeroRows (ra x) qs3).flatMap E.toBytes]

/-- **The state at directive 3557**, in the memory `d`. -/
def mG (d : DataMem) : MachineData where
  regs := { rsp := 0x212FE180, rbp := 3, rdx := 32, r13 := 4 }
  dmem := d
  fsBase := ProverAsm.Runtime.LibcWitness.modelTp

end

public section

theorem groupsK_ok : Ok groupsK := by
  constructor <;> decide +kernel

variable {x : In}

theorem lanes_one : (ra x).nLanes = 1 := by
  show x.stack.length / 1024 = 1
  rw [x.stack_len]

theorem dom_eq : dom (ra x) = 12 := rfl
theorem cut_eq : cutOf (dom (ra x)) = 4 := by rw [dom_eq]; decide

theorem groups_eq : groupsOf (ra x) qs3 = gs3 := by
  have h : ∀ t : ProverAsm.Model.Merkle.CutTree, t.cut = 4 → t.groups qs3 = gs3 := fun t ht ↦ by
    have hs := ProverAsm.Model.Merkle.CutTree.groups_sorted t qs3
    have hm : ∀ g, g ∈ t.groups qs3 ↔ g = 0 ∨ g = 6 := fun g ↦ by
      rw [ProverAsm.Model.Merkle.CutTree.mem_groups, ht]
      simp only [qs3, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
      simp only [show 5 >>> 4 = 0 from rfl, show 100 >>> 4 = 6 from rfl, show 3 >>> 4 = 0 from rfl]
      omega
    generalize t.groups qs3 = l at hs hm
    have h3 := (hm 0).mpr (.inl rfl)
    have h5 := (hm 6).mpr (.inr rfl)
    rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩
    · cases h3
    · simp at h3 h5
      omega
    · have ha := (hm a).mp (by simp)
      have hb := (hm b).mp (by simp)
      have hl : a < b := by simpa using hs
      obtain rfl : a = 0 := by omega
      obtain rfl : b = 6 := by omega
      rfl
    · have ha := (hm a).mp (by simp)
      have hb := (hm b).mp (by simp)
      have hc := (hm c).mp (by simp)
      simp only [List.pairwise_cons, List.mem_cons, forall_eq_or_imp] at hs
      omega
  exact h (treeOf (ra x)) (cut_eq (x := x))

theorem leaves_eq : leaves (ra x) qs3 = ls3 := by
  have h : leaves (ra x) qs3 = (groupsOf (ra x) qs3).flatMap fun g ↦ List.range' (g <<< cutOf (dom (ra x))) ((g + 1) <<< cutOf (dom (ra x)) - g <<< cutOf (dom (ra x))) := rfl
  rw [h, groups_eq, cut_eq]
  rfl

theorem rows_len : (groupWords (ra x) qs3).length = 256 := by
  unfold groupWords
  rw [ProverAsm.Commit.X64.Rows.length_rowsOut, leaves_eq, lanes_one]
  rfl

theorem zeros_len : (zeroRows (ra x) qs3).length = 192 := by
  have h1 : rowWordsOf (ra x).nLanes = 8 := by rw [lanes_one]; rfl
  exact zeroRows_length (a := ra x) (qs := qs3) (by rw [show dom (ra x) = 12 from rfl]; decide) (by rw [h1, lanes_one]; decide) (by rw [h1]; decide)
    (by rw [lanes_one]; exact x.stack_len) (by rw [show dom (ra x) = 12 from rfl]; decide)

theorem groupsB_len : (groupsB x).map List.length = groupsK.big.map (·.2) := by
  show [_, _] = [2048, 4608]
  rw [length_flatMap_toBytes, rows_len, ProverAsm.Whir.Rec.Kit.length_flatMap NativeProver.Transcript.length_toBytes, zeros_len]
  rfl

theorem fixed_of {a : RecArgs} (h1 : a.nLanes = 1) (h2 : a.levels = levels) (h3 : a.μ = 16) (h4 : a.ps = aPs) (h5 : a.config = aConfig) (h6 : a.configBufs = ⟨aRates, aFolds, aQueries⟩) :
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

section
variable [Host] [End] {G C : Label → Nat} {σ σ' : RtState} {d d' : DataMem} {S : Nat} {K : MidData} {bs : List (List UInt8)} {m : MachineData}

/-- **The state in the middle.** -/
theorem mid_state (hK : Ok K) (hb : bs.map List.length = K.big.map (·.2)) (hF : HostFacts G C) (H : Grown G C σ d blocks) (hi : HeapInv σ d (nexts bump0 sizes)) :
    ∃ σ' d', Grown G C σ' d' (K.blocks ++ blocks) ∧ HeapInv σ' d' (nexts (nexts bump0 sizes) K.sizes) ∧ Later σ σ' d d' K.blocks (K.es bs) ∧ ∀ e ∈ K.es bs, HoldsAt d' e.1 e.2.2 := by
  obtain ⟨l1, l2⟩ := K.es_lay hb
  have h := H.more hF hi (ns := K.sizes) (es := K.es bs) hK.sizes.1 hK.sizes.2 l2 (by rw [l1]; exact hK.lay) fun e he ↦ by
    rcases hK.place (e.1, e.2.1) (l1 ▸ List.mem_map.mpr ⟨e, he, rfl⟩) with h | ⟨b, hb, h⟩
    · exact .inl ⟨Nat.le_trans (by decide) h.1, Nat.le_trans h.2 (by decide)⟩
    · exact .inr ⟨b, List.mem_append_left _ (hK.blocks ▸ hb), h⟩
  rw [hK.blocks] at h
  exact h

theorem mid_usize (hK : Ok K) (hd' : ∀ e ∈ K.es bs, HoldsAt d' e.1 e.2.2) {a : BitVec 64} {n : Nat} (h : (a, n) ∈ K.ws) : UsizeAt d' a n :=
  usizeAt_of (hd' (a, 8, w n) (List.mem_append_left _ (List.mem_map.mpr ⟨_, h, rfl⟩))) (hK.lt _ h)

theorem mid_fr (hK : Ok K) (hd' : ∀ e ∈ K.es bs, HoldsAt d' e.1 e.2.2) {o n : Nat} (h : (o, n) ∈ K.frame) : UsizeAt d' (off rspB o) n :=
  mid_usize hK hd' (List.mem_append_left _ (List.mem_map.mpr ⟨_, h, rfl⟩))

/-- A word of the frame. -/
theorem mid_word (hK : Ok K) (hd' : ∀ e ∈ K.es bs, HoldsAt d' e.1 e.2.2) (hm : m.dmem = d') {o n : Nat} (h : (o, n) ∈ K.frame) : FrWord (mR d) o n m := by
  unfold FrWord
  rw [fr_at, hm]
  exact ProverAsm.Bus.X64.wordAt_of_usizeAt (mid_fr hK hd' h)

/-- **The call, in the middle.** -/
theorem mid_kept {rt : Runtime} (hK : Ok K) (hb : bs.map List.length = K.big.map (·.2)) (hF : HostFacts G C) (hT : ThreadFacts C) (H : Grown G C σ d blocks) (H' : Grown G C σ' d' (K.blocks ++ blocks))
    (L : Later σ σ' d d' K.blocks (K.es bs)) (hd' : ∀ e ∈ K.es bs, HoldsAt d' e.1 e.2.2) (hi : rt.Inv σ' d') (hS : S ≤ 0xF0000) (hS' : recFrame ≤ S) (hm : m.dmem = d') (hsp : rspOf m = rspB) (hdf : m.df = false) :
    CallKept rt S σ 2 pE wE (tbE 0) cellW (scW C) recFrame ((ra x).owned ++ (ra x).psBufs.blocks) (ra x).ps (mR d) σ' (scW C).lines K.held m := by
  have hs : StackAt (mR d) S 0x21210008 0x21300008 := stack_at hS
  have hfr : recFrame = 7816 := rfl
  obtain ⟨l1, -⟩ := K.es_lay hb
  refine L.kept_call hF hT H H' hi rfl hm hs (fun e he ↦ ?_) (fun b hb ↦ ?_) (by rw [hsp, ← rsp_eq d]; rfl) hdf (fun r hr ↦ ?_) (fun b hb hl ↦ ?_) ⟨fun b hb ↦ ?_, ?_, fun b hb ↦ ?_⟩ fun b hb ↦ ?_
  · refine (hK.place (e.1, e.2.1) (l1 ▸ List.mem_map.mpr ⟨e, he, rfl⟩)).imp_left fun h q hq ↦ ?_
    dsimp only at h
    have h1 := (NativeRustcX64.Sym.inRange_iff (by omega)).mp hq
    refine (NativeRustcX64.Sym.inRange_iff (by rw [hs.sub]; omega)).mpr ?_
    rw [hs.sub]
    omega
  · have := (hK.low b (List.mem_append_left _ hb)).1
    omega
  · have hw : ∀ {y : BitVec 64} (o : Nat), y = off rspB o → o ∈ [7768, 7776, 7784, 7792, 7800, 7808] → ProverAsm.Runtime.WordAt d' y 8 0 := fun o e h ↦ by
      rw [e]
      exact ProverAsm.Bus.X64.wordAt_of_usizeAt (mid_fr hK hd' (hK.saved o h))
    have key : ∀ r ∈ pushed (mR d), ProverAsm.Runtime.WordAt d' r.2 8 0 ∧ reg (mR d) r.1 = 0 := by
      have e : pushed (mR d) = [(.rbx, 0x21300008 - 48#64), (.r12, 0x21300008 - 40#64), (.r13, 0x21300008 - 32#64), (.r14, 0x21300008 - 24#64), (.r15, 0x21300008 - 16#64), (.rbp, 0x21300008 - 8#64)] := rfl
      rw [e]
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨⟨hw 7768 (by decide) (by decide), rfl⟩, ⟨hw 7776 (by decide) (by decide), rfl⟩, ⟨hw 7784 (by decide) (by decide), rfl⟩, ⟨hw 7792 (by decide) (by decide), rfl⟩,
        ⟨hw 7800 (by decide) (by decide), rfl⟩, ⟨hw 7808 (by decide) (by decide), rfl⟩⟩
    obtain ⟨k1, k2⟩ := key r hr
    rw [k2]
    exact k1
  · refine (hK.old b hb).resolve_left fun hn ↦ ?_
    have h2 := (hK.low b (List.mem_append_left _ hn)).2
    exact H.apart.1 b hl 0 h2 (L.from' b hn _ (ProverAsm.Runtime.inRange_add h2))
  · exact (H'.live b).2 (.inl (hK.live b hb))
  · exact hK.apart.imp fun h ↦ h
  · have h1 := (hK.low b (List.mem_append_right _ hb)).1
    exact hs.off (by unfold NoWrap; omega) (.inl (by omega))
  · exact (hK.low b (List.mem_append_right _ hb)).2

/-- **The kept words of the frame.** -/
theorem mid_fixed (hK : Ok K) (hb : bs.map List.length = K.big.map (·.2)) (hF : HostFacts G C) (H : Grown G C σ d blocks) (L : Later σ σ' d d' K.blocks (K.es bs)) (hd : ∀ e ∈ esR x, HoldsAt d e.1 e.2.2)
    (hd' : ∀ e ∈ K.es bs, HoldsAt d' e.1 e.2.2) (hm : m.dmem = d') (hsp : rspOf m = rspB) : RecFixed (ra x) (mR d) m := by
  obtain ⟨l1, -⟩ := K.es_lay hb
  have rW : ∀ p ∈ fixedW ++ recWitnessWords.map (fun p ↦ (p.1, dataW.getD (p.2 / 8) 0)), ProverAsm.Runtime.WordAt d' (off rspB p.1) 8 p.2 := fun p hp ↦
    ProverAsm.Bus.X64.wordAt_of_usizeAt (mid_fr hK hd' (hK.fixed p hp))
  have harg : ProverAsm.Runtime.WordAt d' (off rspB 7824) 8 aPs.toNat := by
    have h1 : ProverAsm.Runtime.WordAt d (off rspB 7824) 8 aPs.toNat := ProverAsm.Bus.X64.wordAt_of_usizeAt (uW hd (a := off rspR 8) (n := aPs.toNat) (by decide +kernel))
    refine h1.of_agree fun i hi ↦ ?_
    have e : (off rspB 7824 + BitVec.ofNat 64 i).toNat = 0x21300010 + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, show (off rspB 7824).toNat = 0x21300010 by decide]
      omega
    refine L.same _ (fun ho ↦ free_own hF (.inl ⟨by omega, by omega⟩) (H.own (by omega) ho)) fun e' he hq ↦ ?_
    rcases hK.place (e'.1, e'.2.1) (l1 ▸ List.mem_map.mpr ⟨e', he, rfl⟩) with h | ⟨b, hb, h2, h3⟩
    · dsimp only at h
      have := (NativeRustcX64.Sym.inRange_iff (by omega)).mp hq
      omega
    · have h4 := (hK.low b (List.mem_append_left _ hb)).1
      dsimp only at h2 h3
      have := (NativeRustcX64.Sym.inRange_iff (by omega)).mp hq
      omega
  refine ⟨by rw [hsp, ← rsp_eq d]; rfl, fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · rw [hm, hsp]
    exact (fixed_eq p hp).elim (fun h ↦ rW p (List.mem_append_left _ h)) fun h ↦ h ▸ harg
  · have h : wordOf (mR d).dmem (off (ra x).data p.2) 8 = dataW.getD (p.2 / 8) 0 := witness_words hd p hp
    rw [h, hm, hsp]
    exact rW (p.1, dataW.getD (p.2 / 8) 0) (List.mem_append_right _ (List.mem_map.mpr ⟨p, hp, rfl⟩))

/-- **What the opening reads of the state at directive 3244.** -/
theorem mid_cx (hK : Ok K) (hd : ∀ e ∈ esR x, HoldsAt d e.1 e.2.2) (hd' : ∀ e ∈ K.es bs, HoldsAt d' e.1 e.2.2) (hm : m.dmem = d') (hf : RecFixed (ra x) (mR d) m)
    (hq : ∀ p ∈ [(off hQ (8 * 0), 5), (off hQ (8 * 1), 100), (off hQ (8 * 2), 3)], p ∈ K.words) : OpenCx (ra x) (mR d) m ownQ hQ 24 qs3 := by
  have uW' : ∀ {a : BitVec 64} {n : Nat}, (a, n) ∈ K.words → UsizeAt m.dmem a n := fun h ↦ hm ▸ mid_usize hK hd' (List.mem_append_right _ h)
  refine ⟨hf, ⟨List.mem_cons_self, by decide, ⟨noWrap_of (by decide), fun i hi ↦ ?_⟩, by decide⟩, List.cons_ne_nil _ _, by decide, by rw [show dom (ra x) = 12 from rfl]; decide, fun b hb ↦ ?_⟩
  · have hi : i < 3 := hi
    obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    exacts [uW' (n := 5) (hq _ (by simp)), uW' (n := 100) (hq _ (by simp)), uW' (n := 3) (hq _ (by simp))]
  · unfold RecArgs.openedBlocks at hb
    rw [show (ra x).taken (mR d).dmem = taken from taken_eq hd] at hb
    have h0 : wordOf (mR d).dmem (ra x).data 8 = 0 := wordW hd (a := aData) (by decide +kernel)
    rw [h0] at hb
    have h1 : ∀ b ∈ taken, b.1 ≠ hStack → b ∈ ownQ := by decide +kernel
    have h2 := List.mem_filter.mp hb
    have h3 : b.1 ≠ (ra x).stackBuf := by simpa using h2.2
    exact h1 b h2.1 h3

/-- **The cut at directive 3557 holds there**, with two threads, and what the code after it reads of the state at directive 3244. -/
theorem groups_at_cut {rt : Runtime} (hF : HostFacts G C) (hT : ThreadFacts C) (H : Grown G C σ d blocks) (H' : Grown G C σ' d' (groupsK.blocks ++ blocks)) (L : Later σ σ' d d' groupsK.blocks (groupsK.es (groupsB x)))
    (hd : ∀ e ∈ esR x, HoldsAt d e.1 e.2.2) (hd' : ∀ e ∈ groupsK.es (groupsB x), HoldsAt d' e.1 e.2.2) (hi : rt.Inv σ' d') (hS : S ≤ 0xF0000) (hS' : recFrame ≤ S) :
    OpenCx (ra x) (mR d) (mG d') ownQ hQ 24 qs3 ∧
      GroupsAt rt S σ 2 pE wE (tbE 0) cellW (scW C) (ra x) (mR d) (mG d') ownQ hQ qs3 0 σ' (scW C).lines hPos hRows hVals hGroups 32 256 4 (mG d') := by
  have hK := groupsK_ok
  have hfx := mid_fixed (m := mG d') hK groupsB_len hF H L hd hd' rfl rfl
  have hl : (leaves (ra x) qs3).length = 32 := by rw [leaves_eq]; rfl
  have hg : (groupsOf (ra x) qs3).length = 2 := by rw [groups_eq]; rfl
  have hr : rowWordsOf (ra x).nLanes = 8 := by rw [lanes_one]; rfl
  have oW : ∀ p ∈ groupsW, FrWord (mR d) p.1 p.2 (mG d') := fun p hp ↦ mid_word hK hd' rfl (List.mem_append_right _ hp)
  have uF : ∀ {o n : Nat}, (o, n) ∈ groupsW → UsizeAt d' (off rspB o) n := fun h ↦ mid_fr hK hd' (List.mem_append_right _ h)
  have uL : ∀ {p : BitVec 64} {xs : List Nat}, p.toNat + 8 * xs.length ≤ 2 ^ 64 → (∀ y ∈ listAt p xs, y ∈ groupsK.words) → UsizesAt d' p xs := fun {p xs} h1 h2 ↦ by
    refine ⟨noWrap_of h1, fun i hi ↦ mid_usize hK hd' (List.mem_append_right _ (h2 _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, ?_⟩)))⟩
    simp [List.getD_eq_getElem?_getD, hi]
  refine ⟨mid_cx hK hd hd' rfl hfx (by decide +kernel), {
    since := ⟨mid_kept hK groupsB_len hF hT H H' L hd' hi hS hS' rfl rfl rfl, fun _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl⟩
    stay := {
      span := ⟨oW (400, 2) (by decide +kernel), oW (432, 0) (by decide +kernel)⟩
      value2 := oW (2560, 0) (by decide +kernel)
      nodes := by
        rw [show (cutNodes (dom (ra x)) (cutOf (dom (ra x))) (committedWord (ra x).μ (ra x).ρ (ra x).stack)).length = 511 from nodes_len _]
        exact oW (1640, 511) (by decide +kernel)
      leafs := oW (1656, 4096) (by decide +kernel)
      positions := ⟨?_, by rw [fr_at]; exact uF (n := 32) (by decide +kernel)⟩
      rows := ⟨?_, by rw [fr_at]; exact uF (n := 256) (by decide +kernel)⟩
      scalars := ⟨?_, by rw [fr_at]; exact uF (n := 192) (by decide +kernel)⟩
      count := oW (80, 3) (by decide +kernel) }
    groups := {
      cap := oW (792, 4) (by decide +kernel)
      ptr := oW (200, hGroups.toNat) (by decide +kernel)
      len := by rw [hg]; exact oW (248, 2) (by decide +kernel)
      cut := by rw [cut_eq]; exact oW (48, 4) (by decide +kernel)
      at' := by rw [groups_eq]; exact uL (by decide) (by decide +kernel)
      size := by rw [hg]; decide }
    live := {
      queries := oW (40, hQ.toNat) (by decide +kernel)
      rowsPtr := oW (224, hRows.toNat) (by decide +kernel)
      rowsLen := by rw [hl, hr]; exact oW (560, 256) (by decide +kernel)
      row := by rw [hr]; exact oW (16, 8) (by decide +kernel)
      n := by rw [hl]; exact oW (440, 32) (by decide +kernel) }
    cut := cut_eq
    rdx := by rw [hl]; rfl
    r13 := rfl }⟩
  · rw [fr_at, leaves_eq]
    exact ⟨⟨32, uF (o := 336) (n := 32) (by decide +kernel), uF (o := 344) (n := hPos.toNat) (by decide +kernel), uF (o := 352) (n := 32) (by decide +kernel), by decide, by decide, by decide, by decide⟩, uL (by decide) (by decide +kernel)⟩
  · rw [fr_at]
    exact ⟨⟨256, uF (o := 256) (n := 256) (by decide +kernel), uF (o := 264) (n := hRows.toNat) (by decide +kernel), by rw [rows_len]; exact uF (o := 272) (n := 256) (by decide +kernel), by rw [rows_len], by decide, by decide, by decide⟩,
      noWrap_of (by rw [rows_len]; decide), hd' (hRows, 2048, _) (List.mem_append_right _ List.mem_cons_self)⟩
  · rw [fr_at]
    exact ⟨⟨192, uF (o := 136) (n := 192) (by decide +kernel), uF (o := 144) (n := hVals.toNat) (by decide +kernel), by rw [zeros_len]; exact uF (o := 152) (n := 192) (by decide +kernel), by rw [zeros_len], by decide, by decide, by decide⟩,
      noWrap_of (by rw [zeros_len]; decide), hd' (hVals, 4608, _) (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))⟩

end

end

#guard_axioms groups_at_cut

end ProverAsm.Witness.RecCut
