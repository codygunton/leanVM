module

public import ProverX64V3Clmul.Runtime.Witness.Joint.States.RecMid
import ProverAsm.Whir.Rec.OpenFirst.FillModel
import ProverAsm.Bus.X64.Kit
import ProverAsm.Heavy

/-!
# The openings of level 0 with the opened rows written, at a state with two threads

`written_at_two`: `RowsWritten`, the cut at directive 3524, holds at a state that follows the one of `RecRead.lean`. The library gave out one block more, for the `3 * 64` scalars.
-/

namespace ProverAsm.Witness.RecTwo

open NativeRustcX64 LeanVM.Parameters LeanVM.Semantics LeanVM.Prover LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier XmssAsm.Witness ProverAsm.Runtime
open ProverAsm.Runtime.LibcWitness.Two (End tbE pE wE)
open ProverAsm.Witness.ImageWindows ProverAsm.Witness.EntryProve ProverAsm.Witness.WarmProve ProverAsm.Witness.TwoState ProverAsm.Witness.HeapState
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir ProverAsm.Contract.Whir
open ProverAsm.Contract.Prove.Cut
open ProverAsm.Whir.Rec.OpenFirst
open ProverAsm.Witness.Commit (Ent w usizeAt_of noWrap_of LayOk)
open ProverAsm.Contract.Commit (length_flatMap_toBytes)
open ProverX64V3Clmul.Runtime.Witness.Joint (blocksAt nexts)

set_option maxRecDepth 100000

@[expose] public section

abbrev hVals : BitVec 64 := 0x10199fa0

/-- The words that the loop over the queries left: the scalars' `Vec`, the rows' address and number, the words of a row, the number of the queries. -/
def writtenW : List (Nat × Nat) := [(136, 192), (144, hVals.toNat), (152, 192), (224, hRows.toNat), (560, 16), (16, 8), (80, 3)]

def frameW : List (Nat × Nat) := fixedW ++ recWitnessWords.map (fun p ↦ (p.1, dataW.getD (p.2 / 8) 0)) ++ openW

/-- The queries and the positions. -/
def listW : List (BitVec 64 × Nat) := [(off hQ (8 * 0), 5), (off hQ (8 * 1), 3), (off hQ (8 * 2), 5), (off hPos (8 * 0), 3), (off hPos (8 * 1), 5)]

def writtenK : MidData where
  sizes := [24, 16, 128, 4608]
  blocks := [(hQ, 24), (hPos, 16), (hRows, 128), (hVals, 4608)]
  frame := frameW ++ writtenW
  words := listW
  big := [(hRows, 128), (hVals, 4608)]
  held := [(hVals, 4608), (hRows, 128), (hPos, 16)] ++ ownQ

def writtenB (x : In) : List (List UInt8) := [(groupWords (ra x) qs3).flatMap K.toBytes, (zeroRows (ra x) qs3).flatMap E.toBytes]

/-- **The state at directive 3524**, in the memory `d`. -/
def mW (d : DataMem) : MachineData where
  regs := { rsp := 0x212FE180, rbp := 3, r14 := 192, r12 := 0 }
  dmem := d
  fsBase := ProverAsm.Runtime.LibcWitness.modelTp

end

public section

theorem writtenK_ok : writtenK.Ok := by
  constructor <;> decide +kernel

variable {x : In}

theorem zeros_len : (zeroRows (ra x) qs3).length = 192 := by
  have h1 : rowWordsOf (ra x).nLanes = 8 := by rw [lanes_one]; rfl
  exact zeroRows_length (a := ra x) (qs := qs3) (by rw [show dom (ra x) = 11 from rfl]; decide) (by rw [h1, lanes_one]; decide) (by rw [h1]; decide)
    (by rw [lanes_one]; exact x.stack_len) (by rw [show dom (ra x) = 11 from rfl]; decide)

theorem writtenB_len : (writtenB x).map List.length = writtenK.big.map (·.2) := by
  show [_, _] = [128, 4608]
  rw [length_flatMap_toBytes, rows_len, ProverAsm.Whir.Rec.Kit.length_flatMap NativeProver.Transcript.length_toBytes, zeros_len]
  rfl

section
variable [Host] [End] {G C : Label → Nat} {σ σ' : RtState} {d d' : DataMem} {S : Nat} {M : MidData} {bs : List (List UInt8)} {m : MachineData}

/-- The positions' and the rows' `Vec`s, and the words that the cuts share, at any state that has them. -/
theorem mid_lists (hK : M.Ok) (hd' : ∀ e ∈ M.es bs, HoldsAt d' e.1 e.2.2) (hm : m.dmem = d') (hf : ∀ p ∈ openW, p ∈ M.frame) (hw : ∀ p ∈ listW, p ∈ M.words)
    (hb : (hRows, 128, (groupWords (ra x) qs3).flatMap K.toBytes) ∈ M.es bs) :
    Words (ra x) (mR d) hQ qs3 0 m ∧ (VecUsizesAt m.dmem (fr (mR d) 336) hPos (leaves (ra x) qs3) ∧ UsizeAt m.dmem (fr (mR d) 336) 2) ∧ VecKAt m.dmem (fr (mR d) 256) hRows (groupWords (ra x) qs3) ∧
      UsizeAt m.dmem (fr (mR d) 256) 16 := by
  have oW : ∀ p ∈ openW, FrWord (mR d) p.1 p.2 m := fun p hp ↦ mid_word hK hd' hm (hf p hp)
  have uF : ∀ {o n : Nat}, (o, n) ∈ openW → UsizeAt d' (off rspB o) n := fun h ↦ mid_fr hK hd' (hf _ h)
  have uL : ∀ {a : BitVec 64} {n : Nat}, (a, n) ∈ listW → UsizeAt d' a n := fun h ↦ mid_usize hK hd' (List.mem_append_right _ (hw _ h))
  have hdom : dom (ra x) = 11 := rfl
  have hcut : cutOf (dom (ra x)) = 0 := by rw [hdom]; decide
  subst hm
  refine ⟨{
    span := ⟨oW (400, 2) (by decide +kernel), oW (432, 0) (by decide +kernel)⟩
    value2 := oW (2560, 0) (by decide +kernel)
    queries := oW (40, hQ.toNat) (by decide +kernel)
    nodes := by
      rw [show (cutNodes (dom (ra x)) (cutOf (dom (ra x))) (committedWord (ra x).μ (ra x).ρ (ra x).stack)).length = 4095 from nodes_len _]
      exact oW (1640, 4095) (by decide +kernel)
    cut := by rw [hcut]; exact oW (1648, 0) (by decide +kernel)
    leaves := oW (1656, 2048) (by decide +kernel) }, ⟨?_, by rw [fr_at]; exact uF (by decide +kernel)⟩, ?_, by rw [fr_at]; exact uF (by decide +kernel)⟩
  · rw [fr_at, leaves_eq]
    refine ⟨⟨2, uF (o := 336) (n := 2) (by decide +kernel), uF (o := 344) (n := hPos.toNat) (by decide +kernel), uF (o := 352) (n := 2) (by decide +kernel), by decide, by decide, by decide, by decide⟩,
      noWrap_of (by decide), fun i hi ↦ ?_⟩
    have hi : i < 2 := hi
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    exacts [uL (n := 3) (by decide +kernel), uL (n := 5) (by decide +kernel)]
  · rw [fr_at]
    exact ⟨⟨16, uF (o := 256) (n := 16) (by decide +kernel), uF (o := 264) (n := hRows.toNat) (by decide +kernel), by rw [rows_len]; exact uF (o := 272) (n := 16) (by decide +kernel), by rw [rows_len],
      by decide, by decide, by decide⟩, noWrap_of (by rw [rows_len]; decide), hd' _ hb⟩

/-- **The cut at directive 3524 holds there**, with two threads, and what the code after it reads of the state at directive 3244. -/
theorem written_at_two {rt : Runtime} (hF : HostFacts G C) (hT : ThreadFacts C) (H : Grown G C σ d blocks) (H' : Grown G C σ' d' (writtenK.blocks ++ blocks)) (L : Later σ σ' d d' writtenK.blocks (writtenK.es (writtenB x)))
    (hd : ∀ e ∈ esR x, HoldsAt d e.1 e.2.2) (hd' : ∀ e ∈ writtenK.es (writtenB x), HoldsAt d' e.1 e.2.2) (hi : rt.Inv σ' d') (hS : S ≤ 0xF0000) (hS' : recFrame ≤ S) :
    OpenCx (ra x) (mR d) (mW d') ownQ hQ 24 qs3 ∧
      RowsWritten rt S σ 2 pE wE (tbE 0) cellW (scW C) (ra x) (mR d) (mW d') ownQ hQ qs3 0 σ' (scW C).lines hPos hRows hVals 2 16 (mW d') := by
  have hK := writtenK_ok
  have hfx := mid_fixed (m := mW d') hK writtenB_len hF H L hd hd' rfl rfl
  obtain ⟨w1, w2, w3, w4⟩ := mid_lists (x := x) (d := d) (m := mW d') hK hd' rfl (fun p hp ↦ List.mem_append_left _ (List.mem_append_right _ hp)) (fun p hp ↦ hp) (List.mem_append_right _ List.mem_cons_self)
  have oW : ∀ p ∈ writtenW, FrWord (mR d) p.1 p.2 (mW d') := fun p hp ↦ mid_word hK hd' rfl (List.mem_append_right _ hp)
  have uF : ∀ {o n : Nat}, (o, n) ∈ writtenW → UsizeAt d' (off rspB o) n := fun h ↦ mid_fr hK hd' (List.mem_append_right _ h)
  refine ⟨mid_cx hK hd hd' rfl hfx (by decide +kernel), {
    since := ⟨mid_kept hK writtenB_len hF hT H H' L hd' hi hS hS' rfl rfl rfl, fun _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl⟩
    words := w1
    positions := w2
    rows := ⟨w3, w4⟩
    scalars := ⟨?_, by rw [fr_at]; exact uF (n := 192) (by decide +kernel)⟩
    rowsPtr := oW (224, hRows.toNat) (by decide +kernel)
    rowsLen := by rw [rows_len]; exact oW (560, 16) (by decide +kernel)
    row := by rw [lanes_one]; exact oW (16, 8) (by decide +kernel)
    count := oW (80, 3) (by decide +kernel)
    rbp := rfl
    r12 := rfl
    r14 := rfl }⟩
  rw [fr_at]
  exact ⟨⟨192, uF (o := 136) (n := 192) (by decide +kernel), uF (o := 144) (n := hVals.toNat) (by decide +kernel), by rw [zeros_len]; exact uF (o := 152) (n := 192) (by decide +kernel), by rw [zeros_len], by decide, by decide, by decide⟩,
    noWrap_of (by rw [zeros_len]; decide), hd' (hVals, 4608, _) (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))⟩

end

end

#guard_axioms written_at_two

end ProverAsm.Witness.RecTwo
