module

public import ProverX64V3Clmul.Whir.RecDrain.Contract
public import ProverX64V3Clmul.Whir.ExampleLabels
public import ProverAsm.Witness.Commit

/-!
# The recursive prover's out-of-domain value: a state with the job's premises

`rec_example`: two rows of ones, one chunk, and the slots of a pool of two threads. The premises of the contract (`RecIn`, `RecPlaces`) hold together in the memory `mem`, for the bytes of its
entries but the runtime's GOT slots. The memory is made up: it gives no premise of a dispatch to a caller.
-/

namespace ProverX64V3Clmul.Whir.RecDrain

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime LeanVM.Parameters
open ProverAsm.Whir.X64.RecDrain
open XmssAsm.Witness
open ProverAsm.Witness.Commit (Ent storeAll LayOk holdsAt_storeAll mapped_of wordOf_base w z)

set_option maxRecDepth 100000

@[expose] public section

/-- The `tls_index` at `0x1000`, the table at `0x2000`, the runtime's GOT slots from `0x3000`. -/
def exLab (l : Label) : Int64 :=
  if l = tlsIdxLabel then 0x1000 else if l = tabLabel then 0x2000 else if l ∈ runtimeSyms.map gotLabel then Int64.ofNat (0x3000 + 8 * (runtimeSyms.map gotLabel).idxOf l) else 0

/-- The labels that the proofs read. -/
def exNeeded : List Label := [tlsIdxLabel, tabLabel] ++ runtimeSyms.map gotLabel

def exP : Prm where
  T := 2
  data := 0x2000000
  v := 0x2000100
  rc := 0x2000200
  mc := 0x2000300
  pv := 0x2000400
  ev := 0x2000440
  cell := 0
  base := 0x2000800
  pp := 0x2000500
  ep := 0x2000600
  p := [1, 1]
  eq := [1, 1]

def ents : List Ent :=
  [(0x2000000, 16, w 0x2000100 ++ w 0x2000200), (0x2000100, 24, w 0x2000800 ++ w 1 ++ w 2), (0x2000200, 8, w 0x2000300), (0x2000300, 16, w 0x2000400 ++ w 0x2000440),
    (0x2000400, 24, w 2 ++ w 0x2000500 ++ w 2), (0x2000440, 24, w 2 ++ w 0x2000600 ++ w 2), (0x2000500, 48, [(1 : E), 1].flatMap E.toBytes),
    (0x2000600, 48, [(1 : E), 1].flatMap E.toBytes), (0x2000800, 256, z 256), (0x1000, 16, z 16), (0x2000, 16, ProverAsm.Whir.X64.FoldRows.shuffleA)]

/-- The memory. -/
def mem : DataMem := storeAll {} ents

end

public section

theorem layOk : LayOk (ents.map fun e ↦ (e.1, e.2.1)) := by decide +kernel
theorem ents_len : ∀ e ∈ ents, e.2.2.length = e.2.1 := by decide +kernel
theorem hold (i : Nat) (h : i < ents.length) : HoldsAt mem ents[i].1 ents[i].2.2 := holdsAt_storeAll ents {} ents_len layOk _ (List.getElem_mem h)

/-- A word of entry `i`. -/
theorem word (i j : Nat) (h : i < ents.length) (hj : j + 8 ≤ ents[i].2.2.length) {a : BitVec 64} {v : Nat} (ha : a = ents[i].1 + BitVec.ofNat 64 j)
    (hv : ((List.range 8).map fun k ↦ (ents[i].2.2.getD (j + k) 0).toNat * 256 ^ k).sum = v) : WordAt mem a 8 v := by
  subst ha
  exact ⟨ProverAsm.Witness.Commit.mapped_at (hold i h) j 8 hj, (ProverAsm.Witness.Commit.wordOf_at (hold i h) j 8 hj).trans hv⟩

theorem slots_mapped : Mapped mem exP.base 256 := mapped_of (hold 8 (by decide)) 256 (by decide)

theorem slot_eq {i : Nat} (hi : i < 2) : exP.slot i = exP.base + BitVec.ofNat 64 (128 * i) ∧ 128 * i + 32 ≤ 256 := ⟨rfl, by omega⟩

/-- **The premises of `rec_run` hold together**, for a pool of two threads. -/
theorem rec_example [Host] (hl : LabelsAt exLab exNeeded) : RecIn exP mem ∧ RecPlaces exP fun q ↦ rdB exP q ∨ InRange exP.base 256 q := by
  have hs : ∀ i < 2, OptEAt mem (exP.slot i) none := fun i hi ↦ by
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · exact word 8 0 (by decide) (by decide) (by decide) (by decide +kernel)
    · exact word 8 128 (by decide) (by decide) (by decide) (by decide +kernel)
  have ht : (Kraken.label! tlsIdxLabel).toBitVec = 0x1000 := (congrArg Int64.toBitVec (hl _ (by decide +kernel))).trans (by decide +kernel)
  have hb : (Kraken.label! tabLabel).toBitVec = 0x2000 := (congrArg Int64.toBitVec (hl _ (by decide +kernel))).trans (by decide +kernel)
  refine ⟨⟨fun cell hc ha ↦ show RecDrainInvOf (fun _ ↦ True) exP.T exP.data exP.v exP.rc exP.mc exP.pv exP.ev cell exP.base exP.pp exP.ep exP.p exP.eq mem from
    ⟨word 0 0 (by decide) (by decide) (by decide) (by decide +kernel), word 0 8 (by decide) (by decide) (by decide) (by decide +kernel),
      word 1 0 (by decide) (by decide) (by decide) (by decide +kernel), word 1 8 (by decide) (by decide) (by decide) (by decide +kernel),
      word 1 16 (by decide) (by decide) (by decide) (by decide +kernel), word 2 0 (by decide) (by decide) (by decide) (by decide +kernel),
      word 3 0 (by decide) (by decide) (by decide) (by decide +kernel), word 3 8 (by decide) (by decide) (by decide) (by decide +kernel),
      word 4 8 (by decide) (by decide) (by decide) (by decide +kernel), word 4 16 (by decide) (by decide) (by decide) (by decide +kernel),
      word 5 8 (by decide) (by decide) (by decide) (by decide +kernel), word 5 16 (by decide) (by decide) (by decide) (by decide +kernel),
      by decide, ⟨by unfold NoWrap; decide, hold 6 (by decide)⟩, ⟨by unfold NoWrap; decide, hold 7 (by decide)⟩, by unfold NoWrap; decide, by decide,
      fun i hi _ ↦ ⟨⟨none, hs i hi⟩, fun j hj ↦ ?_⟩, ?_, by unfold NoWrap; rw [ht]; decide +kernel, ?_, ?_, by rw [hb]; decide +kernel, by unfold NoWrap; rw [hb]; decide +kernel, by unfold Apart; rw [hb]; decide +kernel,
      fun r hr ↦ ?_, by unfold Apart; decide, by unfold Apart; decide⟩, hs, by decide, by unfold Apart; rw [show tlsA = 0x1000 from ht]; decide +kernel⟩, fun q h ↦ .inl h, fun q h ↦ ⟨.inr h, ?_⟩⟩
  · have := (slot_eq hi).2
    rw [show slotAddr exP.base i = _ from (slot_eq hi).1, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact slots_mapped _ (by omega)
  · rw [ht]
    exact mapped_of (hold 9 (by decide)) 16 (by decide)
  · rw [ht]
    exact word 9 8 (by decide) (by decide) (by decide) (by decide +kernel)
  · rw [hb]
    exact hold 10 (by decide)
  · simp only [envRegions, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact ⟨hc, ha⟩ | exact ⟨by unfold NoWrap; decide, by unfold Apart; decide⟩
  · have hq := (Sym.inRange_iff (show exP.base.toNat + slotBytes * exP.T ≤ 2 ^ 64 by decide)).1 h
    have e : exP.base.toNat = 0x2000800 ∧ slotBytes * exP.T = 256 := by decide
    rw [e.1, e.2] at hq
    have := q.isLt
    exact ProverAsm.Witness.Commit.gotApart_at (g := 0x3000) (fun l hL ↦ by rw [hl.gotAddr (List.mem_append_right _ (List.mem_map_of_mem hL))]; exact (by decide +kernel : ∀ l ∈ runtimeSyms, (exLab (gotLabel l)).toBitVec = BitVec.ofNat 64 (0x3000 + 8 * runtimeSyms.idxOf l)) l hL) (by omega) (by decide) (.inl (by omega))

#guard_axioms rec_example

end

end ProverX64V3Clmul.Whir.RecDrain
