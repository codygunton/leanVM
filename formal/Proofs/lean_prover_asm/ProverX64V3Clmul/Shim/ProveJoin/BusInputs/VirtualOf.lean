import ProverX64V3Clmul.Shim.ProveJoin.BusInputs.Start
import ProverAsm.Commit.X64.Ood.Point
import ProverAsm.Contract.Bus.LayoutPlacements
import ProverAsm.Contract.Layout.Build
import ProverAsm.Heavy

/-!
# The virtual columns of a `Witness` in memory

`vecs_of`: a `Vec` of columns, each in a `Vec` of its own, in the words that the drop, the walk and the named blocks use.
-/

namespace ProverX64V3Clmul.Shim.ProveJoin.BusInputs

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Layout (vecBlock)
open ProverX64V3Clmul.DropGlue (vecFree arrayFree vecVecFree vecVecReads VecOk ptrOf)
open ProverAsm.Model.End (fieldOf)
open LeanVM.Parameters

/-- **A `Vec` of words**: as the code's contracts say it, with its block. -/
theorem vecK_of {d : DataMem} {a : BitVec 64} {xs : List K} (h : ProverAsm.Statement.VecKAt (fun _ ↦ True) d a xs) :
    VecKAt d a (vecBlock d a 8).1 xs ∧ 8 * xs.length ≤ (vecBlock d a 8).2 := by
  obtain ⟨cap, ptr, h0, h1, h2, hle, hlt, hn, h8, hw, he⟩ := h
  have u0 := ProverAsm.Commit.X64.Ood.usizeAt_of_natAt h0
  have u1 : UsizeAt d (off a 8) ptr := ProverAsm.Commit.X64.Ood.usizeAt_of_natAt h1
  have u2 : UsizeAt d (off a 16) xs.length := ProverAsm.Commit.X64.Ood.usizeAt_of_natAt h2
  have e0 := (ProverAsm.Bus.X64.wordAt_of_usizeAt u0).2
  have e1 := (ProverAsm.Bus.X64.wordAt_of_usizeAt u1).2
  have hp : (BitVec.ofNat 64 ptr).toNat = ptr := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt u1.1
  unfold vecBlock
  rw [e0, e1]
  refine ⟨⟨⟨cap, u0, by rw [hp]; exact u1, u2, hle, hlt, fun h ↦ hn (by rw [← hp]; exact congrArg BitVec.toNat h), by rw [hp]; exact h8⟩, by unfold NoWrap; rw [hp]; exact hw, ?_⟩, Nat.mul_le_mul_left 8 hle⟩
  refine ProverAsm.Keccak.X64.HashMany.bytesAt_flatMap (c := 8) (fun x ↦ by simp [K.toBytes, LeanVM.Protocol.KeccakHash.wordBytes]) xs _ fun j hj ↦ ?_
  have := (ProverAsm.Commit.X64.Ood.usizeAt_of_natAt (he j hj)).2
  rw [Nat.toUInt64_eq, UInt64.ofNat_toNat] at this
  rwa [BitVec.ofNat_add] at this

/-- **A `Vec` of columns**, with room for the columns that it has: where its header says, each column has its `Vec`, and a drop frees each column's block and then the array's. -/
theorem vecs_of {d : DataMem} {a : BitVec 64} {xs : List (List K)} (h : ProverAsm.Statement.VecAt (fun _ ↦ True) 24 8 (ProverAsm.Statement.VecKAt (fun _ ↦ True)) d a xs) (hc : wordOf d a 8 = xs.length) (h0 : 0 < xs.length)
    (hx : ∀ x ∈ xs, 0 < x.length) :
    let p := (vecBlock d a 24).1
    VecAt d a p xs.length ∧ (∀ i < xs.length, VecKAt d (off p (24 * i)) (vecBlock d (off p (24 * i)) 8).1 (xs.getD i []) ∧ 8 * (xs.getD i []).length ≤ (vecBlock d (off p (24 * i)) 8).2) ∧
      vecVecFree d a = (List.range xs.length).map (fun i ↦ (vecBlock d (off p (24 * i)) 8).1) ++ [p] ∧ VecOk d a ∧ vecVecReads d a = [(p, 24 * xs.length)] := by
  obtain ⟨cap, ptr, g0, g1, g2, hle, hlt, hn, h8, -, he⟩ := h
  have u0 := ProverAsm.Commit.X64.Ood.usizeAt_of_natAt g0
  have u1 : UsizeAt d (off a 8) ptr := ProverAsm.Commit.X64.Ood.usizeAt_of_natAt g1
  have u2 : UsizeAt d (off a 16) xs.length := ProverAsm.Commit.X64.Ood.usizeAt_of_natAt g2
  have e1 := (ProverAsm.Bus.X64.wordAt_of_usizeAt u1).2
  have hp : (BitVec.ofNat 64 ptr).toNat = ptr := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt u1.1
  have ep : (vecBlock d a 24).1 = BitVec.ofNat 64 ptr := by unfold vecBlock; rw [e1]
  intro p
  have hpp : p = BitVec.ofNat 64 ptr := ep
  have inner : ∀ i < xs.length, VecKAt d (off p (24 * i)) (vecBlock d (off p (24 * i)) 8).1 (xs.getD i []) ∧ 8 * (xs.getD i []).length ≤ (vecBlock d (off p (24 * i)) 8).2 := fun i hi ↦ by
    have := vecK_of (he i hi)
    rw [List.getD_eq_getElem _ _ hi, hpp]
    rwa [show BitVec.ofNat 64 (ptr + 24 * i) = off (BitVec.ofNat 64 ptr) (24 * i) from BitVec.ofNat_add ..] at this
  have hcap : fieldOf d a 0 = xs.length := by rw [← hc]; unfold fieldOf; rw [show a + BitVec.ofNat 64 (8 * 0) = a from BitVec.add_zero _]
  have hlen : fieldOf d a 2 = xs.length := (ProverAsm.Bus.X64.wordAt_of_usizeAt u2).2
  have hptr : ptrOf d a 1 = p := by rw [hpp]; exact congrArg (BitVec.ofNat 64) e1
  refine ⟨⟨cap, u0, by rw [hpp, hp]; exact u1, u2, hle, hlt, fun h ↦ hn (by rw [← hp, ← hpp, h]; rfl), by rw [hpp, hp]; exact h8⟩, inner, ?_, by unfold VecOk; rw [hcap, hlen], ?_⟩
  · unfold vecVecFree arrayFree
    rw [hptr, hlen]
    congr 1
    · refine (List.flatMap_congr fun i hi ↦ ?_).trans List.map_eq_flatMap.symm
      have hi := List.mem_range.1 hi
      have h1 := (inner i hi).2
      have h2 := hx _ (List.getElem_mem hi)
      rw [List.getD_eq_getElem _ _ hi] at h1
      have h3 : fieldOf d (off p (24 * i)) 0 ≠ 0 := by
        unfold fieldOf
        rw [show off p (24 * i) + BitVec.ofNat 64 (8 * 0) = off p (24 * i) from BitVec.add_zero _]
        intro h
        unfold vecBlock at h1
        rw [h] at h1
        omega
      show vecFree d (off p (24 * i)) = _
      unfold vecFree
      rw [ite_eq_right h3]
      rfl
    · unfold vecFree
      rw [hcap, ite_eq_right (by omega), hptr]
  · unfold vecVecReads
    rw [hlen, ite_eq_right (by omega), hptr]

#guard_axioms vecK_of
#guard_axioms vecs_of

end ProverX64V3Clmul.Shim.ProveJoin.BusInputs
