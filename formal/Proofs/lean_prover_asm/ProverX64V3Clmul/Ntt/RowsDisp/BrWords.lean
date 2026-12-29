module

public import ProverX64V3Clmul.Ntt.BuiltRows.Site
public import ProverAsm.Commit.X64.RunLayers.Kit
import ProverAsm.Heavy

/-!
# `built_rows`: the job's words in another memory

`Words.of_agree`: the words of `built_rows`' job are the same in a memory that agrees on the job's regions.
-/

namespace ProverX64V3Clmul.Ntt.BuiltRows

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Commit.X64.RunLayers (Agree length_flatMap_toBytes)

public section

section
variable [Kraken.Labels] {x : BrArgs} {d d' : DataMem}

/-- **The job's words move to memory that agrees on the job's regions.** -/
theorem BrArgs.Words.of_agree (h : x.Words d) (hs : ∀ i < x.cnt, (x.ys i).length = x.words)
    (hag : ∀ q, InRegions x.rs q → d'.get? q = d.get? q) : x.Words d' := by
  have R : ∀ {r : BitVec 64 × Nat}, r ∈ x.rs → Agree d d' r.1 r.2 := fun hr i hi =>
    hag _ ⟨_, hr, ProverAsm.Runtime.inRange_ofLt hi⟩
  have U : ∀ {r : BitVec 64 × Nat} {o n : Nat}, r ∈ x.rs → o + 8 ≤ r.2 → UsizeAt d (off r.1 o) n →
      UsizeAt d' (off r.1 o) n := fun hr ho hu => hu.agree ((R hr).shift ho)
  have U0 : ∀ {r : BitVec 64 × Nat} {n : Nat}, r ∈ x.rs → 8 ≤ r.2 → UsizeAt d r.1 n → UsizeAt d' r.1 n :=
    fun hr ho hu => hu.agree fun i hi => R hr i (Nat.lt_of_lt_of_le hi ho)
  have H : ∀ {r : BitVec 64 × Nat}, r ∈ [(x.env, 8), (x.e, 16), (x.view, 24), (x.clp, 8), (x.cl, 24), (x.aLog, 1),
      (x.aLanes, 8), (x.b, 40), (x.s, 16), (x.vec, 24), (x.aSub, 8), (x.aDim, 8), (x.aDeep, 8), (x.aNum, 8),
      (addrOf scratchTlsIndexLabel, 16)] → r ∈ x.rs := fun hr => List.mem_append_left _ hr
  have rNtt : ∀ {r : BitVec 64 × Nat}, r ∈ nttRegions x.ntt x.ev x.tb x.dim → r ∈ x.rs := fun hr =>
    List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hr)))
  have rTab : ∀ {r : BitVec 64 × Nat}, r ∈ tableRegions runLayersTables → r ∈ x.rs := fun hr =>
    List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hr)))
  have rPart : ∀ {i : Nat}, i < x.cnt → (x.partAt i, 48) ∈ x.rs := fun hi =>
    List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_map.mpr ⟨_, List.mem_range.mpr hi, rfl⟩)))
  have rTask : ∀ {i : Nat} {r : BitVec 64 × Nat}, i < x.cnt → r ∈ x.taskRs i → r ∈ x.rs := fun hi hr =>
    List.mem_append_right _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, List.mem_range.mpr hi, hr⟩))
  exact {
    env := U0 (r := (x.env, 8)) (H (by simp)) (Nat.le_refl _) h.env
    e0 := U (r := (x.e, 16)) (H (by simp)) (Nat.le_of_ble_eq_true rfl) h.e0
    e8 := U (r := (x.e, 16)) (H (by simp)) (Nat.le_of_ble_eq_true rfl) h.e8
    view0 := U (r := (x.view, 24)) (H (by simp)) (Nat.le_of_ble_eq_true rfl) h.view0
    view8 := U (r := (x.view, 24)) (H (by simp)) (Nat.le_of_ble_eq_true rfl) h.view8
    view16 := U (r := (x.view, 24)) (H (by simp)) (Nat.le_of_ble_eq_true rfl) h.view16
    clp := U0 (r := (x.clp, 8)) (H (by simp)) (Nat.le_refl _) h.clp
    cl0 := U (r := (x.cl, 24)) (H (by simp)) (Nat.le_of_ble_eq_true rfl) h.cl0
    cl8 := U (r := (x.cl, 24)) (H (by simp)) (Nat.le_of_ble_eq_true rfl) h.cl8
    cl16 := U (r := (x.cl, 24)) (H (by simp)) (Nat.le_of_ble_eq_true rfl) h.cl16
    log := h.log.of_agree (R (r := (x.aLog, 1)) (H (by simp)))
    lanes := U0 (r := (x.aLanes, 8)) (H (by simp)) (Nat.le_refl _) h.lanes
    b0 := U (r := (x.b, 40)) (H (by simp)) (Nat.le_of_ble_eq_true rfl) h.b0
    b8 := U (r := (x.b, 40)) (H (by simp)) (Nat.le_of_ble_eq_true rfl) h.b8
    b16 := U (r := (x.b, 40)) (H (by simp)) (Nat.le_of_ble_eq_true rfl) h.b16
    b24 := U (r := (x.b, 40)) (H (by simp)) (Nat.le_of_ble_eq_true rfl) h.b24
    b32 := U (r := (x.b, 40)) (H (by simp)) (Nat.le_of_ble_eq_true rfl) h.b32
    s0 := U (r := (x.s, 16)) (H (by simp)) (Nat.le_of_ble_eq_true rfl) h.s0
    s8 := U (r := (x.s, 16)) (H (by simp)) (Nat.le_of_ble_eq_true rfl) h.s8
    vec8 := U (r := (x.vec, 24)) (H (by simp)) (Nat.le_of_ble_eq_true rfl) h.vec8
    vec16 := U (r := (x.vec, 24)) (H (by simp)) (Nat.le_of_ble_eq_true rfl) h.vec16
    sub := U0 (r := (x.aSub, 8)) (H (by simp)) (Nat.le_refl _) h.sub
    dim := U0 (r := (x.aDim, 8)) (H (by simp)) (Nat.le_refl _) h.dim
    deep := U0 (r := (x.aDeep, 8)) (H (by simp)) (Nat.le_refl _) h.deep
    num := U0 (r := (x.aNum, 8)) (H (by simp)) (Nat.le_refl _) h.num
    table := h.table.agree fun _ hr => R (rNtt hr)
    tabs := fun t ht => (h.tabs t ht).agree (R (r := (addrOf t.1, t.2.length)) (rTab (List.mem_map.mpr ⟨t, ht, rfl⟩)))
    part := fun i hi => {
      dst := U (r := (x.partAt i, 48)) (rPart hi) (Nat.le_of_ble_eq_true rfl) (h.part i hi).dst
      dstLen := U (r := (x.partAt i, 48)) (rPart hi) (Nat.le_of_ble_eq_true rfl) (h.part i hi).dstLen
      run := U (r := (x.partAt i, 48)) (rPart hi) (Nat.le_of_ble_eq_true rfl) (h.part i hi).run
      runLen := U (r := (x.partAt i, 48)) (rPart hi) (Nat.le_of_ble_eq_true rfl) (h.part i hi).runLen
      lp := U (r := (x.partAt i, 48)) (rPart hi) (Nat.le_of_ble_eq_true rfl) (h.part i hi).lp
      liveLen := U (r := (x.partAt i, 48)) (rPart hi) (Nat.le_of_ble_eq_true rfl) (h.part i hi).liveLen
      pos := U0 (r := ((x.part i).run, 8)) (rTask hi (by simp [BrArgs.taskRs])) (Nat.le_refl _) (h.part i hi).pos
      live := fun j hj => U (r := ((x.part i).lp, 8 * (x.part i).live.length)) (rTask hi (by simp [BrArgs.taskRs]))
        (by show 8 * j + 8 ≤ 8 * (x.part i).live.length; omega) ((h.part i hi).live j hj)
      src := ⟨(h.part i hi).src.1, (h.part i hi).src.2.agree fun q hq =>
        R (r := (x.srcAt i, 8 * x.words)) (rTask hi (by simp [BrArgs.taskRs])) q (by
          rw [length_flatMap_toBytes, hs i hi] at hq
          exact hq)⟩ } }

end

end

#guard_axioms BrArgs.Words.of_agree

end ProverX64V3Clmul.Ntt.BuiltRows
