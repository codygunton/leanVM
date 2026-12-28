module

public import ProverX64V3Clmul.Ntt.Rebuild.Site
public import ProverAsm.Commit.X64.RunLayers.Kit
import ProverAsm.Heavy

/-!
# `Rebuild::run`: the job's words in another memory

`Words.of_agree`: the words of the job are the same in a memory that agrees on the job's regions.
-/

namespace ProverX64V3Clmul.Ntt.Rebuild

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Commit.X64.RunLayers (Agree length_flatMap_toBytes)
open ProverAsm.Model.Ntt (rebuildGp)

public section

section
variable [Kraken.Labels] {x : RbArgs} {d d' : DataMem}

/-- **The job's words move to memory that agrees on the job's regions.** -/
theorem RbArgs.Words.of_agree (h : x.Words d) (hag : ∀ q, InRegions x.rs q → d'.get? q = d.get? q) : x.Words d' := by
  have R : ∀ {r : BitVec 64 × Nat}, r ∈ x.rs → Agree d d' r.1 r.2 := fun hr i hi =>
    hag _ ⟨_, hr, ProverAsm.Runtime.inRange_ofLt hi⟩
  have U : ∀ {r : BitVec 64 × Nat} {o n : Nat}, r ∈ x.rs → o + 8 ≤ r.2 → UsizeAt d (off r.1 o) n →
      UsizeAt d' (off r.1 o) n := fun hr ho hu => hu.agree ((R hr).shift ho)
  have U0 : ∀ {r : BitVec 64 × Nat} {n : Nat}, r ∈ x.rs → 8 ≤ r.2 → UsizeAt d r.1 n → UsizeAt d' r.1 n :=
    fun hr ho hu => hu.agree fun i hi => R hr i (Nat.lt_of_lt_of_le hi ho)
  have H : ∀ {r : BitVec 64 × Nat}, r ∈ [(x.env, 64), (x.aRows, 8), (x.aN, 8), (x.self, 72), (x.aDeep, 8),
      (x.aStart, 8), (x.aOut, 8), (x.aSub, 8), (addrOf scratchTlsIndexLabel, 16), (x.msgPtr, 8 * x.msg.size)] →
      r ∈ x.rs := fun hr => List.mem_append_left _ hr
  have rNtt : ∀ {r : BitVec 64 × Nat}, r ∈ nttRegions x.ntt x.ev x.tb x.p.logD → r ∈ x.rs := fun hr =>
    List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hr)))
  have rTab : ∀ {r : BitVec 64 × Nat}, r ∈ tableRegions runLayersTables → r ∈ x.rs := fun hr =>
    List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hr)))
  have rRec : ∀ {i : Nat}, i < x.cnt → (x.recAt i, 48) ∈ x.rs := fun hi =>
    List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_map.mpr ⟨_, List.mem_range.mpr hi, rfl⟩)))
  have rLive : ∀ {i : Nat}, i < x.cnt → (x.lp i, 8 * (x.live i).length) ∈ x.rs := fun hi =>
    List.mem_append_right _ (List.mem_append_right _ (List.mem_map.mpr ⟨_, List.mem_range.mpr hi, rfl⟩))
  have rSelf : (x.self, 72) ∈ x.rs := H (by simp)
  -- the stage, at `24` in the job
  have S : ∀ {o : Nat} {w : BitVec 64}, 24 + o + 8 ≤ 72 → KeccakF.WordAt d (x.self + BitVec.ofNat 64 (24 + o)) w →
      KeccakF.WordAt d' (x.self + BitVec.ofNat 64 (24 + o)) w := fun ho hw =>
    BytesAt.agree hw (by
      rw [List.length_map, List.length_range]
      exact (R rSelf).shift ho)
  have hst : ProverX64V3Clmul.Ntt.Fill.StageAt d' (x.self + 24#64)
      (ProverX64V3Clmul.Ntt.Fill.stageOf (rebuildGp x.p) x.msgPtr x.msg.size x.nLanes) := by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h.stage
    have e : ∀ o : Nat, x.self + 24#64 + BitVec.ofNat 64 o = x.self + BitVec.ofNat 64 (24 + o) := fun o => by
      rw [show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add]
    have go : ∀ {o : Nat} {w : BitVec 64}, 24 + o + 8 ≤ 72 → KeccakF.WordAt d (x.self + 24#64 + BitVec.ofNat 64 o) w →
        KeccakF.WordAt d' (x.self + 24#64 + BitVec.ofNat 64 o) w := fun {o w} ho hw => by
      rw [e] at hw ⊢
      exact S ho hw
    refine ⟨S (o := 0) (by decide) h1, go (o := 8) (by decide) h2, go (o := 16) (by decide) h3,
      go (o := 24) (by decide) h4, go (o := 32) (by decide) h5, go (o := 40) (by decide) h6, h7⟩
  exact {
    e0 := U (r := (x.env, 64)) (H (by simp)) (Nat.le_of_ble_eq_true rfl) h.e0
    e8 := U (r := (x.env, 64)) (H (by simp)) (Nat.le_of_ble_eq_true rfl) h.e8
    e16 := U (r := (x.env, 64)) (H (by simp)) (Nat.le_of_ble_eq_true rfl) h.e16
    e24 := U (r := (x.env, 64)) (H (by simp)) (Nat.le_of_ble_eq_true rfl) h.e24
    e32 := U (r := (x.env, 64)) (H (by simp)) (Nat.le_of_ble_eq_true rfl) h.e32
    e40 := U (r := (x.env, 64)) (H (by simp)) (Nat.le_of_ble_eq_true rfl) h.e40
    e48 := U (r := (x.env, 64)) (H (by simp)) (Nat.le_of_ble_eq_true rfl) h.e48
    e56 := U (r := (x.env, 64)) (H (by simp)) (Nat.le_of_ble_eq_true rfl) h.e56
    rows := U0 (r := (x.aRows, 8)) (H (by simp)) (Nat.le_refl _) h.rows
    n := U0 (r := (x.aN, 8)) (H (by simp)) (Nat.le_refl _) h.n
    recs := U (r := (x.self, 72)) rSelf (Nat.le_of_ble_eq_true rfl) h.recs
    cnt := U (r := (x.self, 72)) rSelf (Nat.le_of_ble_eq_true rfl) h.cnt
    stage := hst
    deep := U0 (r := (x.aDeep, 8)) (H (by simp)) (Nat.le_refl _) h.deep
    start := U0 (r := (x.aStart, 8)) (H (by simp)) (Nat.le_refl _) h.start
    out := U0 (r := (x.aOut, 8)) (H (by simp)) (Nat.le_refl _) h.out
    sub := U0 (r := (x.aSub, 8)) (H (by simp)) (Nat.le_refl _) h.sub
    msg := ⟨h.msg.1, h.msg.2.agree (by
      rw [length_flatMap_toBytes, Array.length_toList]
      exact R (r := (x.msgPtr, 8 * x.msg.size)) (H (by simp)))⟩
    table := h.table.agree fun _ hr => R (rNtt hr)
    tabs := fun t ht => (h.tabs t ht).agree (R (r := (addrOf t.1, t.2.length)) (rTab (List.mem_map.mpr ⟨t, ht, rfl⟩)))
    coset := fun i hi => {
      lo := U (r := (x.recAt i, 48)) (rRec hi) (Nat.le_of_ble_eq_true rfl) (h.coset i hi).lo
      hi := U (r := (x.recAt i, 48)) (rRec hi) (Nat.le_of_ble_eq_true rfl) (h.coset i hi).hi
      coset := U (r := (x.recAt i, 48)) (rRec hi) (Nat.le_of_ble_eq_true rfl) (h.coset i hi).coset
      lp := U (r := (x.recAt i, 48)) (rRec hi) (Nat.le_of_ble_eq_true rfl) (h.coset i hi).lp
      len := U (r := (x.recAt i, 48)) (rRec hi) (Nat.le_of_ble_eq_true rfl) (h.coset i hi).len
      live := fun j hj => U (r := (x.lp i, 8 * (x.live i).length)) (rLive hi)
        (by show 8 * j + 8 ≤ 8 * (x.live i).length; omega) ((h.coset i hi).live j hj) } }

end

end

#guard_axioms RbArgs.Words.of_agree

end ProverX64V3Clmul.Ntt.Rebuild
