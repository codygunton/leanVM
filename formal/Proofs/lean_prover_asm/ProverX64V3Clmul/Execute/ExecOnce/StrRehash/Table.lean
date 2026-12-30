module

public import ProverX64V3Clmul.Execute.ExecOnce.StrRehash.Model
public import ProverAsm.Runtime.X64.Topology.HashSet.Table
import ProverAsm.Heavy

/-!
# The names' table in memory

A table of `b` buckets has its block at `nb`: the entries of 24 bytes, the last one first, then the control bytes at `24 b`
(`TabAt`, by offsets from `nb`). `TabAt.agree` carries it over a change of memory, `TabAt.put` over an entry's copy, `entry_move` an
entry from bucket to bucket.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce.StrRehash

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.HashTable
open NativeRustcX64.Sym (addr_add)
open ProverAsm.Runtime.Topo.HashSet.Rehash (Pow add_sub_ofNat bucket_base)
open ProverX64V3Clmul.Execute.ExecOnce.PlanJob (strEntryIn)

@[expose] public section

/-- **A table's block in memory**: the control bytes that a group at a bucket reads, and the full buckets' entries. -/
structure TabAt (N : BitVec 64 → Prop) (d : DataMem) (nb : BitVec 64) (b : Nat) (u : Tab) : Prop where
  ctrlB : ∀ j < b + 15, d.get? (nb + BitVec.ofNat 64 (24 * b + j)) = some (u.ctrl j)
  elems : ∀ i < b, u.Full i → strEntryIn N d (nb + BitVec.ofNat 64 (24 * (b - 1 - i))) (u.key i) (u.val i)

/-- The block of a table of `b` buckets. -/
abbrev tabBlk (nb : BitVec 64) (b : Nat) : BitVec 64 × Nat := (nb, 25 * b + 16)

/-- The start of the block of the table `t` at `ctrl`. -/
abbrev oldAt (ctrl : BitVec 64) (t : Tab) : BitVec 64 := ctrl - BitVec.ofNat 64 (24 * (t.mask + 1))

end

public section

variable {N : BitVec 64 → Prop} {d d' : DataMem} {a a' nb ctrl : BitVec 64} {b i : Nat} {t u : Tab} {k : String} {v : Nat}

/-- The same bytes at another address are the same word. -/
theorem wordAt_move {n v : Nat} (h : WordAt d a n v)
    (hs : ∀ o < n, d'.get? (a' + BitVec.ofNat 64 o) = d.get? (a + BitVec.ofNat 64 o)) : WordAt d' a' n v := by
  refine ⟨fun i hi ↦ by rw [hs i hi]; exact h.1 i hi, Eq.trans ?_ h.2⟩
  unfold wordOf
  congr 1
  refine List.map_congr_left fun i hi ↦ ?_
  rw [hs i (List.mem_range.mp hi)]

/-- **An entry's 24 bytes at another address are the entry**, if the names' bytes are the same. -/
theorem entry_move (h : strEntryIn N d a k v) (hs : ∀ o < 24, d'.get? (a' + BitVec.ofNat 64 o) = d.get? (a + BitVec.ofNat 64 o))
    (hN : ∀ q, N q → d'.get? q = d.get? q) : strEntryIn N d' a' k v := by
  obtain ⟨⟨⟨p, h1, h2, h3, h4⟩, h5⟩, p', h6, h7⟩ := h
  obtain rfl : p = p' := BitVec.eq_of_toNat_eq (h1.2.symm.trans h6.2)
  have w : ∀ {o n x : Nat}, o + n ≤ 24 → WordAt d (a + BitVec.ofNat 64 o) n x → WordAt d' (a' + BitVec.ofNat 64 o) n x :=
    fun ho hw ↦ wordAt_move hw fun j hj ↦ by
      rw [addr_add, addr_add]
      exact hs _ (by omega)
  have w0 : WordAt d' a' 8 p.toNat := wordAt_move h1 fun j hj ↦ hs j (by omega)
  refine ⟨⟨⟨p, w0, w (o := 8) (by decide) h2, fun j hj ↦ ?_, h4⟩, w (o := 16) (by decide) h5⟩, p, w0, h7⟩
  rw [hN _ (h7 j (by rwa [name_len] at hj))]
  exact h3 j hj

theorem TabAt.agree (h : TabAt N d nb b u)
    (hs : ∀ o < 25 * b + 16, d'.get? (nb + BitVec.ofNat 64 o) = d.get? (nb + BitVec.ofNat 64 o))
    (hN : ∀ q, N q → d'.get? q = d.get? q) : TabAt N d' nb b u where
  ctrlB j hj := (hs _ (by omega)).trans (h.ctrlB j hj)
  elems i hi hf := entry_move (h.elems i hi hf) (fun o ho ↦ by
    rw [addr_add]
    exact hs _ (by omega)) hN

/-- **One bucket written**: its control byte and its mirror, its entry, and nothing else of the block. -/
theorem TabAt.put (h : TabAt N d nb b u) (hs : u.Shape) (hm : u.mask + 1 = b) (hi : i < b) {c : UInt8}
    (hc : ∀ j < b + 15, j = i ∨ j = RawTable.mirrorPos u.mask i →
      d'.get? (nb + BitVec.ofNat 64 (24 * b + j)) = some c)
    (he : strEntryIn N d' (nb + BitVec.ofNat 64 (24 * (b - 1 - i))) k v)
    (ho : ∀ o < 25 * b + 16, ¬ (24 * (b - 1 - i) ≤ o ∧ o < 24 * (b - 1 - i) + 24) → o ≠ 24 * b + i →
      o ≠ 24 * b + RawTable.mirrorPos u.mask i →
        d'.get? (nb + BitVec.ofNat 64 o) = d.get? (nb + BitVec.ofNat 64 o))
    (hN : ∀ q, N q → d'.get? q = d.get? q) : TabAt N d' nb b (u.setSlot i k v c) where
  ctrlB j hj := by
    show _ = some (if j = i ∨ j = RawTable.mirrorPos u.mask i then c else u.ctrl j)
    by_cases hp : j = i ∨ j = RawTable.mirrorPos u.mask i
    · rw [ite_eq_left hp]
      exact hc j hj hp
    · rw [ite_eq_right hp, ho _ (by omega) (by omega) (by omega) (by omega)]
      exact h.ctrlB j hj
  elems i' hi' hf := by
    show strEntryIn N d' _ (if i' = i then k else u.key i') (if i' = i then v else u.val i')
    by_cases hii : i' = i
    · rw [ite_eq_left hii, ite_eq_left hii, hii]
      exact he
    · rw [ite_eq_right hii, ite_eq_right hii]
      have hf' : u.Full i' := by
        have h1 : (u.setSlot i k v c).ctrl i' = u.ctrl i' := hs.setCtrl_other (by omega) (by omega) hii c
        unfold RawTable.Full at hf ⊢
        rwa [h1] at hf
      refine entry_move (h.elems i' hi' hf') (fun o ho' ↦ ?_) hN
      rw [addr_add]
      exact ho _ (by omega) (by omega) (by omega) (by omega)

theorem ctrl_eq : ctrl = oldAt ctrl t + BitVec.ofNat 64 (24 * (t.mask + 1)) := (BitVec.sub_add_cancel _ _).symm

/-- **An allocated table's block**, by offsets from its start. -/
theorem TabAt.of (h : RawTableAtBy 24 (strEntryIn N) d a ctrl t) : TabAt N d (oldAt ctrl t) (t.mask + 1) t where
  ctrlB j hj := by
    rw [← addr_add, ← ctrl_eq]
    exact h.ctrlBytes j (by unfold ctrlLen; omega)
  elems i hi hf := by
    rw [← bucket_base (by omega), ← ctrl_eq]
    exact h.elems i (by omega) hf

/-- **A table's block and its header's words** are the table. -/
theorem TabAt.table (h : TabAt N d nb b u) (hm : u.mask + 1 = b) {ctrl : BitVec 64} (hc : ctrl = nb + BitVec.ofNat 64 (24 * b))
    (h0 : WordAt d a 8 ctrl.toNat) (h8 : WordAt d (a + 8#64) 8 u.mask) (h16 : WordAt d (a + 16#64) 8 u.growth)
    (h24 : WordAt d (a + 24#64) 8 u.items) (hal : ctrl.toNat % 16 = 0) : RawTableAtBy 24 (strEntryIn N) d a ctrl u where
  ptr := h0
  mask := h8
  growth := h16
  items := h24
  align := hal
  ctrlBytes j hj := by
    unfold ctrlLen at hj
    rw [hc, addr_add]
    exact h.ctrlB j (by omega)
  elems i hi hf := by
    rw [hc, bucket_base (by omega)]
    exact h.elems i (by omega) hf

end

end ProverX64V3Clmul.Execute.ExecOnce.StrRehash
