module

public import ProverX64V3Clmul.Execute.ExecOnce.LoopFix
import ProverAsm.Runtime.DispatchRt
import ProverAsm.Runtime.Word
import ProverAsm.Heavy

/-!
# `execute_once` (x86-64): `stream_of` with one more entry

- `StrHdr.ins`: the buffers with the name's entry in bucket `i`;
- `tab_off`: the control bytes and the buckets as offsets in the table's block;
- `ins_write`: the memory, from the slot's byte, its mirror and the bucket's 20 bytes written;
- `ins_strA`: what then holds whatever the memory.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region)
open ProverAsm.Runtime.HashTable (RawTable ctrlEmpty)
open ProverAsm.Runtime.HashTable.RawTable (mirrorPos)
open ProverX64V3Clmul.Execute.ExecOnce.PlanJob (strFoldHash)

@[expose] public section

/-- **The buffers with the entry `(s, n)`** in bucket `i`, its name's bytes at `p`. -/
def StrHdr.ins (h : StrHdr) (i : Nat) (s : String) (p : BitVec 64) (n : Nat) : StrHdr :=
  { h with
    t := h.t.setSlot i s n (HashTable.h2 (strFoldHash s))
    kq := fun j ↦ if j = i then p else h.kq j }

/-- The map with `s`. -/
def tmIns (tm : String → Option Nat) (s : String) (n : Nat) : String → Option Nat :=
  fun x ↦ if x = s then some n else tm x

end

public section

/-- A bucket as an offset in the table's block. -/
theorem bktI_addr (ctrl : BitVec 64) {C i : Nat} (h : 24 * (i + 1) ≤ C) :
    HashTable.bucketAt ctrl 24 i = ctrl - BitVec.ofNat 64 C + BitVec.ofNat 64 (C - 24 * (i + 1)) := by
  unfold HashTable.bucketAt
  have h1 : BitVec.ofNat 64 C = BitVec.ofNat 64 (24 * (i + 1)) + BitVec.ofNat 64 (C - 24 * (i + 1)) := by
    rw [← BitVec.ofNat_add, Nat.add_sub_cancel' h]
  rw [h1]
  exact (sub_add_part _ _ _).symm

theorem off_ne {x : BitVec 64} {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : a ≠ b) :
    x + BitVec.ofNat 64 a ≠ x + BitVec.ofNat 64 b := fun he ↦ by
  have h' : BitVec.ofNat 64 a = BitVec.ofNat 64 b := by simpa using he
  exact h (ofNat_eq ha hb h')

section
variable [Kraken.Labels] {c : Call} {bl0 : List Region} {M0 : DataMem → Prop} {h : StrHdr} {ss : List StrE}
  {ps : List Nat} {tm : String → Option Nat} {σ' : RtState} {d : MachineData} {d0 d' : DataMem} {n i : Nat}
  {s : String} {p : BitVec 64}

/-- **The memory with one more entry**, from `d0`: the slot's byte, its mirror, the bucket; every other held byte
kept. -/
theorem ins_write (he : Entry c) (hO : MidOk c bl0 M0 h ss.length ps.length tm)
    (hrt : c.fr.RtNow σ' (h.blocks ++ bl0) d) (hM : StrM c M0 h ss ps d0) (hi : i ≤ h.t.mask)
    (hkeep : ∀ a, Held c (h.blocks ++ bl0) a → a ≠ h.ctrl + BitVec.ofNat 64 i →
      a ≠ h.ctrl + BitVec.ofNat 64 (mirrorPos h.t.mask i) → ¬ InRange (HashTable.bucketAt h.ctrl 24 i) 24 a →
      d'.get? a = d0.get? a)
    (h1 : d'.get? (h.ctrl + BitVec.ofNat 64 i) = some (HashTable.h2 (strFoldHash s)))
    (h2 : d'.get? (h.ctrl + BitVec.ofNat 64 (mirrorPos h.t.mask i)) = some (HashTable.h2 (strFoldHash s)))
    (hk : M0 d' → StrRefP d' (HashTable.bucketAt h.ctrl 24 i) p s)
    (hv : WordAt d' (HashTable.bucketAt h.ctrl 24 i + BitVec.ofNat 64 16) 4 n) :
    StrM c M0 (h.ins i s p n) ss ps d' := by
  have hYt := hO.tblk
  have hY := mem_t (bl0 := bl0) hYt
  have hnw : NoWrap _ _ := (hrt.handed _ hY).2.1
  have hnd := (perm_t (h := h) (bl0 := bl0)).nodup_iff.mp hO.nd
  have hC : 24 * (h.t.mask + 1) ≤ HashTable.ctrlOff 24 (h.t.mask + 1) := by
    unfold HashTable.ctrlOff
    omega
  have hml := mirror_lt h.t.mask i
  have hmo := mirror_or hO.rep hi
  have hrest : ∀ a, Held c (h.s.block 40 ++ (h.p.block 8 ++ bl0)) a → ¬ InRange
      (h.ctrl - BitVec.ofNat 64 (HashTable.ctrlOff 24 (h.t.mask + 1)))
      (HashTable.ctrlOff 24 (h.t.mask + 1) + h.t.mask + 1 + 16) a := fun a ha ↦
    held_off_blk he hrt hY (fun _ hZ ↦ (perm_t (h := h) (bl0 := bl0)).mem_iff.mpr (List.mem_append_right _ hZ))
      (fun hZ ↦ (List.nodup_append.mp hnd).2.2 _ hYt _ hZ rfl) ha
  have hblk : ∀ a, InRange (h.ctrl - BitVec.ofNat 64 (HashTable.ctrlOff 24 (h.t.mask + 1)))
      (HashTable.ctrlOff 24 (h.t.mask + 1) + h.t.mask + 1 + 16) a → Held c (h.blocks ++ bl0) a := fun a ha ↦
    .inl ⟨_, hY, ha⟩
  have cA := ctrl_addr h.ctrl (HashTable.ctrlOff 24 (h.t.mask + 1))
  have bA : ∀ j ≤ h.t.mask, HashTable.bucketAt h.ctrl 24 j =
      h.ctrl - BitVec.ofNat 64 (HashTable.ctrlOff 24 (h.t.mask + 1)) +
        BitVec.ofNat 64 (HashTable.ctrlOff 24 (h.t.mask + 1) - 24 * (j + 1)) := fun j hj ↦ bktI_addr _ (by omega)
  -- offsets in the table's block from here on
  generalize h.ctrl - BitVec.ofNat 64 (HashTable.ctrlOff 24 (h.t.mask + 1)) = x at hnw hrest hblk cA bA
  generalize HashTable.ctrlOff 24 (h.t.mask + 1) = C at hnw hC hrest hblk cA bA
  have hnw' : x.toNat + (C + h.t.mask + 1 + 16) ≤ 2 ^ 64 := hnw
  -- a byte at an offset of the block, off the three places
  have keepO : ∀ o < C + h.t.mask + 1 + 16, o ≠ C + i → o ≠ C + mirrorPos h.t.mask i →
      (o < C - 24 * (i + 1) ∨ C - 24 * (i + 1) + 24 ≤ o) →
      d'.get? (x + BitVec.ofNat 64 o) = d0.get? (x + BitVec.ofNat 64 o) := fun o ho n1 n2 n3 ↦ by
    refine hkeep _ (hblk _ (ProverX64V3Clmul.Hints.inRange_off0 ho)) ?_ ?_ ?_
    · rw [← cA]
      exact off_ne (by omega) (by omega) n1
    · rw [← cA]
      exact off_ne (by omega) (by omega) n2
    · rw [bA i hi]
      exact slot_off hnw (by omega) ho n3
  have hoff : ∀ a, Held c (h.s.block 40 ++ (h.p.block 8 ++ bl0)) a → d'.get? a = d0.get? a := fun a ha ↦ by
    have hn := hrest a ha
    refine hkeep a (ha.mono fun _ hZ ↦ (perm_t (h := h) (bl0 := bl0)).mem_iff.mpr (List.mem_append_right _ hZ))
      (fun e ↦ hn ?_) (fun e ↦ hn ?_) fun hin ↦ hn ?_
    · rw [e, ← cA]
      exact ProverX64V3Clmul.Hints.inRange_off0 (by omega)
    · rw [e, ← cA]
      exact ProverX64V3Clmul.Hints.inRange_off0 (by omega)
    · rw [bA i hi] at hin
      exact slot_sub (by omega) hin
  have hM0 := hO.held _ _ (fun a ha ↦ hoff a (ha.mono fun _ hZ ↦
    List.mem_append_right _ (List.mem_append_right _ hZ))) hM.1
  refine ⟨hM0, (strs_held hO.sLe).mono (fun _ hZ ↦ List.mem_append_left _ hZ) _ _ hoff hM.2.str,
    (pops_held hO.pLe).mono (fun _ hZ ↦ List.mem_append_right _ (List.mem_append_left _ hZ)) _ _ hoff hM.2.pop,
    fun j hj ↦ ?_, fun j hj hf ↦ ?_⟩
  · -- a control byte
    have hj' : j < h.t.mask + 16 := hj
    show d'.get? (h.ctrl + BitVec.ofNat 64 j) =
      some (if j = i ∨ j = mirrorPos h.t.mask i then HashTable.h2 (strFoldHash s) else h.t.ctrl j)
    by_cases h3 : j = i
    · rw [ite_eq_left (.inl h3), h3]
      exact h1
    by_cases h4 : j = mirrorPos h.t.mask i
    · rw [ite_eq_left (.inr h4), h4]
      exact h2
    · rw [ite_eq_right (fun h ↦ h.elim h3 h4), ← hM.2.tab.bytes j hj, ← cA]
      exact keepO _ (by omega) (by omega) (by omega) (by omega)
  · -- an entry
    have hj' : j ≤ h.t.mask := hj
    show StrRefP d' (HashTable.bucketAt h.ctrl 24 j) (if j = i then p else h.kq j) (if j = i then s else h.t.key j) ∧
      WordAt d' (HashTable.bucketAt h.ctrl 24 j + BitVec.ofNat 64 16) 4 (if j = i then n else h.t.val j)
    by_cases h3 : j = i
    · rw [ite_eq_left h3, ite_eq_left h3, ite_eq_left h3, h3]
      exact ⟨hk hM0, hv⟩
    · rw [ite_eq_right h3, ite_eq_right h3, ite_eq_right h3]
      have hf' : ((if j = i ∨ j = mirrorPos h.t.mask i then HashTable.h2 (strFoldHash s) else h.t.ctrl j)).toNat <
        0x80 := hf
      rw [ite_eq_right (fun h ↦ h.elim h3 (by omega))] at hf'
      obtain ⟨e1, e2⟩ := hM.2.tab.ent j hj' hf'
      have kb : ∀ q < 24, d'.get? (HashTable.bucketAt h.ctrl 24 j + BitVec.ofNat 64 q) =
          d0.get? (HashTable.bucketAt h.ctrl 24 j + BitVec.ofNat 64 q) := fun q hq ↦ by
        rw [bA j hj', addr_add]
        exact keepO _ (by omega) (by omega) (by omega) (by omega)
      refine ⟨e1.same (hO.key j hj' hf') (fun q hq ↦ kb q (by omega)) fun b m hb q hq ↦ hoff _ (held_area hb q hq),
        word_same e2 fun q hq ↦ ?_⟩
      rw [addr_add]
      exact kb _ (by omega)

/-- **The state with one more entry**, whatever the memory: `ss` ends with the new stream, of the name `s`. -/
theorem ins_strA {ss0 : List StrE} {en : StrE} (hss : ss = ss0 ++ [en]) (hen : en.1 = s) (hn : ss0.length = n)
    (hO : MidOk c bl0 M0 h ss.length ps.length tm) (hl : ps.length = ss.length)
    (hmap : ∀ s w, tm s = some w ↔ ∃ hi : w < ss0.length, ss0[w].1 = s) (hs : tm s = none) (hN : NameOk c p s)
    (hins : h.t.findInsertSlot (strFoldHash s) = some i) :
    StrA c bl0 M0 (h.ins i s p n) ss ps (tmIns tm s n) := by
  obtain ⟨hi, hnf, -⟩ := hO.rep.findInsertSlot_spec hins
  have hmo := mirror_or hO.rep hi
  refine ⟨{ len := hl, sLe := hO.sLe, pLe := hl ▸ hO.pLe, sLt := hO.sLt, pLt := hO.pLt, lt32 := hO.s32,
            rep := hO.rep.insert hs (strFoldHash_lt s) hins fun _ ↦ hO.room
            noDel := noDel_set hO.noDel (HashTable.RawTable.h2_ne_deleted (strFoldHash_lt s))
            map := fun x w ↦ ?_, al := hO.al, stat := fun h0 ↦ absurd h0 hO.mask, key := fun j hj hf ↦ ?_ },
    hO.nd, hO.held⟩
  · subst hss hn
    unfold tmIns
    by_cases hx : x = s
    · rw [ite_eq_left hx]
      constructor
      · intro h
        cases h
        refine ⟨by rw [List.length_append, List.length_singleton]; exact Nat.lt_succ_self _, ?_⟩
        rw [List.getElem_append_right (Nat.le_refl _)]
        simp only [Nat.sub_self, List.getElem_cons_zero]
        exact hen.trans hx.symm
      · rintro ⟨hw, h⟩
        rw [List.length_append, List.length_singleton] at hw
        rcases Nat.lt_succ_iff_lt_or_eq.mp hw with hw' | rfl
        · rw [List.getElem_append_left hw', hx] at h
          rw [(hmap s w).mpr ⟨hw', h⟩] at hs
          cases hs
        · rfl
    · rw [ite_eq_right hx, hmap]
      constructor
      · rintro ⟨hw, h⟩
        refine ⟨by rw [List.length_append]; exact Nat.lt_add_right _ hw, ?_⟩
        rw [List.getElem_append_left hw]
        exact h
      · rintro ⟨hw, h⟩
        rw [List.length_append, List.length_singleton] at hw
        rcases Nat.lt_succ_iff_lt_or_eq.mp hw with hw' | rfl
        · rw [List.getElem_append_left hw'] at h
          exact ⟨hw', h⟩
        · rw [List.getElem_append_right (Nat.le_refl _)] at h
          simp only [Nat.sub_self, List.getElem_cons_zero] at h
          exact absurd (h.symm.trans hen) hx
  · have hj' : j ≤ h.t.mask := hj
    show NameOk c (if j = i then p else h.kq j) (if j = i then s else h.t.key j)
    by_cases h3 : j = i
    · rw [ite_eq_left h3, ite_eq_left h3]
      exact hN
    · rw [ite_eq_right h3, ite_eq_right h3]
      have hf' : ((if j = i ∨ j = mirrorPos h.t.mask i then HashTable.h2 (strFoldHash s) else h.t.ctrl j)).toNat <
        0x80 := hf
      rw [ite_eq_right (fun h ↦ h.elim h3 (by omega))] at hf'
      exact hO.key j hj' hf'

#guard_axioms ins_write
#guard_axioms ins_strA

end

end

end ProverX64V3Clmul.Execute.ExecOnce
