module

public import ProverAsm.Commit.X64.Complete.Facts
public import ProverAsm.Commit.X64.Finish.Nodes
public import ProverAsm.Model.Keccak.Contract
public import ProverAsm.Model.Merkle.Complete.Stage

/-!
# `MerkleBuilder::complete`: one level of a climb, in memory

`hash_many_from_state_uninit` on `m` written nodes of level `j` from `f`, 64 bytes each, from the zero
state, into the slots of their parents: the model's `climbLevel` (`climb_mem`). Each parent is
`hashPair` of its children (`spongeFrom` of their bytes from the zero state), the children are
written, so every slot the call writes is a slot the climbed state holds: `Fr` carries over.

The flat layout: level `j`'s node `i` is at index `2^(h+1-cut) - 2^(h+1-j) + i` (`idx_eq`), the levels
end to end (`idx_lt_next`), below the buffer's length (`idx_lt_len`).
-/

namespace ProverAsm.Commit.X64.Complete

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.Merkle ProverAsm.Model.Merkle.Builder ProverAsm.Contract.Commit.Merkle
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash ProverAsm.Statement.Keccak
open ProverAsm.Commit.X64.Finish (flatStart_sub length_digestBytes shift_pow)

@[expose] public section

/-! ## Bytes -/

theorem length_bytesOf' (d : DataMem) (a : BitVec 64) (n : Nat) : (NativeRustcX64.bytesOf d a n).length = n := by
  simp [NativeRustcX64.bytesOf]

/-- Bytes in memory read back. -/
theorem bytesOf_of_bytesAt {d : DataMem} {a : BitVec 64} {bs : List UInt8} (h : BytesAt d a bs) :
    NativeRustcX64.bytesOf d a bs.length = bs := by
  apply List.ext_getElem (by simp [NativeRustcX64.bytesOf])
  intro i h1 h2
  simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range]
  rw [h i h2]
  rfl

/-- A window of the bytes from `a`. -/
theorem chunk_bytesOf (d : DataMem) (a : BitVec 64) {n len i : Nat} (h : (i + 1) * len ≤ n) :
    chunk (NativeRustcX64.bytesOf d a n) len i = NativeRustcX64.bytesOf d (a + BitVec.ofNat 64 (i * len)) len := by
  rw [Nat.succ_mul] at h
  apply List.ext_getElem
  · simp only [chunk, List.length_take, List.length_drop, length_bytesOf']; omega
  · intro t h1 h2
    simp only [chunk, List.getElem_take, List.getElem_drop]
    simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range, addr_add]

/-- The bytes from `a`, in two. -/
theorem bytesOf_split (d : DataMem) (a : BitVec 64) (k l : Nat) :
    NativeRustcX64.bytesOf d a (k + l) = NativeRustcX64.bytesOf d a k ++ NativeRustcX64.bytesOf d (a + BitVec.ofNat 64 k) l := by
  apply List.ext_getElem (by simp only [List.length_append, length_bytesOf'])
  intro t h1 h2
  rw [length_bytesOf'] at h1
  by_cases ht : t < k
  · rw [List.getElem_append_left (by rw [length_bytesOf']; exact ht)]
    simp [NativeRustcX64.bytesOf]
  · rw [List.getElem_append_right (by rw [length_bytesOf']; omega)]
    simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range, List.length_map, List.length_range, addr_add]
    rw [show k + (t - k) = t by omega]

/-- The digest at `i` of digests in memory. -/
theorem bytesAt_digest_get {d : DataMem} {a : BitVec 64} (g : Nat → Digest256) {n i : Nat} (hi : i < n)
    (h : BytesAt d a ((List.range n).flatMap fun t ↦ digestBytes (g t))) :
    BytesAt d (a + BitVec.ofNat 64 (32 * i)) (digestBytes (g i)) := by
  intro s hs
  rw [length_digestBytes] at hs
  rw [addr_add]
  have hsplit : (List.range n).flatMap (fun t ↦ digestBytes (g t)) =
      ((List.range i).flatMap fun t ↦ digestBytes (g t)) ++ digestBytes (g i) ++
        ((List.range (n - i - 1)).flatMap fun t ↦ digestBytes (g (i + 1 + t))) := by
    rw [show n = i + 1 + (n - i - 1) by omega, List.range_add, List.flatMap_append, List.range_succ,
      List.flatMap_append, List.flatMap_singleton, List.flatMap_map]
    simp only [show i + 1 + (n - i - 1) - i - 1 = n - i - 1 by omega]
  have hl : ((List.range i).flatMap fun t ↦ digestBytes (g t)).length = 32 * i := by
    rw [show ((List.range i).flatMap fun t ↦ digestBytes (g t)) = ((List.range i).map g).flatMap digestBytes by
      rw [List.flatMap_map], ProverAsm.Commit.X64.Finish.length_flatMap_digest, List.length_map, List.length_range]
  have := h (32 * i + s) (by rw [hsplit]; simp [hl, length_digestBytes]; omega)
  rw [this]
  simp only [hsplit, List.append_assoc]
  rw [List.getElem_append_right (by rw [hl]; omega), List.getElem_append_left (by rw [length_digestBytes]; simp [hl]; omega)]
  simp [hl]

/-- The zero state's lanes. -/
theorem lanesOf_zero : lanesOf (List.replicate 200 0) = Vector.replicate 25 0 := by decide

/-- **`spongeFrom` from the zero state of two digests' bytes is their `hashPair`.** -/
theorem spongeFrom_pair (l r : Digest256) :
    spongeFrom (Vector.replicate 25 0) (digestBytes l ++ digestBytes r) = hashPair keccakF1600 l r := rfl

/-! ## The flat layout -/

section
variable {N h cut : Nat}

/-- A node's index in the buffer. -/
abbrev idx (N cut j i : Nat) : Nat := flatStart N j - flatStart N cut + i

theorem idx_eq (hN : N = 2 ^ h) {j i : Nat} (hc : cut ≤ j) (hj : j ≤ h + 1) :
    idx N cut j i = 2 ^ (h + 1 - cut) - 2 ^ (h + 1 - j) + i := by
  unfold idx; rw [hN, flatStart_sub hc hj]

/-- A level's nodes come before the next level's. -/
theorem idx_lt_next (hN : N = 2 ^ h) {j i : Nat} (hc : cut ≤ j) (hj : j ≤ h) (hi : i < 2 ^ (h - j)) :
    idx N cut j i < idx N cut (j + 1) 0 := by
  rw [idx_eq hN hc (by omega), idx_eq hN (by omega) (by omega)]
  have e : 2 ^ (h + 1 - j) = 2 * 2 ^ (h - j) := by
    rw [show h + 1 - j = (h - j) + 1 by omega, Nat.pow_succ]; omega
  have e2 : 2 ^ (h + 1 - j) ≤ 2 ^ (h + 1 - cut) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [show h + 1 - (j + 1) = h - j by omega]
  omega

/-- The levels' starts grow. -/
theorem idx_mono (hN : N = 2 ^ h) {j j' : Nat} (hc : cut ≤ j) (hjj : j ≤ j') (hj : j' ≤ h + 1) :
    idx N cut j 0 ≤ idx N cut j' 0 := by
  rw [idx_eq hN hc (by omega), idx_eq hN (by omega) hj]
  have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show h + 1 - j' ≤ h + 1 - j by omega)
  omega

/-- Nodes of levels `j < j'` apart. -/
theorem idx_lt_of_lt (hN : N = 2 ^ h) {j j' i i' : Nat} (hc : cut ≤ j) (hjj : j < j') (hj : j' ≤ h)
    (hi : i < 2 ^ (h - j)) : idx N cut j i < idx N cut j' i' := by
  have h1 := idx_lt_next hN hc (by omega) hi
  have h2 := idx_mono hN (by omega : cut ≤ j + 1) (show j + 1 ≤ j' by omega) (by omega)
  unfold idx at *
  omega

/-- Every node from the cut up is in the buffer. -/
theorem idx_lt_len (hN : N = 2 ^ h) {j i : Nat} (hc : cut ≤ j) (hj : j ≤ h) (hi : i < 2 ^ (h - j)) :
    idx N cut j i < (2 * N) >>> cut - 1 := by
  rw [idx_eq hN hc (by omega), hN, show 2 * 2 ^ h = 2 ^ (h + 1) by rw [Nat.pow_succ]; omega,
    shift_pow (by omega)]
  have e : 2 ^ (h + 1 - j) = 2 * 2 ^ (h - j) := by
    rw [show h + 1 - j = (h - j) + 1 by omega, Nat.pow_succ]; omega
  have e2 : 2 ^ (h + 1 - j) ≤ 2 ^ (h + 1 - cut) := Nat.pow_le_pow_right (by decide) (by omega)
  have e3 := Nat.one_le_two_pow (n := h - j)
  omega

end

/-! ## The climb -/

namespace Call

variable {c : Call} {h : Nat}

/-- A node's slot's address. -/
theorem nodeAddr_toNat (hN : c.N = 2 ^ h) (hnw : NoWrap c.np (32 * c.len)) {j i : Nat} (hc : c.cut ≤ j)
    (hj : j ≤ h) (hi : i < 2 ^ (h - j)) :
    (c.nodeAddr j i).toNat = c.np.toNat + 32 * idx c.N c.cut j i := by
  have := idx_lt_len hN hc hj hi
  have hl : c.len = (2 * c.N) >>> c.cut - 1 := rfl
  have hi' : idx c.N c.cut j i = flatStart c.N j - flatStart c.N c.cut + i := rfl
  unfold NoWrap at hnw
  exact toNat_add_ofNat _ _ (by omega)

/-- The byte `s` of a node's slot. -/
theorem slot_toNat (hN : c.N = 2 ^ h) (hnw : NoWrap c.np (32 * c.len)) {j i s : Nat} (hc : c.cut ≤ j)
    (hj : j ≤ h) (hi : i < 2 ^ (h - j)) (hs : s < 32) :
    (c.nodeAddr j i + BitVec.ofNat 64 s).toNat = c.np.toNat + 32 * idx c.N c.cut j i + s := by
  have := idx_lt_len hN hc hj hi
  have hl : c.len = (2 * c.N) >>> c.cut - 1 := rfl
  unfold NoWrap at hnw
  rw [toNat_add_ofNat _ _ (by rw [nodeAddr_toNat hN hnw hc hj hi]; omega), nodeAddr_toNat hN hnw hc hj hi]

/-- `InRange` of a range that does not wrap, by `toNat`s. -/
theorem inRange_toNat {b a : BitVec 64} {n : Nat} (hb : b.toNat + n ≤ 2 ^ 64) :
    InRange b n a ↔ b.toNat ≤ a.toNat ∧ a.toNat < b.toNat + n := inRange_iff hb

/-- The climbed state's fields but its nodes are the call's. -/
theorem climbLevel_shape {stc : Builder} (hst : ∃ nodes units, stc = { c.st with nodes, units }) (j f m : Nat) :
    ∃ nodes units, stc.climbLevel keccakF1600 j f m = { c.st with nodes, units } := by
  obtain ⟨nd, us, rfl⟩ := hst
  rw [climbLevel_with]
  exact ⟨_, us, rfl⟩

/-- A byte of the parents' slots is a byte of a written node's slot. -/
theorem out_slot (hN : c.N = 2 ^ h) (hnw : NoWrap c.np (32 * c.len)) {st' : Builder}
    (hst : ∃ nodes units, st' = { c.st with nodes, units }) {j f m : Nat} (hc : c.cut ≤ j) (hj : j + 1 ≤ h)
    (hfm : f / 2 + m / 2 ≤ 2 ^ (h - (j + 1)))
    (hw : ∀ i, f / 2 ≤ i → i < f / 2 + m / 2 → (st'.nodes (j + 1) i).isSome) {a : BitVec 64}
    (ha : InRange (c.nodeAddr (j + 1) (f / 2)) (32 * (m / 2)) a) : NodeSlots c.np st' a := by
  obtain ⟨nd, us, rfl⟩ := hst
  have hm0 : 0 < m / 2 := by
    rcases Nat.eq_zero_or_pos (m / 2) with h0 | h0
    · rw [h0] at ha; unfold InRange at ha; omega
    · exact h0
  have hlast := idx_lt_len hN (show c.cut ≤ j + 1 by omega) hj (show f / 2 + m / 2 - 1 < 2 ^ (h - (j + 1)) by omega)
  have hO := nodeAddr_toNat hN hnw (show c.cut ≤ j + 1 by omega) hj (show f / 2 < 2 ^ (h - (j + 1)) by omega)
  have hl : c.len = (2 * c.N) >>> c.cut - 1 := rfl
  have hidx : ∀ x, idx c.N c.cut (j + 1) x = flatStart c.N (j + 1) - flatStart c.N c.cut + x := fun _ => rfl
  rw [hidx] at hlast hO
  unfold NoWrap at hnw
  rw [inRange_toNat (by rw [hO]; omega), hO] at ha
  have hlog : Nat.log2 c.N = h := by rw [hN, Nat.log2_two_pow]
  refine ⟨j + 1, f / 2 + (a.toNat - (c.nodeAddr (j + 1) (f / 2)).toNat) / 32, hc.trans (by omega),
    by simp only [hlog]; omega, ?_, hw _ (by omega) ?_, ?_⟩
  · show _ < c.N >>> (j + 1)
    rw [shiftRight_two_pow hN (by omega), hO]
    have : (a.toNat - (c.np.toNat + 32 * (flatStart c.N (j + 1) - flatStart c.N c.cut + f / 2))) / 32 < m / 2 := by
      omega
    omega
  · rw [hO]; omega
  · have hs := nodeAddr_toNat (c := c) hN hnw (show c.cut ≤ j + 1 by omega) hj
      (i := f / 2 + (a.toNat - (c.nodeAddr (j + 1) (f / 2)).toNat) / 32) (by rw [hO]; omega)
    rw [hidx, hO] at hs
    show InRange (c.nodeAddr (j + 1) _) 32 a
    rw [hO, inRange_toNat (by rw [hs]; omega), hs]
    omega

/-- A counter's byte is a byte of the counters' regions. -/
theorem ctr_byte {j u t : Nat} (hj : j < c.ups.length) (hu : u < unitCount c.st j) (ht : t < 8) :
    InRegions (builderRegions c.p c.np c.up c.ups none c.st).tail.tail
      (off (c.ups.getD j 0) (8 * u) + BitVec.ofNat 64 t) := by
  refine ⟨(c.ups.getD j 0, 8 * unitCount c.st j), ?_, ?_⟩
  · simp only [builderRegions, List.tail_cons, Option.toList_none, List.append_nil]
    exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)
  · show ((off (c.ups.getD j 0) (8 * u) + BitVec.ofNat 64 t) - c.ups.getD j 0).toNat < 8 * unitCount c.st j
    rw [addr_add, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (by omega)

/-- **One level of a climb, in memory**: `hash_many_from_state_uninit` of the `m` written nodes of level `j`
from `f` into their parents' slots leaves the model's `climbLevel` in memory, every slot it wrote one the
climbed state holds. -/
theorem climb_mem (hN : c.N = 2 ^ h) (hnw : NoWrap c.np (32 * c.len))
    (hctr : ∀ a, InRegions (builderRegions c.p c.np c.up c.ups none c.st).tail.tail a →
      ¬scratch c.m0 c.S a ∧ ¬InRange c.np (32 * c.len) a)
    (hnps : ∀ a, InRange c.np (32 * c.len) a → ¬scratch c.m0 c.S a)
    {stc : Builder} {d d' : MachineData} (hM : c.Mem stc d) (hF : c.Fr stc d)
    {j f m : Nat} (hc : c.cut ≤ j) (hj : j + 1 ≤ h) (hm : m % 2 = 0) (hm0 : 0 < m) (hf : f % 2 = 0)
    (hfm : f + m ≤ 2 ^ (h - j))
    (hw : ∀ i, f ≤ i → i < f + m → (stc.nodes j i).isSome)
    (hout : BytesAt d'.dmem (c.nodeAddr (j + 1) (f / 2))
      (hashMany (bytesOf d.dmem (c.nodeAddr j f) (32 * m)) 64 (Vector.replicate 25 0) (m / 2)))
    (hsame : SameOutside d.dmem d'.dmem
      (fun a => InRange (c.nodeAddr (j + 1) (f / 2)) (32 * (m / 2)) a ∨ scratch c.m0 c.S a)) :
    c.Mem (stc.climbLevel keccakF1600 j f m) d' ∧ c.Fr (stc.climbLevel keccakF1600 j f m) d' ∧
      ∀ i, f / 2 ≤ i → i < f / 2 + m / 2 → ((stc.climbLevel keccakF1600 j f m).nodes (j + 1) i).isSome := by
  obtain ⟨hst, hNA, hUA⟩ := hM
  have hpow : 2 ^ (h - j) = 2 * 2 ^ (h - (j + 1)) := by
    rw [show h - j = (h - (j + 1)) + 1 by omega, Nat.pow_succ]; omega
  have hfm' : f / 2 + m / 2 ≤ 2 ^ (h - (j + 1)) := by omega
  -- The children are written: the parents are, and nothing is unwritten.
  obtain ⟨hgrow, hpar⟩ := climbLevel_written (π := keccakF1600) stc j f m fun t ht =>
    ⟨hw _ (by omega) (by omega), hw _ (by omega) (by omega)⟩
  have hpar' : ∀ i, f / 2 ≤ i → i < f / 2 + m / 2 →
      ((stc.climbLevel keccakF1600 j f m).nodes (j + 1) i).isSome := fun i h1 h2 => by
    have := hpar (i - f / 2) (by omega)
    rwa [show f / 2 + (i - f / 2) = i by omega] at this
  have hst' := climbLevel_shape (c := c) hst j f m
  have hunits : (stc.climbLevel keccakF1600 j f m).units = stc.units := by
    rw [climbLevel_with]
  -- The parents' slots.
  have hlog : Nat.log2 c.N = h := by rw [hN, Nat.log2_two_pow]
  have hO := nodeAddr_toNat (c := c) hN hnw (show c.cut ≤ j + 1 by omega) (by omega)
    (show f / 2 < 2 ^ (h - (j + 1)) by omega)
  have hlast := idx_lt_len hN (show c.cut ≤ j + 1 by omega) (show j + 1 ≤ h by omega)
    (show f / 2 + m / 2 - 1 < 2 ^ (h - (j + 1)) by omega)
  have hl : c.len = (2 * c.N) >>> c.cut - 1 := rfl
  have hidx : ∀ j' x, idx c.N c.cut j' x = flatStart c.N j' - flatStart c.N c.cut + x := fun _ _ => rfl
  have hOn : (c.nodeAddr (j + 1) (f / 2)).toNat + 32 * (m / 2) ≤ 2 ^ 64 := by
    unfold NoWrap at hnw; rw [hO, hidx]; rw [hidx] at hlast; omega
  have hOin : ∀ a, InRange (c.nodeAddr (j + 1) (f / 2)) (32 * (m / 2)) a → InRange c.np (32 * c.len) a := by
    intro a ha
    unfold NoWrap at hnw
    rw [inRange_toNat hOn, hO] at ha
    rw [inRange_toNat hnw]
    rw [hidx] at hlast
    rw [hidx] at ha
    omega
  -- A slot outside the parents' is kept.
  have hkeep : ∀ j' i' s, c.cut ≤ j' → j' ≤ h → i' < 2 ^ (h - j') → s < 32 →
      ¬(j' = j + 1 ∧ f / 2 ≤ i' ∧ i' < f / 2 + m / 2) →
      d'.dmem.get? (c.nodeAddr j' i' + BitVec.ofNat 64 s) = d.dmem.get? (c.nodeAddr j' i' + BitVec.ofNat 64 s) := by
    intro j' i' s hc' hj' hi' hs hne
    refine hsame _ fun hx => hx.elim (fun hx => ?_) fun hx => hnps _ ?_ hx
    · rw [inRange_toNat hOn, hO, slot_toNat hN hnw hc' hj' hi' hs] at hx
      rcases Nat.lt_trichotomy j' (j + 1) with hlt | heq | hgt
      · have := idx_lt_of_lt (i' := f / 2) hN hc' hlt (by omega) hi'
        omega
      · subst heq
        unfold idx at hx
        omega
      · have := idx_lt_of_lt (i := f / 2 + m / 2 - 1) (i' := i') hN (show c.cut ≤ j + 1 by omega) hgt hj'
          (by omega)
        unfold idx at this hx
        omega
    · unfold NoWrap at hnw
      rw [inRange_toNat hnw, slot_toNat hN hnw hc' hj' hi' hs]
      have := idx_lt_len hN hc' hj' hi'
      omega
  refine ⟨⟨hst', fun j' i' v hc' hj' hi' hv => ?_, fun j' hj' u hu => ?_⟩, fun a ha => ?_, hpar'⟩
  · rw [hlog] at hj'
    rw [shiftRight_two_pow hN hj'] at hi'
    rw [climbLevel_nodes] at hv
    split at hv
    · -- A parent: the hash of its children's bytes.
      rename_i hnew
      obtain ⟨rfl, h1, h2⟩ := hnew
      unfold parentOf at hv
      cases hlv : stc.nodes j (2 * i') with
      | none => rw [hlv] at hv; cases hv
      | some l =>
        cases hrv : stc.nodes j (2 * i' + 1) with
        | none => rw [hlv, hrv] at hv; cases hv
        | some r =>
          rw [hlv, hrv] at hv
          cases hv
          have ht : i' - f / 2 < m / 2 := by omega
          have hd := bytesAt_digest_get _ ht hout
          have hchunk : chunk (bytesOf d.dmem (c.nodeAddr j f) (32 * m)) 64 (i' - f / 2) =
              digestBytes l ++ digestBytes r := by
            rw [chunk_bytesOf _ _ (by omega)]
            have hsp := bytesOf_split d.dmem (c.nodeAddr j f + BitVec.ofNat 64 ((i' - f / 2) * 64)) 32 32
            rw [show NativeRustcX64.bytesOf d.dmem (c.nodeAddr j f + BitVec.ofNat 64 ((i' - f / 2) * 64)) 64 = _
              from hsp]
            have hl' := hNA j (2 * i') l hc (by rw [hlog]; omega) (by rw [shiftRight_two_pow hN (by omega)]; omega) hlv
            have hr' := hNA j (2 * i' + 1) r hc (by rw [hlog]; omega) (by rw [shiftRight_two_pow hN (by omega)]; omega) hrv
            have e1 : c.nodeAddr j f + BitVec.ofNat 64 ((i' - f / 2) * 64) = c.nodeAddr j (2 * i') := by
              show c.np + _ + _ = c.np + _
              rw [addr_add]; congr 2; omega
            have e2 : c.nodeAddr j (2 * i') + BitVec.ofNat 64 32 = c.nodeAddr j (2 * i' + 1) := by
              show c.np + _ + _ = c.np + _
              rw [addr_add]; congr 2
            rw [e1, e2, ← length_digestBytes l, bytesOf_of_bytesAt hl', length_digestBytes, ← length_digestBytes r,
              bytesOf_of_bytesAt hr']
          rw [hchunk, spongeFrom_pair] at hd
          have e3 : c.nodeAddr (j + 1) (f / 2) + BitVec.ofNat 64 (32 * (i' - f / 2)) = c.nodeAddr (j + 1) i' := by
            show c.np + _ + _ = c.np + _
            rw [addr_add]; congr 2
            unfold flatStart; omega
          rwa [e3] at hd
    · -- Any other node: its slot is kept.
      rename_i hne
      intro s hs
      rw [length_digestBytes] at hs
      rw [hkeep j' i' s hc' hj' hi' hs hne]
      exact hNA j' i' v hc' (by rw [hlog]; exact hj') (by rw [shiftRight_two_pow hN hj']; exact hi') hv s
        (by rw [length_digestBytes]; exact hs)
  · -- The counters: kept.
    rw [hunits]
    refine ⟨(hUA j' hj' u hu).1, fun t ht => ?_⟩
    have hb := ctr_byte (c := c) hj' hu (show t < 8 by simpa [NativeRustc.length_wordBytes] using ht)
    obtain ⟨hs, hn⟩ := hctr _ hb
    rw [hsame _ fun hx => hx.elim (fun hx => hn (hOin _ hx)) hs]
    exact (hUA j' hj' u hu).2 t ht
  · -- Memory as at the entry but where the climbed state allows.
    by_cases hx : InRange (c.nodeAddr (j + 1) (f / 2)) (32 * (m / 2)) a
    · exact absurd (.inr (.inl (out_slot hN hnw hst' hc hj hfm' hpar' hx))) ha
    · have hsc : ¬scratch c.m0 c.S a := fun h => ha (.inl h)
      rw [hsame a fun h => h.elim hx hsc]
      refine hF a fun h => ha ?_
      rcases h with h | h | h
      · exact .inl h
      · obtain ⟨j', i', hc', hj', hi', hv, hr⟩ := h
        have hg := hgrow j' i' hv
        obtain ⟨nd, us, rfl⟩ := hst
        obtain ⟨nd', us', he⟩ := hst'
        unfold Builder.Written at hg
        rw [he] at hg ⊢
        exact .inr (.inl ⟨j', i', hc', hj', hi', hg, hr⟩)
      · obtain ⟨nd, us, rfl⟩ := hst
        obtain ⟨nd', us', he⟩ := hst'
        exact .inr (.inr (by rw [he]; exact h))

end Call

end

end ProverAsm.Commit.X64.Complete
