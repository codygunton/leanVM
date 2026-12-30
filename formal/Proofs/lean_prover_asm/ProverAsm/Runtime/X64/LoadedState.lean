module

public import ProverAsm.Runtime.X64.LoadedBlock
import ProverAsm.Heavy

/-!
# For a given block and given slot words, a memory that the loader's rule describes exists

`FileLoaded` and `FirstLoaded` are premises on the memory of a process. For a file that `stateOk` accepts, and for a block that the caller chooses
(`blk` at or above `top`, with room for `k + 8` bytes below `2 ^ 64`) and slot words `w` that the caller supplies, one memory has both. `stateOk` alone
chooses no block and no slot word.

- `exists_mem`: each partial function on the addresses is a memory.
- `exists_words`: the bytes of a function `t`, with other 8-byte words at the addresses `W`.
- `loaded_exists`: a memory with the file's bytes, its relative words, the words `w` at the slots `G`, and the first bytes of a thread's block at `blk`,
  with the block's address at the thread pointer. At all other addresses above the file it is `rest`, so a stack, a heap and an input can be there.

**What this shows.** The rule does not contradict itself on such a file. The memory is a model's, at the load base 0. It says nothing of a process, and
nothing of a run.
-/

namespace ProverAsm.Runtime.X64

open NativeRustc.Binary.Elf64 NativeRustcX64 ProverAsm.Runtime

@[expose] public section

/-- **The file's places fit the rule**, below `top`: each relocation writes one aligned word; the segments are apart; the statics' ranges `S` are below
`top`, the thread-locals' ranges `T` in the first `k` bytes of the block; at each slot of `G` is a relocation, and no relative one. -/
def stateOk (f : File) (S T : List (Nat × Nat)) (G : List Nat) (k top : Nat) : Bool :=
  f.ehdr.eMachine == EM_X86_64 && decide (top ≤ 2 ^ 64) &&
    (f.relas.all fun r ↦ decide (r.offset % 8 = 0) && decide (r.offset + 8 ≤ top) && decide (relaWidth f.ehdr.eMachine f.dynsym r = some 8)) &&
    (f.loadSegments.all fun p ↦ decide (p.pFilesz ≤ p.pMemsz) && decide (p.pVaddr + p.pMemsz ≤ top) &&
      f.loadSegments.all fun q ↦ decide (p = q) || decide (p.pVaddr + p.pMemsz ≤ q.pVaddr) || decide (q.pVaddr + q.pMemsz ≤ p.pVaddr)) &&
    (S.all fun r ↦ decide (r.1 + r.2 ≤ top)) && (T.all fun r ↦ decide (r.1 + r.2 ≤ k)) &&
    G.all fun g ↦ (f.relas.any fun r ↦ decide (r.offset = g)) && f.relas.all fun r ↦ decide (r.offset ≠ g) || decide (r.rType ≠ R_X86_64_RELATIVE)

/-- `stateOk` as facts. -/
structure StateOk (f : File) (S T : List (Nat × Nat)) (G : List Nat) (k top : Nat) : Prop where
  small : top ≤ 2 ^ 64
  rela : ∀ r ∈ f.relas, r.offset % 8 = 0 ∧ r.offset + 8 ≤ top ∧ relaWidth f.ehdr.eMachine f.dynsym r = some 8
  seg : ∀ p ∈ f.loadSegments, p.pFilesz ≤ p.pMemsz ∧ p.pVaddr + p.pMemsz ≤ top
  segs : ∀ p ∈ f.loadSegments, ∀ q ∈ f.loadSegments, p = q ∨ p.pVaddr + p.pMemsz ≤ q.pVaddr ∨ q.pVaddr + q.pMemsz ≤ p.pVaddr
  static : ∀ r ∈ S, r.1 + r.2 ≤ top
  cell : ∀ r ∈ T, r.1 + r.2 ≤ k
  slot : ∀ g ∈ G, (∃ r ∈ f.relas, r.offset = g) ∧ ∀ r ∈ f.relas, r.offset = g → r.rType ≠ R_X86_64_RELATIVE

/-- The file's byte for the address `a`: that of the segment there, `0` after the file's part and where no segment is. -/
def segByte (f : File) (a : Nat) : UInt8 :=
  match f.loadSegments.find? fun p ↦ decide (p.pVaddr ≤ a) && decide (a < p.pVaddr + p.pMemsz) with
  | some p => if a - p.pVaddr < p.pFilesz then (f.bytes.data[p.pOffset + (a - p.pVaddr)]?).getD 0 else 0
  | none => 0

/-- The first byte of a thread's block at the offset `v`. -/
def tlsByte (f : File) (v : Nat) : UInt8 :=
  match f.phdrs.filter fun p ↦ p.pType == 7 with
  | [p] => if v < p.pFilesz then (f.bytes.data[p.pOffset + v]?).getD 0 else 0
  | _ => 0

end

public section

/-! ## Memories -/

/-- Each partial function on the addresses is a memory. -/
theorem exists_mem (g : BitVec 64 → Option UInt8) : ∃ d : DataMem, ∀ p, d.get? p = g p := by
  have h : ∀ n, n ≤ 2 ^ 64 → ∃ d : DataMem, ∀ p, d.get? p = if p.toNat < n then g p else none := by
    intro n
    induction n with
    | zero => exact fun _ ↦ ⟨∅, fun p ↦ by simp⟩
    | succ n ih =>
      intro hn
      obtain ⟨d, hd⟩ := ih (by omega)
      have hv : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat]; omega
      have hp : ∀ p : BitVec 64, p.toNat = n → p = BitVec.ofNat 64 n := fun p h ↦ BitVec.eq_of_toNat_eq (h.trans hv.symm)
      cases hg : g (BitVec.ofNat 64 n) with
      | none =>
        refine ⟨d, fun p ↦ ?_⟩
        rw [hd]
        by_cases h1 : p.toNat < n
        · rw [ite_eq_left h1, ite_eq_left (by omega)]
        · rw [ite_eq_right h1]
          by_cases h2 : p.toNat = n
          · rw [ite_eq_left (by omega), hp p h2, hg]
          · rw [ite_eq_right (by omega)]
      | some b =>
        refine ⟨d.insert (BitVec.ofNat 64 n) b, fun p ↦ ?_⟩
        rw [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert, ← Std.ExtHashMap.get?_eq_getElem?, hd]
        by_cases h2 : p.toNat = n
        · rw [ite_eq_left (by rw [hp p h2]; exact beq_self_eq_true _), ite_eq_left (by omega), hp p h2, hg]
        · have h3 : ¬ (BitVec.ofNat 64 n == p) = true := fun h ↦ h2 (by rw [← eq_of_beq h, hv])
          rw [ite_eq_right h3]
          by_cases h1 : p.toNat < n
          · rw [ite_eq_left h1, ite_eq_left (by omega)]
          · rw [ite_eq_right h1, ite_eq_right (by omega)]
  obtain ⟨d, hd⟩ := h (2 ^ 64) (Nat.le_refl _)
  exact ⟨d, fun p ↦ by rw [hd, ite_eq_left p.isLt]⟩

/-- **The bytes of `t`, with the word `v a` at each `a` of `W`** where `t` has the 8 bytes. No two of the words share a byte. -/
theorem exists_words (t : BitVec 64 → Option UInt8) (W : List (BitVec 64)) (v : BitVec 64 → BitVec 64)
    (hW : ∀ a ∈ W, ∀ b ∈ W, ∀ q, InRange a 8 q → InRange b 8 q → a = b) :
    ∃ d : DataMem, (∀ p, (∀ a ∈ W, ¬ InRange a 8 p) → d.get? p = t p) ∧
      ∀ a ∈ W, (∀ i < 8, (t (a + BitVec.ofNat 64 i)).isSome) → WordAt d a 8 (v a).toNat := by
  classical
  obtain ⟨d, hd⟩ := exists_mem fun p ↦
    if h : ∃ a ∈ W, InRange a 8 p then (t p).map fun _ ↦ UInt8.ofNat ((v h.choose).toNat / 256 ^ (p - h.choose).toNat) else t p
  refine ⟨d, fun p hp ↦ ?_, fun a ha ht ↦ wordAt_of_digits (by have := (v a).isLt; simpa using this) fun i hi ↦ ?_⟩
  · rw [hd, dite_eq_right_iff.mpr fun ⟨a, ha, h⟩ ↦ absurd h (hp a ha)]
  · have hq : InRange a 8 (a + BitVec.ofNat 64 i) := inRange_add hi
    have h : ∃ a' ∈ W, InRange a' 8 (a + BitVec.ofNat 64 i) := ⟨a, ha, hq⟩
    have e : h.choose = a := hW _ h.choose_spec.1 _ ha _ h.choose_spec.2 hq
    have e2 : (a + BitVec.ofNat 64 i - a).toNat = i := by
      rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
      omega
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (ht i hi)
    rw [hd, dite_eq_left h, hb, Option.map_some, e, e2]

/-! ## The file -/

theorem StateOk.of_ok {f : File} {S T : List (Nat × Nat)} {G : List Nat} {k top : Nat} (h : stateOk f S T G k top = true) : StateOk f S T G k top := by
  simp only [stateOk, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨-, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  exact ⟨h1, fun r hr ↦ ⟨(h2 r hr).1.1, (h2 r hr).1.2, (h2 r hr).2⟩, fun p hp ↦ (h3 p hp).1, fun p hp q hq ↦ or_assoc.1 ((h3 p hp).2 q hq), h4, h5,
    fun g hg ↦ ⟨(h6 g hg).1, fun r hr he ↦ ((h6 g hg).2 r hr).resolve_left fun h ↦ h he⟩⟩

section
variable {f : File} {S T : List (Nat × Nat)} {G : List Nat} {k top : Nat}

/-- A relocation's word, by address. -/
theorem StateOk.word_nat (h : StateOk f S T G k top) {r : Rela} (hr : r ∈ f.relas) {q : BitVec 64} (hq : InRange (BitVec.ofNat 64 r.offset) 8 q) :
    r.offset ≤ q.toNat ∧ q.toNat < r.offset + 8 := by
  have h1 := h.small
  obtain ⟨-, h2, -⟩ := h.rela r hr
  have e : (BitVec.ofNat 64 r.offset).toNat = r.offset := by rw [BitVec.toNat_ofNat]; omega
  have := inRange_nat (by rw [e]; omega) hq
  rwa [e] at this

/-- Where no relocation is, no relocation's word is. -/
theorem StateOk.off_words (h : StateOk f S T G k top) {a n i : Nat} (hn : f.noRelasInRange a n = true) (hi : i < n) {p : BitVec 64} (hp : p.toNat = a + i)
    {r : Rela} (hr : r ∈ f.relas) : ¬ InRange (BitVec.ofNat 64 r.offset) 8 p := fun hq ↦ by
  have h1 := h.word_nat hr hq
  have h2 : f.relaTouches a n r = false := by simpa using List.all_eq_true.mp hn r hr
  unfold File.relaTouches at h2
  rw [(h.rela r hr).2.2] at h2
  simp only [Bool.not_eq_false', decide_eq_true_eq] at h2
  omega

/-- Two relocations' words that share a byte are at one address. -/
theorem StateOk.words_eq (h : StateOk f S T G k top) {r s : Rela} (hr : r ∈ f.relas) (hs : s ∈ f.relas) {q : BitVec 64}
    (h1 : InRange (BitVec.ofNat 64 r.offset) 8 q) (h2 : InRange (BitVec.ofNat 64 s.offset) 8 q) : r.offset = s.offset := by
  have a1 := h.word_nat hr h1
  have a2 := h.word_nat hs h2
  have b1 := (h.rela r hr).1
  have b2 := (h.rela s hs).1
  omega

/-- The segment that has the address is the one that `segByte` reads. -/
theorem StateOk.segByte_eq (h : StateOk f S T G k top) {p : Phdr} (hp : p ∈ f.loadSegments) {o : Nat} (ho : o < p.pMemsz) :
    segByte f (p.pVaddr + o) = if o < p.pFilesz then (f.bytes.data[p.pOffset + o]?).getD 0 else 0 := by
  have hc : (decide (p.pVaddr ≤ p.pVaddr + o) && decide (p.pVaddr + o < p.pVaddr + p.pMemsz)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    omega
  unfold segByte
  cases hs : f.loadSegments.find? fun p' ↦ decide (p'.pVaddr ≤ p.pVaddr + o) && decide (p.pVaddr + o < p'.pVaddr + p'.pMemsz) with
  | none => exact absurd hc (List.find?_eq_none.1 hs p hp)
  | some s =>
    have h1 := List.find?_some hs
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    have e : p = s := (h.segs p hp s (List.mem_of_find?_eq_some hs)).resolve_right fun h2 ↦ by omega
    subst e
    dsimp only
    rw [Nat.add_sub_cancel_left]

/-- **A memory with the relocated file, the thread's block and the slots exists**, with any bytes `rest` elsewhere above the file. `w g` is the word at the
slot `g`. -/
theorem loaded_exists (h : StateOk f S T G k top) {blk : BitVec 64} (hb : top ≤ blk.toNat) (hk : blk.toNat + k + 8 ≤ 2 ^ 64) (w : Nat → BitVec 64)
    (rest : BitVec 64 → Option UInt8) :
    ∃ d : DataMem, FileLoaded f d ∧ FirstLoaded f S T blk d ∧ (∀ g ∈ G, WordAt d (BitVec.ofNat 64 g) 8 (w g).toNat) ∧
      WordAt d (blk + BitVec.ofNat 64 k) 8 (blk + BitVec.ofNat 64 k).toNat ∧
      ∀ q : BitVec 64, top ≤ q.toNat → q.toNat < blk.toNat ∨ blk.toNat + k + 8 ≤ q.toNat → d.get? q = rest q := by
  classical
  have ht := h.small
  let tp : BitVec 64 := blk + BitVec.ofNat 64 k
  have htp : tp.toNat = blk.toNat + k := by
    show (blk + BitVec.ofNat 64 k).toNat = _
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  let t : BitVec 64 → Option UInt8 := fun p ↦ if p.toNat < top then some (segByte f p.toNat) else
    if blk.toNat ≤ p.toNat ∧ p.toNat < blk.toNat + k + 8 then some (tlsByte f (p.toNat - blk.toNat)) else rest p
  have t1 : ∀ p : BitVec 64, p.toNat < top → t p = some (segByte f p.toNat) := fun p hp ↦ ite_eq_left hp
  have t2 : ∀ p : BitVec 64, blk.toNat ≤ p.toNat → p.toNat < blk.toNat + k + 8 → t p = some (tlsByte f (p.toNat - blk.toNat)) := fun p h1 h2 ↦
    (ite_eq_right (by omega)).trans (ite_eq_left ⟨h1, h2⟩)
  let W : List (BitVec 64) := tp :: f.relas.map fun r ↦ BitVec.ofNat 64 r.offset
  let v : BitVec 64 → BitVec 64 := fun a ↦ if a = tp then tp else if a.toNat ∈ G then w a.toNat else
    match f.relas.find? fun r ↦ decide (r.offset = a.toNat) with
    | some r => r.addend.toBitVec
    | none => 0
  have tpq : ∀ q, InRange tp 8 q → blk.toNat + k ≤ q.toNat ∧ q.toNat < blk.toNat + k + 8 := fun q hq ↦ by
    have := inRange_nat (by rw [htp]; omega) hq
    rwa [htp] at this
  have hW : ∀ a ∈ W, ∀ b ∈ W, ∀ q, InRange a 8 q → InRange b 8 q → a = b := by
    intro a ha b hb' q h1 h2
    rcases List.mem_cons.1 ha with rfl | ha <;> rcases List.mem_cons.1 hb' with rfl | hb'
    · rfl
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hb'
      have := tpq q h1
      have := h.word_nat hr h2
      have := (h.rela r hr).2.1
      omega
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 ha
      have := tpq q h2
      have := h.word_nat hr h1
      have := (h.rela r hr).2.1
      omega
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 ha
      obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hb'
      exact congrArg _ (h.words_eq hr hs h1 h2)
  obtain ⟨d, d1, d2⟩ := exists_words t W v hW
  -- the bytes of the file where no relocation is
  have file : ∀ {a n i : Nat}, f.noRelasInRange a n = true → i < n → a + n ≤ top →
      d.get? (BitVec.ofNat 64 (a + i)) = some (segByte f (a + i)) := fun {a n i} hn hi ha ↦ by
    have e : (BitVec.ofNat 64 (a + i)).toNat = a + i := by rw [BitVec.toNat_ofNat]; omega
    rw [d1 _ fun b hb' hq ↦ ?_, t1 _ (by omega), e]
    rcases List.mem_cons.1 hb' with rfl | hb'
    · have := tpq _ hq
      omega
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hb'
      exact h.off_words hn hi e hr hq
  -- the words of the relocations
  have word : ∀ r ∈ f.relas, WordAt d (BitVec.ofNat 64 r.offset) 8 (v (BitVec.ofNat 64 r.offset)).toNat := fun r hr ↦ by
    refine d2 _ (List.mem_cons_of_mem _ (List.mem_map.2 ⟨r, hr, rfl⟩)) fun i hi ↦ ?_
    have h2 := (h.rela r hr).2.1
    rw [t1 _ (by rw [← BitVec.ofNat_add, BitVec.toNat_ofNat]; omega)]
    rfl
  have vr : ∀ r ∈ f.relas, BitVec.ofNat 64 r.offset ≠ tp ∧ (BitVec.ofNat 64 r.offset).toNat = r.offset := fun r hr ↦ by
    have h2 := (h.rela r hr).2.1
    have e : (BitVec.ofNat 64 r.offset).toNat = r.offset := by rw [BitVec.toNat_ofNat]; omega
    refine ⟨fun h3 ↦ ?_, e⟩
    have := congrArg BitVec.toNat h3
    omega
  have rel : ∀ r ∈ f.relas, r.rType = R_X86_64_RELATIVE → f.relas.filter (f.relaTouches r.offset 8) = [r] →
      WordAt d (BitVec.ofNat 64 r.offset) 8 r.addend.toBitVec.toNat := fun r hr hty h1 ↦ by
    obtain ⟨n1, e⟩ := vr r hr
    have hv : v (BitVec.ofNat 64 r.offset) = r.addend.toBitVec := by
      show (if _ then _ else if _ then _ else _) = _
      rw [ite_eq_right n1, e, ite_eq_right fun hg ↦ (h.slot _ hg).2 r hr rfl hty]
      cases hs : f.relas.find? fun s ↦ decide (s.offset = r.offset) with
      | none => exact absurd (decide_eq_true rfl) (List.find?_eq_none.1 hs r hr)
      | some s =>
        have hs1 : s.offset = r.offset := of_decide_eq_true (List.find?_some (p := fun s : Rela ↦ decide (s.offset = r.offset)) hs)
        have hsm := List.mem_of_find?_eq_some hs
        have : s ∈ f.relas.filter (f.relaTouches r.offset 8) := by
          refine List.mem_filter.2 ⟨hsm, ?_⟩
          unfold File.relaTouches
          rw [(h.rela s hsm).2.2, hs1]
          simp only [Bool.not_eq_true', decide_eq_false_iff_not]
          omega
        rw [h1, List.mem_singleton] at this
        rw [this]
    have := word r hr
    rwa [hv] at this
  refine ⟨d, ⟨fun p hp _ o n ho _ hr _ i hi b hb' ↦ ?_, fun _ r hr hty _ _ h1 _ ↦ rel r hr hty h1⟩,
    ⟨fun a n bs _ hd ↦ ?_, fun _ r hr hty _ _ h1 _ ↦ rel r hr hty h1, fun x n bs hx hd ↦ ?_⟩, fun g hg ↦ ?_, ?_, fun q h1 h2 ↦ ?_⟩
  · obtain ⟨s1, s2⟩ := h.seg p hp
    rw [← Nat.add_assoc, file hr hi (by omega), Nat.add_assoc, h.segByte_eq hp (by omega), ite_eq_left (by omega), hb', Option.getD_some]
  · unfold dataBytes at hd
    split at hd
    · next p hf =>
      split at hd
      · next hc =>
        obtain rfl := Option.some.inj hd
        simp only [Bool.and_eq_true] at hc
        have h1 := List.find?_some hf
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
        have hp := List.mem_of_find?_eq_some hf
        have h2 := (h.seg p hp).2
        intro i hi
        rw [firstBytes_length] at hi
        have e : a + i = p.pVaddr + (a - p.pVaddr + i) := by omega
        rw [← BitVec.ofNat_add, file hc.1.2 hi (by omega), e, h.segByte_eq hp (by omega)]
        simp only [firstBytes, List.getElem_map, List.getElem_range]
      · cases hd
    · cases hd
  · unfold tlsBytesOf at hd
    split at hd
    · next p hf =>
      split at hd
      · obtain rfl := Option.some.inj hd
        intro i hi
        rw [firstBytes_length] at hi
        obtain ⟨r, hr, h1⟩ := List.any_eq_true.1 hx
        rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at h1
        have h2 := h.cell r hr
        have e : (blk + BitVec.ofNat 64 x + BitVec.ofNat 64 i).toNat = blk.toNat + (x + i) := by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.toNat_add, BitVec.toNat_ofNat]
          omega
        rw [d1 _ fun b hb' hq ↦ ?_, t2 _ (by omega) (by omega), e, Nat.add_sub_cancel_left]
        · unfold tlsByte
          rw [hf]
          simp only [firstBytes, List.getElem_map, List.getElem_range]
        · rcases List.mem_cons.1 hb' with rfl | hb'
          · have := tpq _ hq
            omega
          · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hb'
            have := h.word_nat hr hq
            have := (h.rela r hr).2.1
            omega
      · cases hd
    · cases hd
  · obtain ⟨⟨r, hr, rfl⟩, -⟩ := h.slot g hg
    obtain ⟨n1, e⟩ := vr r hr
    have hv : v (BitVec.ofNat 64 r.offset) = w r.offset := by
      show (if _ then _ else if _ then _ else _) = _
      rw [ite_eq_right n1, e, ite_eq_left hg]
    have := word r hr
    rwa [hv] at this
  · have hv : v tp = tp := ite_eq_left rfl
    have := d2 tp List.mem_cons_self fun i hi ↦ by
      have e : (tp + BitVec.ofNat 64 i).toNat = blk.toNat + k + i := by
        rw [BitVec.toNat_add, htp, BitVec.toNat_ofNat]
        omega
      rw [t2 _ (by omega) (by omega)]
      rfl
    rwa [hv] at this
  · rw [d1 q fun b hb' hq ↦ ?_]
    · exact (ite_eq_right (by omega)).trans (ite_eq_right (by omega))
    · rcases List.mem_cons.1 hb' with rfl | hb'
      · have := tpq _ hq
        omega
      · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hb'
        have := h.word_nat hr hq
        have := (h.rela r hr).2.1
        omega

end

end

#guard_axioms exists_words
#guard_axioms loaded_exists

end ProverAsm.Runtime.X64
