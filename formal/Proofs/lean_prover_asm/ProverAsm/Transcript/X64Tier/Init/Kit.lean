module

public import ProverAsm.Contract.Prove.TranscriptInit
public import ProverAsm.Runtime.Fragment
public import ProverAsm.Transcript.X64Tier.Common
public import ProverAsm.Transcript.X64Tier.Duplex

/-!
# `ProverState::new` inlined into `cpu::prove_execution`: bytes and frame slots

- `word_of_table`, `table_of_words`: a list of words' bytes in memory, word by word;
- `rawFs_seed`: the seed's state, 30 words of the frame, is a `FiatShamirState` on the seed's lanes (`RawFsAt`);
- `fsAt_move`: a state copied byte by byte;
- `slotN`, `slot_inRange`: a frame slot's address, and its bytes by their addresses.
-/

namespace ProverAsm.Transcript.X64Tier.Init

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg NativeRustcX64.Hasher
open ProverAsm.Runtime ProverAsm.Contract.Transcript
open ProverAsm.Statement.Commit.X64 (frameAt)
open ProverAsm.Statement.Transcript ProverAsm.Statement.TranscriptTier
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash

public section

/-- A byte of a table of words: byte `i` of word `t`. -/
theorem getElem?_words : ∀ (ws : List UInt64) (t i : Nat), t < ws.length → i < 8 →
    (ws.flatMap wordBytes)[8 * t + i]? = some (byteOf (ws.getD t 0).toBitVec i)
  | [], _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | w :: ws, 0, i, _, hi => by
    rw [List.flatMap_cons, List.getElem?_append_left (by rw [NativeRustc.length_wordBytes]; omega),
      NativeRustcProverX64.Transcript.wordBytes_toBitVec]
    simp [hi]
  | w :: ws, t + 1, i, h, hi => by
    rw [List.flatMap_cons, List.getElem?_append_right (by rw [NativeRustc.length_wordBytes]; omega),
      NativeRustc.length_wordBytes, show 8 * (t + 1) + i - 8 = 8 * t + i by omega,
      getElem?_words ws t i (by simp at h; omega) hi]
    rfl

/-- The length of a table of words. -/
theorem length_words (ws : List UInt64) : (ws.flatMap wordBytes).length = 8 * ws.length := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    rw [List.flatMap_cons, List.length_append, ih, NativeRustc.length_wordBytes, List.length_cons]
    omega

/-- **A word of a table of words in memory.** -/
theorem word_of_table {d : DataMem} {a : BitVec 64} {ws : List UInt64} (h : BytesAt d a (ws.flatMap wordBytes))
    {t : Nat} (ht : t < ws.length) {i : Nat} (hi : i < 8) :
    d.get? (a + BitVec.ofNat 64 (8 * t + i)) = some (byteOf (ws.getD t 0).toBitVec i) := by
  have hlen : 8 * t + i < (ws.flatMap wordBytes).length := by rw [length_words]; omega
  rw [h _ hlen, ← List.getElem?_eq_getElem hlen, getElem?_words ws t i ht hi]

/-- **A table of words in memory, from its words.** -/
theorem table_of_words {d : DataMem} {a : BitVec 64} {ws : List UInt64}
    (h : ∀ t < ws.length, ∀ i < 8,
      d.get? (a + BitVec.ofNat 64 (8 * t + i)) = some (byteOf (ws.getD t 0).toBitVec i)) :
    BytesAt d a (ws.flatMap wordBytes) := fun k hk => by
  have hk' : k < 8 * ws.length := by rwa [length_words] at hk
  have hi : k % 8 < 8 := Nat.mod_lt _ (by decide)
  have ht : k / 8 < ws.length := by omega
  have he : 8 * (k / 8) + k % 8 = k := Nat.div_add_mod k 8
  have h1 := h (k / 8) ht (k % 8) hi
  have h2 := getElem?_words ws (k / 8) (k % 8) ht hi
  rw [he] at h1 h2
  rw [h1, ← List.getElem?_eq_getElem hk, h2]

/-- The seed's words from the state's byte 32: the 25 lanes, then the count, zero. -/
@[expose] def seedWords (iv pi : Digest256) : List UInt64 := iv.toList ++ pi.toList ++ List.replicate 18 0

theorem seed_bytes (iv pi : Digest256) :
    (seedWords iv pi).flatMap wordBytes = lanesBytes (seedInput iv pi) ++ wordBytes (0 : Nat).toUInt64 := by
  have hz : (List.replicate 18 (0 : UInt64)).flatMap wordBytes =
      List.replicate 136 0 ++ wordBytes (0 : Nat).toUInt64 := by
    decide
  rw [NativeProver.Transcript.lanesBytes_seedInput, seedWords, List.flatMap_append, List.flatMap_append, hz,
    ← List.append_assoc]
  rfl

/-- **The seed's state**: a zero tag, any 24 bytes, the seed's lanes and a zero count are a `FiatShamirState` on the
seed's lanes with no grind's challenge. -/
theorem rawFs_seed {d : DataMem} {a : BitVec 64} {iv pi : Digest256}
    (htag : ∀ i < 8, d.get? (a + BitVec.ofNat 64 i) = some (byteOf (BitVec.ofNat 64 0) i))
    (hmap : Mapped d (a + BitVec.ofNat 64 8) scalarSize)
    (hw : ∀ t < 26, ∀ i < 8, d.get? (a + BitVec.ofNat 64 (32 + (8 * t + i))) =
      some (byteOf ((seedWords iv pi).getD t 0).toBitVec i)) :
    RawFsAt d a none (seedInput iv pi) 0 := by
  have hlen : (seedWords iv pi).length = 26 := by simp [seedWords]
  have h0 : BytesAt d a (wordBytes 0) := fun i hi => by
    rw [NativeRustc.length_wordBytes] at hi
    rw [htag i hi, ← List.getElem?_eq_getElem, show (0 : UInt64) = (0#64 : BitVec 64).toNat.toUInt64 by rfl,
      NativeRustcProverX64.Transcript.wordBytes_toBitVec, List.getElem?_map, List.getElem?_range hi]
    rfl
  have hsp : BytesAt d (a + BitVec.ofNat 64 8)
      (NativeRustcX64.bytesOf d (a + BitVec.ofNat 64 8) scalarSize) := bytesAt_bytesOf hmap
  have hspl : (NativeRustcX64.bytesOf d (a + BitVec.ofNat 64 8) scalarSize).length = scalarSize := by
    simp [NativeRustcX64.bytesOf]
  have hl : BytesAt d (a + BitVec.ofNat 64 32) ((seedWords iv pi).flatMap wordBytes) :=
    table_of_words fun t ht i hi => by rw [addr_add]; exact hw t (by omega) i hi
  refine ⟨_, hspl, ?_⟩
  rw [List.append_assoc, ← seed_bytes]
  refine BytesAt.append (BytesAt.append h0 ?_) ?_
  · rw [NativeRustc.length_wordBytes]; exact hsp
  · rw [NativeProver.Transcript.length_groundBytes none hspl]
    exact hl

/-- **A state copied byte by byte.** -/
theorem fsAt_move {d d' : DataMem} {a a' : BitVec 64} {s : Sponge} (h : FsAt d a s)
    (hc : ∀ i < stateSize, d'.get? (a' + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) : FsAt d' a' s := by
  obtain ⟨B, hB, hat⟩ := h
  refine ⟨B, hB, fun i hi => ?_⟩
  rw [hc i (by rw [NativeProver.Transcript.length_stateBytes hB] at hi; exact hi)]
  exact hat i hi

/-- A frame slot's address. -/
theorem slotN {m : MachineData} (hnw : NoWrap (rspOf m) 2888) {o : Nat} (ho : o < 2888) :
    (frameAt m o).toNat = (rspOf m).toNat + o :=
  toNat_add_ofNat _ _ (by unfold NoWrap at hnw; omega)

/-- A frame slot's bytes, by their addresses. -/
theorem slot_inRange {m : MachineData} (hnw : NoWrap (rspOf m) 2888) {o n : Nat} (hn : 0 < n) (h : o + n ≤ 2888)
    {p : BitVec 64} :
    InRange (frameAt m o) n p ↔ (rspOf m).toNat + o ≤ p.toNat ∧ p.toNat < (rspOf m).toNat + o + n := by
  have ho := slotN hnw (o := o) (by omega)
  unfold NoWrap at hnw
  rw [inRange_iff (by omega), ho]

/-! ## The frame as the walks' region 0 -/

/-- Offset `j ≥ 8` of the frame region is the slot `j - 8`. -/
theorem frag_at (m : MachineData) {j : Nat} (hj : 8 ≤ j) :
    Fragment.fragBase m + BitVec.ofNat 64 j = frameAt m (j - 8) := Fragment.fragBase_add m hj

theorem frame_add (m : MachineData) (o i : Nat) : frameAt m o + BitVec.ofNat 64 i = frameAt m (o + i) := addr_add _ _ _

/-- The frame region, its first 8 bytes the callees' return slot, is data memory. -/
theorem frame_mapped {m : MachineData} {S : Nat} (hstk : StackOk m S) (hS : 8 ≤ S) (hf : Mapped m.dmem (rspOf m) 2888) :
    Mapped m.dmem (Fragment.fragBase m) 2896 := fun j hj => by
  have h1 := hstk.1
  have h2 := hstk.2.1
  by_cases h8 : j < 8
  · have hs := hstk.2.2 (S - 8 + j) (by omega)
    have he : rspOf m - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - 8 + j) = Fragment.fragBase m + BitVec.ofNat 64 j := by
      apply BitVec.eq_of_toNat_eq
      rw [toNat_add_ofNat _ _ (by rw [Fragment.sub_toNat h1]; omega), Fragment.sub_toNat h1,
        toNat_add_ofNat _ _ (by rw [Fragment.fragBase_toNat (by omega)]; omega), Fragment.fragBase_toNat (by omega)]
      omega
    rwa [he] at hs
  · have := hf (j - 8) (by omega)
    rwa [← Fragment.fragBase_add m (by omega)] at this

section
variable [Kraken.Labels] {env : Env} {m : MachineData}

/-- **A word a walk wrote to a frame slot**, byte by byte. -/
theorem slot_written (h0 : env.regions[0]? = some (Fragment.fragBase m, 2896)) {T : SState} {d : MachineData}
    (hm : Match env T d) {o : Nat} {v : Sym} (ho : o + 8 ≤ 2888)
    (hw : ∀ i < 8, findWrite 0 (o + 8 + i) T.mem = some (v, i)) :
    ∀ i < 8, d.dmem.get? (frameAt m (o + i)) = some (byteOf (v.eval env) i) := fun i hi => by
  have h := hm.bytesAt_write h0 (by omega) hw i (by simpa using hi)
  rw [addr_add, frag_at m (by omega), show o + 8 + i - 8 = o + i by omega] at h
  simpa using h

omit [Kraken.Labels] in
/-- A byte of ranges of the frame region, by its address. -/
theorem lim_addr (h0 : env.regions[0]? = some (Fragment.fragBase m, 2896)) (h8 : 8 ≤ (rspOf m).toNat)
    {lim : List (Nat × Nat × Nat)} (hl : lim.all (fun q => q.1 == 0) = true) {a : BitVec 64} (h : InLim env lim a) :
    ∃ q ∈ lim, (rspOf m).toNat - 8 + q.2.1 ≤ a.toNat ∧ a.toNat < (rspOf m).toNat - 8 + q.2.2 := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  have hq0 : q.1 = 0 := by simpa using List.all_eq_true.mp hl q hq
  rw [hq0, h0, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, -⟩ := hb
  rw [Fragment.fragBase_toNat h8] at h1 h2
  exact ⟨q, hq, h1, h2⟩

end

/-- A byte of a slot the fragment writes, by its address. -/
theorem inFrame {m : MachineData} (hnw : NoWrap (rspOf m) 2888) {o n : Nat} (hs : (o, n) ∈ initSlots) {a : BitVec 64}
    (h1 : (rspOf m).toNat + o ≤ a.toNat) (h2 : a.toNat < (rspOf m).toNat + o + n) : InRegions (initFrame m) a := by
  have hall : ∀ s ∈ initSlots, 0 < s.2 ∧ s.1 + s.2 ≤ 2888 := by decide
  obtain ⟨hn, hle⟩ := hall _ hs
  exact ⟨(frameAt m o, n), List.mem_map.mpr ⟨_, hs, rfl⟩, (slot_inRange hnw hn hle).mpr ⟨h1, h2⟩⟩

/-- A byte of the scratch stack, by its address. -/
theorem scratch_iff {m : MachineData} {S : Nat} (hS : S ≤ (rspOf m).toNat) {a : BitVec 64} :
    scratch m S a ↔ (rspOf m).toNat - S ≤ a.toNat ∧ a.toNat < (rspOf m).toNat := by
  have hl := (rspOf m).isLt
  have hs := Fragment.sub_toNat hS
  unfold scratch
  rw [inRange_iff (by omega), hs]
  omega

/-- A byte of the scratch stack of a callee entered with RSP at the frame's return slot, by its address. -/
theorem callee_scratch {m d : MachineData} {n : Nat} (hr : rspOf d = Fragment.fragBase m)
    (hn : n + 8 ≤ (rspOf m).toNat) {a : BitVec 64} (ha : scratch d n a) :
    (rspOf m).toNat ≤ a.toNat + (n + 8) ∧ a.toNat + 8 < (rspOf m).toNat := by
  have hfb := Fragment.fragBase_toNat (m := m) (by omega)
  have h := (scratch_iff (m := d) (S := n) (by rw [hr, hfb]; omega)).mp ha
  rw [hr, hfb] at h
  clear ha hr
  omega

/-- What `duplex` writes, called with the state at `480(%rsp)`, its challenge at `1344(%rsp)` and RSP at the frame's
return slot, by its address. -/
theorem duplex_addr {m d : MachineData} (hnw : NoWrap (rspOf m) 2888) (hr : rspOf d = Fragment.fragBase m)
    (hn : 304 ≤ (rspOf m).toNat) {a : BitVec 64}
    (ha : InRange (frameAt m 480) 240 a ∨ InRange (frameAt m 1344) 24 a ∨ scratch d 296 a) :
    ((rspOf m).toNat ≤ a.toNat + 304 ∧ a.toNat + 8 < (rspOf m).toNat) ∨
      ((rspOf m).toNat + 480 ≤ a.toNat ∧ a.toNat < (rspOf m).toNat + 720) ∨
      ((rspOf m).toNat + 1344 ≤ a.toNat ∧ a.toNat < (rspOf m).toNat + 1368) := by
  rcases ha with ha | ha | ha
  · exact .inr (.inl ((slot_inRange hnw (by decide) (by decide)).mp ha))
  · exact .inr (.inr ((slot_inRange hnw (by decide) (by decide)).mp ha))
  · exact .inl (callee_scratch hr (n := 296) (by omega) ha)

/-- The round constants are 192 bytes. -/
theorem length_rc : Statement.Keccak.rcBytes.length = rcSize := by
  simp [Statement.Keccak.rcBytes]
  rfl

/-- A byte the fragment reads and never writes is below the stack or above the frame. -/
theorem reads_off [Kraken.Labels] {S : Nat} {iv pi : Digest256} {m : MachineData} (h : InitPre S iv pi m) {r : Region}
    (hr : r ∈ initReads m) {i : Nat} (hi : i < r.2) :
    ¬ ((rspOf m).toNat - S ≤ (r.1 + BitVec.ofNat 64 i).toNat ∧
      (r.1 + BitVec.ofNat 64 i).toNat < (rspOf m).toNat + 2888) := by
  have h1 := h.readsNoWrap r hr
  have h2 := h.readsApart r hr
  have h3 := h.stack.1
  unfold NoWrap at h1
  unfold Apart at h2
  rw [Fragment.sub_toNat h3] at h2
  rw [toNat_add_ofNat _ _ (by omega)]
  omega

end

end ProverAsm.Transcript.X64Tier.Init
