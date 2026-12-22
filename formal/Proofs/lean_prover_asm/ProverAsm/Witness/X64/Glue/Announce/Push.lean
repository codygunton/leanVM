module

public import ProverAsm.Witness.X64.Glue.Announce.Step

/-!
# A scalar's push on the proof

Scalar `j`'s push writes its 24 bytes at the slot, `24 (j - 1)` bytes into the proof's block, after the first
`j - 1` scalars' bytes (`Prf`):

- `PR_congr`, `PM_congr`: the facts at a cut, for ghosts that agree but at the slot's (20), and `PR`'s but at the
  proof's capacity and pointer (`PR_vec`);
- `Prf.keep`: the proof's bytes stay across a change of memory in near bytes and the slot;
- `push_bytes`: after the push, the proof's block holds the first `j` scalars' bytes;
- `slot_old`, `slot_in_block`: the slot's bytes are the block's.
-/

namespace ProverAsm.Witness.X64.Glue.Announce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Fragment
open ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Glue ProverAsm.Statement.TranscriptTier
open ProverAsm.Statement.Transcript
open ProverAsm.Transcript.X64Tier (inRange_add InRange.exists)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-! ## The scalars' bytes -/

theorem toBytes_eOfNat (w : Nat) : (eOfNat w).toBytes = wordsBytes [UInt64.ofNat w, 0, 0] := by
  simp only [E.toBytes, eOfNat, ofK, E.limb, K.toBytes, K.ofBits, wordsBytes, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.append_assoc]
  rfl

theorem length_proofBytes (x : Ctx) {n : Nat} (hn : n ≤ 8) : (x.proofBytes n).length = 24 * n := by
  simp only [Ctx.proofBytes, List.length_flatMap, NativeProver.Transcript.length_toBytes, List.map_const',
    List.sum_replicate, List.length_take, length_xs, smul_eq_mul, Nat.min_eq_left hn, scalarSize]
  omega

theorem proofBytes_succ (x : Ctx) {j : Nat} (hj1 : 1 ≤ j) (hj8 : j ≤ 8) :
    x.proofBytes j = x.proofBytes (j - 1) ++ (eOfNat (x.words.getD (j - 1) 0)).toBytes := by
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
  have hl : x.words.length = 8 := by rw [Ctx.words, List.length_map]; rfl
  show ((x.words.map eOfNat).take (n + 1)).flatMap E.toBytes =
    ((x.words.map eOfNat).take (n + 1 - 1)).flatMap E.toBytes ++ (eOfNat (x.words.getD (n + 1 - 1) 0)).toBytes
  generalize x.words = ws at hl ⊢
  have hn : n < ws.length := by omega
  rw [Nat.add_sub_cancel, List.take_add_one, List.flatMap_append, List.getElem?_map, List.getElem?_eq_getElem hn,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hn]
  simp

/-! ## Facts at the cuts across ghosts -/

section
variable [Kraken.Labels] {x : Ctx}

theorem PR_congr {j : Nat} {g g' : Nat → BitVec 64} {d : MachineData} (h : ∀ i, i ≠ 20 → g' i = g i)
    (hP : PR x j g d) : PR x j g' d := by
  obtain ⟨hdf, hB, hS1, hS2, ⟨σ', hrt⟩, hprf⟩ := hP
  refine ⟨hdf, ⟨fun i hi ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ ?_, ?_, ?_, ?_⟩, fun i hi ↦ ?_, fun h5 i hi ↦ ?_,
    ⟨σ', ?_⟩, ?_⟩
  · rw [h _ (by omega)]; exact hB.scal i hi
  · rw [h _ (by omega)]; exact hB.pi i hi
  · rw [h _ (by omega)]; exact hB.iv i hi
  · rw [h _ (by omega)]; exact hB.size
  · rw [h _ (by omega)]; exact hB.piA
  · rw [h _ (by omega)]; exact hB.ivA
  · rw [h _ (by omega)]; exact hS1 i hi
  · rw [h _ (by omega)]; exact hS2 h5 i hi
  · rw [h 50 (by omega), h 21 (by omega)]; exact hrt
  · rw [Prf, h 50 (by omega), h 21 (by omega)]; exact hprf

omit [Kraken.Labels] in
/-- `Base` across ghosts that agree but at the proof's capacity, pointer and slot. -/
theorem Base.congr {g g' : Nat → BitVec 64} (h : ∀ i, i ≠ 20 → i ≠ 21 → i ≠ 50 → g' i = g i) (hB : Base x g) :
    Base x g' :=
  ⟨fun i hi ↦ by rw [h _ (by omega) (by omega) (by omega)]; exact hB.scal i hi,
    fun i hi ↦ by rw [h _ (by omega) (by omega) (by omega)]; exact hB.pi i hi,
    fun i hi ↦ by rw [h _ (by omega) (by omega) (by omega)]; exact hB.iv i hi,
    by rw [h _ (by omega) (by omega) (by omega)]; exact hB.size,
    by rw [h _ (by omega) (by omega) (by omega)]; exact hB.piA,
    by rw [h _ (by omega) (by omega) (by omega)]; exact hB.ivA⟩

omit [Kraken.Labels] in
/-- `Base` across ghosts that agree on its own: 18, 19, 22 to 37 and 51. -/
theorem Base.congr2 {g g' : Nat → BitVec 64} (h : ∀ i, (18 ≤ i ∧ i ≤ 37) ∨ i = 51 → g' i = g i) (hB : Base x g) :
    Base x g' :=
  ⟨fun i hi ↦ by rw [h _ (by omega)]; exact hB.scal i hi,
    fun i hi ↦ by rw [h _ (by omega)]; exact hB.pi i hi,
    fun i hi ↦ by rw [h _ (by omega)]; exact hB.iv i hi,
    by rw [h _ (by omega)]; exact hB.size,
    by rw [h _ (by omega)]; exact hB.piA,
    by rw [h _ (by omega)]; exact hB.ivA⟩

omit [Kraken.Labels] in
theorem Sp1.congr {g g' : Nat → BitVec 64} (h : ∀ i, i ≠ 20 → i ≠ 21 → i ≠ 50 → g' i = g i) (hS : Sp1 x g) :
    Sp1 x g' := fun i hi ↦ by rw [h _ (by omega) (by omega) (by omega)]; exact hS i hi

omit [Kraken.Labels] in
theorem Sp2.congr {g g' : Nat → BitVec 64} (h : ∀ i, i ≠ 20 → i ≠ 21 → i ≠ 50 → g' i = g i) (hS : Sp2 x g) :
    Sp2 x g' := fun i hi ↦ by rw [h _ (by omega) (by omega) (by omega)]; exact hS i hi

end

/-! ## The proof's bytes -/

section
variable [Host] {k : Nat} {x : Ctx}

/-- The proof's block, `n` scalars in, has room: its bytes are `Old`, data memory, not wrapping. -/
theorem RtB.blk {σc : RtState} {d : MachineData} {g : Nat → BitVec 64} (hr : RtB x σc ⟨g 50, g 21⟩ d)
    {n : Nat} (hroom : 24 * (n + 1) ≤ (g 50).toNat) {i : Nat} (hi : i < 24 * (n + 1)) :
    Old x (g 21 + BitVec.ofNat 64 i) ∧ (g 21).toNat + (g 50).toNat ≤ 2 ^ 64 := by
  have := hr.blk_byte (i := i) (by omega)
  exact ⟨this.1, this.2.2⟩

/-- **The proof's bytes stay** across a change of memory in near bytes and the slot after them. -/
theorem bytes_keep (hx : Ok x) {n : Nat} {g : Nat → BitVec 64} {d d' : MachineData} {σc : RtState}
    (hb : BytesAt d.dmem (g 21) (x.proofBytes n)) (hroom : 24 * n ≤ (g 50).toNat)
    (hr : RtB x σc ⟨g 50, g 21⟩ d) (hn : n ≤ 8) {R : BitVec 64 → Prop}
    (hs : SameOutside d.dmem d'.dmem R)
    (hR : ∀ a, R a → Near x a ∨ (24 * n + 24 ≤ (g 50).toNat ∧ InRange (g 21 + BitVec.ofNat 64 (24 * n)) 24 a)) :
    BytesAt d'.dmem (g 21) (x.proofBytes n) := by
  intro i hi
  rw [length_proofBytes x hn] at hi
  have hbb := hr.blk_byte (i := i) (by omega)
  rw [hs _ fun hR' ↦ ?_]
  · exact hb i (by rw [length_proofBytes x hn]; exact hi)
  · rcases hR _ hR' with h | ⟨hroom', h⟩
    · exact hx.near_not_old h hbb.1
    · have hnw := hbb.2.2
      have hs1 : (g 21 + BitVec.ofNat 64 (24 * n)).toNat = (g 21).toNat + 24 * n := toNat_add_ofNat _ _ (by omega)
      have hs2 : (g 21 + BitVec.ofNat 64 i).toNat = (g 21).toNat + i := toNat_add_ofNat _ _ (by omega)
      rw [inRange_iff (by rw [hs1]; omega), hs1, hs2] at h
      omega

theorem Prf.keep (hx : Ok x) {n : Nat} {g : Nat → BitVec 64} {d d' : MachineData} {σc : RtState}
    (hP : Prf x n g d) (hr : RtB x σc ⟨g 50, g 21⟩ d) (hn : n ≤ 8) {R : BitVec 64 → Prop}
    (hs : SameOutside d.dmem d'.dmem R)
    (hR : ∀ a, R a → Near x a ∨ InRange (g 21 + BitVec.ofNat 64 (24 * n)) 24 a) : Prf x n g d' :=
  ⟨bytes_keep hx hP.1 (by have := hP.2; omega) hr hn hs fun a h ↦ (hR a h).imp_right fun h ↦ ⟨by
    have := hP.2; omega, h⟩, hP.2⟩

/-- The slot's bytes are `Old`: the block's, `24 (j - 1)` bytes on. -/
theorem slot_old {σc : RtState} {d : MachineData} {g : Nat → BitVec 64} (hr : RtB x σc ⟨g 50, g 21⟩ d)
    {j : Nat} (hj : 1 ≤ j) (hroom : 24 * j ≤ (g 50).toNat) (h20 : g 20 = g 21 + BitVec.ofNat 64 (24 * (j - 1)))
    {i : Nat} (hi : i < 24) : Old x (g 20 + BitVec.ofNat 64 i) := by
  rw [h20, addr_add]
  exact (hr.blk (n := j - 1) (by rw [show j - 1 + 1 = j by omega]; exact hroom) (by omega)).1

omit [Host] in
/-- The slot's bytes are in the block. -/
theorem slot_in_block {g : Nat → BitVec 64}
    {j : Nat} (hj : 1 ≤ j) (hroom : 24 * j ≤ (g 50).toNat) (h20 : g 20 = g 21 + BitVec.ofNat 64 (24 * (j - 1)))
    {i : Nat} (hi : i < 24) :
    ProverAsm.Statement.TranscriptTier.InRegions ((⟨g 50, g 21⟩ : VecHdr).block 1) (g 20 + BitVec.ofNat 64 i) := by
  rw [ProverAsm.Transcript.X64Tier.VecHdr.block_of_lt (n := 0) (by show 0 < (g 50).toNat; omega), h20, addr_add]
  exact ⟨_, List.mem_singleton_self _, inRange_add _ (by simp only; omega)⟩

/-! ## At a leaf -/

/-- A byte of the ranges `limW` is near or the slot's. -/
theorem Ok.limW_slot (hx : Ok x) {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 8 x.Out H A P g st) (hrs : A.rs = rs0 ∨ A.rs = rsJ) {a : BitVec 64}
    (h : InLim (A.envAt k g st.data) limW a) : Near x a ∨ (A.rs = rsJ ∧ InRange (g 20) 24 a) := by
  by_cases hJ : A.rs = rsJ
  · rcases hx.limW_near hA hrs (bl := [(g 20, 24)]) (fun _ i hi ↦ ⟨_, List.mem_singleton_self _,
      inRange_add _ hi⟩) h with h | ⟨r, hr, hin⟩
    · exact .inl h
    · rw [List.mem_singleton] at hr
      subst hr
      exact .inr ⟨hJ, hin⟩
  · rcases hx.limW_near hA hrs (bl := []) (fun h ↦ absurd h hJ) h with h | ⟨r, hr, -⟩
    · exact .inl h
    · cases hr

/-- **After scalar `j`'s push**, the proof's block holds the first `j` scalars' bytes: the first `j - 1` kept, the
slot written. -/
theorem Ok.push_bytes (hx : Ok x) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k x.m0 8 x.Out no A P g st) (hrs : A.rs = rsJ) (hB : Base x g) {j : Nat}
    (hj1 : 1 ≤ j) (hj8 : j ≤ 8) {σc : RtState} (hr : RtB x σc ⟨g 50, g 21⟩ st.data) (hprf : Prf x (j - 1) g st.data)
    (h20 : g 20 = g 21 + BitVec.ofNat 64 (24 * (j - 1))) {S : SState} {d : MachineData}
    (hm : Match (A.envAt k g st.data) S d) (hw : writesWithin S limW = true) (hslot : SlotW S j) :
    BytesAt d.dmem (g 21) (x.proofBytes j) := by
  have hroom := hprf.2
  rw [show j - 1 + 1 = j by omega] at hroom
  have hkeep : Prf x (j - 1) g d := hprf.keep hx hr (by omega) (hm.sameOutside_within hA.wf hw) fun a h ↦ by
    rcases hx.limW_slot hA (.inr hrs) h with h | ⟨-, h⟩
    · exact .inl h
    · rw [h20] at h; exact .inr h
  have hb3 : (A.envAt k g st.data).regions[3]? = some (g 20, 24) := by
    show (A.regions g)[3]? = _
    rw [Cut.regions_get, hrs]; rfl
  have hs := words_of_find hm hb3 (o := 0) (vs := [.var (21 + j), .lit 0, .lit 0]) (by simp) fun i hi t ht ↦ by
    simpa using hslot i hi t ht
  have hv : (A.envAt k g st.data).vars (21 + j) = BitVec.ofNat 64 (x.words.getD (j - 1) 0) := by
    show g (21 + j) = _
    rw [show 21 + j = 22 + (j - 1) by omega]
    exact hB.scal _ (by omega)
  simp only [List.map_cons, List.map_nil, Sym.eval, BitVec.add_zero, hv] at hs
  rw [proofBytes_succ x hj1 hj8, toBytes_eOfNat]
  refine ProverAsm.Transcript.X64Tier.BytesAt.append hkeep.1 ?_
  rw [length_proofBytes x (by omega), ← h20]
  convert hs using 2
  simp only [List.cons.injEq, and_true]
  exact ⟨rfl, rfl, rfl⟩

end

end

end ProverAsm.Witness.X64.Glue.Announce
