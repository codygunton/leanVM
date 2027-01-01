module

public import ProverAsm.Whir.Rec.Kit.Frame
import ProverAsm.Contract.Commit.Layout
import NativeProver.Transcript.Bytes
import ProverAsm.Bus.X64.Kit
import ProverAsm.Transcript.X64Tier.Draw
import ProverAsm.Heavy

/-!
# The objects of the cuts in a later memory

`Eqs d d' a n`: the `n` bytes from `a` are the same. It comes from `FrSame` for bytes of the frame, and from `OwnSame` for the buffer of a held block. An object whose bytes are the same is still there:
`VecAt`, `VecHeld`, `EsAt`, `UsizesAt`, `VecBytesAt`, `NttAt`, `CutTreeAt`, `CodewordAt` (with a buffer), `CommitmentHeld`, `ProverStateAt`; and the lists of buffers that the cuts name are the same
(`frBuf_same`, `laterBufs_same`).
-/

namespace ProverAsm.Whir.Rec.Kit

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir ProverAsm.Statement.Whir
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash LeanVM.Prover
open ProverAsm.Bus.X64 (UsizeAt.of_eq)

set_option linter.unusedSectionVars false

@[expose] public section

/-- The `n` bytes from `a` are the same in both memories. -/
def Eqs (d d' : DataMem) (a : BitVec 64) (n : Nat) : Prop := ∀ i < n, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)

end

public section

section
variable {d d' : DataMem} {a p : BitVec 64} {n o k : Nat} {own own' : List (BitVec 64 × Nat)}

theorem Eqs.sub (h : Eqs d d' a n) (hk : o + k ≤ n) : Eqs d d' (off a o) k := fun i hi ↦ by
  rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact h _ (by omega)

theorem Eqs.mono (h : Eqs d d' a n) (hk : k ≤ n) : Eqs d d' a k := fun i hi ↦ h i (by omega)

theorem Eqs.ofOwn (h : OwnSame own d d') (hp : Held own p n) : Eqs d d' p n := fun i hi ↦ by
  rcases hp with hp | ⟨b, hb, rfl, hn⟩
  · omega
  · refine h b hb _ ?_
    unfold InRange
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (by omega)

theorem Eqs.ofFrame {m0 : MachineData} {F N : Nat} {L : List (Nat × Nat)} (h : FrSame m0 F N L d d') (hc : clear L o n = true) (ho : o + n ≤ N) : Eqs d d' (slot m0 F o) n := fun _ hi ↦
  h.byte hc ho hi

theorem _root_.ProverAsm.Contract.Prove.Cut.Held.mono (h : Held own p n) (hs : ∀ b ∈ own, 0 < n → b.1 = p → b ∈ own') : Held own' p n := by
  rcases h with h | ⟨b, hb, he, hn⟩
  · exact .inl h
  · by_cases h0 : n = 0
    · exact .inl h0
    · exact .inr ⟨b, hs b hb (by omega) he, he, hn⟩

theorem Eqs.word (h : Eqs d d' a 8) : wordOf d' a 8 = wordOf d a 8 := wordOf_congr h

theorem Eqs.wordAt {v : Nat} (h : Eqs d d' a n) (hw : WordAt d a n v) : WordAt d' a n v := hw.of_agree h

theorem Eqs.usize {v : Nat} (h : Eqs d d' a 8) (hw : UsizeAt d a v) : UsizeAt d' a v := ProverAsm.Bus.X64.UsizeAt.of_eq hw h

theorem Eqs.bytes {bs : List UInt8} (h : Eqs d d' a n) (hl : bs.length ≤ n) (hb : BytesAt d a bs) : BytesAt d' a bs := fun i hi ↦ (h i (by omega)).trans (hb i hi)

theorem Eqs.vec {len : Nat} (h : Eqs d d' a 24) (hv : VecAt d a p len) : VecAt d' a p len := by
  obtain ⟨cap, h0, h8, h16, hr⟩ := hv
  exact ⟨cap, (h.mono (by omega)).usize h0, (h.sub (by omega)).usize h8, (h.sub (by omega)).usize h16, hr⟩

theorem length_flatMap {α : Type} {f : α → List UInt8} (hf : ∀ x, (f x).length = n) (xs : List α) : (xs.flatMap f).length = n * xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih => rw [List.flatMap_cons, List.length_append, ih, hf, List.length_cons, Nat.mul_succ, Nat.add_comm]

theorem K_length (x : K) : x.toBytes.length = 8 := by simp [K.toBytes, wordBytes]

theorem Eqs.ks {xs : List K} (h : Eqs d d' a (8 * xs.length)) (hx : KsAt d a xs) : KsAt d' a xs := ⟨hx.1, h.bytes (Nat.le_of_eq (length_flatMap K_length xs)) hx.2⟩

theorem Eqs.es {xs : List E} (h : Eqs d d' a (24 * xs.length)) (hx : EsAt d a xs) : EsAt d' a xs :=
  ⟨hx.1, h.bytes (Nat.le_of_eq (length_flatMap NativeProver.Transcript.length_toBytes xs)) hx.2⟩

theorem Eqs.digests {xs : List Digest256} (h : Eqs d d' a (32 * xs.length)) (hx : DigestsAt d a xs) : DigestsAt d' a xs :=
  ⟨hx.1, h.bytes (Nat.le_of_eq (length_flatMap NativeProver.Transcript.length_digestBytes xs)) hx.2⟩

theorem Eqs.usizes {ns : List Nat} (h : Eqs d d' a (8 * ns.length)) (hx : UsizesAt d a ns) : UsizesAt d' a ns := ⟨hx.1, fun i hi ↦ (h.sub (by omega)).usize (hx.2 i hi)⟩

theorem Eqs.vecBytes {cap : Nat} {bs : List UInt8} (h : Eqs d d' a 24) (hb : Eqs d d' p bs.length) (hv : VecBytesAt d a p cap bs) : VecBytesAt d' a p cap bs := by
  obtain ⟨h0, h8, h16, h1, h2, h3, h4, h5⟩ := hv
  exact ⟨(h.mono (by omega)).usize h0, (h.sub (by omega)).usize h8, (h.sub (by omega)).usize h16, h1, h2, h3, h4, hb.bytes (Nat.le_refl _) h5⟩

/-- **A `Vec<F192>`**, its buffer held before and after. -/
theorem Eqs.vecHeld {xs : List E} (h : Eqs d d' a 24) (hs : OwnSame own d d') (hv : VecHeld own d a xs) (ho : ∀ q, Held own q (24 * xs.length) → Held own' q (24 * xs.length)) :
    VecHeld own' d' a xs := by
  obtain ⟨q, ⟨h1, h2⟩, h3⟩ := hv
  exact ⟨q, ⟨h.vec h1, (Eqs.ofOwn hs h3).es h2⟩, ho q h3⟩

theorem Eqs.ntt {ev tb : BitVec 64} {N : Nat} (h : Eqs d d' a 48) (h1 : Eqs d d' ev (8 * (nttEvals N).length)) (h2 : Eqs d d' tb (tableBytes * N)) (hn : NttAt d a ev tb N) : NttAt d' a ev tb N := by
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := hn
  have hl := ProverAsm.Contract.Commit.length_nttTables N
  exact ⟨⟨(h.mono (by omega)).vec a1, h1.ks a2⟩, (h.sub (by omega)).vec a3, (h2.mono (by rw [hl]; unfold tableBytes; omega)).ks a4⟩

theorem Eqs.tree {N c : Nat} {w : Word} (h : Eqs d d' a 40) (h1 : Eqs d d' p (32 * (cutNodes N c w).length)) (ht : CutTreeAt d a p N c w) : CutTreeAt d' a p N c w :=
  ⟨(h.mono (by omega)).vec ht.1, h1.digests ht.2.1, (h.sub (by omega)).usize ht.2.2.1, (h.sub (by omega)).usize ht.2.2.2⟩

/-- The buffer that a codeword names is the same. -/
theorem Eqs.codewordBuf (h : Eqs d d' a 72) : CodewordBuf d' a = CodewordBuf d a := by
  unfold CodewordBuf
  rw [(h.mono (by omega)).word, (h.sub (o := 56) (by omega)).word, (h.sub (o := 64) (by omega)).word]

theorem usize_word {v : Nat} (h : UsizeAt d a v) : wordOf d a 8 = v := (ProverAsm.Bus.X64.wordAt_of_usizeAt h).2

/-- **A codeword that keeps a buffer.** -/
theorem Eqs.codeword {N s w : Nat} {lane : Nat → Array K} {msg : List K} (h : Eqs d d' a 72) (ht : wordOf d a 8 < 2) (hb : ∀ x ∈ CodewordBuf d a, Eqs d d' x.1 x.2) (hc : CodewordAt d a N s w lane msg) :
    CodewordAt d' a N s w lane msg := by
  have us : ∀ {o v : Nat}, o + 8 ≤ 72 → UsizeAt d (off a o) v → UsizeAt d' (off a o) v := fun ho hv ↦ (h.sub ho).usize hv
  have u0 : ∀ {v : Nat}, UsizeAt d a v → UsizeAt d' a v := fun hv ↦ (h.mono (by omega)).usize hv
  have buf : ∀ {q : BitVec 64} {xs : List K}, VecKAt d (off a 48) q xs → VecKAt d' (off a 48) q xs := fun {q xs} hv ↦ by
    have hx : CodewordBuf d a = some (q, 8 * xs.length) := by
      obtain ⟨⟨cap, -, h8, h16, -⟩, -⟩ := hv
      have e8 : off a 56 = off (off a 48) 8 := by simp only [off, BitVec.add_assoc]; rfl
      have e16 : off a 64 = off (off a 48) 16 := by simp only [off, BitVec.add_assoc]; rfl
      unfold CodewordBuf
      rw [ite_eq_right (by omega), e8, e16, usize_word h8, usize_word h16, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact ⟨(h.sub (by omega)).vec hv.1, (hb _ hx).ks hv.2⟩
  obtain ⟨h1, h2, h3, deep, maxG, h4, h5, h6, h7, h8⟩ := hc
  refine ⟨us (by omega) h1, us (by omega) h2, us (by omega) h3, deep, maxG, us (by omega) h4, us (by omega) h5, h6, h7, ?_⟩
  rcases h8 with ⟨ht, q, hv⟩ | ⟨ht, q, xs, hv, hr⟩ | ⟨ht', -⟩
  · exact .inl ⟨u0 ht, q, buf hv⟩
  · exact .inr (.inl ⟨u0 ht, q, xs, buf hv, hr⟩)
  · rw [usize_word ht'] at ht
    omega

theorem Eqs.symm (h : Eqs d d' a n) : Eqs d' d a n := fun i hi ↦ (h i hi).symm

theorem Eqs.subBlocks {N w : Nat} (h : Eqs d d' a 72) (hs : SubBlocks d a N w) : SubBlocks d' a N w := fun h1 deep h2 ↦ by
  have := hs ((h.mono (by omega)).symm.usize h1) deep ((h.sub (by omega)).symm.usize h2)
  rwa [(h.sub (o := 64) (k := 8) (by omega)).word]

/-- **A commitment of a later level**, its blocks held before and after. -/
theorem Eqs.commitment {b : DataBufs} {poly : Array E} {cols : Nat} {level : Whir.Level} {m m' : MachineData} (h : Eqs m.dmem m'.dmem a 160) (hs : OwnSame own m.dmem m'.dmem)
    (hc : CommitmentHeld own a b poly cols level m) (ho : ∀ x ∈ own, x.1 ∈ (CodewordBuf m.dmem a).toList.map (·.1) ++ [b.ev, b.tb, b.nodes] → x ∈ own') : CommitmentHeld own' a b poly cols level m' := by
  obtain ⟨⟨h1, h2, h3, h4⟩, h5, h6, h7, h8, h9, h10⟩ := hc
  have hb : CodewordBuf m'.dmem a = CodewordBuf m.dmem a := (h.mono (by omega)).codewordBuf
  have e0 := (h.mono (k := 8) (by omega)).word
  have held : ∀ {q : BitVec 64} {n : Nat}, q ∈ [b.ev, b.tb, b.nodes] → Held own q n → Held own' q n := fun hq hh ↦
    Held.mono hh fun x hx _ he ↦ ho x hx (List.mem_append_right _ (he ▸ hq))
  refine ⟨⟨by rw [e0]; exact h1, (h.mono (by omega)).codeword h1 (fun x hx ↦ ?_) h2, ?_, ?_⟩, fun x hx ↦ ?_, fun q hq ↦ ?_, held (by simp) h7, held (by simp) h8, held (by simp) h9, (h.mono (by omega)).subBlocks h10⟩
  · obtain ⟨n, hn, hm⟩ := h5 x hx
    exact Eqs.ofOwn hs (.inr ⟨_, hm, rfl, hn⟩)
  · exact (h.sub (by omega)).ntt (Eqs.ofOwn hs h7) (Eqs.ofOwn hs h8) h3
  · exact (h.sub (by omega)).tree (Eqs.ofOwn hs h9) h4
  · rw [hb] at hx
    obtain ⟨n, hn, hm⟩ := h5 x hx
    exact ⟨n, hn, ho _ hm (List.mem_append_left _ (List.mem_map.mpr ⟨x, Option.mem_toList.mpr hx, rfl⟩))⟩
  · obtain ⟨n, hm⟩ := h6 q hq
    exact ⟨n, ho _ hm (List.mem_append_right _ hq)⟩

end

/-! ## The `ProverState` -/

section
variable {d d' : DataMem} {own own' : List (BitVec 64 × Nat)} {p : BitVec 64} {sp : Sponge} {proof : List UInt8} {openings : List (List UInt8)} {b : PsBufs}

/-- **The `ProverState`**, its buffers held. -/
theorem Eqs.proverState (h : Eqs d d' p 288) (hs : OwnSame own d d') (hb : ∀ x ∈ b.blocks, x ∈ own) (hp : ProverStateAt d p sp proof openings b) : ProverStateAt d' p sp proof openings b := by
  obtain ⟨⟨bs, hS, hbs⟩, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := hp
  have held : ∀ {q : BitVec 64} {cap n : Nat}, (q, cap) ∈ b.proof :: (b.openings.1, 24 * b.openings.2) :: b.each → n ≤ cap → Held own q n := fun {q cap n} hm hn ↦ by
    by_cases h0 : n = 0
    · exact .inl h0
    · exact .inr ⟨(q, cap), hb _ (List.mem_filter.mpr ⟨hm, decide_eq_true (by show 0 < cap; omega)⟩), rfl, hn⟩
  have hv : Eqs d d' b.openings.1 (24 * openings.length) := Eqs.ofOwn hs (held (List.mem_cons_of_mem _ List.mem_cons_self) (by omega))
  refine ⟨⟨bs, hS, h.bytes (by rw [ProverAsm.Transcript.X64Tier.stateBytes_length hS]; omega) hbs⟩,
    (h.sub (by omega)).vecBytes (Eqs.ofOwn hs (held List.mem_cons_self h1.2.2.2.1)) h1, (h.sub (by omega)).usize h2, (h.sub (by omega)).usize h3, (h.sub (by omega)).usize h4, h5, h6, h7, h8, h9, h10,
    fun i hi hi' ↦ ?_⟩
  have hx := h11 i hi hi'
  exact (hv.sub (by omega)).vecBytes (Eqs.ofOwn hs (held (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.getElem_mem hi'))) hx.2.2.2.1)) hx

end

/-! ## The buffers that the frame names -/

section
variable {m0 m m' : MachineData} {F N : Nat} {L : List (Nat × Nat)}

theorem fr_slot (o : Nat) : fr m0 o = slot m0 recFrame o := rfl

theorem FrSame.fr (h : FrSame m0 recFrame N L m.dmem m'.dmem) {o n : Nat} (hc : clear L o n = true) (ho : o + n ≤ N) : Eqs m.dmem m'.dmem (fr m0 o) n := Eqs.ofFrame h hc ho

theorem FrSame.frWord (h : FrSame m0 recFrame N L m.dmem m'.dmem) {o v : Nat} (hw : FrWord m0 o v m) (hc : clear L o = true) (ho : o + 8 ≤ N) : FrWord m0 o v m' := h.word hc ho hw

theorem frBuf_same (h : FrSame m0 recFrame N L m.dmem m'.dmem) {c p : Nat} (hc : clear L c = true) (hp : clear L p = true) (h1 : c + 8 ≤ N) (h2 : p + 8 ≤ N) : frBuf m0 c p m' = frBuf m0 c p m := by
  unfold frBuf bufAt
  rw [(h.fr hc h1).word, (h.fr hp h2).word]

theorem levelBufs_same (h : FrSame m0 recFrame N L m.dmem m'.dmem) (hc : ([184, 464, 496, 504, 688, 696].all fun o ↦ clear L o) = true) (hN : 704 ≤ N) : levelBufs m0 m' = levelBufs m0 m := by
  have hc := List.all_eq_true.mp hc
  unfold levelBufs
  rw [frBuf_same h (hc 184 (by decide)) (hc 464 (by decide)) (by omega) (by omega), frBuf_same h (hc 496 (by decide)) (hc 504 (by decide)) (by omega) (by omega),
    frBuf_same h (hc 688 (by decide)) (hc 696 (by decide)) (by omega) (by omega)]

theorem laterBufs_same (h : FrSame m0 recFrame N L m.dmem m'.dmem) {o : Nat} (hc : clear L o 136 = true) (ho : o + 136 ≤ N) : laterBufs m0 o m' = laterBufs m0 o m := by
  have hs : ∀ k, k + 8 ≤ 136 → clear L (o + k) = true := fun k hk ↦ List.all_eq_true.mpr fun r hr ↦ by
    have := List.all_eq_true.mp hc r hr
    simp only [Bool.or_eq_true, Nat.ble_eq] at this ⊢
    omega
  have h0 := (h.fr (hs 0 (by omega)) (by omega)).word
  rw [Nat.add_zero] at h0
  unfold laterBufs
  rw [h0, frBuf_same h (hs 48 (by omega)) (hs 56 (by omega)) (by omega) (by omega), frBuf_same h (hs 72 (by omega)) (hs 80 (by omega)) (by omega) (by omega),
    frBuf_same h (hs 96 (by omega)) (hs 104 (by omega)) (by omega) (by omega), frBuf_same h (hs 120 (by omega)) (hs 128 (by omega)) (by omega) (by omega)]

theorem fr_off (o k : Nat) : fr m0 (o + k) = off (fr m0 o) k := by
  unfold fr off
  rw [BitVec.add_assoc (rspOf m0 - BitVec.ofNat 64 recFrame), ← BitVec.ofNat_add]

/-- The buffer of a `Vec` that is not empty. -/
theorem bufAt_vec {d : DataMem} {a p : BitVec 64} {len : Nat} (hl : 0 < len) (h : VecAt d a p len) : bufAt d a (off a 8) = [p] := by
  obtain ⟨cap, h0, h8, -, h1, -⟩ := h
  unfold bufAt
  rw [usize_word h0, usize_word h8, ite_eq_right (by omega), BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem evals_pos {N : Nat} (hN : 0 < N) : 0 < (nttEvals N).length := by
  rw [nttEvals, List.length_flatMap]
  refine Nat.lt_of_lt_of_le (m := (evalRow N 0).length) (by rw [evalRow, List.length_map, List.length_range]; omega) ?_
  exact List.single_le_sum (fun _ _ ↦ Nat.zero_le _) _ (List.mem_map.mpr ⟨0, List.mem_range.mpr hN, rfl⟩)

theorem nodes_pos (N : Nat) (w : Word) : 0 < (cutNodes N (cutOf N) w).length := by
  refine List.length_pos_of_mem (a := treeNode N w (cutOf N + 0) 0) (List.mem_flatMap.mpr ⟨0, List.mem_range.mpr ?_, List.mem_map.mpr ⟨0, List.mem_range.mpr (Nat.two_pow_pos _), rfl⟩⟩)
  unfold cutOf
  split <;> omega

/-- A buffer of a commitment: in a held block, at a multiple of 8, not empty. -/
@[expose] def BufOk (own : List (BitVec 64 × Nat)) (r : BitVec 64 × Nat) : Prop := (∃ n, r.2 ≤ n ∧ (r.1, n) ∈ own) ∧ r.1.toNat % 8 = 0 ∧ 0 < r.2

theorem BufOk.of {own : List (BitVec 64 × Nat)} {p : BitVec 64} {n : Nat} (h : Held own p n) (ha : p.toNat % 8 = 0) (h0 : 0 < n) : BufOk own (p, n) := by
  rcases h with h | ⟨b, hb, rfl, hn⟩
  · omega
  · exact ⟨⟨b.2, hn, hb⟩, ha, h0⟩

/-- **The buffers of a later commitment** are in held blocks, and they are those that the cut names. -/
theorem _root_.ProverAsm.Contract.Whir.CommitmentHeld.regs {own : List (BitVec 64 × Nat)} {b : DataBufs} {poly : Array E} {cols : Nat} {level : Whir.Level} {o : Nat} (hc : CommitmentHeld own (fr m0 o) b poly cols level m)
    (hN : 0 < cols + level.logInvRate) : ∃ cw, CodewordBuf m.dmem (fr m0 o) = some cw ∧ laterBufs m0 o m = [cw.1, b.ev, b.tb, b.nodes] ∧
      ∀ r ∈ [cw, (b.ev, 8 * (nttEvals (cols + level.logInvRate)).length), (b.tb, tableBytes * (cols + level.logInvRate)),
        (b.nodes, 32 * (cutNodes (cols + level.logInvRate) (cutOf (cols + level.logInvRate)) (ProverAsm.Model.Whir.Recursive.ligeroCommitExt poly cols level.fold level.logInvRate)).length)], BufOk own r := by
  obtain ⟨⟨h1, h2, h3, h4⟩, h5, -, h7, h8, h9, -⟩ := hc
  have hcw : ∃ (q : BitVec 64) (len : Nat), 0 < len ∧ VecAt m.dmem (off (fr m0 o) 48) q len := by
    obtain ⟨-, -, -, deep, maxG, -, -, -, -, h⟩ := h2
    rcases h with ⟨-, q, hv⟩ | ⟨-, q, xs, hv, h0, -⟩ | ⟨ht, -⟩
    · refine ⟨q, _, ?_, hv.1⟩
      rw [List.length_ofFn]
      exact Nat.mul_pos (Nat.two_pow_pos _) (Nat.mul_pos (by decide) (Nat.two_pow_pos _))
    · exact ⟨q, _, h0, hv.1⟩
    · rw [usize_word ht] at h1
      omega
  obtain ⟨q, len, hl, hv⟩ := hcw
  have hx : CodewordBuf m.dmem (fr m0 o) = some (q, 8 * len) := by
    obtain ⟨cap, -, h8, h16, -⟩ := hv
    unfold CodewordBuf
    rw [ite_eq_right (by omega), show off (fr m0 o) 56 = off (off (fr m0 o) 48) 8 by rw [← fr_off, ← fr_off, ← fr_off], show off (fr m0 o) 64 = off (off (fr m0 o) 48) 16 by rw [← fr_off, ← fr_off, ← fr_off],
      usize_word h8, usize_word h16, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have al : ∀ {a p : BitVec 64} {len : Nat}, VecAt m.dmem a p len → p.toNat % 8 = 0 := fun ⟨_, _, _, _, _, _, _, h⟩ ↦ h
  have buf : ∀ {k : Nat} {p : BitVec 64} {len : Nat}, 0 < len → VecAt m.dmem (off (fr m0 o) k) p len → frBuf m0 (o + k) (o + k + 8) m = [p] := fun {k p len} hl hv ↦ by
    unfold frBuf
    rw [fr_off (o + k) 8, fr_off o k]
    exact bufAt_vec hl hv
  refine ⟨_, hx, ?_, fun r hr ↦ ?_⟩
  · unfold laterBufs
    rw [ite_eq_left h1, buf (k := 48) hl hv, buf (k := 72) (evals_pos hN) h3.1.1, show o + 96 = o + 72 + 24 from rfl, show o + 104 = o + 72 + 24 + 8 from rfl,
      show frBuf m0 (o + 72 + 24) (o + 72 + 24 + 8) m = [b.tb] from buf (k := 96) hN (by rw [show off (fr m0 o) 96 = off (off (fr m0 o) 72) 24 by rw [← fr_off, ← fr_off, ← fr_off]]; exact h3.2.1),
      buf (k := 120) (nodes_pos _ _) h4.1]
    rfl
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact ⟨h5 _ hx, al hv, by show 0 < 8 * len; omega⟩
    · exact .of h7 (al h3.1.1) (Nat.mul_pos (by decide) (evals_pos hN))
    · exact .of h8 (al h3.2.1) (Nat.mul_pos (by decide) hN)
    · exact .of h9 (al h4.1) (Nat.mul_pos (by decide) (nodes_pos _ _))

end

end

end ProverAsm.Whir.Rec.Kit
