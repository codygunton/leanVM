module

public import ProverAsm.Whir.Rec.Kit.OpenedZero
public import ProverAsm.Whir.Rec.Kit.Arg
import ProverAsm.Bus.X64.Kit
import ProverAsm.Model.Whir.Recursive.LevelFacts
import ProverAsm.Heavy

/-!
# The commitment of the stack, moved into the frame

At level `0` the code moves the `ProverData` from the words where the setup put it to `1504(%rsp)`.

- `packet_of`: a `ProverData` whose words are copied and whose buffers keep their bytes. A codeword that keeps nothing (tag 2) has no words at 56 and 64, so the copy of these two says nothing.
- `packet_at`: the one at `1504(%rsp)`.
- `zeroBufs`, `zero_bufs`: the buffers of the stack's commitment, and of the stack where its codeword keeps nothing. They are in held blocks, at different addresses.
-/

namespace ProverAsm.Whir.Rec.OpenFirst

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir ProverAsm.Statement.Whir
open ProverAsm.Statement.Whir.X64 ProverAsm.Whir.Rec.Kit
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Prover
open ProverAsm.Model.Whir.Recursive (LevelState)

set_option linter.unusedSectionVars false

@[expose] public section

/-- The rows of the stack's codeword, as their logarithm. -/
def dom (a : RecArgs) : Nat := a.μ - 6 + a.ρ

/-- The buffers that the opening of level `0` reads. -/
def zeroBufs (a : RecArgs) (m0 : MachineData) : List (BitVec 64 × Nat) :=
  (if wordOf m0.dmem a.data 8 = 2 then [(a.stackBuf, 8 * a.stack.length)] else []) ++ (CodewordBuf m0.dmem a.data).toList ++
    [(a.dataBufs.ev, 8 * (nttEvals (dom a)).length), (a.dataBufs.tb, tableBytes * dom a),
      (a.dataBufs.nodes, 32 * (cutNodes (dom a) (cutOf (dom a)) (committedWord a.μ a.ρ a.stack)).length)]

end

public section

theorem off_off (p : BitVec 64) (o k : Nat) : off (off p o) k = off p (o + k) := by rw [off, off, off, BitVec.add_assoc, ← BitVec.ofNat_add]
theorem off_zero (p : BitVec 64) : off p 0 = p := BitVec.add_zero p

section
variable {d d' : DataMem} {p p' : BitVec 64} {b : DataBufs} {logN ρ : Nat} {msg : List K}

/-- **The `ProverData` copied**, word by word. -/
theorem packet_of (hU : ∀ o v, o % 8 = 0 → o + 8 ≤ 168 → (o = 56 ∨ o = 64 → wordOf d p 8 ≠ 2) → UsizeAt d (off p o) v → UsizeAt d' (off p' o) v)
    (h1 : Eqs d d' b.ev (8 * (nttEvals (logN - 6 + ρ)).length)) (h2 : Eqs d d' b.tb (tableBytes * (logN - 6 + ρ)))
    (h3 : Eqs d d' b.nodes (32 * (cutNodes (logN - 6 + ρ) (cutOf (logN - 6 + ρ)) (committedWord logN ρ msg)).length)) (h4 : ∀ x ∈ CodewordBuf d p, Eqs d d' x.1 x.2)
    (h : ProverDataAt d p b logN ρ msg) : ProverDataAt d' p' b logN ρ msg ∧ CodewordBuf d' p' = CodewordBuf d p := by
  have U : ∀ {o v : Nat}, o % 8 = 0 → o + 8 ≤ 168 → o ≠ 56 → o ≠ 64 → UsizeAt d (off p o) v → UsizeAt d' (off p' o) v := fun h1 h2 h3 h4 ↦ hU _ _ h1 h2 (by omega)
  have U0 : ∀ {v : Nat}, UsizeAt d p v → UsizeAt d' p' v := fun {v} hv ↦ by
    have := U (o := 0) (v := v) (by decide) (by decide) (by decide) (by decide) (by rw [off_zero]; exact hv)
    rwa [off_zero] at this
  have V : ∀ {o len : Nat} {q : BitVec 64}, o % 8 = 0 → o + 24 ≤ 168 → (wordOf d p 8 ≠ 2 ∨ 72 ≤ o) → VecAt d (off p o) q len → VecAt d' (off p' o) q len := fun {o len q} h1 h2 h3 ⟨cap, h0, h8, h16, r⟩ ↦ by
    rw [off_off] at h8 h16
    refine ⟨cap, hU _ _ (by omega) (by omega) (by omega) h0, ?_, ?_, r⟩
    · rw [off_off]; exact hU _ _ (by omega) (by omega) (by omega) h8
    · rw [off_off]; exact hU _ _ (by omega) (by omega) (by omega) h16
  obtain ⟨⟨u8, u16, u24, deep, maxG, u32, u40, hsd, hdN, hc⟩, ⟨⟨hv, hk⟩, hv2, hk2⟩, ⟨tv, td, t24, t32⟩, hrw⟩ := h
  rw [off_off] at hv2 t24 t32
  have hl := ProverAsm.Contract.Commit.length_nttTables (logN - 6 + ρ)
  have vbuf : ∀ {q : BitVec 64} {xs : List K}, wordOf d p 8 ≠ 2 → VecKAt d (off p 48) q xs → CodewordBuf d p = some (q, 8 * xs.length) ∧ VecKAt d' (off p' 48) q xs := fun {q xs} ht hv ↦ by
    have hx : CodewordBuf d p = some (q, 8 * xs.length) := by
      obtain ⟨⟨cap, -, h8, h16, -⟩, -⟩ := hv
      rw [off_off] at h8 h16
      unfold CodewordBuf
      rw [ite_eq_right ht, usize_word h8, usize_word h16, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact ⟨hx, V (by decide) (by decide) (.inl ht) hv.1, (h4 _ hx).ks hv.2⟩
  have buf' : ∀ {q : BitVec 64} {xs : List K}, wordOf d' p' 8 ≠ 2 → VecKAt d' (off p' 48) q xs → CodewordBuf d' p' = some (q, 8 * xs.length) := fun {q xs} ht hv ↦ by
    obtain ⟨⟨cap, -, h8, h16, -⟩, -⟩ := hv
    rw [off_off] at h8 h16
    unfold CodewordBuf
    rw [ite_eq_right ht, usize_word h8, usize_word h16, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hrest : NttAt d' (off p' 72) b.ev b.tb (logN - 6 + ρ) ∧ CutTreeAt d' (off p' 120) b.nodes (logN - 6 + ρ) (cutOf (logN - 6 + ρ)) (committedWord logN ρ msg) ∧
      UsizeAt d' (off p' 160) (rowWordsOf (msg.length / 2 ^ (logN - 6))) := by
    refine ⟨⟨⟨V (by decide) (by decide) (.inr (by decide)) hv, h1.ks hk⟩, ?_, (h2.mono (by rw [hl]; unfold tableBytes; omega)).ks hk2⟩, ⟨V (by decide) (by decide) (.inr (by decide)) tv, h3.digests td, ?_, ?_⟩,
      U (by decide) (by decide) (by decide) (by decide) hrw⟩
    · rw [off_off]; exact V (by decide) (by decide) (.inr (by decide)) hv2
    · rw [off_off]; exact U (by decide) (by decide) (by decide) (by decide) t24
    · rw [off_off]; exact U (by decide) (by decide) (by decide) (by decide) t32
  have hdr := (show UsizeAt d' (off p' 8) _ ∧ UsizeAt d' (off p' 16) _ ∧ UsizeAt d' (off p' 24) _ ∧ UsizeAt d' (off p' 32) _ ∧ UsizeAt d' (off p' 40) _ from
    ⟨U (by decide) (by decide) (by decide) (by decide) u8, U (by decide) (by decide) (by decide) (by decide) u16, U (by decide) (by decide) (by decide) (by decide) u24,
      U (by decide) (by decide) (by decide) (by decide) u32, U (by decide) (by decide) (by decide) (by decide) u40⟩)
  rcases hc with ⟨ht, q, hv⟩ | ⟨ht, q, xs, hv, hr⟩ | ⟨ht, n, hn, hln⟩
  · have h2 : wordOf d p 8 ≠ 2 := by rw [usize_word ht]; decide
    obtain ⟨e1, e2⟩ := vbuf h2 hv
    exact ⟨⟨⟨hdr.1, hdr.2.1, hdr.2.2.1, deep, maxG, hdr.2.2.2.1, hdr.2.2.2.2, hsd, hdN, .inl ⟨U0 ht, q, e2⟩⟩, hrest⟩, (buf' (by rw [usize_word (U0 ht)]; decide) e2).trans e1.symm⟩
  · have h2 : wordOf d p 8 ≠ 2 := by rw [usize_word ht]; decide
    obtain ⟨e1, e2⟩ := vbuf h2 hv
    exact ⟨⟨⟨hdr.1, hdr.2.1, hdr.2.2.1, deep, maxG, hdr.2.2.2.1, hdr.2.2.2.2, hsd, hdN, .inr (.inl ⟨U0 ht, q, xs, e2, hr⟩)⟩, hrest⟩, (buf' (by rw [usize_word (U0 ht)]; decide) e2).trans e1.symm⟩
  · refine ⟨⟨⟨hdr.1, hdr.2.1, hdr.2.2.1, deep, maxG, hdr.2.2.2.1, hdr.2.2.2.2, hsd, hdN, .inr (.inr ⟨U0 ht, n, U (by decide) (by decide) (by decide) (by decide) hn, hln⟩)⟩, hrest⟩, ?_⟩
    unfold CodewordBuf
    rw [ite_eq_left (usize_word (U0 ht)), ite_eq_left (usize_word ht)]

/-- **The words of a `ProverData`**: each is there, but 56 and 64 of a codeword that keeps nothing. -/
theorem data_words (h : ProverDataAt d p b logN ρ msg) {o : Nat} (h8 : o % 8 = 0) (ho : o + 8 ≤ 168) (h2 : o = 56 ∨ o = 64 → wordOf d p 8 ≠ 2) : ∃ v, UsizeAt d (off p o) v := by
  obtain ⟨⟨u8, u16, u24, deep, maxG, u32, u40, -, -, hc⟩, ⟨⟨hv, -⟩, hv2, -⟩, ⟨tv, -, t24, t32⟩, hrw⟩ := h
  rw [off_off] at hv2 t24 t32
  have vec : ∀ {o' len : Nat} {q : BitVec 64}, VecAt d (off p o') q len → o = o' ∨ o = o' + 8 ∨ o = o' + 16 → ∃ v, UsizeAt d (off p o) v := fun ⟨cap, k0, k8, k16, _⟩ hx ↦ by
    rw [off_off] at k8 k16
    rcases hx with rfl | rfl | rfl
    exacts [⟨_, k0⟩, ⟨_, k8⟩, ⟨_, k16⟩]
  have hx : o = 0 ∨ o = 8 ∨ o = 16 ∨ o = 24 ∨ o = 32 ∨ o = 40 ∨ (o = 48 ∨ o = 56 ∨ o = 64) ∨ (o = 72 ∨ o = 80 ∨ o = 88) ∨ (o = 96 ∨ o = 104 ∨ o = 112) ∨ (o = 120 ∨ o = 128 ∨ o = 136) ∨ o = 144 ∨ o = 152 ∨ o = 160 := by omega
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | hx | hx | hx | hx | rfl | rfl | rfl
  · rw [off_zero]
    rcases hc with ⟨h0, -⟩ | ⟨h0, -⟩ | ⟨h0, -⟩ <;> exact ⟨_, h0⟩
  · exact ⟨_, u8⟩
  · exact ⟨_, u16⟩
  · exact ⟨_, u24⟩
  · exact ⟨_, u32⟩
  · exact ⟨_, u40⟩
  · rcases hc with ⟨-, w, hv⟩ | ⟨-, w, xs, hv, -⟩ | ⟨h0, n, hn, -⟩
    · exact vec hv.1 hx
    · exact vec hv.1 hx
    · rcases hx with rfl | hx
      · exact ⟨_, hn⟩
      · exact absurd (usize_word h0) (h2 hx)
  · exact vec hv hx
  · exact vec hv2 hx
  · exact vec tv hx
  · exact ⟨_, t24⟩
  · exact ⟨_, t32⟩
  · exact ⟨_, hrw⟩

/-- **The `ProverData` is data memory** where its codeword keeps a buffer. -/
theorem data_mapped (h : ProverDataAt d p b logN ρ msg) (h2 : wordOf d p 8 ≠ 2) : Mapped d p proverDataBytes :=
  mapped_words (n := 21) fun _ hk ↦ data_words h (by omega) (by omega) fun _ ↦ h2

end

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W : Array E} {m0 m m' : MachineData}
  {f : Nat} {lines : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} {level : Whir.Level} {before : LevelState}

/-- The sizes at level `0`. -/
theorem dom_facts (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) : 0 < dom a ∧ dom a ≤ 28 ∧ 1 ≤ a.ρ ∧ 1 ≤ a.nLanes ∧ a.nLanes ≤ 64 ∧ a.stack.length = a.nLanes * 2 ^ (a.μ - 6) ∧ 0 < a.stack.length := by
  obtain ⟨-, -, -, -, -, -, -, hl, -, -, -, hlen, h1, h2, -⟩ := hE.pre
  obtain ⟨r1, r2, r3⟩ := ProverAsm.Model.Whir.Recursive.ladder_range hl
  unfold dom
  exact ⟨by omega, by omega, r2, h1, h2, hlen, by rw [hlen]; exact Nat.mul_pos h1 (Nat.two_pow_pos _)⟩

/-- A word of the `ProverData` now is the entry's. -/
theorem data_now (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hk : CallKept rt S σ T pool wp tb cell sc f (a.owned ++ a.psBufs.blocks) a.ps m0 σ' lines own m)
    {o : Nat} (h8 : o % 8 = 0) (ho : o + 8 ≤ 168) (h2 : o = 56 ∨ o = 64 → wordOf m0.dmem a.data 8 ≠ 2) : Eqs m0.dmem m.dmem (off a.data o) 8 := fun i hi ↦ by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hpd, -⟩ := hE.pre
  obtain ⟨v, hv⟩ := data_words hpd h8 ho h2
  refine arg_keep hE hk (r := (a.data, proverDataBytes)) (by simp [RecArgs.regions]) ((ProverAsm.Bus.X64.wordAt_of_usizeAt hv).1 i hi) ?_
  rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact inRange_lt' (by show o + i < 168; omega)

/-- **The buffers that the opening of level `0` reads** are in held blocks, at different addresses. -/
theorem zero_bufs (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (ho : ∀ b ∈ a.openedBlocks m0.dmem, b ∈ own) : (∀ r ∈ zeroBufs a m0, BufOk own r) ∧ ((zeroBufs a m0).map (·.1)).Nodup := by
  obtain ⟨d1, -, -, -, -, -, d7⟩ := dom_facts hE
  have hN0 := hE.takenApart
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hsv, -, -, -, -, -, -, -, -, hpd, -⟩ := hE.pre
  obtain ⟨⟨-, -, -, _, _, -, -, -, -, hc⟩, ⟨⟨hv, -⟩, hv2, -⟩, ⟨tv, -⟩, -⟩ := hpd
  rw [off_off] at hv2
  have cap : ∀ {p q : BitVec 64} {len : Nat}, VecAt m0.dmem p q len → len ≤ wordOf m0.dmem p 8 ∧ q.toNat % 8 = 0 := fun ⟨c, h0, _, _, hl, _, _, h⟩ ↦ ⟨by rw [usize_word h0]; exact hl, h⟩
  obtain ⟨c1, l1⟩ := cap hv
  obtain ⟨c2, l2⟩ := cap hv2
  obtain ⟨c3, l3⟩ := cap tv
  obtain ⟨c4, l4⟩ := cap hsv.1
  have p1 : 0 < (nttEvals (dom a)).length := evals_pos d1
  have p3 : 0 < (cutNodes (dom a) (cutOf (dom a)) (committedWord a.μ a.ρ a.stack)).length := nodes_pos _ _
  have c1 : (nttEvals (dom a)).length ≤ wordOf m0.dmem (off a.data 72) 8 := c1
  have c2 : dom a ≤ wordOf m0.dmem (off a.data 96) 8 := c2
  have c3 : (cutNodes (dom a) (cutOf (dom a)) (committedWord a.μ a.ρ a.stack)).length ≤ wordOf m0.dmem (off a.data 120) 8 := c3
  have tb0 : 0 < tableBytes := by decide
  have t1 : 0 < tableBytes * dom a := Nat.mul_pos tb0 d1
  have t2 : tableBytes * dom a ≤ tableBytes * wordOf m0.dmem (off a.data 96) 8 := Nat.mul_le_mul_left _ c2
  have mk : ∀ {p : BitVec 64} {n c : Nat}, (p, c) ∈ a.openedBlocks m0.dmem → n ≤ c → p.toNat % 8 = 0 → 0 < n → BufOk own (p, n) := fun hm hn ha h0 ↦ ⟨⟨_, hn, ho _ hm⟩, ha, h0⟩
  by_cases ht : wordOf m0.dmem a.data 8 = 2
  · have hcb : CodewordBuf m0.dmem a.data = none := by unfold CodewordBuf; rw [ite_eq_left ht]
    have htk : a.taken m0.dmem = [(a.stackBuf, 8 * wordOf m0.dmem a.stackVec 8), (a.dataBufs.ev, 8 * wordOf m0.dmem (off a.data 72) 8), (a.dataBufs.tb, tableBytes * wordOf m0.dmem (off a.data 96) 8),
        (a.dataBufs.nodes, 32 * wordOf m0.dmem (off a.data 120) 8)] := by
      unfold RecArgs.taken
      rw [ite_eq_left ht, List.append_nil]
      refine List.filter_eq_self.mpr fun b hb ↦ decide_eq_true ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl | rfl <;> simp only <;> omega
    rw [htk] at hN0
    have hob : ∀ b ∈ a.taken m0.dmem, b ∈ a.openedBlocks m0.dmem := fun b hb ↦ List.mem_filter.mpr ⟨hb, decide_eq_true (.inr ht)⟩
    rw [htk] at hob
    refine ⟨fun r hr ↦ ?_, ?_⟩
    · unfold zeroBufs at hr
      rw [ite_eq_left ht, hcb] at hr
      simp only [Option.toList_none, List.append_nil, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact mk (hob (a.stackBuf, 8 * wordOf m0.dmem a.stackVec 8) (by simp)) (by omega) l4 (by omega)
      · exact mk (hob (a.dataBufs.ev, 8 * wordOf m0.dmem (off a.data 72) 8) (by simp)) (by omega) l1 (by omega)
      · exact mk (hob (a.dataBufs.tb, tableBytes * wordOf m0.dmem (off a.data 96) 8) (by simp)) (by omega) l2 (by omega)
      · exact mk (hob (a.dataBufs.nodes, 32 * wordOf m0.dmem (off a.data 120) 8) (by simp)) (by omega) l3 (by omega)
    · unfold zeroBufs
      rw [ite_eq_left ht, hcb]
      simp only [Option.toList_none, List.append_nil, List.cons_append, List.nil_append, List.map_cons, List.map_nil] at hN0 ⊢
      exact hN0
  · have hcw : ∃ (q : BitVec 64) (len : Nat), 0 < len ∧ VecAt m0.dmem (off a.data 48) q len := by
      obtain ⟨r1, r2⟩ := ProverAsm.Model.Merkle.rowWordsOf_bounds (show a.nLanes ≤ 64 from (dom_facts hE).2.2.2.2.1)
      rcases hc with ⟨-, q, hv⟩ | ⟨-, q, xs, hv, h0, -⟩ | ⟨h0, -⟩
      · refine ⟨q, _, ?_, hv.1⟩
        rw [List.length_ofFn]
        exact Nat.mul_pos (Nat.two_pow_pos _) (Nat.lt_of_lt_of_le (dom_facts hE).2.2.2.1 r1)
      · exact ⟨q, _, h0, hv.1⟩
      · exact absurd (usize_word h0) ht
    obtain ⟨q, len, hl0, hvq⟩ := hcw
    obtain ⟨c5, l5⟩ := cap hvq
    obtain ⟨_, -, h8, h16, -⟩ := hvq
    rw [off_off] at h8 h16
    have h56 : BitVec.ofNat 64 (wordOf m0.dmem (off a.data 56) 8) = q := by rw [usize_word h8, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have hcb : CodewordBuf m0.dmem a.data = some (q, 8 * len) := by unfold CodewordBuf; rw [ite_eq_right ht, h56, usize_word h16]
    have htk : a.taken m0.dmem = [(a.stackBuf, 8 * wordOf m0.dmem a.stackVec 8), (a.dataBufs.ev, 8 * wordOf m0.dmem (off a.data 72) 8), (a.dataBufs.tb, tableBytes * wordOf m0.dmem (off a.data 96) 8),
        (a.dataBufs.nodes, 32 * wordOf m0.dmem (off a.data 120) 8), (q, 8 * wordOf m0.dmem (off a.data 48) 8)] := by
      unfold RecArgs.taken
      rw [ite_eq_right ht, h56]
      refine List.filter_eq_self.mpr fun b hb ↦ decide_eq_true ?_
      simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl | rfl | rfl <;> simp only <;> omega
    rw [htk] at hN0
    have hob : ∀ b ∈ a.taken m0.dmem, b.1 ≠ a.stackBuf → b ∈ a.openedBlocks m0.dmem := fun b hb hn ↦ List.mem_filter.mpr ⟨hb, decide_eq_true (.inl hn)⟩
    rw [htk] at hob
    simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true] at hN0
    obtain ⟨⟨n1, n2, n3, n4⟩, ⟨n5, n6, n7⟩, ⟨n8, n9⟩, n10⟩ := hN0
    refine ⟨fun r hr ↦ ?_, ?_⟩
    · unfold zeroBufs at hr
      rw [ite_eq_right ht, hcb] at hr
      simp only [Option.toList_some, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · exact mk (hob (q, 8 * wordOf m0.dmem (off a.data 48) 8) (by simp) (Ne.symm n4)) (by omega) l5 (by omega)
      · exact mk (hob (a.dataBufs.ev, 8 * wordOf m0.dmem (off a.data 72) 8) (by simp) (Ne.symm n1)) (by omega) l1 (by omega)
      · exact mk (hob (a.dataBufs.tb, tableBytes * wordOf m0.dmem (off a.data 96) 8) (by simp) (Ne.symm n2)) (by omega) l2 (by omega)
      · exact mk (hob (a.dataBufs.nodes, 32 * wordOf m0.dmem (off a.data 120) 8) (by simp) (Ne.symm n3)) (by omega) l3 (by omega)
    · unfold zeroBufs
      rw [ite_eq_right ht, hcb]
      simp only [Option.toList_some, List.nil_append, List.cons_append, List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
      exact ⟨⟨Ne.symm n7, Ne.symm n9, Ne.symm n10⟩, ⟨n5, n6⟩, n8⟩

/-- **The `ProverData` at `1504(%rsp)`**, its words those of the entry. -/
theorem packet_at (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hk : CallKept rt S σ T pool wp tb cell sc f (a.owned ++ a.psBufs.blocks) a.ps m0 σ' lines own m)
    (h : OpenedHeld own a m0 0 level before m) (hs : OwnSame own m.dmem m'.dmem) (hw : ∀ o, o % 8 = 0 → o + 8 ≤ 168 → FrWord m0 (1504 + o) (wordOf m0.dmem (off a.data o) 8) m') :
    ProverDataAt m'.dmem (fr m0 1504) a.dataBufs a.μ a.ρ a.stack ∧ CodewordBuf m'.dmem (fr m0 1504) = CodewordBuf m0.dmem a.data ∧ wordOf m'.dmem (fr m0 1504) 8 = wordOf m0.dmem a.data 8 ∧
      (wordOf m0.dmem a.data 8 = 2 → KsAt m'.dmem a.stackBuf a.stack) := by
  unfold OpenedHeld at h
  rw [ite_eq_left rfl] at h
  obtain ⟨hpd, hsv, hob⟩ := h
  obtain ⟨hb, -⟩ := zero_bufs hE hob
  have eq : ∀ {r : BitVec 64 × Nat}, r ∈ zeroBufs a m0 → Eqs m.dmem m'.dmem r.1 r.2 := fun hr ↦ by
    obtain ⟨⟨n, h1, h2⟩, -⟩ := hb _ hr
    exact Eqs.ofOwn hs (.inr ⟨_, h2, rfl, h1⟩)
  have e0 : wordOf m.dmem a.data 8 = wordOf m0.dmem a.data 8 := by
    have := (data_now hE hk (o := 0) (by decide) (by decide) (by omega)).word
    rwa [off_zero] at this
  have hcb : CodewordBuf m.dmem a.data = CodewordBuf m0.dmem a.data := by
    unfold CodewordBuf
    rw [e0]
    by_cases ht : wordOf m0.dmem a.data 8 = 2
    · rw [ite_eq_left ht, ite_eq_left ht]
    · rw [ite_eq_right ht, ite_eq_right ht, (data_now hE hk (o := 56) (by decide) (by decide) fun _ ↦ ht).word, (data_now hE hk (o := 64) (by decide) (by decide) fun _ ↦ ht).word]
  have hU : ∀ o v, o % 8 = 0 → o + 8 ≤ 168 → (o = 56 ∨ o = 64 → wordOf m.dmem a.data 8 ≠ 2) → UsizeAt m.dmem (off a.data o) v → UsizeAt m'.dmem (off (fr m0 1504) o) v := fun o v h8 ho h2 hv ↦ by
    have hx := hw o h8 ho
    rw [← (data_now hE hk h8 ho fun hx ↦ e0 ▸ h2 hx).word, usize_word hv] at hx
    rw [← fr_off]
    exact ProverAsm.Bus.X64.usizeAt_of_wordAt hx hv.1
  obtain ⟨g1, g2⟩ := packet_of (p' := fr m0 1504) hU (eq (List.mem_append_right _ List.mem_cons_self)) (eq (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    (eq (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
    (fun x hx ↦ eq (List.mem_append_left _ (List.mem_append_right _ (Option.mem_toList.mpr (hcb ▸ hx))))) hpd
  refine ⟨g1, g2.trans hcb, ?_, fun ht ↦ ?_⟩
  · have := (hw 0 (by decide) (by decide)).2
    rwa [off_zero, Nat.add_zero] at this
  · have hx : (a.stackBuf, 8 * a.stack.length) ∈ zeroBufs a m0 := by
      unfold zeroBufs
      rw [ite_eq_left ht]
      exact List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self)
    have he : Eqs m.dmem m'.dmem a.stackBuf (8 * a.stack.length) := eq hx
    exact he.ks (hsv (e0.trans ht)).2

end

end

end ProverAsm.Whir.Rec.OpenFirst
