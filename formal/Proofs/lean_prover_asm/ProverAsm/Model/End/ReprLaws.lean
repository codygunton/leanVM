module

public import ProverAsm.Model.End.Repr
public import ProverAsm.Model.End.ProgramLaws
import ProverAsm.Runtime.Bytes
import ProverAsm.Heavy

/-!
# The pinned build's representation meets `ProgramLaws`

`shimRepr_laws`: a `Program` and a witness element as `shimRepr` lays them out (`Repr.lean`, read
through the restriction of memory to their bytes and blocks) are what `execute_once` reads
(`ProgramIn`, `ElemIn`, `ProgramLaws.lean`), on their own bytes and blocks, given that none of them
wraps around and that the blocks are data memory.

The restriction `r` of memory `d` agrees with `d` wherever it holds a byte (`Agrees`), and a byte
it holds is one of its blocks: each field `Repr.lean` reads through `r` from mapped bytes is the
same word of `d` (`wordAt_of`), and each byte it reads is among the reads `R` (`reads_of`). A
`Vec` as `Repr.lean` states it is one as `ProgramLaws.lean` states it (`vecIn_of_body`), its buffer
not wrapping since its block does not. An op's fields (`OpAt`) are `opFields`, a hint's (`RHintAt`)
`hintFields`, at the same offsets. The hint map's control bytes read by groups of 16 are `16
⌈(mask + 1) / 16⌉`: with 16 buckets or more, the buckets' bytes; with fewer, also the bytes after the last bucket's, which lie in
the table's block. Whatever those hold, the full buckets come first (`fullPos_prefix`), and the map has as many entries. The program's sites are empty (`start` passes
`Vec::new()` for `fn_ranges` and `src_lines`).
-/

namespace ProverAsm.Model.End.Repr

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier LeanVM.Parameters
open ProverAsm.Model.Execute (Op RHint)
open ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Shim.DecodeOp (byteAt u32At u64At derefIdx OpAt)

@[expose] public section

/-! ## Memory that agrees where it holds a byte -/

/-- `r` agrees with `d` wherever it holds a byte. -/
def Agrees (r d : DataMem) : Prop := ∀ q, (r.get? q).isSome → r.get? q = d.get? q

theorem agrees_restrict (d : DataMem) (bl : List HeapBlock) : Agrees (restrict d bl) d :=
  fun _ h ↦ restrict_eq h

/-- A byte the restriction holds lies in one of its blocks. -/
theorem inRegions_of_restrict {d : DataMem} {bl : List HeapBlock} {q : BitVec 64}
    (h : ((restrict d bl).get? q).isSome) : InRegions bl q := by
  rw [restrict_get?] at h
  cases hin : bl.any fun b ↦ decide ((q - b.1).toNat < b.2) with
  | false => rw [hin] at h; simp at h
  | true =>
    obtain ⟨b, hb, hlt⟩ := List.any_eq_true.mp hin
    exact ⟨b, hb, (of_decide_eq_true hlt : (q - b.1).toNat < b.2)⟩

section
variable {r d : DataMem} (hag : Agrees r d)
include hag

theorem mapped_of {a : BitVec 64} {n : Nat} (h : Mapped r a n) : Mapped d a n :=
  fun i hi ↦ by rw [← hag _ (h i hi)]; exact h i hi

theorem wordOf_of {a : BitVec 64} {n : Nat} (h : Mapped r a n) : wordOf r a n = wordOf d a n :=
  wordOf_congr fun i hi ↦ hag _ (h i hi)

/-- **A word read through `r` from mapped bytes** is the same word of `d`. -/
theorem wordAt_of {a : BitVec 64} {n v : Nat} (h : Mapped r a n) (hv : wordOf r a n = v) :
    WordAt d a n v :=
  ⟨mapped_of hag h, (wordOf_of hag h).symm.trans hv⟩

end

theorem mapped_sub {r : DataMem} {a : BitVec 64} {n o k : Nat} (h : Mapped r a n) (hk : o + k ≤ n) :
    Mapped r (a + BitVec.ofNat 64 o) k := fun i hi ↦ by
  rw [add_ofNat_add]; exact h _ (by omega)

/-- The field of `k` bytes at `o` of mapped bytes at `a`. -/
theorem field_of {r d : DataMem} (hag : Agrees r d) {a : BitVec 64} {n o k v : Nat}
    (h : Mapped r a n) (hk : o + k ≤ n) (hv : wordOf r (a + BitVec.ofNat 64 o) k = v) :
    WordAt d (a + BitVec.ofNat 64 o) k v :=
  wordAt_of hag (mapped_sub h hk) hv

/-- The `n` bytes from `a`, mapped in `r`, are among the reads `R` of every byte `r` holds. -/
theorem reads_of {r : DataMem} {R : BitVec 64 → Prop} (hR : ∀ q, (r.get? q).isSome → R q)
    {a : BitVec 64} {n : Nat} (h : Mapped r a n) : ReadsIn R a n :=
  fun i hi ↦ hR _ (h i hi)

theorem byteAt_eq (r : DataMem) (a : BitVec 64) (o : Nat) :
    byteAt r a o = wordOf r (a + BitVec.ofNat 64 o) 1 := by
  simp [byteAt, wordOf]

theorem add_zero' (a : BitVec 64) : a + BitVec.ofNat 64 0 = a := by
  simp

theorem toNat_ofNat_word (d : DataMem) (a : BitVec 64) :
    (BitVec.ofNat 64 (wordOf d a 8)).toNat = wordOf d a 8 := by
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by have := wordOf_lt_pow d a 8; simpa using this)

/-- The `size`-byte elements from `ptr`, each mapped, map their `size · n` bytes. -/
theorem mapped_array {r : DataMem} {ptr size n : Nat}
    (h : ∀ j < n, Mapped r (elemAddr ptr size j) size) :
    Mapped r (BitVec.ofNat 64 ptr) (size * n) := fun i hi ↦ by
  have hs : 0 < size := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hi
  have hj : i / size < n := (Nat.div_lt_iff_lt_mul hs).mpr (by rw [Nat.mul_comm]; exact hi)
  have := h (i / size) hj (i % size) (Nat.mod_lt _ hs)
  simp only [elemAddr, add_ofNat_add, Nat.div_add_mod] at this
  exact this

/-- A block not wrapping holds its sub-range: the `size` bytes of element `j < cap` of a buffer of
`cap` elements at `ptr` do not wrap. -/
theorem noWrap_elemAddr {ptr size cap j : Nat} (hp : ptr < 2 ^ 64)
    (h : NoWrap (BitVec.ofNat 64 ptr) (size * cap)) (hj : j < cap) :
    NoWrap (elemAddr ptr size j) size := by
  unfold NoWrap at h ⊢
  rcases Nat.eq_zero_or_pos size with rfl | hs
  · rw [Nat.add_zero]; exact Nat.le_of_lt (BitVec.isLt _)
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp] at h
  have h1 : size * j + size ≤ size * cap := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hj
  have h2 : size * j < 2 ^ 64 := by omega
  rw [elemAddr, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp,
    Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt (by omega)]
  omega

/-! ## `Vec`s -/

theorem u64At_lt (r : DataMem) (a : BitVec 64) (o : Nat) : u64At r a o < 2 ^ 64 := by
  have := wordOf_lt_pow r (a + BitVec.ofNat 64 o) 8; simpa [u64At] using this

theorem wordAt8_lt {d : DataMem} {a : BitVec 64} {v : Nat} (h : WordAt d a 8 v) : v < 2 ^ 64 := by
  have := wordOf_lt_pow d a 8; rw [h.2] at this; simpa using this

/-- A `Vec`'s elements, each mapped, map its buffer's `size · len` bytes. -/
theorem VecBody.mapped {α : Type} {r : DataMem} {size align cap ptr : Nat}
    {elem : BitVec 64 → α → Prop} {xs : List α} (hb : VecBody r size align elem cap ptr xs) :
    Mapped r (BitVec.ofNat 64 ptr) (size * xs.length) :=
  mapped_array fun j hj ↦ (hb.2.2.2.2 j hj).1

/-- A `Vec`'s buffer of `len` elements does not wrap when its block does not. -/
theorem VecBody.noWrap {α : Type} {r : DataMem} {size align cap ptr : Nat}
    {elem : BitVec 64 → α → Prop} {xs : List α} (hb : VecBody r size align elem cap ptr xs)
    (hnw : ∀ b ∈ vecBlock size cap ptr, NoWrap b.1 b.2) :
    NoWrap (BitVec.ofNat 64 ptr) (size * xs.length) := by
  rcases Nat.eq_zero_or_pos xs.length with h0 | hpos
  · unfold NoWrap; rw [h0, Nat.mul_zero, Nat.add_zero]; exact Nat.le_of_lt (BitVec.isLt _)
  · have hc : cap ≠ 0 := by have := hb.1; omega
    have := hnw (BitVec.ofNat 64 ptr, size * cap) (by simp [vecBlock, hc])
    unfold NoWrap at this ⊢
    have : size * xs.length ≤ size * cap := Nat.mul_le_mul_left _ hb.1
    simp only at *
    omega

/-- Element `j` of a `Vec`'s buffer does not wrap when its block does not. -/
theorem VecBody.noWrap_elem {α : Type} {r : DataMem} {size align cap ptr : Nat}
    {elem : BitVec 64 → α → Prop} {xs : List α} (hb : VecBody r size align elem cap ptr xs)
    (hnw : ∀ b ∈ vecBlock size cap ptr, NoWrap b.1 b.2) (hp : ptr < 2 ^ 64) {j : Nat}
    (hj : j < xs.length) : NoWrap (elemAddr ptr size j) size := by
  have hc : cap ≠ 0 := by have := hb.1; omega
  exact noWrap_elemAddr hp (hnw (BitVec.ofNat 64 ptr, size * cap) (by simp [vecBlock, hc]))
    (by have := hb.1; omega)


/-- **A `Vec` as `Repr.lean` states it is one as `ProgramLaws.lean` does**: its header at `a` in
`d` (capacity `cap`, pointer `ptr`, its length), its 24 bytes among `R`; its body (`VecBody`, read
through `r`) whose buffer's block does not wrap; each element as `elem'` says, from `elem`, its
bytes mapped in `r` and not wrapping. -/
theorem vecIn_of_body {α : Type} {r : DataMem} {d : DataMem} {R : BitVec 64 → Prop}
    (hR : ∀ q, (r.get? q).isSome → R q) {a : BitVec 64} {size align cap ptr : Nat}
    {elem elem' : BitVec 64 → α → Prop} {xs : List α}
    (hcap : WordAt d a 8 cap) (hptr : WordAt d (a + 8#64) 8 ptr)
    (hlen : WordAt d (a + 16#64) 8 xs.length) (hrd : ReadsIn R a 24)
    (hb : VecBody r size align elem cap ptr xs)
    (hnw : ∀ b ∈ vecBlock size cap ptr, NoWrap b.1 b.2)
    (hel : ∀ j (hj : j < xs.length), Mapped r (elemAddr ptr size j) size →
      NoWrap (elemAddr ptr size j) size → elem (elemAddr ptr size j) xs[j] →
      elem' (elemAddr ptr size j) xs[j]) :
    ProverAsm.Model.End.VecIn R d a size elem' xs := by
  have hptr64 : ptr < 2 ^ 64 := wordAt8_lt hptr
  have hcap64 : cap < 2 ^ 64 := wordAt8_lt hcap
  refine ⟨⟨BitVec.ofNat 64 cap, BitVec.ofNat 64 ptr⟩, ⟨?_, ?_, hlen, ?_⟩, hrd, hb.noWrap hnw,
    reads_of hR hb.mapped, fun j hj ↦ hel j hj (hb.2.2.2.2 j hj).1 (hb.noWrap_elem hnw hptr64 hj)
      (hb.2.2.2.2 j hj).2⟩
  · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcap64]; exact hcap
  · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hptr64]; exact hptr
  · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcap64]; exact hb.1

/-- `vecIn_of_body` for a `Vec` whose header `Repr.lean` reads at `a + o` through `r`. -/
theorem vecIn_of {α : Type} {r d : DataMem} (hag : Agrees r d) {R : BitVec 64 → Prop}
    (hR : ∀ q, (r.get? q).isSome → R q) {a : BitVec 64} {o size align : Nat}
    {elem elem' : BitVec 64 → α → Prop} {xs : List α}
    (h : Repr.VecIn r a o size align elem xs)
    (hnw : ∀ b ∈ vecBlock size (u64At r a o) (u64At r a (o + 8)), NoWrap b.1 b.2)
    (hel : ∀ j (hj : j < xs.length), Mapped r (elemAddr (u64At r a (o + 8)) size j) size →
      NoWrap (elemAddr (u64At r a (o + 8)) size j) size →
      elem (elemAddr (u64At r a (o + 8)) size j) xs[j] →
      elem' (elemAddr (u64At r a (o + 8)) size j) xs[j]) :
    ProverAsm.Model.End.VecIn R d (a + BitVec.ofNat 64 o) size elem' xs := by
  obtain ⟨hm, hlen, hb⟩ := h
  have hm8 : ∀ k, k + 8 ≤ 24 →
      WordAt d (a + BitVec.ofNat 64 o + BitVec.ofNat 64 k) 8 (u64At r a (o + k)) := fun k hk ↦
    field_of hag hm hk (by rw [add_ofNat_add]; rfl)
  have h0 : WordAt d (a + BitVec.ofNat 64 o) 8 (u64At r a o) := by
    have := hm8 0 (by omega); rw [add_zero', Nat.add_zero] at this; exact this
  exact vecIn_of_body hR h0 (hm8 8 (by omega)) (hlen ▸ hm8 16 (by omega)) (reads_of hR hm) hb hnw hel

/-! ## Ops -/

/-- `Repr`'s `DerefMode` byte is `WalkMem`'s. -/
theorem derefIdx_eq (m : LeanVM.Semantics.DerefMode) : derefIdx m = derefModeByte m := by
  cases m <;> rfl

/-- **An op as `Repr.lean` states it** (`OpAt`, its 48 bytes mapped in `r`) **is one as
`walk::<Mem>` reads it**: its tag byte, its 48 bytes, its fields (`opFields`). -/
theorem opIn_of {r d : DataMem} (hag : Agrees r d) {a : BitVec 64} {op : Op}
    (hm : Mapped r a 48) (h : OpAt r a op) : ProverAsm.Model.End.OpIn d a op := by
  have W : ∀ o k v, o + k ≤ 48 → wordOf r (a + BitVec.ofNat 64 o) k = v →
      WordAt d (a + BitVec.ofNat 64 o) k v := fun o k v hk hv ↦ field_of hag hm hk hv
  have B : ∀ o v, o < 48 → byteAt r a o = v → WordAt d (a + BitVec.ofNat 64 o) 1 v :=
    fun o v ho hv ↦ W o 1 v (by omega) (by rw [← byteAt_eq]; exact hv)
  have W1 : ∀ k v, 1 + k < 48 → byteAt r a (1 + k) = v → WordAt d (a + 1#64 + BitVec.ofNat 64 k) 1 v :=
    fun k v hk hv ↦ by rw [add_ofNat_add]; exact B (1 + k) v hk hv
  have tag : ∀ v, byteAt r a 0 = v → WordAt d a 1 v := fun v hv ↦ by
    have := B 0 v (by omega) hv; rwa [add_zero'] at this
  refine ⟨?_, mapped_of hag hm, ?_⟩
  · cases op <;> simp only [OpAt] at h <;> exact tag _ h.1
  · cases op with
    | xor x y z =>
      obtain ⟨-, h4, h8, h12⟩ := h
      exact ⟨W 4 4 x (by omega) h4, W 8 4 y (by omega) h8, W 12 4 z (by omega) h12⟩
    | mul x y z =>
      obtain ⟨-, h4, h8, h12⟩ := h
      exact ⟨W 4 4 x (by omega) h4, W 8 4 y (by omega) h8, W 12 4 z (by omega) h12⟩
    | set o k =>
      obtain ⟨-, h4, h8, h16, h24⟩ := h
      exact ⟨W 4 4 _ (by omega) h4, W 8 8 _ (by omega) h8, W 16 8 _ (by omega) h16,
        W 24 8 _ (by omega) h24⟩
    | deref o1 o2 o3 mode =>
      obtain ⟨-, h1, h4, h8, h12⟩ := h
      exact ⟨B 1 _ (by omega) (h1.trans (derefIdx_eq mode)), W 4 4 _ (by omega) h4,
        W 8 4 _ (by omega) h8, W 12 4 _ (by omega) h12⟩
    | jump x y z =>
      obtain ⟨-, h4, h8, h12⟩ := h
      exact ⟨W 4 4 x (by omega) h4, W 8 4 y (by omega) h8, W 12 4 z (by omega) h12⟩
    | keccak m tail b8 cap out x f =>
      obtain ⟨-, h1, h2, h3, h4, h5, h6, h7, hm0, hm1, hm2, hm3, ht, hb, hc, ho, hx0, hx1⟩ := h
      refine ⟨⟨B 1 _ (by omega) h1, W1 1 _ (by omega) h2, W1 2 _ (by omega) h3,
        W1 3 _ (by omega) h4, W1 4 _ (by omega) h5, W1 5 _ (by omega) h6,
        fun c hc' ↦ W1 6 _ (by omega) (h7 c hc')⟩, ?_⟩
      exact ⟨W 8 4 _ (by omega) hm0, W 12 4 _ (by omega) hm1, W 16 4 _ (by omega) hm2,
        W 20 4 _ (by omega) hm3, W 24 4 _ (by omega) ht, W 28 4 _ (by omega) hb,
        W 32 4 _ (by omega) hc, W 36 4 _ (by omega) ho, W 40 4 _ (by omega) hx0,
        W 44 4 _ (by omega) hx1⟩

/-! ## Hints -/

/-- The low byte of a word of `n ≥ 1` bytes. -/
theorem wordAt_low {d : DataMem} {a : BitVec 64} {n v : Nat} (h : WordAt d a n v) (hn : 1 ≤ n)
    (hv : v < 256) : WordAt d a 1 v := by
  refine wordAt_of_digits (by simpa using hv) fun i hi ↦ ?_
  have hi0 : i = 0 := by omega
  subst hi0
  simpa using h.byte (i := 0) (by omega)

/-- **A `String` as `Repr.lean` states it** (`StrIn`, at `a + o`, read through `r`), its block
not wrapping, **is a `&str` naming it** at `a + o + 8` (`StrRefIn`). -/
theorem strRefIn_of {r d : DataMem} (hag : Agrees r d) {R : BitVec 64 → Prop}
    (hR : ∀ q, (r.get? q).isSome → R q) {a : BitVec 64} {o : Nat} {s : String}
    (hs : StrIn r a o s) (hblk : ∀ b ∈ vecBlock 1 (u64At r a o) (u64At r a (o + 8)), NoWrap b.1 b.2) :
    ProverAsm.Model.End.StrRefIn R d (a + BitVec.ofNat 64 (o + 8)) s := by
  obtain ⟨hm, hl, hb⟩ := hs
  have hlen : s.toUTF8.toList.length = s.utf8ByteSize := by
    rw [ProverAsm.Model.Shim.length_toUTF8_toList]
    rfl
  have hp : WordAt d (a + BitVec.ofNat 64 (o + 8)) 8 (BitVec.ofNat 64 (u64At r a (o + 8))).toNat := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u64At_lt r a _), ← add_ofNat_add]
    exact field_of hag hm (o := 8) (by omega) (by rw [add_ofNat_add]; rfl)
  have hl' : WordAt d (a + BitVec.ofNat 64 (o + 8) + 8#64) 8 s.utf8ByteSize := by
    rw [← hlen, ← add_ofNat_add, add_ofNat_add (a + BitVec.ofNat 64 o)]
    exact field_of hag hm (o := 16) (by omega) (by rw [add_ofNat_add]; exact hl)
  have hm' := hb.mapped
  have hnw' := hb.noWrap hblk
  simp only [Nat.one_mul, hlen] at hm' hnw'
  refine ⟨⟨_, hp, hl', fun i hi ↦ ?_, hnw'⟩, ?_, fun p hp' ↦ ?_⟩
  · have := (hb.2.2.2.2 i hi).2
    simp only [elemAddr, Nat.one_mul] at this
    exact (hag _ (by rw [this]; rfl)).symm.trans this
  · have := mapped_sub hm (o := 8) (k := 16) (by omega)
    rw [add_ofNat_add] at this
    exact reads_of hR this
  · have hpe : p = BitVec.ofNat 64 (u64At r a (o + 8)) :=
      BitVec.eq_of_toNat_eq (hp'.2.symm.trans hp.2)
    subst hpe
    exact reads_of hR hm'

/-- **A hint as `Repr.lean` states it** (`RHintAt`, its 40 bytes mapped in `r`, not wrapping, the
blocks it owns not wrapping) **is one as `walk::<Mem>` reads it** (`HintIn`), on the reads `R`
of every byte `r` holds. -/
theorem hintIn_of {r d : DataMem} (hag : Agrees r d) {R : BitVec 64 → Prop}
    (hR : ∀ q, (r.get? q).isSome → R q) {a : BitVec 64} {h : RHint}
    (hm : Mapped r a 40) (hnwa : NoWrap a 40) (hnw : ∀ b ∈ rhintBlocks r a, NoWrap b.1 b.2)
    (hh : RHintAt r a h) : ProverAsm.Model.End.HintIn R d a h := by
  have W : ∀ o k v, o + k ≤ 40 → wordOf r (a + BitVec.ofNat 64 o) k = v →
      WordAt d (a + BitVec.ofNat 64 o) k v := fun o k v hk hv ↦ field_of hag hm hk hv
  have tag : ∀ v, wordOf r (a + BitVec.ofNat 64 0) 4 = v → WordAt d a 4 v := fun v hv ↦ by
    have := W 0 4 v (by omega) hv; rwa [add_zero'] at this
  have dest : ∀ o (b : LeanVM.Prover.Exec.BitsDest), o + 8 ≤ 40 → DestAt r a o b →
      bitsFields d (a + BitVec.ofNat 64 o) b := fun o b ho hb ↦ by
    cases b with
    | stack x =>
      obtain ⟨h0, h1⟩ := hb
      exact ⟨W o 4 _ (by omega) h0, by rw [add_ofNat_add]; exact W (o + 4) 4 _ (by omega) h1⟩
    | heap x =>
      obtain ⟨h0, h1⟩ := hb
      exact ⟨W o 4 _ (by omega) h0, by rw [add_ofNat_add]; exact W (o + 4) 4 _ (by omega) h1⟩
  -- a `String` at `16` (a witness hint's name): its `&str` at `24`
  have str : ∀ s, StrIn r a 16 s → (u32At r a 0 = 6 ∨ u32At r a 0 = 7) →
      ProverAsm.Model.End.StrRefIn R d (a + 24#64) s ∧ s.utf8ByteSize < 2 ^ 63 := fun s hs htag ↦ by
    refine ⟨strRefIn_of hag hR hs fun b hb' ↦ hnw b (by
      rcases htag with h67 | h67 <;> simp only [rhintBlocks, h67] <;> exact hb'), ?_⟩
    obtain ⟨-, -, hcap, hlt, -⟩ := hs
    rw [ProverAsm.Model.Shim.length_toUTF8_toList] at hcap
    exact Nat.lt_of_le_of_lt hcap hlt
  cases h with
  | frameAddress off =>
    obtain ⟨h0, h4⟩ := hh
    exact ⟨tag _ h0, W 4 4 _ (by omega) h4, mapped_of hag hm, hnwa, reads_of hR hm,
      fun _ hp ↦ hp.elim, fun _ hs ↦ by cases hs⟩
  | allocFrames ptr size stop si tail =>
    obtain ⟨h0, h4, h8, h12, h16, h24⟩ := hh
    exact ⟨tag _ h0, ⟨W 4 4 _ (by omega) h4, W 8 4 _ (by omega) h8, W 12 4 _ (by omega) h12,
      W 16 4 _ (by omega) h16, W 24 8 _ (by omega) h24⟩, mapped_of hag hm, hnwa, reads_of hR hm,
      fun _ hp ↦ hp.elim, fun _ hs ↦ by cases hs⟩
  | alloc ptr size =>
    obtain ⟨h0, h4, h8⟩ := hh
    exact ⟨tag _ h0, ⟨W 4 4 _ (by omega) h4, W 8 4 _ (by omega) h8⟩, mapped_of hag hm, hnwa,
      reads_of hR hm, fun _ hp ↦ hp.elim, fun _ hs ↦ by cases hs⟩
  | allocDyn ptr size =>
    obtain ⟨h0, h4, h8⟩ := hh
    exact ⟨tag _ h0, ⟨W 4 4 _ (by omega) h4, W 8 4 _ (by omega) h8⟩, mapped_of hag hm, hnwa,
      reads_of hR hm, fun _ hp ↦ hp.elim, fun _ hs ↦ by cases hs⟩
  | allocArm ptr sel sizes =>
    obtain ⟨h0, h4, h8, -, hl, hb⟩ := hh
    have hblk : ∀ b ∈ vecBlock 4 (u64At r a 16) (u64At r a (16 + 8)), NoWrap b.1 b.2 :=
      fun b hb' ↦ hnw b (by simp only [rhintBlocks, h0]; exact hb')
    have hp : WordAt d (a + 24#64) 8 (BitVec.ofNat 64 (u64At r a (16 + 8))).toNat := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u64At_lt r a _)]
      exact W 24 8 _ (by omega) rfl
    have hl' : WordAt d (a + 32#64) 8 sizes.length := W 32 8 _ (by omega) hl
    have hm' := hb.mapped
    refine ⟨tag _ h0, ⟨W 4 4 _ (by omega) h4, W 8 4 _ (by omega) h8, _, hp, hl',
      mapped_of hag hm', hb.noWrap hblk, fun i hi ↦ ?_⟩, mapped_of hag hm, hnwa, reads_of hR hm,
      ?_, fun _ hs ↦ by cases hs⟩
    · have := field_of hag (hb.2.2.2.2 i hi).1 (o := 0) (by omega) (hb.2.2.2.2 i hi).2
      rwa [add_zero'] at this
    · rintro q ⟨sp, len, hsp, hlen, hq⟩
      have hspe : sp = u64At r a (16 + 8) := hsp.2.symm.trans (hp.2.trans
        (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u64At_lt r a _)]))
      have hlene : len = sizes.length := hlen.2.symm.trans hl'.2
      subst hspe hlene
      have hq' : q = BitVec.ofNat 64 (u64At r a (16 + 8)) +
          BitVec.ofNat 64 (q - BitVec.ofNat 64 (u64At r a (16 + 8))).toNat := by
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
      rw [hq']
      exact hR _ (hm' _ hq)
  | cellAddress ptr cell =>
    obtain ⟨h0, h4, h8⟩ := hh
    exact ⟨tag _ h0, ⟨W 4 4 _ (by omega) h4, W 8 4 _ (by omega) h8⟩, mapped_of hag hm, hnwa,
      reads_of hR hm, fun _ hp ↦ hp.elim, fun _ hs ↦ by cases hs⟩
  | witnessStack name base len =>
    obtain ⟨h0, h4, h8, hs⟩ := hh
    exact ⟨tag _ h0, ⟨W 4 4 _ (by omega) h4, W 8 4 _ (by omega) h8⟩, mapped_of hag hm, hnwa,
      reads_of hR hm, fun _ hp ↦ hp.elim, fun s hs' ↦ by
        cases hs'; exact str _ hs (.inl h0)⟩
  | witnessHeap name ptr lo len =>
    obtain ⟨h0, h4, h8, h12, hs⟩ := hh
    exact ⟨tag _ h0, ⟨W 4 4 _ (by omega) h4, W 8 4 _ (by omega) h8, W 12 4 _ (by omega) h12⟩,
      mapped_of hag hm, hnwa, reads_of hR hm, fun _ hp ↦ hp.elim, fun s hs' ↦ by
        cases hs'; exact str _ hs (.inr h0)⟩
  | log2Ceil bits dst nbits floor =>
    obtain ⟨h0, h4, h8, h12, h16⟩ := hh
    exact ⟨tag _ h0, ⟨W 4 4 _ (by omega) h4, W 8 4 _ (by omega) h8, W 12 4 _ (by omega) h12,
      dest 16 bits (by omega) h16⟩, mapped_of hag hm, hnwa, reads_of hR hm, fun _ hp ↦ hp.elim,
      fun _ hs ↦ by cases hs⟩
  | bitDecompose value bits nbits =>
    obtain ⟨h0, h4, h8, h12⟩ := hh
    exact ⟨tag _ h0, ⟨W 4 4 _ (by omega) h4, W 8 4 _ (by omega) h8,
      dest 12 bits (by omega) h12⟩, mapped_of hag hm, hnwa, reads_of hR hm, fun _ hp ↦ hp.elim,
      fun _ hs ↦ by cases hs⟩
  | bitDecomposeExp value bits nbits =>
    obtain ⟨h0, h4, h8, h12⟩ := hh
    exact ⟨tag _ h0, ⟨W 4 4 _ (by omega) h4, W 8 4 _ (by omega) h8,
      dest 12 bits (by omega) h12⟩, mapped_of hag hm, hnwa, reads_of hR hm, fun _ hp ↦ hp.elim,
      fun _ hs ↦ by cases hs⟩
  | digitDecomposeExp value dst nbits ndigits digitBits start startCell =>
    obtain ⟨h0, h4, h8, h12, h16, h20, h24, h32⟩ := hh
    have opt : optFields d (a + 32#64) startCell := by
      cases startCell with
      | none => exact wordAt_low (W 32 4 0 (by omega) h32) (by omega) (by omega)
      | some c =>
        obtain ⟨ht, hc⟩ := h32
        exact ⟨wordAt_low (W 32 4 1 (by omega) ht) (by omega) (by omega),
          by rw [add_ofNat_add]; exact W (32 + 4) 4 c (by omega) hc⟩
    exact ⟨tag _ h0, ⟨W 4 4 _ (by omega) h4, W 8 4 _ (by omega) h8, W 12 4 _ (by omega) h12,
      W 16 4 _ (by omega) h16, W 20 4 _ (by omega) h20, dest 24 dst (by omega) h24, opt⟩,
      mapped_of hag hm, hnwa, reads_of hR hm, fun _ hp ↦ hp.elim, fun _ hs ↦ by cases hs⟩
  | windowsExp value dest' pos start width count =>
    obtain ⟨h0, h4, h8, h12, h16, h20, h24⟩ := hh
    exact ⟨tag _ h0, ⟨W 4 4 _ (by omega) h4, W 8 4 _ (by omega) h8, W 12 4 _ (by omega) h12,
      W 16 4 _ (by omega) h16, W 20 4 _ (by omega) h20, dest 24 dest' (by omega) h24⟩,
      mapped_of hag hm, hnwa, reads_of hR hm, fun _ hp ↦ hp.elim, fun _ hs ↦ by cases hs⟩
  | fieldLimbs value base len =>
    obtain ⟨h0, h4, h8, h12⟩ := hh
    exact ⟨tag _ h0, ⟨W 4 4 _ (by omega) h4, W 8 4 _ (by omega) h8, W 12 4 _ (by omega) h12⟩,
      mapped_of hag hm, hnwa, reads_of hR hm, fun _ hp ↦ hp.elim, fun _ hs ↦ by cases hs⟩
  | inverse value dst =>
    obtain ⟨h0, h4, h8⟩ := hh
    exact ⟨tag _ h0, ⟨W 4 4 _ (by omega) h4, W 8 4 _ (by omega) h8⟩, mapped_of hag hm, hnwa,
      reads_of hR hm, fun _ hp ↦ hp.elim, fun _ hs ↦ by cases hs⟩
  | print cell =>
    obtain ⟨h0, h4, -⟩ := hh
    exact ⟨tag _ h0, W 4 4 _ (by omega) h4, mapped_of hag hm, hnwa, reads_of hR hm,
      fun _ hp ↦ hp.elim, fun _ hs ↦ by cases hs⟩


/-! ## The hint map -/

theorem mem_fullIdx {d : DataMem} {ctrl mask i : Nat} (h : i ∈ fullIdx d ctrl mask) :
    i ≤ mask := by
  simp only [fullIdx, List.mem_filter, List.mem_range] at h
  omega

/-- **The control bytes read by groups of 16** (`16 ⌈(mask + 1) / 16⌉` of them): the full buckets of the table come first. -/
theorem fullPos_prefix {r d : DataMem} (hag : Agrees r d) {ctrl mask : Nat} (hmap : Mapped r (BitVec.ofNat 64 ctrl) (mask + 1)) :
    ∃ L, fullPos d (BitVec.ofNat 64 ctrl) ((mask + 16) / 16 * 16) = fullIdx r ctrl mask ++ L := by
  have hn : (mask + 16) / 16 * 16 = (mask + 1) + ((mask + 16) / 16 * 16 - (mask + 1)) := by omega
  unfold fullPos fullIdx
  rw [hn, List.range_add, List.filter_append]
  refine ⟨_, congrArg (· ++ _) (List.filter_congr fun i hi ↦ ?_)⟩
  have e : ((d.get? (BitVec.ofNat 64 ctrl + BitVec.ofNat 64 i)).getD 0).toNat = byteAt r (BitVec.ofNat 64 ctrl) i := by
    unfold byteAt
    rw [hag _ (hmap i (by simp only [List.mem_range] at hi; omega))]
  exact decide_eq_decide.mpr (iff_of_eq (congrArg (· < 128) e))

/-- A sub-range of `k > 0` bytes at offset `o` of `n` bytes that do not wrap does not wrap. -/
theorem noWrap_sub {a : BitVec 64} {n o k : Nat} (h : NoWrap a n) (hk0 : 0 < k) (hk : o + k ≤ n) :
    NoWrap (a + BitVec.ofNat 64 o) k := by
  unfold NoWrap at h ⊢
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  have hx := a.isLt
  generalize a.toNat = x at h hx ⊢
  generalize 2 ^ 64 = N at h hx ⊢
  have ho : o < N := by omega
  rw [Nat.mod_eq_of_lt ho, Nat.mod_eq_of_lt (by omega)]
  omega

/-- No bytes do not wrap. -/
theorem noWrap_zero (a : BitVec 64) : NoWrap a 0 := by
  unfold NoWrap; rw [Nat.add_zero]; exact Nat.le_of_lt a.isLt

/-- The word of `n` bytes at offset `o` of the bytes `bs` at `a`. -/
theorem slot_word {d : DataMem} {a : BitVec 64} {bs : List UInt8} (hbs : BytesAt d a bs) {o n : Nat}
    (h : o + n ≤ bs.length) : WordAt d (a + BitVec.ofNat 64 o) n (bsWord bs o n) := by
  refine ⟨fun i hi ↦ ?_, ?_⟩
  · rw [add_ofNat_add, hbs (o + i) (by omega)]; rfl
  · unfold wordOf bsWord
    congr 1
    refine List.map_congr_left fun i hi ↦ ?_
    have hi' := List.mem_range.mp hi
    rw [add_ofNat_add, hbs (o + i) (by omega), Option.getD_some,
      List.getD_eq_getElem _ _ (by omega)]

/-- The `n` bytes at offset `o` of the 216 bytes at `a` are among them. -/
theorem slot_reads {a : BitVec 64} {P : BitVec 64 → Prop} {o n : Nat} (h : o + n ≤ 216) :
    ReadsIn (fun q ↦ InRange a 216 q ∨ P q) (a + BitVec.ofNat 64 o) n := fun i hi ↦
  .inl (by unfold InRange; rw [add_ofNat_add, toNat_add_ofNat_sub a (by omega)]; omega)

/-- **The hint map as `Repr.lean` states it** (`HintsAt`, its words at `72`, `80`, `96` of the 216
bytes at `a`), its blocks data memory of `d`, not wrapping and among the reads `R`, the table's control bytes 16-aligned (`hal`), **is the map
`Plan::new` iterates** (`HintMapIn`), on the reads `R` of every byte `r` holds; the control bytes read are `16 ⌈(mask + 1) / 16⌉`. -/
theorem hintMapIn_of {r d : DataMem} (hag : Agrees r d) {R : BitVec 64 → Prop}
    (hR : ∀ q, (r.get? q).isSome → R q) {a : BitVec 64} {bs : List UInt8} (hbs : BytesAt d a bs)
    (hlen : bs.length = 216) {hs : List (Nat × List RHint)}
    (h : HintsAt r (bsWord bs 72 8) (bsWord bs 80 8) (bsWord bs 96 8) hs) (hal : bsWord bs 80 8 ≠ 0 → bsWord bs 72 8 % 16 = 0)
    (hnw : ∀ b ∈ hintsBlocks r (bsWord bs 72 8) (bsWord bs 80 8) (bsWord bs 96 8),
      NoWrap b.1 b.2)
    (hbm : ∀ b ∈ hintsBlocks r (bsWord bs 72 8) (bsWord bs 80 8) (bsWord bs 96 8),
      Mapped d b.1 b.2 ∧ ∀ q, InRange b.1 b.2 q → R q) :
    ProverAsm.Model.End.HintMapIn R d a hs := by
  have hw72 := slot_word hbs (o := 72) (n := 8) (by omega)
  generalize hc : bsWord bs 72 8 = ctrl at h hnw hbm hal hw72
  generalize hmk : bsWord bs 80 8 = mask at h hnw hbm hal
  generalize hit : bsWord bs 96 8 = items at h hnw hbm
  have hclt := wordAt8_lt hw72
  have hctrl : (BitVec.ofNat 64 ctrl).toNat = ctrl := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hclt
  have hhl : hs.length = items := by
    by_cases hm0 : mask = 0
    · obtain ⟨rfl, rfl⟩ := h.1 hm0; rfl
    · exact (h.2 hm0).2.2.1
  refine ⟨BitVec.ofNat 64 ctrl, (mask + 16) / 16 * 16, by rw [hctrl]; exact hw72,
    by rw [hhl, ← hit]; exact slot_word hbs (o := 96) (by omega), fun hne ↦ ?_⟩
  have hm0 : mask ≠ 0 := fun h0 ↦ hne (h.1 h0).1
  obtain ⟨hmap1, hfl, -, hb⟩ := h.2 hm0
  have hn : (mask + 16) / 16 * 16 ≤ mask + 16 := Nat.div_mul_le_self _ _
  -- the table's block does not wrap, so its buckets are below the control bytes
  have htab : (BitVec.ofNat 64 ctrl - BitVec.ofNat 64 (32 * (mask + 1)), 33 * (mask + 1) + 16) ∈ hintsBlocks r ctrl mask items := by
    unfold hintsBlocks
    simp only [hm0, ↓reduceIte]
    exact List.mem_append_right _ (List.mem_singleton_self _)
  obtain ⟨hle, hnwc⟩ : 32 * (mask + 1) ≤ ctrl ∧ NoWrap (BitVec.ofNat 64 ctrl) (mask + 16) := by
    have hT := hnw _ htab
    unfold NoWrap at hT ⊢
    rw [hctrl]
    have hK : 32 * (mask + 1) < 2 ^ 64 := by omega
    rw [BitVec.toNat_sub, hctrl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hK] at hT
    have hM : 33 * (mask + 1) = 32 * (mask + 1) + (mask + 1) := by omega
    rw [hM] at hT
    generalize 32 * (mask + 1) = K at hT hK ⊢
    rcases Nat.lt_or_ge ctrl K with hlt | hge
    · rw [Nat.mod_eq_of_lt (by omega)] at hT
      omega
    · rw [show 2 ^ 64 - K + ctrl = (ctrl - K) + 2 ^ 64 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hT
      omega
  -- the control bytes that the groups read are in the table's block
  have hbyte : ∀ i < (mask + 16) / 16 * 16, (d.get? (BitVec.ofNat 64 ctrl + BitVec.ofNat 64 i)).isSome ∧ R (BitVec.ofNat 64 ctrl + BitVec.ofNat 64 i) := fun i hi ↦ by
    have e : BitVec.ofNat 64 ctrl + BitVec.ofNat 64 i =
        BitVec.ofNat 64 ctrl - BitVec.ofNat 64 (32 * (mask + 1)) + BitVec.ofNat 64 (32 * (mask + 1) + i) := by
      rw [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel]
    have hlt : 32 * (mask + 1) + i < 33 * (mask + 1) + 16 := by omega
    obtain ⟨h1, h2⟩ := hbm _ htab
    rw [e]
    refine ⟨h1 _ hlt, h2 _ ?_⟩
    unfold InRange
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hlt
  obtain ⟨L, hfp⟩ := fullPos_prefix hag hmap1
  refine ⟨by rw [hctrl]; exact hal hm0, Nat.mul_mod_left _ _, ?_, fun i hi ↦ (hbyte i hi).1, fun i hi ↦ (hbyte i hi).2,
    by rw [hfp, List.length_append, hfl, hhl]; exact Nat.le_add_right _ _, fun t ht ↦ ?_⟩
  · unfold NoWrap at hnwc ⊢; omega
  have hget : (fullPos d (BitVec.ofNat 64 ctrl) ((mask + 16) / 16 * 16)).getD t 0 = (fullIdx r ctrl mask).getD t 0 := by
    rw [hfp, List.getD_append _ _ _ _ (by rw [hfl, ← hhl]; exact ht)]
  rw [hget]
  obtain ⟨hmb, hkey, hvec⟩ := hb t ht
  have htl : t < (fullIdx r ctrl mask).length := by rw [hfl, ← hhl]; exact ht
  have hjmem : (fullIdx r ctrl mask).getD t 0 ∈ fullIdx r ctrl mask := by
    rw [List.getD_eq_getElem _ _ htl]; exact List.getElem_mem _
  have hjle := mem_fullIdx hjmem
  have hbk : ∀ b ∈ bucketBlocks r (bucketAt ctrl ((fullIdx r ctrl mask).getD t 0)), NoWrap b.1 b.2 :=
    fun b hb' ↦ hnw b (by
      unfold hintsBlocks
      simp only [hm0, ↓reduceIte]
      rw [List.take_of_length_le (by omega)]
      exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨_, hjmem, hb'⟩))
  have hbo : bucketOf (BitVec.ofNat 64 ctrl) ((fullIdx r ctrl mask).getD t 0) =
      bucketAt ctrl ((fullIdx r ctrl mask).getD t 0) := rfl
  rw [hbo]
  generalize bucketAt ctrl ((fullIdx r ctrl mask).getD t 0) = bk at hmb hkey hvec hbk
  refine ⟨by rw [hctrl]; have := Nat.mul_le_mul_left 32 (Nat.succ_le_succ hjle); omega,
    mapped_of hag hmb, reads_of hR hmb, ?_, ?_, u64At r bk 16,
    field_of hag hmb (o := 16) (by omega) rfl, hvec.2.2.2.2.1⟩
  · have := field_of hag hmb (o := 0) (by omega) hkey; rwa [add_zero'] at this
  · refine vecIn_of hag hR (o := 8) hvec
      (fun b hb' ↦ hbk b (List.mem_append_right _ hb')) fun j hj hmj hnwj hrh ↦
        hintIn_of hag hR hmj hnwj (fun b hb' ↦ hbk b (List.mem_append_left _ ?_)) hrh
    have hl := hvec.2.1
    unfold arrayBlocks
    exact List.mem_flatMap.mpr ⟨j, List.mem_range.mpr (by
      rw [show (8 : Nat) + 16 = 24 from rfl] at hl; rw [hl]; exact hj), hb'⟩

/-! ## The program -/

/-- **The program's sites** with no function ranges nor source lines (`fn_ranges`' and
`src_lines`' lengths `0`, at `40` and `64`): `SitesAt`. -/
theorem sitesAt_of {d : DataMem} {a : BitVec 64} {bs : List UInt8}
    (W : ∀ o n, o + n ≤ 216 → WordAt d (a + BitVec.ofNat 64 o) n (bsWord bs o n))
    (h40 : bsWord bs 40 8 = 0) (h64 : bsWord bs 64 8 = 0) (hnwa : NoWrap a 216) :
    ProverX64V3Clmul.Execute.SegWalk.SitesAt d a := by
  have h32 := W 32 8 (by omega)
  have h40' := W 40 8 (by omega)
  have h56 := W 56 8 (by omega)
  have h64' := W 64 8 (by omega)
  rw [h40] at h40'
  rw [h64] at h64'
  refine ⟨bsWord bs 32 8, 0, bsWord bs 56 8, 0, h32, h40', h56, h64', (W 32 40 (by omega)).1,
    noWrap_sub hnwa (by omega) (by omega), fun i hi ↦ absurd hi (by omega), noWrap_zero _,
    fun i hi ↦ absurd hi (by omega), noWrap_zero _, fun i hi ↦ absurd hi (by omega)⟩

/-- **The bytes the program's sites occupy**, with no function ranges nor source lines: the 40
bytes from `32` of the 216 at `a`. -/
theorem sitesFoot_of {d : DataMem} {a : BitVec 64} {bs : List UInt8} {P : BitVec 64 → Prop}
    (W : ∀ o n, o + n ≤ 216 → WordAt d (a + BitVec.ofNat 64 o) n (bsWord bs o n))
    (h40 : bsWord bs 40 8 = 0) (h64 : bsWord bs 64 8 = 0) :
    ∀ q, ProverX64V3Clmul.Execute.SegWalk.sitesFoot d a q → InRange a 216 q ∨ P q := by
  rintro q (⟨j, hj, rfl⟩ | ⟨fp, fl, lp, ll, -, hfl, -, hll, hq⟩)
  · have := slot_reads (a := a) (P := P) (o := 32) (n := 40) (by omega) j hj
    rw [add_ofNat_add] at this ⊢
    exact this
  · have hfl0 : fl = 0 := hfl.2.symm.trans ((W 40 8 (by omega)).2.trans h40)
    have hll0 : ll = 0 := hll.2.symm.trans ((W 64 8 (by omega)).2.trans h64)
    subst hfl0 hll0
    rcases hq with ⟨j, hj, -⟩ | ⟨j, hj, -⟩ | ⟨i, hi, -⟩ <;> omega

/-- **A `Program` as `shimRepr` lays it out** (`ProgLayout` through the restriction to its blocks
`bl`, its 216 bytes `bs` at `a`), none of them wrapping, the blocks data memory, **is one `execute_once` reads**
(`ProgramIn`), on its 216 bytes and its blocks. -/
theorem programIn_of {d : DataMem} {a : BitVec 64} {bs : List UInt8}
    {p : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} (hbs : BytesAt d a bs)
    (hlen : bs.length = 216) (hnwa : NoWrap a 216) (hnw : ∀ b ∈ bl, NoWrap b.1 b.2)
    (hbm : ∀ b ∈ bl, Mapped d b.1 b.2) (h : ProgLayout (restrict d bl) bs p bl) (hok : HintsTableOk d (a + BitVec.ofNat 64 72)) :
    ProverAsm.Model.End.ProgramIn (fun q ↦ InRange a 216 q ∨ InRegions bl q) d a p := by
  have hag := agrees_restrict d bl
  have hR : ∀ q, ((restrict d bl).get? q).isSome → InRange a 216 q ∨ InRegions bl q :=
    fun _ hq ↦ .inr (inRegions_of_restrict hq)
  obtain ⟨hbl, ⟨hplen, hvb, -, h40, -, h64, hhints⟩, hmf, -⟩ := h
  have hsub : ∀ b ∈ compiledBlocks bs (restrict d bl), NoWrap b.1 b.2 := fun b hb ↦
    hnw b (by rw [hbl]; exact List.mem_append_left _ hb)
  have W : ∀ o n, o + n ≤ 216 → WordAt d (a + BitVec.ofNat 64 o) n (bsWord bs o n) :=
    fun o n h ↦ slot_word hbs (by omega)
  have f0 : ProverAsm.Model.End.fieldOf d (a + BitVec.ofNat 64 72) 0 = bsWord bs 72 8 := by
    have := (W 72 8 (by omega)).2
    unfold ProverAsm.Model.End.fieldOf
    rwa [add_ofNat_add]
  have f1 : ProverAsm.Model.End.fieldOf d (a + BitVec.ofNat 64 72) 1 = bsWord bs 80 8 := by
    have := (W 80 8 (by omega)).2
    unfold ProverAsm.Model.End.fieldOf
    rwa [add_ofNat_add]
  unfold HintsTableOk at hok
  rw [f0, f1] at hok
  refine ⟨?_, hintMapIn_of hag hR hbs hlen hhints (fun hm ↦ (hok hm).2.1) (fun b hb ↦ hsub b (List.mem_append_right _ hb)) (fun b hb ↦ by
      have hb : b ∈ bl := by
        rw [hbl]
        exact List.mem_append_left _ (List.mem_append_right _ hb)
      exact ⟨hbm b hb, fun q hq ↦ .inr ⟨b, hb, hq⟩⟩), hmf ▸ W 120 4 (by omega), slot_reads (by omega), ?_, ?_, h40 ▸ W 40 8 (by omega), h64 ▸ W 64 8 (by omega)⟩
  · have h0 : WordAt d a 8 (bsWord bs 0 8) := by
      have := W 0 8 (by omega); rw [add_zero'] at this; exact this
    have hr0 : ReadsIn (fun q ↦ InRange a 216 q ∨ InRegions bl q) a 24 := by
      have := slot_reads (a := a) (P := InRegions bl) (o := 0) (n := 24) (by omega)
      rw [add_zero'] at this; exact this
    exact vecIn_of_body hR h0 (W 8 8 (by omega)) (hplen ▸ W 16 8 (by omega)) hr0 hvb
      (fun b hb ↦ hsub b (List.mem_append_left _ hb)) fun j hj hmj _ hop ↦ opIn_of hag hmj hop
  · exact sitesAt_of W h40 h64 hnwa
  · exact sitesFoot_of W h40 h64


/-- **The hint map's table** is one of the blocks of a `Program` laid out as `ProgLayout` says, with a
bucket of 32 bytes and a control byte for each of its `mask + 1` buckets, as many as the entries at
least, and 16 bytes more. -/
theorem hintsBlock_of {r : DataMem} {bs : List UInt8} {p : ProverAsm.Model.Shim.Program}
    {bl : List HeapBlock} (h : ProgLayout r bs p bl) (hne : p.decoded.hints ≠ []) :
    ∃ b ∈ bl, 33 * p.decoded.hints.length + 16 ≤ b.2 := by
  obtain ⟨hbl, ⟨-, -, -, -, -, -, hhints⟩, -, -⟩ := h
  have hm0 : bsWord bs 80 8 ≠ 0 := fun h0 ↦ hne (hhints.1 h0).1
  obtain ⟨-, hfl, hlen, -⟩ := hhints.2 hm0
  have hle : (fullIdx r (bsWord bs 72 8) (bsWord bs 80 8)).length ≤ bsWord bs 80 8 + 1 := by
    unfold fullIdx
    exact Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq List.length_range)
  refine ⟨(BitVec.ofNat 64 (bsWord bs 72 8) - BitVec.ofNat 64 (32 * (bsWord bs 80 8 + 1)),
    33 * (bsWord bs 80 8 + 1) + 16), ?_, ?_⟩
  · rw [hbl]
    refine List.mem_append_left _ (List.mem_append_right _ ?_)
    unfold hintsBlocks
    simp only [hm0, ↓reduceIte]
    exact List.mem_append_right _ (List.mem_singleton_self _)
  · show 33 * p.decoded.hints.length + 16 ≤ 33 * (bsWord bs 80 8 + 1) + 16
    omega

/-- **The instructions' `Vec`** of a `Program` laid out as `ProgLayout` says, its 216 bytes `bs` at `a`: a capacity
below `2 ^ 63`, a pointer that is not null and is aligned to 8 bytes. -/
theorem progVec_of {d r : DataMem} {a : BitVec 64} {bs : List UInt8} {p : ProverAsm.Model.Shim.Program}
    {bl : List HeapBlock} (hbs : BytesAt d a bs) (hlen : bs.length = 216) (h : ProgLayout r bs p bl) :
    ProverAsm.Runtime.wordOf d a 8 < 2 ^ 63 ∧ ProverAsm.Runtime.wordOf d (a + 8#64) 8 ≠ 0 ∧
      ProverAsm.Runtime.wordOf d (a + 8#64) 8 % 8 = 0 := by
  obtain ⟨-, ⟨-, ⟨-, hcap, hptr, hal, -⟩, -⟩, -⟩ := h
  have h0 := (slot_word hbs (o := 0) (n := 8) (by omega)).2
  have h8 := (slot_word hbs (o := 8) (n := 8) (by omega)).2
  rw [add_zero'] at h0
  rw [h0, h8]
  exact ⟨hcap, hptr, hal⟩

/-! ## The witness element -/

/-- **A witness element as `shimRepr` lays it out** (`ElemAt` through the restriction to its 48
bytes and blocks), none of them wrapping, **is one `execute_once` reads** (`ElemIn`). -/
theorem elemIn_of {d : DataMem} {e : BitVec 64} {x : String × List (List E)} (hnwe : NoWrap e 48)
    (hnw : ∀ b ∈ elemBlocks d e, NoWrap b.1 b.2)
    (h : ElemAt (restrict d ((e, 48) :: elemBlocks d e)) e x) :
    ProverAsm.Model.End.ElemIn (fun q ↦ InRange e 48 q ∨ InRegions (elemBlocks d e) q) d e x := by
  have hag := agrees_restrict d ((e, 48) :: elemBlocks d e)
  have hR : ∀ q, ((restrict d ((e, 48) :: elemBlocks d e)).get? q).isSome →
      InRange e 48 q ∨ InRegions (elemBlocks d e) q := fun q hq ↦ by
    obtain ⟨b, hb, hin⟩ := inRegions_of_restrict hq
    rcases List.mem_cons.mp hb with rfl | hb
    · exact .inl hin
    · exact .inr ⟨b, hb, hin⟩
  generalize restrict d ((e, 48) :: elemBlocks d e) = r at hag hR h
  obtain ⟨hm, hs, hv⟩ := h
  -- the element's words, read through `r`, are `d`'s
  have hf : ∀ k, k < 6 → u64At r e (8 * k) = fieldOf d e k := fun k hk ↦
    wordOf_of hag (mapped_sub hm (by omega))
  have hlen : fieldOf d e 5 = x.2.length := by
    rw [← hf 5 (by omega)]; exact hv.2.1
  refine ⟨mapped_of hag hm, hnwe, reads_of hR hm, ?_, ?_⟩
  · have hblk : ∀ b ∈ vecBlock 1 (u64At r e 0) (u64At r e (0 + 8)), NoWrap b.1 b.2 :=
      fun b hb ↦ hnw b (by
        rw [show (0 : Nat) = 8 * 0 from rfl, hf 0 (by omega), show 8 * 0 + 8 = 8 * 1 from rfl,
          hf 1 (by omega)] at hb
        exact List.mem_append_left _ (List.mem_append_left _ hb))
    exact strRefIn_of hag hR hs hblk
  · have hblk : ∀ b ∈ vecBlock 24 (u64At r e 24) (u64At r e (24 + 8)), NoWrap b.1 b.2 :=
      fun b hb ↦ hnw b (by
        rw [show (24 : Nat) = 8 * 3 from rfl, hf 3 (by omega), show 8 * 3 + 8 = 8 * 4 from rfl,
          hf 4 (by omega)] at hb
        exact List.mem_append_right _ hb)
    refine vecIn_of hag hR hv hblk fun j hj hmj hnwj hcol ↦ ?_
    have hp : u64At r e (24 + 8) = fieldOf d e 4 := hf 4 (by omega)
    generalize hc : elemAddr (u64At r e (24 + 8)) 24 j = c at hmj hnwj hcol
    have hcf : ∀ k, k < 2 → u64At r c (8 * k) = fieldOf d c k := fun k hk ↦
      wordOf_of hag (mapped_sub hmj (by omega))
    have hblk' : ∀ b ∈ vecBlock 24 (u64At r c 0) (u64At r c (0 + 8)), NoWrap b.1 b.2 :=
      fun b hb ↦ hnw b (by
        rw [show (0 : Nat) = 8 * 0 from rfl, hcf 0 (by omega), show 8 * 0 + 8 = 8 * 1 from rfl,
          hcf 1 (by omega)] at hb
        refine List.mem_append_left _ (List.mem_append_right _ ?_)
        unfold innerBlocks
        refine List.mem_flatMap.mpr ⟨j, List.mem_range'.mpr ⟨j, by rw [hlen]; exact hj, by omega⟩, ?_⟩
        rw [← hc, elemAddr, hp] at hb
        simpa using hb)
    have := vecIn_of hag hR (o := 0) (elem' := LanesAt d) hcol hblk' fun k hk hmk _ hl ↦ by
      obtain ⟨h0, h8, h16⟩ := hl
      exact ⟨by have := field_of hag hmk (o := 0) (by omega) h0; rwa [add_zero'] at this,
        field_of hag hmk (o := 8) (by omega) h8, field_of hag hmk (o := 16) (by omega) h16⟩
    rwa [add_zero'] at this

/-! ## The laws -/

/-- **The pinned build's representation meets `execute_once`'s laws**: a `Program` it lays out is
`ProgramIn` on its 216 bytes and its blocks, a witness element `ElemIn` on its 48 bytes and its
blocks, none of them wrapping; its hint map's table is one of its blocks; its
instructions' `Vec` is well formed. -/
theorem shimRepr_laws : ProgramLaws shimRepr where
  program := fun ⟨⟨_, hlen, hbs, hp⟩, hok, _⟩ hnwa hnw hbm ↦ programIn_of hbs hlen hnwa hnw hbm hp hok.1
  elem := fun h hnwe hnw ↦ elemIn_of hnwe hnw h
  hints := fun ⟨⟨_, _, _, hp⟩, _, _⟩ hne ↦ hintsBlock_of hp hne
  progVec := fun ⟨⟨_, hlen, hbs, hp⟩, _, _⟩ ↦ progVec_of hbs hlen hp

end

#guard_axioms shimRepr_laws

end ProverAsm.Model.End.Repr
