module

public import ProverAsm.Transcript.X64Tier.Common
public import Elf.X64.Sym.Slots

/-!
# A `FiatShamirState` as 30 words

The announce chain's cuts carry a `FiatShamirState` as its 30 words (`Cuts.stW`, `stRaw`): the tag, the three
spare words, the 25 lanes and the count. Here a state's bytes as those words (`stWords`), so that `FsAt` and
`RawFsAt` follow from the words a cut or a walk's leaf holds (`fsAt_of_words`, `rawFsAt_of_words`), and the
words of a state follow from `FsAt` (`words_of_fsAt`).

- `Match.byte`: a byte of a leaf's region is that of the newest write over it, of the walk or of the cut;
- `Match.wordsAt`: words `findWrite` places over a range are its bytes (`wordsBytes`).
-/

namespace ProverAsm.Witness.X64.Glue.Announce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Hasher
open ProverAsm.Statement.Transcript ProverAsm.Statement.TranscriptTier
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash

@[expose] public section

/-- The bytes of words, each little-endian. -/
def wordsBytes (ws : List UInt64) : List UInt8 := ws.flatMap wordBytes

/-- The 30 words of a `FiatShamirState` with no grind's challenge: the tag `0`, the spare words `sp`, the lanes,
the count. -/
def stWords (sp : List UInt64) (lanes : KeccakState) (n : Nat) : List UInt64 :=
  0 :: sp ++ lanes.toList ++ [n.toUInt64]

theorem length_stWords {sp : List UInt64} (hsp : sp.length = 3) (lanes : KeccakState) (n : Nat) :
    (stWords sp lanes n).length = 30 := by
  simp [stWords, hsp]

/-- The bytes of a state's words are its tag, spare, lanes' and count's. -/
theorem wordsBytes_stWords (sp : List UInt64) (lanes : KeccakState) (n : Nat) :
    wordsBytes (stWords sp lanes n) = groundBytes none (wordsBytes sp) ++ lanesBytes lanes ++
      wordBytes n.toUInt64 := by
  simp [wordsBytes, stWords, groundBytes, lanesBytes, List.flatMap_append]

theorem length_wordsBytes (ws : List UInt64) : (wordsBytes ws).length = 8 * ws.length := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [wordsBytes, List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
    rw [ih, show (wordBytes w).length = 8 by simp [wordBytes]]
    omega

/-- **A state from its words**: the bytes of the words of `s`'s state (no challenge waiting) are a state of
`s`. -/
theorem fsAt_of_words {d : DataMem} {a : BitVec 64} {s : Sponge} {sp : List UInt64} (hsp : sp.length = 3)
    (hg : s.ground = none) (hn : s.pending.length ≤ rateScalars)
    (h : BytesAt d a (wordsBytes (stWords sp (duplexInput s) s.pending.length))) : FsAt d a s := by
  refine ⟨_, ⟨hn, wordsBytes sp, by rw [length_wordsBytes, hsp], ?_⟩, h⟩
  rw [wordsBytes_stWords, hg]

/-- **A raw state from its words.** -/
theorem rawFsAt_of_words {d : DataMem} {a : BitVec 64} {lanes : KeccakState} {n : Nat} {sp : List UInt64}
    (hsp : sp.length = 3) (h : BytesAt d a (wordsBytes (stWords sp lanes n))) : RawFsAt d a none lanes n := by
  refine ⟨wordsBytes sp, by rw [length_wordsBytes, hsp], ?_⟩
  rw [← wordsBytes_stWords]
  exact h

/-- Eight bytes are a word's. -/
theorem exists_wordBytes {bs : List UInt8} (h : bs.length = 8) : ∃ w, wordBytes w = bs := by
  match bs, h with
  | [b0, b1, b2, b3, b4, b5, b6, b7], _ =>
    refine ⟨UInt64.ofNat (b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * (b3.toNat + 256 * (b4.toNat +
      256 * (b5.toNat + 256 * (b6.toNat + 256 * b7.toNat))))))), ?_⟩
    have := b0.toNat_lt; have := b1.toNat_lt; have := b2.toNat_lt; have := b3.toNat_lt
    have := b4.toNat_lt; have := b5.toNat_lt; have := b6.toNat_lt; have := b7.toNat_lt
    simp only [wordBytes, List.range, List.range.loop, List.map_cons, List.map_nil, List.cons.injEq,
      and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply UInt8.toNat_inj.mp <;>
      simp only [UInt64.toUInt8, UInt64.toNat_shiftRight] <;>
      norm_num <;> omega

/-- Twenty-four bytes are three words'. -/
theorem exists_words3 {bs : List UInt8} (h : bs.length = 24) : ∃ sp : List UInt64, sp.length = 3 ∧
    wordsBytes sp = bs := by
  obtain ⟨w0, h0⟩ := exists_wordBytes (bs := bs.take 8) (by simp [h])
  obtain ⟨w1, h1⟩ := exists_wordBytes (bs := (bs.drop 8).take 8) (by simp [h])
  obtain ⟨w2, h2⟩ := exists_wordBytes (bs := bs.drop 16) (by simp [h])
  refine ⟨[w0, w1, w2], rfl, ?_⟩
  simp only [wordsBytes, List.flatMap_cons, List.flatMap_nil, List.append_nil, h0, h1, h2]
  conv_rhs => rw [← List.take_append_drop 8 bs, ← List.take_append_drop 8 (bs.drop 8), List.drop_drop]

/-- **The words of a state**: a state of `s` (no challenge waiting) is the bytes of its words. -/
theorem words_of_fsAt {d : DataMem} {a : BitVec 64} {s : Sponge} (h : FsAt d a s) (hg : s.ground = none) :
    ∃ sp : List UInt64, sp.length = 3 ∧
      BytesAt d a (wordsBytes (stWords sp (duplexInput s) s.pending.length)) := by
  obtain ⟨bytes, ⟨-, spare, hsl, hb⟩, hat⟩ := h
  obtain ⟨sp, hsp, he⟩ := exists_words3 hsl
  refine ⟨sp, hsp, ?_⟩
  rw [wordsBytes_stWords, he, ← hg, ← hb]
  exact hat

/-! ## The bytes of a leaf -/

section
variable [Kraken.Labels] {env : Env} {S : SState} {m : MachineData}

/-- **A byte of a leaf's region** is that of the newest write over it: the walk's, or the cut's (its known
words, which hold in the cut's memory). -/
theorem byte_of_find (hm : Match env S m) {r : Nat} {b : BitVec 64} {sz : Nat}
    (hb : env.regions[r]? = some (b, sz)) {i : Nat} (hi : i < sz) {v : Sym} {t : Nat}
    (hw : findWrite r i (S.mem ++ S.known) = some (v, t)) :
    m.dmem.get? (b + BitVec.ofNat 64 i) = some (byteOf (v.eval env) t) := by
  rw [hm.mem r b sz hb i hi]
  unfold memByte
  rw [findWrite_append] at hw
  cases h1 : findWrite r i S.mem with
  | some q =>
    rw [h1] at hw
    cases hw
    rfl
  | none =>
    rw [h1, Option.none_or] at hw
    have hbk := memByte_known (env := env) hm.known hb i
    unfold memByte at hbk
    rw [hw] at hbk
    exact hbk.symm

/-- **Words of a leaf's region**: values `vs` whose bytes the newest writes over `8 · vs.length` bytes from
offset `o` give, word by word. -/
theorem words_of_find (hm : Match env S m) {r : Nat} {b : BitVec 64} {sz : Nat}
    (hb : env.regions[r]? = some (b, sz)) : ∀ {o : Nat} {vs : List Sym}, o + 8 * vs.length ≤ sz →
    (∀ i < vs.length, ∀ t < 8, findWrite r (o + 8 * i + t) (S.mem ++ S.known) = some (vs.getD i (.lit 0), t)) →
    BytesAt m.dmem (b + BitVec.ofNat 64 o) (wordsBytes (vs.map fun v ↦ UInt64.ofBitVec (v.eval env)))
  | _, [], _, _ => fun i hi => by simp [wordsBytes] at hi
  | o, v :: vs, hle, hw => by
    simp only [List.length_cons] at hle
    simp only [List.map_cons, wordsBytes, List.flatMap_cons]
    refine ProverAsm.Transcript.X64Tier.BytesAt.append (fun t ht => ?_) ?_
    · have ht8 : t < 8 := by simpa [wordBytes] using ht
      rw [addr_add, byte_of_find hm hb (by omega) (by simpa using hw 0 (by simp) t ht8)]
      simp [wordBytes_ofBitVec]
    · rw [show (wordBytes (UInt64.ofBitVec (v.eval env))).length = 8 by simp [wordBytes], addr_add]
      exact words_of_find hm hb (by omega) fun i hi t ht => by
        have := hw (i + 1) (by simp; omega) t ht
        rw [show o + 8 * (i + 1) + t = o + 8 + 8 * i + t by omega] at this
        simpa using this
end

end

end ProverAsm.Witness.X64.Glue.Announce
