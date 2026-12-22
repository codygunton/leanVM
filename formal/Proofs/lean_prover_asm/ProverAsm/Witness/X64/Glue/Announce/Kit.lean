module

public import ProverAsm.Witness.X64.Glue.Announce.Props
public import ProverAsm.Witness.X64.Glue.Announce.Relit
public import ProverAsm.Witness.X64.Lanes.Call
public import NativeRustcProverX64.Transcript.Proof.Common

/-!
# Small facts the announce chain's steps share

- `inLim_off`, `inLim_sub`: a range of a region's bytes as `InLim`, and in a larger list of ranges;
- `word_of_bytes`: a word's bytes as the frame's `word` reads them;
- `words_of_stBytes`: the words of a state's bytes, one by one;
- `At2.relitW`: a cut's words restated by ghosts with known values.
-/

namespace ProverAsm.Witness.X64.Glue.Announce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open LeanVM.Protocol.KeccakHash

@[expose] public section

/-- The `n` bytes `o` into region `r` as a range. -/
theorem inLim_off {env : Env} {r : Nat} {b : BitVec 64} {sz : Nat} (hb : env.regions[r]? = some (b, sz))
    (hnw : b.toNat + sz ≤ 2 ^ 64) {o n : Nat} (hle : o + n ≤ sz) {a : BitVec 64}
    (h : InRange (b + BitVec.ofNat 64 o) n a) : InLim env [(r, o, o + n)] a := by
  unfold InRange at h
  rw [BitVec.toNat_sub, toNat_add_ofNat b o (by omega)] at h
  refine ⟨_, List.mem_singleton_self _, b, sz, hb, ?_, ?_⟩ <;> simp only <;> omega

/-- A range in a larger one of a list. -/
theorem inLim_sub {env : Env} {r lo hi lo' hi' : Nat} {L : List (Nat × Nat × Nat)} (hL : (r, lo', hi') ∈ L)
    (h1 : lo' ≤ lo) (h2 : hi ≤ hi') {a : BitVec 64} (h : InLim env [(r, lo, hi)] a) : InLim env L a := by
  obtain ⟨q, hq, b, sz, hb, ha1, ha2⟩ := h
  rw [List.mem_singleton] at hq
  subst hq
  exact ⟨_, hL, b, sz, hb, by simp only at *; omega, by simp only at *; omega⟩

/-- The bytes of a prefix. -/
theorem BytesAt.left {d : DataMem} {a : BitVec 64} {xs ys : List UInt8} (h : BytesAt d a (xs ++ ys)) :
    BytesAt d a xs := fun i hi ↦ by
  have := h i (by simp; omega)
  rwa [List.getElem_append_left hi] at this

section
variable [Kraken.Labels]

/-- **A word in memory**, as the frame's `word` reads it. -/
theorem word_of_bytes {d : DataMem} {a : BitVec 64} {w : UInt64} (h : BytesAt d a (wordBytes w)) :
    word d a = w.toBitVec := by
  rw [NativeRustcProverX64.Transcript.wordBytes_toBitVec] at h
  have hb : ∀ i < 8, d.get? (a + BitVec.ofNat 64 i) = some (byteOf w.toBitVec i) := fun i hi ↦ by
    have := h i (by simpa using hi)
    simpa using this
  have hmap : Mapped d a 8 := fun i hi ↦ by rw [hb i hi]; rfl
  apply BitVec.eq_of_toNat_eq
  have hw := ProverAsm.Transcript.X64Tier.wordAt_of_bytes hb
  rw [ProverAsm.Witness.X64.Lanes.Call.word_eq hmap, hw.2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt w.toBitVec.isLt]

/-- **The words of bytes of words**: word `i` of the bytes is the `i`-th. -/
theorem word_of_wordsBytes : ∀ {ws : List UInt64} {d : DataMem} {a : BitVec 64}, BytesAt d a (wordsBytes ws) →
    ∀ {i : Nat}, i < ws.length → word d (a + BitVec.ofNat 64 (8 * i)) = (ws.getD i 0).toBitVec
  | [], _, _, _, _, hi => by simp at hi
  | w :: ws, d, a, h, i, hi => by
    simp only [wordsBytes, List.flatMap_cons] at h
    cases i with
    | zero => simpa using word_of_bytes (BytesAt.left h)
    | succ i =>
      have h' := ProverAsm.Transcript.X64Tier.BytesAt.drop h 8
      rw [List.drop_left' (by simp [wordBytes])] at h'
      have := word_of_wordsBytes (ws := ws) h' (i := i) (by simpa using hi)
      rw [addr_add] at this
      rw [show 8 * (i + 1) = 8 + 8 * i by omega]
      simpa using this

end

section
variable [Host] {k : Nat} {m0 : MachineData} {fsz : Nat} {Out : BitVec 64 → Prop}
  {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
  {g : Nat → BitVec 64} {st : MachineState}

/-- **A cut's words restated**: each word of `ws` is one of the cut's, or one with a ghost's value in place of the
ghost. -/
theorem At2.relitW (hA : At2 k m0 fsz Out H A P g st) {ws : List Write}
    (hw : ∀ w ∈ ws, ∃ w' ∈ A.words, w'.r = w.r ∧ w'.off = w.off ∧ w'.n = w.n ∧
      w'.v.eval (A.envAt k g st.data) = w.v.eval (A.envAt k g st.data)) :
    At2 k m0 fsz Out H { A with words := ws } P g st :=
  At2.relit hA fun w hw' i hi ↦ by
    obtain ⟨w', hm, hr, ho, hn, hv⟩ := hw w hw'
    have := At2.word hA hm i (by omega)
    rwa [hr, ho, hv] at this

end

end

end ProverAsm.Witness.X64.Glue.Announce
