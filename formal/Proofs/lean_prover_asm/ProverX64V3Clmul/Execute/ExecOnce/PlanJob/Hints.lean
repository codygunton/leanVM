module

public import ProverX64V3Clmul.Execute.ExecOnce.Glue2
public import ProverX64V3Clmul.Execute.ExecOnce.PartsStart
public import ProverX64V3Clmul.Execute.ExecOnce.PlanJob.State
import ProverAsm.Heavy

/-!
# `Plan::new`'s job (x86-64): the hints at the entry

`EoHints`: event `i`'s hints at `hp i`. `EoHints.of_map`: it holds with `hintPtr`, the word at `16` of the `i`-th full bucket, from the program's hint
map (`HintMapAt`) at the `ctrl` and `N` of `Entry2`, its reads off what `execute_once` writes (`ReadsOff`), fewer than `2 ^ 32` hints.
`hintNames_in`: the hints' names' bytes (`HintNames`) are among the program's reads.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce.PlanJob

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region)
open ProverAsm.Model.Execute (RHint)
open ProverAsm.Model.End (HintIn ReadsIn)
open ProverX64V3Clmul.Execute.WalkMem (hintTag)
open ProverX64V3Clmul.Execute.SegRun (inRange_addr)
open ProverX64V3Clmul.Execute.ExecOnce

@[expose] public section

/-- **The hints at the entry**: event `i`'s hints at `hp i`, the pointer of the `i`-th bucket's `Vec`,
not null; their 40 bytes each and their names' bytes areas of the entry; each hint's tag and stream
name, the name shorter than `2 ^ 63` bytes; fewer than `2 ^ 32` in all. `EoHints.of_map` gives it. -/
structure EoHints [Kraken.Labels] (c : Call) (nc : Nat) (hs : List (Nat × List RHint))
    (ctrl : BitVec 64) (N : Nat) (hp : Nat → BitVec 64) : Prop where
  ptr : ∀ i < hs.length, WordAt c.m0.dmem (bucketAt c ctrl N i + 16#64) 8 (hp i).toNat
  nz : ∀ i < hs.length, hp i ≠ 0#64
  noWrap : ∀ i (hi : i < (eoLists nc hs).length), NoWrap (hp i) (40 * (eoLists nc hs)[i].1.length)
  area : ∀ i (hi : i < (eoLists nc hs).length), 0 < (eoLists nc hs)[i].1.length →
    c.fr.Area (hp i) (40 * (eoLists nc hs)[i].1.length)
  hint : ∀ i (hi : i < (eoLists nc hs).length), ∀ j (hj : j < (eoLists nc hs)[i].1.length),
    WordAt c.m0.dmem (hp i + BitVec.ofNat 64 (40 * j)) 4 (hintTag (eoLists nc hs)[i].1[j]) ∧
      HintNameAt c.m0.dmem (hp i + BitVec.ofNat 64 (40 * j)) (eoLists nc hs)[i].1[j]
  names : ∀ i (hi : i < (eoLists nc hs).length), ∀ j (hj : j < (eoLists nc hs)[i].1.length), ∀ s,
    (eoLists nc hs)[i].1[j].streamName = some s → ∀ p : BitVec 64,
      WordAt c.m0.dmem (hp i + BitVec.ofNat 64 (40 * j) + 24#64) 8 p.toNat →
        0 < s.utf8ByteSize → c.fr.Area p s.utf8ByteSize
  nameLt : ∀ i (hi : i < (eoLists nc hs).length), ∀ j (hj : j < (eoLists nc hs)[i].1.length), ∀ s,
    (eoLists nc hs)[i].1[j].streamName = some s → s.utf8ByteSize < 2 ^ 63
  count : ((eoLists nc hs).flatMap (·.1)).length < 2 ^ 32

/-- **Event `i`'s hints' address**: the pointer of the `i`-th full bucket's `Vec`. -/
def hintPtr [Kraken.Labels] (c : Call) (ctrl : BitVec 64) (N i : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (wordOf c.m0.dmem (bucketAt c ctrl N i + 16#64) 8)

end

public section

/-! ## The lists -/

section
variable {nc : Nat} {hs : List (Nat × List RHint)}

/-- List `i`'s hints are entry `i`'s. -/
theorem eoLists_get {i : Nat} (hi : i < (eoLists nc hs).length) :
    ∃ hi' : i < hs.length, (eoLists nc hs)[i].1 = hs[i].2 := by
  have hlen : (eoLists nc hs).length = hs.length := hmFold_len (Nat.le_refl _)
  have hi' : i < hs.length := hlen ▸ hi
  obtain ⟨_, h⟩ := List.getElem?_eq_some_iff.mp (hmFold_get (nc := nc) (hs := hs) (Nat.le_refl _) hi')
  exact ⟨hi', congrArg Prod.fst h⟩

/-- What holds of each entry's hints holds of each list's. -/
theorem forall_lists {P : Nat → List RHint → Prop} (h : ∀ i (hi : i < hs.length), P i hs[i].2) :
    ∀ i (hi : i < (eoLists nc hs).length), P i (eoLists nc hs)[i].1 := fun i hi ↦ by
  obtain ⟨hi', e⟩ := eoLists_get hi
  rw [e]
  exact h i hi'

/-- The lists' hints are the entries'. -/
theorem eoLists_map : (eoLists nc hs).map (·.1) = hs.map (·.2) := by
  refine List.ext_getElem ?_ fun i h1 h2 ↦ ?_
  · rw [List.length_map, List.length_map]
    exact hmFold_len (Nat.le_refl _)
  · rw [List.getElem_map, List.getElem_map]
    exact (eoLists_get _).2

end

/-! ## One entry's hints -/

section
variable [Kraken.Labels] {c : Call} {R : BitVec 64 → Prop} {hs : List (Nat × List RHint)}
  {ctrl : BitVec 64} {N : Nat}

/-- The word at a bucket's `16` is `hintPtr`. -/
theorem hintPtr_word {i v : Nat} (h : WordAt c.m0.dmem (bucketAt c ctrl N i + 16#64) 8 v) :
    (hintPtr c ctrl N i).toNat = v := by
  have hlt := ProverAsm.Runtime.wordOf_lt_pow c.m0.dmem (bucketAt c ctrl N i + 16#64) 8
  rw [show 256 ^ 8 = 2 ^ 64 by decide] at hlt
  unfold hintPtr
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, h.2]

/-- **Entry `i`'s hints**: their address the bucket's word, not null; their `40` bytes each, not
wrapping, among the reads; each a hint as the walk reads it (`HintIn`). -/
theorem hint_vec (h : HintMapAt R c.m0.dmem c.prog hs ctrl N) {i : Nat} (hi : i < hs.length) :
    WordAt c.m0.dmem (bucketAt c ctrl N i + 16#64) 8 (hintPtr c ctrl N i).toNat ∧
      hintPtr c ctrl N i ≠ 0#64 ∧ NoWrap (hintPtr c ctrl N i) (40 * hs[i].2.length) ∧
      ReadsIn R (hintPtr c ctrl N i) (40 * hs[i].2.length) ∧
      ∀ j (hj : j < hs[i].2.length),
        HintIn R c.m0.dmem (hintPtr c ctrl N i + BitVec.ofNat 64 (40 * j)) hs[i].2[j] := by
  obtain ⟨-, -, -, -, ⟨v, hv, -, hnw, hr, hel⟩, w, hw, hw0⟩ := h.bkt i hi
  have hw' : WordAt c.m0.dmem (bucketAt c ctrl N i + 16#64) 8 w := hw
  have hp := hintPtr_word hw'
  have hvw : w = v.ptr.toNat := by
    have hvp := hv.2.1
    rw [BitVec.add_assoc, show 8#64 + 8#64 = 16#64 by decide] at hvp
    exact hw.2.symm.trans hvp.2
  have e : hintPtr c ctrl N i = v.ptr := BitVec.eq_of_toNat_eq (hp.trans hvw)
  refine ⟨by rw [hp]; exact hw', fun h0 ↦ hw0 ?_, ?_⟩
  · rw [h0] at hp
    exact hp.symm
  · rw [e]
    exact ⟨hnw, hr, hel⟩

omit [Kraken.Labels] in
/-- Hints of `40` bytes each, one after the other, are data memory together. -/
theorem mapped_of_hints {d : DataMem} {p : BitVec 64} {l : List RHint}
    (h : ∀ j (hj : j < l.length), HintIn R d (p + BitVec.ofNat 64 (40 * j)) l[j]) :
    Mapped d p (40 * l.length) := fun k hk ↦ by
  have hm := (h (k / 40) (by omega)).2.2.1 (k % 40) (Nat.mod_lt _ (by decide))
  rwa [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.div_add_mod] at hm

omit [Kraken.Labels] in
/-- **A witness hint's name**: its `&str`'s pointer and length at `24` and `32`, its bytes among the
reads. -/
theorem hint_name {d : DataMem} {a : BitVec 64} {x : RHint} (h : HintIn R d a x) {s : String}
    (hs' : x.streamName = some s) : ∃ p : BitVec 64, WordAt d (a + 24#64) 8 p.toNat ∧
      WordAt d (a + 32#64) 8 s.utf8ByteSize ∧ BytesAt d p s.toUTF8.toList ∧ NoWrap p s.utf8ByteSize ∧
      ReadsIn R p s.utf8ByteSize := by
  obtain ⟨⟨⟨p, hp0, hp8, hb, hnw⟩, -, hrd⟩, -⟩ := h.2.2.2.2.2.2 s hs'
  rw [BitVec.add_assoc, show 24#64 + 8#64 = 32#64 by decide] at hp8
  exact ⟨p, hp0, hp8, hb, hnw, hrd p hp0⟩

/-! ## The hints at the entry -/

/-- **The hints at the entry** (`EoHints`), from the program's map, its reads off what `execute_once`
writes, fewer than `2^32` hints. -/
theorem EoHints.of_map {nc : Nat} (hR : ReadsOff c R) (h : HintMapAt R c.m0.dmem c.prog hs ctrl N)
    (hcnt : (hs.flatMap (·.2)).length < 2 ^ 32) :
    EoHints c nc hs ctrl N (hintPtr c ctrl N) where
  ptr := fun _ hi ↦ (hint_vec h hi).1
  nz := fun _ hi ↦ (hint_vec h hi).2.1
  noWrap := forall_lists (P := fun i l ↦ NoWrap (hintPtr c ctrl N i) (40 * l.length))
    fun _ hi ↦ (hint_vec h hi).2.2.1
  area := forall_lists
    (P := fun i l ↦ 0 < l.length → c.fr.Area (hintPtr c ctrl N i) (40 * l.length))
    fun i hi h0 ↦ by
      obtain ⟨-, -, hnw, hr, hel⟩ := hint_vec h hi
      exact hR.area (mapped_of_hints hel) hnw (by omega) hr
  hint := forall_lists
    (P := fun i l ↦ ∀ j (hj : j < l.length),
      WordAt c.m0.dmem (hintPtr c ctrl N i + BitVec.ofNat 64 (40 * j)) 4 (hintTag l[j]) ∧
        HintNameAt c.m0.dmem (hintPtr c ctrl N i + BitVec.ofNat 64 (40 * j)) l[j])
    fun i hi j hj ↦ by
      have hh := (hint_vec h hi).2.2.2.2 j hj
      exact ⟨hh.1, fun s hs' ↦ (hh.2.2.2.2.2.2 s hs').1.1⟩
  names := forall_lists
    (P := fun i l ↦ ∀ j (hj : j < l.length), ∀ s, l[j].streamName = some s → ∀ p : BitVec 64,
      WordAt c.m0.dmem (hintPtr c ctrl N i + BitVec.ofNat 64 (40 * j) + 24#64) 8 p.toNat →
        0 < s.utf8ByteSize → c.fr.Area p s.utf8ByteSize)
    fun i hi j hj s hs' p hp h0 ↦ by
      obtain ⟨p', hp', -, hb, hnw, hr⟩ := hint_name ((hint_vec h hi).2.2.2.2 j hj) hs'
      have e : p' = p := BitVec.eq_of_toNat_eq (hp'.2.symm.trans hp.2)
      rw [e] at hb hnw hr
      refine hR.area (fun k hk ↦ ?_) hnw h0 hr
      rw [hb k (by rw [ProverAsm.Model.Shim.length_toUTF8_toList]; exact hk)]
      rfl
  nameLt := forall_lists
    (P := fun _ l ↦ ∀ j (hj : j < l.length), ∀ s, l[j].streamName = some s →
      s.utf8ByteSize < 2 ^ 63)
    fun i hi j hj s hs' ↦ (((hint_vec h hi).2.2.2.2 j hj).2.2.2.2.2.2 s hs').2
  count := by
    rw [List.flatMap_def, eoLists_map, ← List.flatMap_def]
    exact hcnt

/-- **The hints' names' bytes are among the program's reads.** -/
theorem hintNames_in {nc : Nat} (h : HintMapAt R c.m0.dmem c.prog hs ctrl N) {q : BitVec 64}
    (hq : HintNames c.m0.dmem (eoLists nc hs) (hintPtr c ctrl N) q) : R q := by
  obtain ⟨i, hi, j, hj, a, len, h1, h2, h3, h4⟩ := hq
  refine forall_lists (nc := nc)
    (P := fun i l ↦ ∀ j (hj : j < l.length), ∀ a len : Nat,
      WordAt c.m0.dmem (hintPtr c ctrl N i + BitVec.ofNat 64 (40 * j) + 24#64) 8 a →
      WordAt c.m0.dmem (hintPtr c ctrl N i + BitVec.ofNat 64 (40 * j) + 32#64) 8 len →
      l[j].streamName.isSome → InRange (BitVec.ofNat 64 a) len q → R q)
    (fun i hi j hj a len h1 h2 h3 h4 ↦ ?_) i hi j hj a len h1 h2 h3 h4
  obtain ⟨s, hs'⟩ := Option.isSome_iff_exists.mp h3
  obtain ⟨p, hp0, hp8, -, -, hr⟩ := hint_name ((hint_vec h hi).2.2.2.2 j hj) hs'
  have ha : a = p.toNat := h1.2.symm.trans hp0.2
  have hl : len = s.utf8ByteSize := h2.2.symm.trans hp8.2
  rw [ha, hl, BitVec.ofNat_toNat, BitVec.setWidth_eq] at h4
  obtain ⟨k, hk, e⟩ := inRange_addr h4
  rw [e]
  exact hr k hk

#guard_axioms EoHints.of_map

end

end

end ProverX64V3Clmul.Execute.ExecOnce.PlanJob
