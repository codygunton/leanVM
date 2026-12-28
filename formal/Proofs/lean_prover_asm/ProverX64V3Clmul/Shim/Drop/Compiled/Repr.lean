module

public import ProverX64V3Clmul.Shim.Drop.Compiled.Layout
public import ProverAsm.Model.End.Repr

/-!
# The `CompiledProgram` drop: the program its contract states

`CompiledDropPre` states the program by `Repr.lean`'s layout, read through memory restricted to its
blocks (`Repr.CompiledAt`, `Repr.compiledBlocks`); the drop's proof reads the hint map by
`Layout.lean`'s (`hintsBlocks`), as the hint map's drop does. `compiled_layout` goes
from the first to the second: the same blocks, `fn_ranges` and `src_lines`
without a block.
-/

namespace ProverX64V3Clmul.Shim.Drop.Compiled

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Model.End
open ProverAsm.Model.Execute (Op RHint)
open ProverX64V3Clmul.Shim.DecodeOp (u32At u64At)
open ProverX64V3Clmul.Shim.Drop.Hints (rhintBlocks_eq)

public section

/-! ## Memory that agrees where it holds a byte -/

/-- `r` agrees with `d` wherever it holds a byte. -/
@[expose] def Agrees (r d : DataMem) : Prop := ∀ q, (r.get? q).isSome → r.get? q = d.get? q

theorem agrees_restrict (d : DataMem) (bl : List HeapBlock) : Agrees (Repr.restrict d bl) d :=
  fun _ h ↦ Repr.restrict_eq h

theorem wordOf_of {r d : DataMem} (hag : Agrees r d) {a : BitVec 64} {n : Nat} (h : Mapped r a n) :
    wordOf r a n = wordOf d a n :=
  wordOf_eq_of fun i hi ↦ hag _ (h i hi)

theorem mapped_sub {r : DataMem} {a : BitVec 64} {n o k : Nat} (h : Mapped r a n) (hk : o + k ≤ n) :
    Mapped r (a + BitVec.ofNat 64 o) k := fun i hi ↦ by
  rw [Repr.addr_add]; exact h _ (by omega)

/-- The word of `n` bytes at offset `o` of the bytes `bs` at `a`. -/
theorem slot_word {d : DataMem} {a : BitVec 64} {bs : List UInt8} (hbs : BytesAt d a bs) {o n : Nat}
    (h : o + n ≤ bs.length) : wordOf d (a + BitVec.ofNat 64 o) n = Repr.bsWord bs o n := by
  unfold wordOf Repr.bsWord
  congr 1
  refine List.map_congr_left fun i hi ↦ ?_
  have hi' := List.mem_range.mp hi
  rw [Repr.addr_add, hbs (o + i) (by omega), Option.getD_some, List.getD_eq_getElem _ _ (by omega)]

/-- An `RHint`'s tag is below `16`. -/
theorem tag_lt {r : DataMem} {e : BitVec 64} {x : RHint} (h : Repr.RHintAt r e x) : u32At r e 0 < 16 := by
  cases x <;> exact Nat.lt_of_le_of_lt (Nat.le_of_eq h.1) (by decide)

/-- An `RHint`'s blocks in `Repr.lean`'s layout, by its tag, in the shape of `rhintBlocks_eq`. -/
theorem repr_rhintBlocks_eq (d : DataMem) (e : BitVec 64) :
    Repr.rhintBlocks d e =
      if u32At d e 0 = 15 then vecBlock 1 (u64At d e 8) (u64At d e 16)
      else if u32At d e 0 = 4 then vecBlock 4 (u64At d e 16) (u64At d e 24)
      else if u32At d e 0 = 6 ∨ u32At d e 0 = 7 then vecBlock 1 (u64At d e 16) (u64At d e 24)
      else [] := by
  unfold Repr.rhintBlocks
  split <;> simp_all

section
variable {r d : DataMem} (hag : Agrees r d)
include hag

/-- A word of a mapped value, in both memories. -/
theorem u64_field {b : BitVec 64} {n k o : Nat} (hm : Mapped r b n) (ho : o = 8 * k) (hk : o + 8 ≤ n) :
    u64At r b o = fieldOf d b k := by
  subst ho
  exact wordOf_of hag (mapped_sub hm hk)

/-- An `RHint`'s tag, in both memories. -/
theorem tag_eq {e : BitVec 64} (hm : Mapped r e 40) : u32At r e 0 = wordOf d e 4 := by
  have h := wordOf_of hag (mapped_sub hm (o := 0) (k := 4) (by decide))
  rw [BitVec.add_zero] at h
  show wordOf r (e + BitVec.ofNat 64 0) 4 = _
  rw [BitVec.add_zero]
  exact h

/-- An `RHint`'s blocks, in both layouts. -/
theorem rhintBlocks_of {e : BitVec 64} (hm : Mapped r e 40) : Repr.rhintBlocks r e = rhintBlocks d e := by
  rw [repr_rhintBlocks_eq, rhintBlocks_eq, tag_eq hag hm, u64_field hag hm (o := 8) (k := 1) rfl (by decide),
    u64_field hag hm (o := 16) (k := 2) rfl (by decide), u64_field hag hm (o := 24) (k := 3) rfl (by decide)]

/-- **A bucket** of `Repr.lean`'s layout: its blocks in both layouts, its `Vec<RHint>` no longer than
its capacity, each `RHint`'s tag below `16`. -/
theorem bucket_of {b : BitVec 64} {xs : List RHint} (hm : Mapped r b 32)
    (hv : Repr.VecIn r b 8 40 8 (Repr.RHintAt r) xs) :
    Repr.bucketBlocks r b = bucketBlocks d b ∧ fieldOf d b 3 ≤ fieldOf d b 1 ∧
      ∀ j < fieldOf d b 3, wordOf d (BitVec.ofNat 64 (fieldOf d b 2) + BitVec.ofNat 64 (40 * j)) 4 < 16 := by
  have h1 : u64At r b 8 = fieldOf d b 1 := u64_field hag hm rfl (by decide)
  have h2 : u64At r b 16 = fieldOf d b 2 := u64_field hag hm rfl (by decide)
  have h3 : u64At r b 24 = fieldOf d b 3 := u64_field hag hm rfl (by decide)
  obtain ⟨-, hl, hle, -, -, -, hel⟩ := hv
  have hl' : fieldOf d b 3 = xs.length := h3.symm.trans hl
  have hel' : ∀ j (h : j < xs.length),
      Mapped r (BitVec.ofNat 64 (fieldOf d b 2) + BitVec.ofNat 64 (40 * j)) 40 ∧
        Repr.RHintAt r (BitVec.ofNat 64 (fieldOf d b 2) + BitVec.ofNat 64 (40 * j)) xs[j] := fun j h ↦ by
    rw [← h2]
    exact hel j h
  refine ⟨?_, by rw [hl', ← h1]; exact hle, fun j hj ↦ ?_⟩
  · have hr : Repr.arrayBlocks 40 (fieldOf d b 2) (fieldOf d b 3) (Repr.rhintBlocks r) =
        arrayBlocks 40 (fieldOf d b 2) (fieldOf d b 3) (rhintBlocks d) :=
      flatMap_congr' fun j hj ↦
        rhintBlocks_of hag (hel' j (by rw [← hl']; exact List.mem_range.mp hj)).1
    unfold Repr.bucketBlocks bucketBlocks
    rw [h1, h2, h3, hr]
  · obtain ⟨hmj, hx⟩ := hel' j (by rw [← hl']; exact hj)
    rw [← tag_eq hag hmj]
    exact tag_lt hx

/-- **The hint map** of `Repr.lean`'s layout, its words at `h`: its blocks in both layouts. -/
theorem hints_of {h : BitVec 64} {ctrl mask items : Nat} (h0 : fieldOf d h 0 = ctrl)
    (h1 : fieldOf d h 1 = mask) (h3 : fieldOf d h 3 = items) {hs : List (Nat × List RHint)}
    (hh : Repr.HintsAt r ctrl mask items hs) : Repr.hintsBlocks r ctrl mask items = hintsBlocks d h := by
  unfold Repr.hintsBlocks hintsBlocks
  rw [h0, h1, h3]
  by_cases hm : mask = 0
  · simp only [hm, ↓reduceIte]
  obtain ⟨hmap, hfl, hhl, hb⟩ := hh.2 hm
  -- The full buckets, the control bytes read in either memory.
  have hfi : (List.range (mask + 1)).filter (bucketFull d (BitVec.ofNat 64 ctrl)) = Repr.fullIdx r ctrl mask := by
    unfold Repr.fullIdx
    exact List.filter_congr fun i hi ↦ by
      have hi := List.mem_range.mp hi
      show decide (((d.get? (BitVec.ofNat 64 ctrl + BitVec.ofNat 64 i)).getD 0).toNat < 0x80) =
        decide (((r.get? (BitVec.ofNat 64 ctrl + BitVec.ofNat 64 i)).getD 0).toNat < 0x80)
      rw [hag _ (hmap i (by omega))]
  have hbk : ∀ i ∈ Repr.fullIdx r ctrl mask, ∃ xs, Mapped r (Repr.bucketAt ctrl i) 32 ∧
      Repr.VecIn r (Repr.bucketAt ctrl i) 8 40 8 (Repr.RHintAt r) xs := fun i hi ↦ by
    obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hi
    obtain ⟨hmb, -, hv⟩ := hb t (by omega)
    rw [List.getD_eq_getElem _ _ ht] at hmb hv
    exact ⟨_, hmb, hv⟩
  have hbb : ((Repr.fullIdx r ctrl mask).flatMap fun i ↦ Repr.bucketBlocks r (Repr.bucketAt ctrl i)) =
      (Repr.fullIdx r ctrl mask).flatMap fun i ↦
        bucketBlocks d (BitVec.ofNat 64 ctrl - BitVec.ofNat 64 (32 * (i + 1))) :=
    flatMap_congr' fun i hi ↦ by
      obtain ⟨_, hmb, hv⟩ := hbk i hi
      exact (bucket_of hag hmb hv).1
  simp only [hm, ↓reduceIte]
  rw [fullBuckets, hfi, List.take_of_length_le (by omega), hbb]

end

/-- **The program `CompiledDropPre` states, as the drop reads it**: its blocks `cb`, the capacity and length of `fn_ranges` and the capacity of `src_lines` zero. -/
theorem compiled_layout {m : MachineData} {a : BitVec 64} {cbs : List UInt8} {prog : List Op}
    {hints : List (Nat × List RHint)} {cbl : List HeapBlock} (hlen : cbs.length = 128)
    (hb : BytesAt m.dmem a cbs) (hcb : cbl = Repr.compiledBlocks cbs (Repr.restrict m.dmem cbl))
    (hca : Repr.CompiledAt (Repr.restrict m.dmem cbl) cbs prog hints) :
    cbl = cb m a ∧ fieldOf m.dmem a 3 = 0 ∧ fieldOf m.dmem a 5 = 0 ∧
      fieldOf m.dmem a 6 = 0 := by
  have hf : ∀ {o j}, o = 8 * j → j < 16 → fieldOf m.dmem a j = Repr.bsWord cbs o 8 := fun ho hj ↦ by
    subst ho
    exact slot_word hb (by omega)
  have hh : ∀ {o j}, o = 72 + 8 * j → j < 4 → fieldOf m.dmem (hA a) j = Repr.bsWord cbs o 8 := fun ho hj ↦ by
    subst ho
    unfold fieldOf hA
    rw [addr3]
    exact slot_word hb (by omega)
  obtain ⟨-, -, h24, h40, h48, -, hhs⟩ := hca
  have hhb := hints_of (agrees_restrict m.dmem cbl) (hh (o := 72) (j := 0) rfl (by decide))
    (hh (o := 80) (j := 1) rfl (by decide)) (hh (o := 96) (j := 3) rfl (by decide)) hhs
  refine ⟨?_, (hf (o := 24) (j := 3) rfl (by decide)).trans h24,
    (hf (o := 40) (j := 5) rfl (by decide)).trans h40, (hf (o := 48) (j := 6) rfl (by decide)).trans h48⟩
  refine hcb.trans ?_
  unfold Repr.compiledBlocks cb b0s
  rw [hf (o := 0) (j := 0) rfl (by decide), hf (o := 8) (j := 1) rfl (by decide), ← hhb]

end

end ProverX64V3Clmul.Shim.Drop.Compiled
