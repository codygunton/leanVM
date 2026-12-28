module

public import ProverX64V3Clmul.Execute.ExecOnce.PartsLoop
public import ProverX64V3Clmul.Execute.SegRun.Repr
import ProverAsm.Heavy

/-!
# `execute_once` (x86-64): the streams before the walk are the model's

- `modelAt_streams`: the model's streams are its names' entries, each at position 0;
- `WitOf`: the entry's witness array is the model's witness: the names, the entries' pointers not null, their counts;
- `streamsAt`: the buffer that the parts' loop leaves (`StrsAt`) holds the model's streams (`SegRun.StreamAt`).
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Model.Execute (Stream RenState entriesOf renameStep renumberStep)
open ProverX64V3Clmul.Execute.SegRun (StreamAt)
open LeanVM.Parameters (E)

@[expose] public section

/-- **The witness array of the entry is `wit`**: its names, and each entry's pointer (not null) and count at `we`. -/
structure WitOf (c : Call) (wit : List (String × List (List E))) (we : Nat → BitVec 64 × Nat) : Prop where
  names : c.names = wit.map (·.1)
  ptr : ∀ i < wit.length, (we i).1 ≠ 0
  len : ∀ i (hi : i < wit.length), (we i).2 = wit[i].2.length

/-- Stream `i`'s entries as `d` has them: the pointer and the count's word (any word for a null pointer). -/
def entAt (d : DataMem) (p : BitVec 64) (i : Nat) : BitVec 64 × Nat :=
  (BitVec.ofNat 64 (wordOf d (p + BitVec.ofNat 64 (40 * i + 16)) 8), wordOf d (p + BitVec.ofNat 64 (40 * i + 24)) 8)

end

public section

/-! ## The model -/

/-- One name keeps the streams the names' entries. -/
private theorem rename_streams (wit : List (String × List (List E)))
    (st : List String × List Stream × List Nat × List Nat)
    (h : st.2.1 = st.1.map fun s ↦ ⟨entriesOf wit s, 0⟩) (p : String × Nat) :
    (renameStep wit st p).2.1 = (renameStep wit st p).1.map fun s ↦ ⟨entriesOf wit s, 0⟩ := by
  obtain ⟨a, b, c, d⟩ := st
  obtain ⟨n, m⟩ := p
  have h : b = a.map fun s ↦ ⟨entriesOf wit s, 0⟩ := h
  unfold renameStep
  dsimp only
  by_cases hc : a.findIdx (· == n) < a.length
  · simp only [hc, ↓reduceIte]
    exact h
  · simp only [hc, ↓reduceIte, List.map_append, List.map_cons, List.map_nil]
    rw [h]

private theorem fold_streams (wit : List (String × List (List E))) : ∀ (ns : List (String × Nat))
    (st : List String × List Stream × List Nat × List Nat),
    st.2.1 = st.1.map (fun s ↦ ⟨entriesOf wit s, 0⟩) →
    (ns.foldl (renameStep wit) st).2.1 = (ns.foldl (renameStep wit) st).1.map fun s ↦ ⟨entriesOf wit s, 0⟩
  | [], _, h => h
  | p :: ns, st, h => fold_streams wit ns _ (rename_streams wit st h p)

/-- **The model's streams**: each name's entries, at position 0. -/
theorem modelAt_streams (x : PCx) (t : Nat) :
    (modelAt x t).2.1 = (modelAt x t).1.map fun s ↦ ⟨entriesOf x.wit s, 0⟩ := by
  unfold modelAt
  suffices ∀ (l : List Nat) (st : RenState), st.2.1 = st.1.map (fun s ↦ ⟨entriesOf x.wit s, 0⟩) →
      (l.foldl (fun st q ↦ renumberStep x.wit st (x.part q)) st).2.1 =
        (l.foldl (fun st q ↦ renumberStep x.wit st (x.part q)) st).1.map fun s ↦ ⟨entriesOf x.wit s, 0⟩ from
    this _ _ rfl
  intro l
  induction l with
  | nil => exact fun _ h ↦ h
  | cons q l ih =>
    intro st h
    refine ih _ ?_
    obtain ⟨a, b, c, d, e⟩ := st
    exact fold_streams x.wit (x.part q).1 (a, b, c, []) h

/-! ## The entries of a name -/

section
variable {c : Call} {wit : List (String × List (List E))} {we : Nat → BitVec 64 × Nat} {s : String} {a : BitVec 64}
  {b : Nat}

/-- **A name's entries**: present iff the pointer is not null, as many as the count. -/
theorem entriesOf_ent (hw : WitOf c wit we) (h : EntOk c we s a b) :
    (entriesOf wit s).isSome = (a != 0) ∧ ∀ es, entriesOf wit s = some es → es.size = b := by
  unfold entriesOf
  rcases h with ⟨h1, rfl⟩ | ⟨i, h1, h2, rfl, rfl⟩
  · have hn : wit.find? (·.1 == s) = none := List.find?_eq_none.mpr fun p hp ↦ by
      intro he
      exact h1 (hw.names ▸ List.mem_map.mpr ⟨p, hp, eq_of_beq he⟩)
    rw [hn]
    exact ⟨rfl, fun _ h ↦ by cases h⟩
  · rw [hw.names, List.getElem?_map, Option.map_eq_some_iff] at h1
    obtain ⟨q, hq, rfl⟩ := h1
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hq
    have hf : wit.find? (·.1 == wit[i].1) = some wit[i] := by
      refine List.find?_eq_some_iff_getElem.mpr ⟨beq_self_eq_true _, i, hi, rfl, fun j hj ↦ ?_⟩
      have h3 := h2 j hj
      rw [hw.names, List.getElem?_map, List.getElem?_eq_getElem (by omega)] at h3
      rw [Bool.not_eq_true', beq_eq_false_iff_ne]
      exact fun he ↦ h3 (congrArg some he)
    rw [hf]
    refine ⟨?_, fun es h ↦ ?_⟩
    · show true = _
      exact (bne_iff_ne.mpr (hw.ptr i hi)).symm
    · obtain rfl : wit[i].2.toArray = es := Option.some.inj h
      exact (hw.len i hi).symm

end

/-- **The streams' buffer holds the model's streams.** `hm`: the buffer is data memory. -/
theorem streamsAt {c : Call} {x : PCx} {H : StrHdr} {ss : List StrE} {ps hsv : List Nat} {d : DataMem}
    (hw : WitOf c x.wit x.we) (hP : PSt c x x.T H ss ps hsv) (hS : StrsAt c d H.s.ptr ss)
    (hm : ∀ i < ss.length, Mapped d (H.s.ptr + BitVec.ofNat 64 (40 * i + 24)) 8) :
    (modelAt x x.T).2.1.length = ss.length ∧ ∀ i (hi : i < (modelAt x x.T).2.1.length),
      StreamAt d (H.s.ptr + BitVec.ofNat 64 (40 * i)) (entAt d H.s.ptr i) (modelAt x x.T).2.1[i] := by
  obtain ⟨strs, pr, hmod⟩ := hP.mod
  have hst := modelAt_streams x x.T
  rw [← hmod] at hst ⊢
  have hst : strs = (ss.map (·.1)).map fun s ↦ ⟨entriesOf x.wit s, 0⟩ := hst
  subst hst
  dsimp only
  refine ⟨by rw [List.length_map, List.length_map], fun i hi ↦ ?_⟩
  have hi' : i < ss.length := by rwa [List.length_map, List.length_map] at hi
  rw [List.getElem_map, List.getElem_map]
  obtain ⟨-, h2, h3, h4⟩ := hS i hi'
  obtain ⟨e1, e2⟩ := entriesOf_ent hw (hP.ent _ (List.getElem_mem hi'))
  have e : ∀ o, H.s.ptr + BitVec.ofNat 64 (40 * i) + BitVec.ofNat 64 o = H.s.ptr + BitVec.ofNat 64 (40 * i + o) :=
    fun o ↦ by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hp : (entAt d H.s.ptr i).1 = ss[i].2.1 := by
    show BitVec.ofNat 64 (wordOf d _ 8) = _
    rw [h2.2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have a16 := e 16
  have a24 := e 24
  have a32 := e 32
  exact
    { entries := by
        rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, a16, hp]
        exact h2
      len := by
        rw [show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl, a24]
        exact ⟨hm i hi', rfl⟩
      present := by
        rw [hp]
        exact e1
      size := fun es hes ↦ by
        have h0 : ss[i].2.1 ≠ 0 := by
          have : (entriesOf x.wit ss[i].1).isSome = true := Option.isSome_iff_exists.mpr ⟨es, hes⟩
          exact bne_iff_ne.mp (e1.symm.trans this)
        exact (e2 es hes).trans (h3 h0).2.symm
      next := by
        rw [show (32#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl, a32]
        exact h4 }

#guard_axioms modelAt_streams
#guard_axioms streamsAt

end

end ProverX64V3Clmul.Execute.ExecOnce
