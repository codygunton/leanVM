module

public import ProverX64V3Clmul.Execute.ExecOnce.RunStreams
public import ProverX64V3Clmul.Execute.ExecOnce.CallReads
public import ProverX64V3Clmul.Execute.ExecOnce.WalkKit
public import ProverAsm.Model.End.ProgramLaws
import ProverX64V3Clmul.Execute.WalkMem.Bridge
import ProverAsm.Runtime.Ranges
import ProverAsm.Heavy

/-!
# The streams' entries at `segments::run`'s call (x86-64)

`entries_call`: each stream that the witness has holds its entries, whose bytes are the witness's (`WitSrc`): the
hypothesis `hEn` of `segRunPre_1229`, for the kit's `Entries`.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions)
open ProverAsm.Model.Execute
open ProverAsm.Model.End (VecIn LanesAt)
open ProverX64V3Clmul.Execute.WalkMem
open LeanVM.Parameters (E)

@[expose] public section

/-- **The witness in the entry's memory `d0`**: entry `i`'s columns, `(we i).2` `Vec`s of 24 bytes at `(we i).1`, each
of values of three lanes; all bytes of the witness's blocks `wb`. -/
def WitSrc (wb : List Region) (d0 : DataMem) (wit : List (String × List (List E)))
    (we : Nat → BitVec 64 × Nat) : Prop :=
  ∀ i (hi : i < wit.length), ∀ j (hj : j < wit[i].2.length),
    NoWrap ((we i).1 + BitVec.ofNat 64 (24 * j)) 24 ∧
      VecIn (InRegions wb) d0 ((we i).1 + BitVec.ofNat 64 (24 * j)) 24 (LanesAt d0)
        wit[i].2[j]

end

public section

/-- The entries of a name are its first element's, at its pointer. -/
private theorem entriesOf_src {c : Call} {wit : List (String × List (List E))} {we : Nat → BitVec 64 × Nat}
    {s : String} {a : BitVec 64} {b : Nat} (hw : WitOf c wit we) (h : EntOk c we s a b) {es : Array (List E)}
    (he : entriesOf wit s = some es) : ∃ i, ∃ hi : i < wit.length, a = (we i).1 ∧ es = wit[i].2.toArray := by
  have hs := (entriesOf_ent hw h).1
  rcases h with ⟨-, rfl⟩ | ⟨i, h1, h2, rfl, -⟩
  · rw [he] at hs
    cases hs
  · rw [hw.names, List.getElem?_map, Option.map_eq_some_iff] at h1
    obtain ⟨q, hq, rfl⟩ := h1
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hq
    refine ⟨i, hi, rfl, ?_⟩
    have hf : wit.find? (·.1 == wit[i].1) = some wit[i] := by
      refine List.find?_eq_some_iff_getElem.mpr ⟨beq_self_eq_true _, i, hi, rfl, fun j hj ↦ ?_⟩
      have h3 := h2 j hj
      rw [hw.names, List.getElem?_map, List.getElem?_eq_getElem (by omega)] at h3
      rw [Bool.not_eq_true', beq_eq_false_iff_ne]
      exact fun he ↦ h3 (congrArg some he)
    unfold entriesOf at he
    rw [hf] at he
    exact (Option.some.inj he).symm

/-- **A column of the witness**, in memory that agrees on the reads. -/
theorem column_at {R R' : BitVec 64 → Prop} {d0 d' : DataMem} {a : BitVec 64} {col : List E} (hnw : NoWrap a 24)
    (h : VecIn R' d0 a 24 (LanesAt d0) col) (hsub : ∀ q, R' q → R q) (hag : ∀ q, R' q → d'.get? q = d0.get? q) :
    SegWalk.EntryVecAt R d' a col := by
  obtain ⟨v, h1, h2, h3, h4, h5⟩ := h
  refine ⟨v, Hints.VecHdrAt.of_agree h1 fun p hp ↦ ?_, hnw, fun q hq ↦ hsub _ (h2 q hq), h3, fun j hj ↦ ?_⟩
  · obtain ⟨i, hi, rfl⟩ := SegRun.inRange_addr hp
    exact hag _ (h2 i hi)
  have hb : ∀ q < 24, R' (v.ptr + BitVec.ofNat 64 (24 * j) + BitVec.ofNat 64 q) := fun q hq ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact h4 _ (by omega)
  obtain ⟨l0, l1, l2⟩ := h5 j hj
  refine ⟨⟨l0.of_agree fun q hq ↦ hag _ (hb q (by omega)), l1.of_agree fun q hq ↦ hag _ ?_,
    l2.of_agree fun q hq ↦ hag _ ?_⟩, fun q hq ↦ hsub _ (hb q hq)⟩
  · have := hb (8 + q) (by omega)
    rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this
  · have := hb (16 + q) (by omega)
    rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this

variable {c : Call} {x : PCx} {H : StrHdr} {ss : List StrE} {ps hsv : List Nat} {d : DataMem} {wb pb : List Region}
  {K : HeldLaws}

/-- **The streams' entries at the call**, for the reads `R`, if each column of the witness is there in each memory that agrees on `R` (`hE`). -/
theorem entries_of {R : BitVec 64 → Prop} (hw : WitOf c x.wit x.we) (hP : PSt c x x.T H ss ps hsv) (hS : StrsAt c d H.s.ptr ss)
    (hE : ∀ d' : DataMem, (∀ q, R q → d'.get? q = d.get? q) → ∀ t (ht : t < x.wit.length), ∀ j (hj : j < x.wit[t].2.length),
      SegWalk.EntryVecAt R d' ((x.we t).1 + BitVec.ofNat 64 (24 * j)) x.wit[t].2[j]) :
    ∀ i (hi : i < (modelAt x x.T).2.1.length), (fixedKit R K).Entries d (entAt d H.s.ptr i) (modelAt x x.T).2.1[i] := by
  intro i hi d' hag es hes j hj
  obtain ⟨strs, pr, hmod⟩ := hP.mod
  have hst := modelAt_streams x x.T
  have hs1 : (modelAt x x.T).1 = ss.map (·.1) := by rw [← hmod]
  have hi' : i < ss.length := by rwa [hst, hs1, List.length_map, List.length_map] at hi
  have hsi : (modelAt x x.T).2.1[i] = ⟨entriesOf x.wit ss[i].1, 0⟩ := by
    have h1 : (modelAt x x.T).2.1[i]? = some ⟨entriesOf x.wit ss[i].1, 0⟩ := by
      rw [hst, hs1, List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem hi']
      rfl
    rw [List.getElem?_eq_getElem hi] at h1
    exact Option.some.inj h1
  rw [hsi] at hes
  obtain ⟨t, ht, ha, rfl⟩ := entriesOf_src hw (hP.ent _ (List.getElem_mem hi')) hes
  have hp : (entAt d H.s.ptr i).1 = ss[i].2.1 := by
    show BitVec.ofNat 64 (wordOf d _ 8) = _
    rw [(hS i hi').2.1.2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hj' : j < x.wit[t].2.length := hj
  rw [hp, ha]
  exact hE d' hag t ht j hj'

/-- **The streams' entries at the call.** -/
theorem entries_call (hw : WitOf c x.wit x.we) (hP : PSt c x x.T H ss ps hsv) (hS : StrsAt c d H.s.ptr ss)
    (hE : WitSrc wb c.m0.dmem x.wit x.we)
    (hs0 : ∀ q, InRegions wb q → d.get? q = c.m0.dmem.get? q) :
    ∀ i (hi : i < (modelAt x x.T).2.1.length),
      (fixedKit (eoReadsOf c wb pb) K).Entries d (entAt d H.s.ptr i) (modelAt x x.T).2.1[i] := by
  have hsub : ∀ q, InRegions wb q → eoReadsOf c wb pb q := fun q ⟨b, hb, hq⟩ ↦
    .inr (.inl ⟨b, List.mem_append_right _ hb, hq⟩)
  refine entries_of hw hP hS fun d' hag t ht j hj ↦ ?_
  obtain ⟨h1, h2⟩ := hE t ht j hj
  exact column_at h1 h2 hsub fun q hq ↦ (hag q (hsub q hq)).trans (hs0 q hq)

#guard_axioms entries_of
#guard_axioms entries_call

end

end ProverX64V3Clmul.Execute.ExecOnce
