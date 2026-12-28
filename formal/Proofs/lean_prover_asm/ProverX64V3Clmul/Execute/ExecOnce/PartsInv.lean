module

public import ProverX64V3Clmul.Execute.ExecOnce.NmsLoop
public import ProverX64V3Clmul.Execute.ExecOnce.LoopIds
import ProverAsm.Runtime.DispatchRt
import ProverAsm.Heavy

/-!
# `execute_once` (x86-64): what the parts' loop keeps (492 to 852)

- `PartF`: a part in its slot, its names' bytes at fixed addresses; `partF_held`: read from its blocks and slot;
- `PartF.nms`: its names as `names_all` asks for them;
- `RemBlk`: the blocks of the parts left; `PartsM`: their facts beside a fact `F`;
- `number_ids`: a part's id is `u32::MAX` or one of its names';
- `gidOf`, `ids_H`: the global ids pushed into `hint_streams`.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region VecHdr)
open ProverAsm.Model.Execute (RHint numberStep numberTask noMark)
open ProverX64V3Clmul.Execute.ExecOnce.PlanJob (PartHdr PartAt)

@[expose] public section

/-- A part: its names with their pops, its hints' ids, whether one prints. -/
abbrev PartT : Type := List (String × Nat) × List Nat × Bool

/-- **The part `part` in the slot at `a`**, name `i`'s bytes at `pn i`. -/
structure PartF (d : DataMem) (a : BitVec 64) (h : PartHdr) (part : PartT) (pn : Nat → BitVec 64) : Prop where
  at' : PartAt d a h part
  ptr : ∀ i < part.1.length, WordAt d (h.names.ptr + BitVec.ofNat 64 (24 * i)) 8 (pn i).toNat

/-- **The blocks of the parts from `t` on.** -/
def RemBlk (ph : Nat → PartHdr) (T t : Nat) : List Region := (List.range' t (T - t)).flatMap fun q ↦ (ph q).blocks

/-- **The parts from `t` on** in the slots at `sp`, beside `F`. -/
def PartsM (F : DataMem → Prop) (sp : BitVec 64) (ph : Nat → PartHdr) (part : Nat → PartT)
    (pn : Nat → Nat → BitVec 64) (T t : Nat) (d : DataMem) : Prop :=
  F d ∧ ∀ q, t ≤ q → q < T → PartF d (sp + BitVec.ofNat 64 (56 * q)) (ph q) (part q) (pn q)

/-- A part's id as the global one. -/
def gidOf (gl : List Nat) (s : Nat) : Nat := if s = noMark then s else gl.getD s 0

end

public section

section
variable {c : Call} {B : List Region} {d : DataMem} {a : BitVec 64} {h : PartHdr} {part : PartT} {pn : Nat → BitVec 64}

/-- A name's address is the one its entry holds. -/
theorem PartF.ref (hF : PartF d a h part pn) {i : Nat} (hi : i < part.1.length) :
    StrRefP d (h.names.ptr + BitVec.ofNat 64 (24 * i)) (pn i) part.1[i].1 ∧ NoWrap (pn i) part.1[i].1.utf8ByteSize ∧
      WordAt d (h.names.ptr + BitVec.ofNat 64 (24 * i) + BitVec.ofNat 64 16) 8 part.1[i].2 := by
  obtain ⟨-, -, hr, -⟩ := hF.at'
  obtain ⟨⟨p, h0, h8, hb, hnw⟩, h16⟩ := hr i hi
  obtain rfl : p = pn i := BitVec.eq_of_toNat_eq (h0.2.symm.trans (hF.ptr i hi).2)
  exact ⟨⟨h0, h8, hb⟩, hnw, h16⟩

/-- **A part's facts read its slot, its blocks and areas of the entry.** -/
theorem partF_held (hsl : ∀ i < 56, Held c B (a + BitVec.ofNat 64 i)) (hn : ∀ X ∈ h.names.block 24, X ∈ B)
    (hd : ∀ X ∈ h.ids.block 4, X ∈ B) (hok : ∀ i (hi : i < part.1.length), NameOk c (pn i) part.1[i].1) :
    HeldM c B fun d ↦ PartF d a h part pn := fun d d' hs hF ↦ by
  have sw : ∀ o n v, o + n ≤ 56 → WordAt d (a + BitVec.ofNat 64 o) n v → WordAt d' (a + BitVec.ofNat 64 o) n v :=
    fun o n v ho hw ↦ word_same hw fun j hj ↦ by
      rw [addr_add]
      exact hs _ (hsl _ (by omega))
  have hF' := hF
  obtain ⟨⟨⟨n0, n8, n16, nle⟩, nlt, -, ⟨i0, i8, i16, ile⟩, ilt, iref, pr⟩, ptr⟩ := hF
  have nb : ∀ i < part.1.length, ∀ o n, o + n ≤ 24 → ∀ j < n,
      d'.get? (h.names.ptr + BitVec.ofNat 64 (24 * i) + BitVec.ofNat 64 o + BitVec.ofNat 64 j) =
        d.get? (h.names.ptr + BitVec.ofNat 64 (24 * i) + BitVec.ofNat 64 o + BitVec.ofNat 64 j) :=
    fun i hi o n ho j hj ↦ by
      rw [addr_add _ (24 * i) o]
      exact hs _ (held_blk (X := (h.names.ptr, 24 * h.names.cap.toNat)) (o := 24 * i + o) (n := n)
        (hn _ (by
          rw [vec_block (n := part.1.length) (by omega) nle]
          exact List.mem_singleton_self _)) (by show _ ≤ 24 * h.names.cap.toNat; omega) j hj)
  have n0' := sw 0 8 _ (by decide) (by rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero])
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at n0'
  have hp0 : ∀ i < part.1.length, WordAt d' (h.names.ptr + BitVec.ofNat 64 (24 * i)) 8 (pn i).toNat := fun i hi ↦
    word_same (ptr i hi) fun j hj ↦ by
      have := nb i hi 0 8 (by decide) j hj
      rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
  refine ⟨⟨⟨n0', sw 8 8 _ (by decide) n8, sw 16 8 _ (by decide) n16, nle⟩, nlt, fun i hi ↦ ?_,
    ⟨sw 24 8 _ (by decide) i0, ?_, ?_, ile⟩, ilt, fun i hi ↦ ?_, sw 48 1 _ (by decide) pr⟩, hp0⟩
  · obtain ⟨⟨-, r8, rb⟩, hnw, r16⟩ := hF'.ref hi
    refine ⟨⟨pn i, hp0 i hi, word_same r8 (nb i hi 8 8 (by decide)), fun j hj ↦ ?_, hnw⟩,
      word_same r16 (nb i hi 16 8 (by decide))⟩
    have hj' : j < part.1[i].1.utf8ByteSize := by rwa [utf8_len] at hj
    exact (hs _ (held_area ((hok i hi).2.2.1 (by omega)) j hj')).trans (rb j hj)
  · rw [BitVec.add_assoc, show (24#64 + 8#64 : BitVec 64) = BitVec.ofNat 64 32 from by decide] at i8 ⊢
    exact sw 32 8 _ (by decide) i8
  · rw [BitVec.add_assoc, show (24#64 + 16#64 : BitVec 64) = BitVec.ofNat 64 40 from by decide] at i16 ⊢
    exact sw 40 8 _ (by decide) i16
  · exact word_same (iref i hi) fun j hj ↦ hs _ (held_blk (X := (h.ids.ptr, 4 * h.ids.cap.toNat)) (o := 4 * i) (n := 4)
      (hd _ (by
        rw [vec_block (n := part.2.1.length) (by omega) ile]
        exact List.mem_singleton_self _)) (by show _ ≤ 4 * h.ids.cap.toNat; omega) j hj)

/-- **A part's names for `names_all`.** -/
theorem PartF.nms {Mb : DataMem → Prop} (hB : HeldM c B Mb) (hF : ∀ d, Mb d → PartF d a h part pn) (hd : Mb d)
    (hpos : part.1.length ≠ 0) (hn : ∀ X ∈ h.names.block 24, X ∈ B)
    (hok : ∀ i (hi : i < part.1.length), NameOk c (pn i) part.1[i].1)
    (hres : ∀ i (hi : i < part.1.length), 0 < part.1[i].1.utf8ByteSize →
      Apart (pn i) part.1[i].1.utf8ByteSize c.res 296 ∧ Apart (pn i) part.1[i].1.utf8ByteSize c.vec 24) :
    NmsH c B Mb h part.1 pn := by
  obtain ⟨⟨-, -, -, nle⟩, nlt, -⟩ := (hF d hd).at'
  exact
    { blk := hn _ (by
        rw [vec_block (n := part.1.length) (by omega) nle]
        exact List.mem_singleton_self _)
      le := nle
      lt := nlt
      held := hB
      ref := fun i hi d hd ↦ ⟨((hF d hd).ref hi).1, ((hF d hd).ref hi).2.2⟩
      ok := hok
      res := fun i hi h0 ↦ (hres i hi h0).1
      vec := fun i hi h0 ↦ (hres i hi h0).2 }

end

/-! ## The parts left -/

section
variable {c : Call} {F : DataMem → Prop} {sp : BitVec 64} {ph : Nat → PartHdr} {part : Nat → PartT}
  {pn : Nat → Nat → BitVec 64} {T t : Nat} {B : List Region}

theorem remBlk_succ (ht : t < T) : RemBlk ph T t =
    (ph t).names.block 24 ++ ((ph t).ids.block 4 ++ RemBlk ph T (t + 1)) := by
  unfold RemBlk
  rw [show T - t = (T - (t + 1)) + 1 by omega, List.range'_succ, List.flatMap_cons]
  exact List.append_assoc _ _ _

theorem remBlk_end : RemBlk ph T T = [] := by
  unfold RemBlk
  rw [Nat.sub_self]
  rfl

theorem mem_remBlk {q : Nat} (h1 : t ≤ q) (h2 : q < T) {X : Region} (hX : X ∈ (ph q).blocks) : X ∈ RemBlk ph T t :=
  List.mem_flatMap.mpr ⟨q, List.mem_range'_1.mpr ⟨h1, by omega⟩, hX⟩

theorem PartsM.next {d : DataMem} (h : PartsM F sp ph part pn T t d) : PartsM F sp ph part pn T (t + 1) d :=
  ⟨h.1, fun q h1 h2 ↦ h.2 q (Nat.le_of_succ_le h1) h2⟩

/-- **The parts left read the slots, their blocks and areas of the entry.** -/
theorem partsM_held (hF : HeldM c B F) (hsl : t < T → (sp, 56 * T) ∈ B) (hrem : ∀ X ∈ RemBlk ph T t, X ∈ B)
    (hok : ∀ q < T, ∀ i (hi : i < (part q).1.length), NameOk c (pn q i) (part q).1[i].1) :
    HeldM c B (PartsM F sp ph part pn T t) := fun d d' hs hM ↦
  ⟨hF d d' hs hM.1, fun q h1 h2 ↦ partF_held
    (fun i hi ↦ held_blk (hsl (Nat.lt_of_le_of_lt h1 h2)) (o := 56 * q) (n := 56) (by show _ ≤ 56 * T; omega) i hi)
    (fun X hX ↦ hrem X (mem_remBlk h1 h2 (List.mem_append_left _ hX)))
    (fun X hX ↦ hrem X (mem_remBlk h1 h2 (List.mem_append_right _ hX))) (hok q h2) d d' hs (hM.2 q h1 h2)⟩

end

/-! ## A part's ids -/

private theorem ids_step {st : PartT} (h : ∀ s ∈ st.2.1, s = noMark ∨ s < st.1.length) (a : RHint) :
    ∀ s ∈ (numberStep st a).2.1, s = noMark ∨ s < (numberStep st a).1.length := by
  obtain ⟨names, ids, printing⟩ := st
  dsimp only at h
  unfold numberStep
  cases a.streamName with
  | none =>
    intro s hs
    rcases List.mem_append.mp hs with hs | hs
    · exact h s hs
    · exact .inl (List.mem_singleton.mp hs)
  | some n =>
    dsimp only
    have hle : names.findIdx (·.1 == n) ≤ names.length := List.findIdx_le_length
    intro s hs
    rw [List.length_modify]
    split
    · rename_i hlt
      rcases List.mem_append.mp hs with hs | hs
      · exact h s hs
      · exact .inr (List.mem_singleton.mp hs ▸ hlt)
    · rw [List.length_append, List.length_singleton]
      rcases List.mem_append.mp hs with hs | hs
      · exact (h s hs).imp_right fun h ↦ Nat.lt_succ_of_lt h
      · exact .inr (List.mem_singleton.mp hs ▸ Nat.lt_succ_of_le hle)

private theorem ids_fold : ∀ (l : List RHint) (st : PartT), (∀ s ∈ st.2.1, s = noMark ∨ s < st.1.length) →
    ∀ s ∈ (l.foldl numberStep st).2.1, s = noMark ∨ s < (l.foldl numberStep st).1.length
  | [], _, h => h
  | a :: l, _, h => ids_fold l _ (ids_step h a)

/-- **A part's id is `u32::MAX` or one of its names'.** -/
theorem number_ids (l : List RHint) : ∀ s ∈ (numberTask l).2.1, s = noMark ∨ s < (numberTask l).1.length :=
  ids_fold l ([], [], false) fun _ hs ↦ absurd hs List.not_mem_nil

theorem take_nat {l : List Nat} {j : Nat} (hj : j < l.length) : l.take (j + 1) = l.take j ++ [l[j]] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some]

/-- **The part's ids pushed into `hint_streams`** (`IdsH`): `hsv` there before, `gl` the names' global ids. -/
theorem ids_H {c : Call} {bl B : List Region} {G : DataMem → Prop} {ip gp hp : BitVec 64} {ids gl hsv : List Nat}
    {n icap K : Nat} (hip : (ip, 4 * icap) ∈ bl) (hle : ids.length ≤ icap) (hgp : n ≠ 0 → (gp, 4 * n) ∈ bl)
    (hhp : (hp, 4 * K) ∈ bl) (hroom : hsv.length + ids.length ≤ K) (hm : 4 * ids.length < 2 ^ 64) (hn : n < 2 ^ 32)
    (hG : HeldM c B G) (hB : ∀ X ∈ B, X ∈ bl) (hnw : NoWrap hp (4 * K))
    (hoff : ∀ a, Held c B a → ¬ InRange hp (4 * K) a)
    (hids : ∀ s ∈ ids, s = noMark ∨ s < n) (hgl : gl.length = n) (hlt : ∀ s ∈ gl, s < 2 ^ 32)
    (hread : ∀ d, G d → IdsAt d ip ids ∧ IdsAt d gp gl) :
    IdsH c bl ip gp hp ids.length n hsv.length icap K (fun j ↦ ids.getD j 0) (fun j ↦ gidOf gl (ids.getD j 0))
      fun j ↦ MIds G hp (hsv ++ (ids.take j).map (gidOf gl)) := by
  have hmax : noMark = 4294967295 := by
    unfold noMark
    rfl
  have get : ∀ j (hj : j < ids.length), ids.getD j 0 = ids[j] := fun j hj ↦ List.getD_eq_getElem _ _ hj
  have hsub : ∀ X ∈ (hp, 4 * K) :: B, X ∈ bl := fun X hX ↦ (List.mem_cons.mp hX).elim (fun e ↦ e ▸ hhp) (hB X)
  have hlen : ∀ j, (hsv ++ (ids.take j).map (gidOf gl)).length = hsv.length + min j ids.length := fun j ↦ by
    rw [List.length_append, List.length_map, List.length_take]
  refine
    { ipB := hip, mLe := hle, gpB := hgp, hpB := hhp, room := hroom, mLt := hm, nLt := hn
      held := fun j ↦ (mids_held hG (by rw [hlen]; omega)).mono hsub
      read := fun j hj d hd ↦ ?_
      vLt := fun j hj ↦ ?_
      push := fun j hj d d' hd hs hw ↦ ?_ }
  · obtain ⟨h1, h2⟩ := hread d hd.1
    refine ⟨by rw [get j hj]; exact h1 j hj, ?_⟩
    rw [get j hj]
    unfold gidOf
    by_cases h0 : ids[j] = noMark
    · rw [ite_eq_left h0]
      exact .inl ⟨h0.trans hmax, h0.trans hmax⟩
    · have hx := (hids _ (List.getElem_mem hj)).resolve_left h0
      rw [ite_eq_right h0, List.getD_eq_getElem _ _ (hgl ▸ hx)]
      exact .inr ⟨hx, h2 _ (hgl ▸ hx)⟩
  · rw [get j hj]
    unfold gidOf
    by_cases h0 : ids[j] = noMark
    · rw [ite_eq_left h0, h0, hmax]
      decide
    · have hx := (hids _ (List.getElem_mem hj)).resolve_left h0
      rw [ite_eq_right h0, List.getD_eq_getElem _ _ (hgl ▸ hx)]
      exact hlt _ (List.getElem_mem _)
  · have hl : (hsv ++ (ids.take j).map (gidOf gl)).length = hsv.length + j := by
      rw [hlen, Nat.min_eq_left (Nat.le_of_lt hj)]
    rw [get j hj, ← hl] at hw
    rw [← hl] at hs
    have := mids_snoc hG (by rw [hl]; omega) hnw hoff hd (fun a ha ↦ hs a (ha.mono hsub)) hw
    rwa [List.append_assoc, ← List.map_singleton, ← List.map_append, ← take_nat hj] at this

#guard_axioms partF_held
#guard_axioms number_ids
#guard_axioms ids_H

end

end ProverX64V3Clmul.Execute.ExecOnce
