module

public import ProverX64V3Clmul.Shim.Start.TailWalk
import ProverAsm.Heavy

/-!
# `start`'s phase H: `Program::new` and the return

From `h669` (`.LBB19_133`, before `Program::new`): the compiled program built in the frame
(`480(%rsp)`), `Program::new` called on it, its program copied into the slot and returned, or its
failure (`BAD_PROGRAM`) after the witness's drop.

- `MapOk.hintsAt`: the hint map's entries in its buckets' order (`HintsAt`, which `Program::new`'s
  precondition reads), a permutation of the entries it holds.
-/

namespace ProverX64V3Clmul.Shim.Start

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Model.End
open ProverAsm.Model.Execute (Op RHint)
open LeanVM.Parameters (E)
open ProverX64V3Clmul.Shim (RtNow TodoOk)
open ProverX64V3Clmul.Prove.LeanvmProverPinStart (code)

set_option Elab.async false

@[expose] public section

section
variable [Host] {c : SC}

omit [Host] in
/-- In a list of pairs with distinct keys, a member's key looks up its value. -/
theorem lookup_of_mem_nodup {α β : Type} [BEq α] [LawfulBEq α] :
    ∀ {l : List (α × β)} {e : α × β}, (l.map (·.1)).Nodup → e ∈ l → l.lookup e.1 = some e.2
  | [], _, _, he => absurd he List.not_mem_nil
  | x :: l, e, hnd, he => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp he with rfl | he
    · simp [List.lookup]
    · have hne : (e.1 == x.1) = false := by
        refine beq_false_of_ne fun h ↦ hnd.1 ?_
        rw [← h]
        exact List.mem_map_of_mem he
      simp only [List.lookup, hne]
      exact lookup_of_mem_nodup hnd.2 he

omit [Host] in
/-- A table's full buckets by index, as `Repr.fullIdx` reads its control bytes. -/
theorem fullIdx_eq [Kraken.Labels] {d : DataMem} {a ctrl : BitVec 64}
    {t : ProverAsm.Runtime.HashTable.RawTable UInt32 VecWords}
    (hraw : ProverAsm.Runtime.HashTable.RawTableAtBy 32 hintE d a ctrl t) :
    Repr.fullIdx d ctrl.toNat t.mask = (List.range (t.mask + 1)).filter fun i ↦ decide (t.Full i) := by
  unfold Repr.fullIdx
  refine List.filter_congr fun i hi ↦ ?_
  have hi' := List.mem_range.mp hi
  have hb : DecodeOp.byteAt d (BitVec.ofNat 64 ctrl.toNat) i = (t.ctrl i).toNat := by
    unfold DecodeOp.byteAt
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq,
      hraw.ctrlBytes i (by unfold ProverAsm.Runtime.HashTable.ctrlLen; omega)]
    rfl
  rw [hb]

omit [Host] in
/-- **The hint map's entries in its buckets' order** (`HintsAt`, which `Program::new`'s
precondition reads): a permutation `hs` of the entries `byPc` it holds (`MapOk`), its buckets data
memory. -/
theorem MapOk.hintsAt [Kraken.Labels] {d : DataMem} {a : BitVec 64}
    {byPc : List (Nat × List RHint)} (h : MapOk c d a byPc)
    (hmap : fieldOf d a 1 ≠ 0 → ∀ i ≤ fieldOf d a 1, Mapped d (Repr.bucketAt (fieldOf d a 0) i) 32) :
    ∃ hs, hs.Perm byPc ∧ Repr.HintsAt d (fieldOf d a 0) (fieldOf d a 1) (fieldOf d a 3) hs := by
  by_cases hm : fieldOf d a 1 = 0
  · obtain ⟨rfl, h3⟩ := h.2 hm
    exact ⟨[], List.Perm.refl _, fun _ ↦ ⟨rfl, h3⟩, fun h' ↦ absurd hm h'⟩
  have hmap' := hmap hm
  obtain ⟨ctrl, t, mp, hraw, hrep, -, hitems, hnd, -, hfull⟩ := h.1 hm
  have h0 : fieldOf d a 0 = ctrl.toNat := by
    rw [← hraw.ptr.2]
    unfold fieldOf
    simp
  have h1 : fieldOf d a 1 = t.mask := hraw.mask.2
  have h3 : fieldOf d a 3 = t.items := hraw.items.2
  rw [h0, h1] at hmap'
  rw [h0, h1, h3]
  rw [h1] at hm
  -- The entry of each full bucket: its key and the list `byPc` gives that key.
  let ent : Nat → Nat × List RHint := fun i ↦ ((t.key i).toNat, (byPc.lookup (t.key i).toNat).getD [])
  have hent : ∀ i ≤ t.mask, t.Full i → ∃ e ∈ byPc, ent i = e ∧ (t.val i).2.2 = e.2.length ∧
      Repr.VecBody d 40 8 (Repr.RHintAt d) (t.val i).1 (t.val i).2.1 e.2 := by
    intro i hi hf
    obtain ⟨e, he, hk, hl, hv⟩ := hfull i hi hf
    refine ⟨e, he, ?_, hl, hv⟩
    have hlk : byPc.lookup e.1 = some e.2 := lookup_of_mem_nodup hnd he
    simp only [ent, hk, hlk, Option.getD_some]
  let F := Repr.fullIdx d ctrl.toNat t.mask
  have hF : F = (List.range (t.mask + 1)).filter fun i ↦ decide (t.Full i) := fullIdx_eq hraw
  have hFmem : ∀ i ∈ F, i ≤ t.mask ∧ t.Full i := fun i hi ↦ by
    rw [hF, List.mem_filter, List.mem_range, decide_eq_true_eq] at hi
    exact ⟨by omega, hi.2⟩
  have hFlen : F.length = t.items := by
    rw [hF, hrep.items]
    rfl
  refine ⟨F.map ent, ?_, fun h' ↦ absurd h' hm, fun _ ↦ ⟨?_, hFlen, by rw [List.length_map, hFlen], ?_⟩⟩
  · -- Distinct full buckets hold distinct keys; as many full buckets as entries.
    have hsub : F.map ent ⊆ byPc := fun x hx ↦ by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
      obtain ⟨hi1, hi2⟩ := hFmem i hi
      obtain ⟨e, he, hee, -⟩ := hent i hi1 hi2
      rw [hee]
      exact he
    have hndF : (F.map ent).Nodup := by
      refine List.Nodup.map_on (fun i hi i' hi' he ↦ ?_) (by rw [hF]; exact (List.nodup_range).filter _)
      obtain ⟨hi1, hi2⟩ := hFmem i hi
      obtain ⟨hi1', hi2'⟩ := hFmem i' hi'
      have hk : (t.key i).toNat = (t.key i').toNat := congrArg Prod.fst he
      exact hrep.uniq i hi1 i' hi1' hi2 hi2' (UInt32.toNat_inj.mp hk)
    refine (List.subperm_of_subset hndF hsub).perm_of_length_le ?_
    rw [List.length_map, hFlen, hitems]
  · intro j hj
    have hlt : t.mask + 1 ≤ ProverAsm.Runtime.HashTable.ctrlLen t.mask := by
      unfold ProverAsm.Runtime.HashTable.ctrlLen; omega
    have := hraw.ctrlBytes j (by omega)
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, this]
    rfl
  · intro k hk
    rw [List.length_map] at hk
    have hiF : F.getD k 0 ∈ F := by
      rw [List.getD_eq_getElem _ _ hk]
      exact List.getElem_mem hk
    obtain ⟨hi1, hi2⟩ := hFmem _ hiF
    obtain ⟨e, -, hee, hl, hv⟩ := hent _ hi1 hi2
    have hget : (F.map ent)[k] = e := by
      rw [List.getElem_map, ← List.getD_eq_getElem _ 0 hk]
      exact hee
    obtain ⟨hku, hv0, hv1, hv2⟩ := hraw.elems _ hi1 hi2
    have hb : Repr.bucketAt ctrl.toNat (F.getD k 0) =
        ProverAsm.Runtime.HashTable.bucketAt ctrl 32 (F.getD k 0) := by
      unfold Repr.bucketAt ProverAsm.Runtime.HashTable.bucketAt
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have hm32 := hmap' _ hi1
    rw [hget, hb]
    rw [hb] at hm32
    set b := ProverAsm.Runtime.HashTable.bucketAt ctrl 32 (F.getD k 0)
    have hw : ∀ o, b + 8#64 + BitVec.ofNat 64 (8 * o) = b + BitVec.ofNat 64 (8 + 8 * o) := fun o ↦ by
      rw [BitVec.add_assoc, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]
    refine ⟨hm32, ?_, ?_⟩
    · rw [hku, ← hee]
    unfold Repr.VecIn
    refine ⟨fun i hi ↦ ?_, ?_, ?_⟩
    · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hm32 _ (by omega)
    · show ProverAsm.Runtime.wordOf d (b + BitVec.ofNat 64 (8 + 16)) 8 = e.2.length
      rw [← hl, ← hv2]
      unfold fieldOf
      rw [hw 2]
    · have e1 : DecodeOp.u64At d b 8 = (t.val (F.getD k 0)).1 := by
        rw [← hv0]
        unfold fieldOf DecodeOp.u64At
        rw [hw 0]
      have e2 : DecodeOp.u64At d b (8 + 8) = (t.val (F.getD k 0)).2.1 := by
        rw [← hv1]
        unfold fieldOf DecodeOp.u64At
        rw [hw 1]
      rw [e1, e2]
      exact hv

end

end

#guard_axioms MapOk.hintsAt

end ProverX64V3Clmul.Shim.Start
