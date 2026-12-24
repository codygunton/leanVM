module

public import ProverAsm.Bus.X64.Sort.Move
public import ProverX64V3Clmul.Shim.ProgramNew.Coll.SortMove
public import ProverAsm.Model.Execute.PlaceFills

/-!
# `driftsort_main<(K, Vec<u16>)>`'s elements

The sort sees an entry of `Bytecode::new`'s blocks as four words (`Ent`): the key, the `Vec<u16>`'s
capacity, buffer and length; 32 bytes, compared by the length, the word at `24`. `EntAt` reads only
the 32 bytes (`entAt_local`, `entAt_moves`), which are data memory (`entAt_mapped`); an entry is its
bytes (`entAt_iff`: `entBytes`, each word below `2^64`).
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Drift

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Statement.Commit ProverAsm.Contract.Sort ProverAsm.Bus.X64.Sort
open ProverX64V3Clmul.Shim.ProgramNew.Coll (Ent entBytes wordBytes_length bytesAt_append)
open ProverAsm.Model.Execute.Bytes (bytesLane wordBytes_bytesLane)
open LeanVM.Protocol.KeccakHash (wordBytes)

@[expose] public section

/-- An entry at `a`: its four words. -/
def EntAt (d : DataMem) (a : BitVec 64) (v : Ent) : Prop :=
  UsizeAt d a v.1 ∧ UsizeAt d (off a 8) v.2.1 ∧ UsizeAt d (off a 16) v.2.2.1 ∧ UsizeAt d (off a 24) v.2.2.2

/-- The sort's key: the `Vec<u16>`'s length. -/
def key (v : Ent) : Nat := v.2.2.2

/-- Each of an entry's words is below `2^64`. -/
def EntW (v : Ent) : Prop := v.1 < 2 ^ 64 ∧ v.2.1 < 2 ^ 64 ∧ v.2.2.1 < 2 ^ 64 ∧ v.2.2.2 < 2 ^ 64

theorem entAt_local : Local EntAt 32 := fun _ _ a _ h he =>
  ⟨ProverAsm.Bus.X64.UsizeAt.of_eq h.1 fun i hi => he i (by omega),
    ProverAsm.Bus.X64.UsizeAt.of_eq h.2.1 fun i hi => by rw [off, addr_add]; exact he _ (by omega),
    ProverAsm.Bus.X64.UsizeAt.of_eq h.2.2.1 fun i hi => by rw [off, addr_add]; exact he _ (by omega),
    ProverAsm.Bus.X64.UsizeAt.of_eq h.2.2.2 fun i hi => by rw [off, addr_add]; exact he _ (by omega)⟩

theorem entAt_moves : Moves EntAt 32 := fun _ _ a a' _ h he =>
  ⟨usizeAt_moves _ _ _ _ _ h.1 fun i hi => he i (by omega),
    usizeAt_moves _ _ _ _ _ h.2.1 fun i hi => by simp only [off, addr_add]; exact he _ (by omega),
    usizeAt_moves _ _ _ _ _ h.2.2.1 fun i hi => by simp only [off, addr_add]; exact he _ (by omega),
    usizeAt_moves _ _ _ _ _ h.2.2.2 fun i hi => by simp only [off, addr_add]; exact he _ (by omega)⟩

theorem entAt_mapped : ElemMapped EntAt 32 := fun d a _ h i hi => by
  rcases (by omega : i < 8 ∨ 8 ≤ i ∧ i < 16 ∨ 16 ≤ i ∧ i < 24 ∨ 24 ≤ i) with h' | h' | h' | h'
  · exact usizeAt_mapped _ _ _ h.1 i h'
  · have := usizeAt_mapped _ _ _ h.2.1 (i - 8) (by omega)
    simp only [off, addr_add] at this
    rwa [show 8 + (i - 8) = i by omega] at this
  · have := usizeAt_mapped _ _ _ h.2.2.1 (i - 16) (by omega)
    simp only [off, addr_add] at this
    rwa [show 16 + (i - 16) = i by omega] at this
  · have := usizeAt_mapped _ _ _ h.2.2.2 (i - 24) (by omega)
    simp only [off, addr_add] at this
    rwa [show 24 + (i - 24) = i by omega] at this

/-- **An entry is its 32 bytes**, each word below `2^64`. -/
theorem entAt_iff {d : DataMem} {e : BitVec 64} {v : Ent} :
    EntAt d e v ↔ BytesAt d e (entBytes v) ∧ EntW v := by
  simp only [EntAt, EntW, UsizeAt, entBytes, bytesAt_append, List.length_append, wordBytes_length, off]
  constructor
  · rintro ⟨⟨h0, b0⟩, ⟨h8, b8⟩, ⟨h16, b16⟩, ⟨h24, b24⟩⟩
    exact ⟨⟨⟨⟨b0, b8⟩, b16⟩, b24⟩, h0, h8, h16, h24⟩
  · rintro ⟨⟨⟨⟨b0, b8⟩, b16⟩, b24⟩, h0, h8, h16, h24⟩
    exact ⟨⟨h0, b0⟩, ⟨h8, b8⟩, ⟨h16, b16⟩, ⟨h24, b24⟩⟩

/-! ## Bytes as entries -/

/-- The entry of 32 bytes: its four little-endian words. -/
def entOf (e : List UInt8) : Ent :=
  ((bytesLane e).toNat, (bytesLane (e.drop 8)).toNat, (bytesLane (e.drop 16)).toNat,
    (bytesLane (e.drop 24)).toNat)

theorem entOf_w (e : List UInt8) : EntW (entOf e) :=
  ⟨UInt64.toNat_lt _, UInt64.toNat_lt _, UInt64.toNat_lt _, UInt64.toNat_lt _⟩

/-- The first eight bytes, read as a word and written back. -/
theorem wordBytes_lane {e : List UInt8} (h : 8 ≤ e.length) :
    wordBytes (bytesLane e).toNat.toUInt64 = e.take 8 := by
  rw [show (bytesLane e).toNat.toUInt64 = bytesLane e from UInt64.ofNat_toNat, wordBytes_bytesLane]
  refine List.ext_getElem (by simp; omega) fun i h1 h2 => ?_
  simp only [List.length_map, List.length_range] at h1
  simp only [List.getElem_map, List.getElem_range, List.getElem_take, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (show i < e.length by omega), Option.getD_some]

/-- **32 bytes are an entry's bytes.** -/
theorem entOf_bytes {e : List UInt8} (h : e.length = 32) : entBytes (entOf e) = e := by
  simp only [entBytes, entOf]
  rw [wordBytes_lane (by omega), wordBytes_lane (by simp; omega), wordBytes_lane (by simp; omega),
    wordBytes_lane (by simp; omega)]
  conv => rhs; rw [← List.take_append_drop 8 e, ← List.take_append_drop 8 (e.drop 8),
    ← List.take_append_drop 8 ((e.drop 8).drop 8)]
  rw [List.drop_drop, List.drop_drop, List.take_of_length_le (l := e.drop 24) (by simp; omega)]
  simp only [List.append_assoc]

theorem off_succ32 (v : BitVec 64) (i : Nat) : off (v + BitVec.ofNat 64 32) (32 * i) = off v (32 * (i + 1)) := by
  simp only [off, BitVec.add_assoc, ← BitVec.ofNat_add]
  congr 2; omega

/-- **The slice's bytes as entries.** -/
theorem bytes_ents {d : DataMem} : ∀ (es : List (List UInt8)) (v : BitVec 64), (∀ e ∈ es, e.length = 32) →
    BytesAt d v es.flatten → ∃ xs : List Ent, xs.map entBytes = es ∧ ElemsAt EntAt 32 d v xs
  | [], _, _, _ => ⟨[], rfl, fun i hi => absurd hi (by simp)⟩
  | e :: es, v, hl, h => by
    rw [List.flatten_cons, bytesAt_append] at h
    have he := hl e List.mem_cons_self
    obtain ⟨xs, hxs, hx⟩ := bytes_ents es _ (fun e' h' => hl e' (List.mem_cons_of_mem _ h'))
      (by rw [he] at h; exact h.2)
    refine ⟨entOf e :: xs, by rw [List.map_cons, entOf_bytes he, hxs], fun i hi => ?_⟩
    cases i with
    | zero =>
      have : off v (32 * 0) = v := by simp [off]
      rw [this]
      show EntAt d v (entOf e)
      exact entAt_iff.mpr ⟨by rw [entOf_bytes he]; exact h.1, entOf_w e⟩
    | succ i =>
      have := hx i (by simp at hi; omega)
      rwa [off_succ32] at this

/-- **Entries as the slice's bytes.** -/
theorem ents_bytes {d : DataMem} : ∀ (ys : List Ent) (v : BitVec 64), ElemsAt EntAt 32 d v ys →
    BytesAt d v (ys.map entBytes).flatten
  | [], _, _ => fun i hi => by simp at hi
  | y :: ys, v, h => by
    rw [List.map_cons, List.flatten_cons, bytesAt_append, ProverX64V3Clmul.Shim.ProgramNew.Coll.entBytes_length]
    refine ⟨?_, ents_bytes ys _ fun i hi => ?_⟩
    · have := (entAt_iff.mp (h 0 (by simp))).1
      rwa [show off v (32 * 0) = v by simp [off]] at this
    · have := h (i + 1) (by simp; omega)
      rwa [← off_succ32] at this

end

end ProverX64V3Clmul.Shim.ProgramNew.Drift
