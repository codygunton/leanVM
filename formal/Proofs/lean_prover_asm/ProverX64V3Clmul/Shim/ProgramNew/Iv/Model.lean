module

public import ProverX64V3Clmul.Shim.ProgramNew.Iface

/-!
# `Program::new`'s IV and blocks' count: the model's side

The IV phase (`.LBB188_134`) hashes the 9 bytes `"leanvm-v1"` and the stacked words' `128 n` bytes
with `keccak_hash`, then sizes `bytecode.blocks` to `(n + 1023) >> 10` blocks. Here:

- `bytesAt_words`: words in memory, 8 bytes each (`WordsAt`), are their `K` words' bytes;
- `ivBytes_eq`: `ivBytes prog` is Keccak-256 of the tag and those bytes;
- `versionTag_eq`: the tag is the bytes the code stores, the word `8515582825852921196` and `49`;
- `nBlk_eq`: `nBlk n` is `(n + 1023) / 1024`.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Iv

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Model.End ProverAsm.Statement.Commit LeanVM.Parameters
open ProverX64V3Clmul.Shim.ProgramNew
open ProverX64V3Clmul.Shim.DecodeOp (u64At)

@[expose] public section

/-- A word of memory is below `2 ^ 64`. -/
theorem wordOf8_lt (d : DataMem) (a : BitVec 64) : wordOf d a 8 < 2 ^ 64 := by
  unfold wordOf
  simp only [List.range_succ, List.range_zero, List.map_append, List.map_nil, List.map_cons,
    List.sum_append, List.sum_cons, List.sum_nil, List.nil_append]
  have : ∀ i, ((d.get? (a + BitVec.ofNat 64 i)).getD 0).toNat < 256 := fun i => UInt8.toNat_lt _
  have h0 := this 0; have h1 := this 1; have h2 := this 2; have h3 := this 3
  have h4 := this 4; have h5 := this 5; have h6 := this 6; have h7 := this 7
  omega

/-- The bytes `xs ++ ys` from `a`: `xs`'s, then `ys`'s after them. -/
theorem bytesAt_append {d : DataMem} {a : BitVec 64} {xs ys : List UInt8} (hx : BytesAt d a xs)
    (hy : BytesAt d (a + BitVec.ofNat 64 xs.length) ys) : BytesAt d a (xs ++ ys) := by
  intro i hi
  by_cases h : i < xs.length
  · rw [List.getElem_append_left h]; exact hx i h
  · rw [List.length_append] at hi
    rw [List.getElem_append_right (by omega)]
    have := hy (i - xs.length) (by omega)
    rwa [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_cancel' (by omega)] at this

/-- **Words in memory are their `K` words' bytes**: the `j`th of `ws`, 8 bytes at `b + 8 j`. -/
theorem bytesAt_words {d : DataMem} : ∀ (ws : List Nat) (b : BitVec 64),
    (∀ j (h : j < ws.length), Mapped d (b + BitVec.ofNat 64 (8 * j)) 8 ∧
      wordOf d (b + BitVec.ofNat 64 (8 * j)) 8 = ws[j]) →
    BytesAt d b ((ws.map ProverAsm.Model.Shim.kOf).flatMap K.toBytes)
  | [], _, _ => fun i h => absurd h (by simp)
  | w :: ws, b, h => by
    rw [List.map_cons, List.flatMap_cons]
    have h0 := h 0 (by simp)
    rw [Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero,
      List.getElem_cons_zero] at h0
    have hw : w < 2 ^ 64 := by have := wordOf8_lt d b; rw [h0.2] at this; exact this
    have hu := ProverAsm.Bus.X64.usizeAt_of_wordAt (d := d) (a := b) ⟨h0.1, h0.2⟩ hw
    have hl : (K.toBytes (ProverAsm.Model.Shim.kOf w)).length = 8 := by
      simp only [K.toBytes, LeanVM.Protocol.KeccakHash.wordBytes, List.length_map, List.length_range]
    refine bytesAt_append hu.2 ?_
    rw [hl]
    refine bytesAt_words ws (b + BitVec.ofNat 64 8) fun j hj => ?_
    have := h (j + 1) (by simp; omega)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 8 + 8 * j = 8 * (j + 1) by omega]
    exact this

/-- **The stacked words' bytes**: `WordsAt`'s words at `p`, as `K` words. -/
theorem bytesAt_of_wordsAt {d : DataMem} {p : Nat} {ws : List Nat} (h : WordsAt d p ws) :
    BytesAt d (BitVec.ofNat 64 p) ((ws.map ProverAsm.Model.Shim.kOf).flatMap K.toBytes) :=
  bytesAt_words ws _ fun j hj => by
    refine ⟨(h j hj).1, ?_⟩
    have h2 := (h j hj).2
    unfold ProverX64V3Clmul.Shim.DecodeOp.u64At ProverAsm.Model.End.Repr.elemAddr at h2
    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h2

/-- Writes that set entries keep an array's size. -/
theorem foldl_setIfInBounds_size (ws : List (Nat × Nat)) (a : Array Nat) :
    (ws.foldl (fun a w ↦ a.setIfInBounds w.1 w.2) a).size = a.size := by
  induction ws generalizing a with
  | nil => rfl
  | cons w ws ih => rw [List.foldl_cons, ih, Array.size_setIfInBounds]

/-- **The stacked words' count**: `16 n`. -/
theorem stackedOf_size (prog : List ProverAsm.Model.Execute.Op) :
    (stackedOf prog).size = 16 * prog.length := by
  have hl : (tuplesOf prog).length = prog.length := List.length_map _
  rw [stackedOf, ProverAsm.Model.Shim.stackBytecode, foldl_setIfInBounds_size, Array.size_replicate,
    hl, ProverAsm.Model.Shim.busBits, Nat.shiftLeft_eq]
  omega

/-- **Words in memory**, in memory that agrees on their bytes. -/
theorem WordsAt.frame {d d' : DataMem} {p : Nat} {ws : List Nat} (h : WordsAt d p ws)
    (he : ∀ i < 8 * ws.length, d'.get? (BitVec.ofNat 64 p + BitVec.ofNat 64 i) =
      d.get? (BitVec.ofNat 64 p + BitVec.ofNat 64 i)) : WordsAt d' p ws := by
  intro j hj
  obtain ⟨hm, hv⟩ := h j hj
  have hb : ∀ t < 8, d'.get? (ProverAsm.Model.End.Repr.elemAddr p 8 j + BitVec.ofNat 64 t) =
      d.get? (ProverAsm.Model.End.Repr.elemAddr p 8 j + BitVec.ofNat 64 t) := fun t ht => by
    unfold ProverAsm.Model.End.Repr.elemAddr
    rw [ProverAsm.Model.End.Repr.addr_add]
    exact he _ (by omega)
  refine ⟨fun t ht => by rw [hb t ht]; exact hm t ht, ?_⟩
  unfold ProverX64V3Clmul.Shim.DecodeOp.u64At at hv ⊢
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hv ⊢
  rw [ProverAsm.Model.End.Repr.wordOf_agree hb]
  exact hv

/-- **The IV's bytes**: Keccak-256 of the version tag and the stacked words' bytes. -/
theorem ivBytes_eq (prog : List ProverAsm.Model.Execute.Op) :
    ivBytes prog = LeanVM.Protocol.KeccakHash.digestBytes (LeanVM.Protocol.KeccakHash.keccak256
      (LeanVM.Protocol.Verifier.versionTag ++
        (((stackedOf prog).toList.map ProverAsm.Model.Shim.kOf).flatMap K.toBytes))) := by
  rw [ivBytes, Array.toList_map]
  rfl

/-- **The version tag** is the word the code stores, `8515582825852921196`, and the byte `49`. -/
theorem versionTag_eq : LeanVM.Protocol.Verifier.versionTag =
    (List.range 8).map (Sym.byteOf (8515582825852921196#64)) ++ [Sym.byteOf (49#64) 0] := by
  decide +kernel

/-- **The blocks' count**: `⌈16 n / 2^14⌉` is `(n + 1023) / 1024`. -/
theorem nBlk_eq (n : Nat) : nBlk n = (n + 1023) / 1024 := by
  unfold nBlk
  omega

/-- There is a block when there is an instruction. -/
theorem nBlk_pos {n : Nat} (h : 0 < n) : 0 < nBlk n := by
  rw [nBlk_eq]; omega

end

end ProverX64V3Clmul.Shim.ProgramNew.Iv
