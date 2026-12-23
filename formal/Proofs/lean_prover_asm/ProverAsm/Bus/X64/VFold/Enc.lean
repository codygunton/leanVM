module

public import ProverAsm.Bus.X64.VFold.Rows

/-!
# A group's bytes

`groupEnc`: a group's 1536 bytes as the vertical kernels store it (`[F192x8; 8]`, each vector's
`x8Bytes`: lane `4 h + i`'s limb `k` at `96 h + 32 k + 8 i`), whose bytes mean the group through
`lanes`. `groupEnc_of_words`: sixteen blocks of twelve words (`WordsAt`, block `b` at `96 b`) are
the bytes of the group of their words.
-/

namespace ProverAsm.Bus.X64.VFold

open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters ProverAsm.Model.Gkr ProverAsm.Contract.Bus.Callees
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Commit.X64
open ProverAsm.Bus.X64.Products ProverAsm.Bus.X64.Products.Closure
open ProverAsm.Bus.X64.ProductsInto (x8Bytes x8Bytes_length x8Bytes_getElem? limbW flatMap_getElem?_uniform
  flatMap_length_uniform finRange_getElem? bytesAt_of_get?)

@[expose] public section

/-- A group's bytes: its eight `F192x8`s one after the other. -/
def encG (G : Vertical.Group) : List UInt8 := (List.finRange 8).flatMap fun j => x8Bytes (G j)

end

public section

theorem encG_length (G : Vertical.Group) : (encG G).length = 1536 := by
  rw [encG, flatMap_length_uniform _ (fun j => x8Bytes_length (G j)), List.length_finRange]

/-- A group's byte: vector `j`'s lane `4 h + i`'s limb `k`'s byte `t`. -/
theorem encG_getElem? (G : Vertical.Group) {j h k i t : Nat} (hj : j < 8) (hh : h < 2) (hk : k < 3)
    (hi : i < 4) (ht : t < 8) :
    (encG G)[192 * j + (96 * h + (32 * k + (8 * i + t)))]? =
      some (byteOf (limbW (G ⟨j, hj⟩ ⟨4 * h + i, by omega⟩) ⟨k, hk⟩) t) := by
  rw [encG, flatMap_getElem?_uniform _ (fun j => x8Bytes_length (G j)) _ (by omega), finRange_getElem? hj,
    Option.bind_some, x8Bytes_getElem? _ hh hk hi ht]

/-- A lane's limb `k`: word `k`. -/
theorem limbW_laneOf (w : Fin 3 → Fin 4 → BitVec 64) (i : Fin 4) (k : Fin 3) : limbW (laneOf w i) k = w k i := by
  match k with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl
  | ⟨2, _⟩ => rfl

/-- **A group's bytes mean the group.** -/
theorem groupAt_of_encG {d : DataMem} {a : BitVec 64} {G : Vertical.Group} (h : BytesAt d a (encG G)) :
    GroupAt lanes d a (some G) := by
  have hw : ∀ (j : Fin 8) (hh : Nat) (hh2 : hh < 2),
      WordsAt d (off a (192 * j.val + 96 * hh)) fun k i => limbW (G j ⟨4 * hh + i.val, by omega⟩) k := by
    intro j hh hh2 k i t ht
    rw [off, addr_add, show 192 * j.val + 96 * hh + (32 * k.val + 8 * i.val + t) =
      192 * j.val + (96 * hh + (32 * k.val + (8 * i.val + t))) by omega,
      ProverAsm.Bus.X64.ProductsInto.BytesAt.get? h (by rw [encG_length]; omega),
      encG_getElem? G j.isLt hh2 k.isLt i.isLt ht]
  intro j
  constructor
  · have hx := x4At_of_words (hw j 0 (by decide))
    simp only [Nat.mul_zero, Nat.add_zero] at hx
    convert hx using 2 with p
    dsimp only
    rw [laneOf_limbW (fun i => G j ⟨4 * 0 + i.val, by omega⟩) p]
    simp [show p.val < 8 by omega]
  · have hx := x4At_of_words (hw j 1 (by decide))
    rw [show off a (192 * j.val + 96 * 1) = off (off a (192 * j.val)) 96 by
      simp only [off, BitVec.add_assoc, ← BitVec.ofNat_add]] at hx
    convert hx using 2 with p
    dsimp only
    rw [laneOf_limbW (fun i => G j ⟨4 * 1 + i.val, by omega⟩) p]
    simp [show 4 + p.val < 8 by omega]

/-- **A group's encoding** with the lanes' meaning `lanes`. -/
@[expose] def groupEnc : GroupEnc lanes where
  enc := encG
  length := encG_length
  rep := fun _ _ _ h => groupAt_of_encG h

/-- **Sixteen blocks of twelve words are the bytes of the group of their words.** -/
theorem encG_of_words {d : DataMem} {a : BitVec 64} {w : Fin 16 → Fin 3 → Fin 4 → BitVec 64}
    (h : ∀ b : Fin 16, WordsAt d (a + BitVec.ofNat 64 (96 * b.val)) (w b)) : BytesAt d a (encG (groupOf w)) := by
  refine bytesAt_of_get? fun q hq => ?_
  rw [encG_length] at hq
  have e : 192 * (q / 192) + (96 * (q % 192 / 96) + (32 * (q % 96 / 32) + (8 * (q % 32 / 8) + q % 8))) = q := by
    omega
  have key := encG_getElem? (groupOf w) (j := q / 192) (h := q % 192 / 96) (k := q % 96 / 32) (i := q % 32 / 8)
    (t := q % 8) (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [e] at key
  have hb := h ⟨2 * (q / 192) + q % 192 / 96, by omega⟩ ⟨q % 96 / 32, by omega⟩ ⟨q % 32 / 8, by omega⟩ (q % 8)
    (by omega)
  rw [addr_add] at hb
  simp only at hb
  rw [show 96 * (2 * (q / 192) + q % 192 / 96) + (32 * (q % 96 / 32) + 8 * (q % 32 / 8) + q % 8) = q by omega] at hb
  rw [hb, key]
  simp only [groupOf]
  rw [limbW_laneOf]
  have e1 : (⟨2 * (q / 192) + q % 192 / 96, by omega⟩ : Fin 16) =
      ⟨2 * (q / 192) + (4 * (q % 192 / 96) + q % 32 / 8) / 4, by omega⟩ := Fin.ext (by simp only; omega)
  have e2 : (⟨q % 32 / 8, by omega⟩ : Fin 4) = ⟨(4 * (q % 192 / 96) + q % 32 / 8) % 4, by omega⟩ :=
    Fin.ext (by simp only; omega)
  rw [e1, e2]

end

end ProverAsm.Bus.X64.VFold
