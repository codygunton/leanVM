module

public import ProverAsm.Bus.X64.FoldWindow.St2
public import ProverAsm.Bus.X64.Kit
import ProverAsm.Heavy

/-!
# Scalars in memory, word by word

A scalar is three words, its limbs (`lwk`). `esAt_words` reads the words of a list of scalars, and `esAt_of_words` makes the list from its words. `eval_low`: a condition that compares a length with `3`.
-/

namespace ProverAsm.Bus.X64.Products

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Bus
open ProverAsm.Bus.X64.ProductsInto.Kernel (lwk)
open LeanVM.Parameters

public section

variable {d : DataMem} {a : BitVec 64} {xs : List E}

/-- The bytes of a list of scalars. -/
theorem esAt_bytes (h : EsAt d a xs) {e m t : Nat} (he : e < xs.length) (hm : m < 3) (ht : t < 8) :
    d.get? (a + BitVec.ofNat 64 (24 * e + (8 * m + t))) = some (Sym.byteOf (lwk m (xs.getD e 0)) t) := by
  have key := ProductsInto.inBytes_getElem? xs he hm ht
  have hl : 24 * e + (8 * m + t) < (xs.flatMap E.toBytes).length := by rw [LayoutTables.esBytes_length]; omega
  rw [h.2 _ hl, ← List.getElem?_eq_getElem hl, key, ProductsInto.Kernel.lwk_eq hm, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem he]
  rfl

/-- **The words of a list of scalars.** -/
theorem esAt_words (h : EsAt d a xs) {e m : Nat} (he : e < xs.length) (hm : m < 3) :
    WordAt d (a + BitVec.ofNat 64 (24 * e + 8 * m)) 8 (lwk m (xs.getD e 0)).toNat := by
  refine wordAt_of_digits (BitVec.isLt _) fun i hi ↦ ?_
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc, esAt_bytes h he hm hi]
  unfold Sym.byteOf
  rw [Nat.pow_mul]

/-- **A list of scalars from its words.** -/
theorem esAt_of_words (hn : NoWrap a (24 * xs.length)) (h : ∀ e < xs.length, ∀ m < 3, WordAt d (a + BitVec.ofNat 64 (24 * e + 8 * m)) 8 (lwk m (xs.getD e 0)).toNat) : EsAt d a xs := by
  refine FoldWindow.esAt_of_lwk hn fun e he m hm t ht ↦ ?_
  have := (h e he m hm).byte ht
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc] at this
  rw [this]
  unfold Sym.byteOf
  rw [Nat.pow_mul]

end

end ProverAsm.Bus.X64.Products
