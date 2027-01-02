module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.Held
public import ProverAsm.Bus.X64.ProductsInto.Facts
import ProverAsm.Bus.X64.BalanceCallees.FoldHalves.Values
import ProverAsm.Heavy

/-!
# Elements in memory by their bytes (x86-64)

`elemAt_bytes`, `elemsAt_bytes`: the cuts' elements, three words each, are the callees' (`E.toBytes`).
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Model.KeccakGkr.Callees (toF)
open LeanVM.Parameters LeanVM.Protocol.Compile

public section

variable {d : DataMem} {p : BitVec 64}

/-- **An element's words are its bytes.** -/
theorem elemAt_bytes {x : E} : ElemAt d p x ↔ BytesAt d p x.toBytes := by
  have hl : x.toBytes.length = 24 := ProverAsm.Bus.X64.ProductsInto.E.toBytes_length x
  have hb : ∀ k (hk : k < 3) t (ht : t < 8), x.toBytes[8 * k + t]'(by omega) = NativeRustcX64.Sym.byteOf (x.limb ⟨k, hk⟩).lane.toBitVec t := fun k hk t ht ↦ by
    have := ProverAsm.Bus.X64.ProductsInto.E.toBytes_getElem? x hk ht
    rw [List.getElem?_eq_getElem (by omega)] at this
    exact Option.some.inj this
  have hs : ∀ k t : Nat, p + BitVec.ofNat 64 (8 * k) + BitVec.ofNat 64 t = p + BitVec.ofNat 64 (8 * k + t) := fun k t ↦ by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  constructor
  · rintro ⟨h0, h1, h2⟩ i hi
    have key : ∀ k (hk : k < 3) t (ht : t < 8), d.get? (p + BitVec.ofNat 64 (8 * k + t)) = some (x.toBytes[8 * k + t]'(by omega)) := fun k hk t ht ↦ by
      rw [hb k hk t ht, ← hs]
      have w : ∀ {v : BitVec 64} {q : BitVec 64}, KeccakF.WordAt d q v → d.get? (q + BitVec.ofNat 64 t) = some (NativeRustcX64.Sym.byteOf v t) := fun h ↦ (h t (by simpa using ht)).trans (by simp)
      match k, hk with
      | 0, _ => exact (congrArg (fun q ↦ d.get? (q + BitVec.ofNat 64 t)) (BitVec.add_zero p)).trans (w h0)
      | 1, _ => exact w h1
      | 2, _ => exact w h2
    have e : i = 8 * (i / 8) + i % 8 := by omega
    have := key (i / 8) (by omega) (i % 8) (by omega)
    simp only [← e] at this
    exact this
  · intro h
    have key : ∀ k (hk : k < 3), KeccakF.WordAt d (p + BitVec.ofNat 64 (8 * k)) (x.limb ⟨k, hk⟩).lane.toBitVec := fun k hk t ht ↦ by
      have ht : t < 8 := by simpa using ht
      rw [hs, h (8 * k + t) (by omega), hb k hk t ht]
      simp
    refine ⟨?_, key 1 (by decide), key 2 (by decide)⟩
    have := key 0 (by decide)
    rw [BitVec.add_zero] at this
    exact this

/-- **A list of elements is its bytes.** -/
theorem elemsAt_bytes {l : List E} : ElemsAt d p l.length (fun i ↦ l.getD i 0) ↔ BytesAt d p (l.flatMap E.toBytes) := by
  have hl : (l.flatMap E.toBytes).length = 24 * l.length := ProverAsm.Bus.X64.LayoutTables.esBytes_length l
  have hx : ∀ x : E, x.toBytes.length = 24 := ProverAsm.Bus.X64.ProductsInto.E.toBytes_length
  have hs : ∀ k t : Nat, p + BitVec.ofNat 64 (24 * k) + BitVec.ofNat 64 t = p + BitVec.ofNat 64 (24 * k + t) := fun k t ↦ by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hg : ∀ k (hk : k < l.length), l.getD k 0 = l[k] := fun k hk ↦ by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
  constructor
  · intro h i hi
    have key : ∀ k (hk : k < l.length) t (ht : t < 24), d.get? (p + BitVec.ofNat 64 (24 * k + t)) = some ((l.flatMap E.toBytes)[24 * k + t]'(by omega)) := fun k hk t ht ↦ by
      have := elemAt_bytes.mp (h k hk) t (by rw [hx]; exact ht)
      rw [← hs, this]
      simp only [hg k hk]
      exact congrArg some (ProverAsm.Bus.X64.BalanceCallees.FoldHalves.flatMap_toBytes_getElem l hk ht).symm
    have e : i = 24 * (i / 24) + i % 24 := by omega
    have := key (i / 24) (by omega) (i % 24) (by omega)
    simp only [← e] at this
    exact this
  · intro h k hk
    refine elemAt_bytes.mpr fun t ht ↦ ?_
    have ht : t < 24 := by rw [hx] at ht; exact ht
    rw [hs, h (24 * k + t) (by omega)]
    simp only [hg k hk]
    exact congrArg some (ProverAsm.Bus.X64.BalanceCallees.FoldHalves.flatMap_toBytes_getElem l hk ht)

end

#guard_axioms elemAt_bytes
#guard_axioms elemsAt_bytes

end ProverX64V3Clmul.KeccakGkr.ProveLayer
