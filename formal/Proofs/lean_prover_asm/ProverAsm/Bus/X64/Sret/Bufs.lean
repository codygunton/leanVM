module

public import Bridge.ProverAsm.Statement.Bus.Layout
public import ProverAsm.Bus.X64.Sret.Held
public import Elf.X64.Sym.Sound
import ProverAsm.Bus.X64.LayoutTables.Kit
import ProverAsm.Bus.X64.BalanceCallees.FoldHalves.Values

/-!
# Buffers of scalars and of products, one element at a time

`EsAt` and `ProdsAt` in a memory that agrees on their bytes (`esAt_congr`, `prodsAt_congr`), and with one more element
(`prodsAt_snoc`; `EsAt`'s is `FoldHalves.esAt_snoc`). `Held.usize`, `Held.esAt`: what the entry holds in bytes that
nobody writes.
-/

namespace ProverAsm.Bus.X64.Sret

open NativeRustcX64 LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus

public section

theorem add_ofNat (a : BitVec 64) (i j : Nat) :
    a + BitVec.ofNat 64 i + BitVec.ofNat 64 j = a + BitVec.ofNat 64 (i + j) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-- The offset in a block that does not wrap. -/
theorem toNat_off {a : BitVec 64} {n i : Nat} (h : NoWrap a n) (hi : i < n) :
    (a + BitVec.ofNat 64 i).toNat = a.toNat + i := by
  unfold NoWrap at h
  exact ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (by omega)

/-- A window of a range that does not wrap. -/
theorem noWrap_sub {a : BitVec 64} {n o l : Nat} (h : NoWrap a n) (hl : 0 < l) (hle : o + l ≤ n) :
    NoWrap (a + BitVec.ofNat 64 o) l := by
  have := toNat_off h (i := o) (by omega)
  unfold NoWrap at h ⊢
  omega

theorem bytesAt_congr {d d' : DataMem} {a : BitVec 64} {bs : List UInt8} (h : BytesAt d a bs)
    (hs : ∀ i < bs.length, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) : BytesAt d' a bs :=
  fun i hi ↦ (hs i hi).trans (h i hi)

theorem usizeAt_congr {d d' : DataMem} {a : BitVec 64} {n : Nat} (h : UsizeAt d a n)
    (hs : ∀ i < 8, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) : UsizeAt d' a n :=
  ⟨h.1, bytesAt_congr h.2 fun i hi ↦ hs i (by simpa [LeanVM.Protocol.KeccakHash.wordBytes] using hi)⟩

theorem esAt_congr {d d' : DataMem} {a : BitVec 64} {xs : List E} (h : EsAt d a xs)
    (hs : ∀ i < 24 * xs.length, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) : EsAt d' a xs :=
  ⟨h.1, bytesAt_congr h.2 fun i hi ↦ hs i (by rwa [LayoutTables.esBytes_length] at hi)⟩

theorem prodsAt_congr {d d' : DataMem} {a : BitVec 64} {ps : List (Nat × Nat × E)} (h : ProdsAt d a ps)
    (hs : ∀ i < 40 * ps.length, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) :
    ProdsAt d' a ps := by
  refine ⟨h.1, fun i hi ↦ ?_⟩
  obtain ⟨h1, h2, h3⟩ := h.2 i hi
  refine ⟨usizeAt_congr h1 fun j hj ↦ ?_, usizeAt_congr h2 fun j hj ↦ ?_, bytesAt_congr h3 fun j hj ↦ ?_⟩ <;>
    rw [off, add_ofNat]
  · exact hs _ (by omega)
  · exact hs _ (by omega)
  · rw [LayoutTables.E_toBytes_length] at hj
    exact hs _ (by omega)

/-- The products and one more after them. -/
theorem prodsAt_snoc {d : DataMem} {a : BitVec 64} {ps : List (Nat × Nat × E)} {t : Nat × Nat × E}
    (h : ProdsAt d a ps) (hnw : NoWrap a (40 * (ps.length + 1))) (h1 : UsizeAt d (off a (40 * ps.length)) t.1)
    (h2 : UsizeAt d (off a (40 * ps.length + 8)) t.2.1)
    (h3 : BytesAt d (off a (40 * ps.length + 16)) t.2.2.toBytes) : ProdsAt d a (ps ++ [t]) := by
  refine ⟨by simpa using hnw, fun i hi ↦ ?_⟩
  by_cases h' : i < ps.length
  · simpa only [List.getElem_append_left h'] using h.2 i h'
  · obtain rfl : i = ps.length := by simp at hi; omega
    simp only [List.getElem_concat_length]
    exact ⟨h1, h2, h3⟩

variable [Kraken.Labels] {rt : Runtime} {S rsz : Nat} {σ0 σ : RtState} {m0 d : MachineData} {bl : List Blk}

theorem Held.usize (H : Held rt S rsz σ0 m0 bl σ d) {a : BitVec 64} {n : Nat} (h : UsizeAt m0.dmem a n)
    (hr : ∀ i < 8, Rd S rsz σ0 m0 (a + BitVec.ofNat 64 i)) : UsizeAt d.dmem a n :=
  usizeAt_congr h fun i hi ↦ H.same (hr i hi)

theorem Held.esAt (H : Held rt S rsz σ0 m0 bl σ d) {a : BitVec 64} {xs : List E} (h : EsAt m0.dmem a xs)
    (hr : ∀ i < 24 * xs.length, Rd S rsz σ0 m0 (a + BitVec.ofNat 64 i)) : EsAt d.dmem a xs :=
  esAt_congr h fun i hi ↦ H.same (hr i hi)

omit [Kraken.Labels] in
/-- **A load of a word.** -/
theorem load_usize [Kraken.Labels] {env : NativeRustcX64.Sym.Env} {r o n : Nat} {a : BitVec 64} (hb : env.base r = a)
    (h : UsizeAt env.mem0 (off a o) n) : env.load r o 8 = BitVec.ofNat 64 n := by
  refine LayoutTables.load_of_bytes fun i hi ↦ ?_
  rw [hb]
  exact LayoutTables.bytes_of_usizeAt h i hi

end

end ProverAsm.Bus.X64.Sret
