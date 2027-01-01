module

public import ProverAsm.P02CertSrc.FrozenP02
public import ProverAsm.P02CertSrc.P02Fixed
import ProverAsm.Heavy

/-!
# `h_places`: the frozen `LinkedPlaces` from the certificate's `placesOld`

`linkedPlaces_of_nat`: the four fields of `Frozen.LinkedPlaces`, on a host that gives each label of the layout `Int64.ofNat a`, follow from `PlacesNat` on the held lists (`proverRelro = pinnedRelro ++ pinnedTargets`, `proverData = pinnedData`).
`places_of_facts` is that, in main's host, for `LinkedFileFacts.placesOld`.
-/

namespace ProverAsm.P02CertSrc

open NativeRustc.Binary.Elf64 NativeRustc.Binary.X64 NativeRustc.ElfWitness NativeRustcX64 NativeRustcX64.BinaryBridge ProverAsm.Runtime ProverAsm.Runtime.X64
open ProverAsm.Statement.X64 ProverAsm.Contract.Prove.EntryImage ProverX64V3Clmul.Execute.ExecOnce

@[expose] public section

/-- A difference that fits in 32 signed bits is its own sign extension. -/
theorem signExtend_of_small (d : BitVec 64) (h : d.toNat < 2 ^ 31 ∨ 2 ^ 64 - 2 ^ 31 ≤ d.toNat) : (d.setWidth 32).signExtend 64 = d := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend_of_le (by omega), BitVec.toInt_setWidth, BitVec.toInt_eq_toNat_cond]
  have := d.isLt
  simp only [Int.bmod_def]
  split <;> split <;> omega

theorem toNat_i64 {a : Nat} (h : a < 2 ^ 64) : (Int64.ofNat a).toBitVec.toNat = a := by
  show (BitVec.ofNat 64 a).toNat = a
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt h

theorem tableAlignOld_eq : tableAlignOld = OldElf.tableAlign := rfl

/-- **`h_places`**, for any host that labels the layout's addresses `Int64.ofNat a`. -/
theorem linkedPlaces_of_nat [Kraken.Labels] {A : Label → Option Nat}
    (hlab : ∀ l a, A l = some a → Kraken.label! l = Int64.ofNat a) (hA : ∀ l a, A l = some a → a < 2 ^ 64)
    (h : PlacesNat A (pinnedRelro ++ pinnedTargets) pinnedData) : Frozen.LinkedPlaces where
  near t ht l hl := by
    obtain ⟨a, b, ha, hb, hd⟩ := h.near t ht l hl
    rw [hlab l a ha, hlab t.1 b hb]
    have ha' := hA l a ha
    have hb' := hA t.1 b hb
    apply signExtend_of_small
    have e : ((Int64.ofNat a).toBitVec - (Int64.ofNat b).toBitVec).toNat = (a + 2 ^ 64 - b) % 2 ^ 64 := by
      rw [BitVec.toNat_sub, toNat_i64 ha', toNat_i64 hb']
      congr 1
      omega
    rw [e]
    exact hd
  placed t ht := by
    obtain ⟨a, ha, h0, h1, h2⟩ := h.placed t ht
    rw [hlab t.1 a ha]
    rw [toNat_i64 (by omega)]
    exact ⟨h0, h1, h2⟩
  apart t ht t' ht' hne := by
    obtain ⟨a, a', ha, ha', hh⟩ := h.apart t ht t' ht' hne
    rw [hlab t.1 a ha, hlab t'.1 a' ha']
    have e1 := hA t.1 a ha
    have e2 := hA t'.1 a' ha'
    simp only [Apart, toNat_i64 e1, toNat_i64 e2]
    exact hh
  statics t ht := by
    obtain ⟨a, ha, h0⟩ := h.statics t ht
    rw [hlab t.1 a ha]
    have := hA t.1 a ha
    rw [toNat_i64 this]
    exact h0

variable {bs : ByteArray} {fs : List FnAt} {ts : List TabAt} {Xs : List (FlatSec Instr ConstExpr)} {k top : Nat}

/-- **`h_places` in main's host.** -/
theorem places_of_facts (F : LinkedFileFacts bs fs ts Xs k top) {Lb Rf tp} (hX : (layOf fs ts).structuralOkExt (specOf fs ts) Xs = true) :
    letI : _root_.Host := mkX64HostExt (specOf fs ts) (layOf fs ts) Xs hX Lb Rf tp
    Frozen.LinkedPlaces := by
  let host : _root_.Host := mkX64HostExt (specOf fs ts) (layOf fs ts) Xs hX Lb Rf tp
  exact linkedPlaces_of_nat (fun l a h ↦ Kraken.Labels.label!_of_label? (label_of_layout hX l a h)) (fun _ _ h ↦ (layoutAddr_at h).2) F.placesOld

end

end ProverAsm.P02CertSrc
