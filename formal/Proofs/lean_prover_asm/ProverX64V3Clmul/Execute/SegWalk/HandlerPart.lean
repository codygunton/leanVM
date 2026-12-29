module

public import ProverX64V3Clmul.Execute.SegWalk.Callees

/-!
# Part of `Handler` (x86-64)

Declarations of `ProverX64V3Clmul.Execute.SegWalk.Handler`:
`SitesAt.of_foot`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier

@[expose] public section

/-- **The program's sites hold in every memory that agrees on their bytes.** -/
theorem SitesAt.of_foot {d d' : DataMem} {p : BitVec 64} (hs : SitesAt d p)
    (he : ∀ q, sitesFoot d p q → d'.get? q = d.get? q) : SitesAt d' p := by
  obtain ⟨fp, fl, lp, ll, hfp, hfl, hlp, hll, hmh, hnh, hmf, hnf, hml, hnl, hn⟩ := hs
  have hdr : ∀ {o : Nat}, o + 8 ≤ 40 → ∀ j < 8,
      d'.get? (p + BitVec.ofNat 64 (32 + o) + BitVec.ofNat 64 j) =
        d.get? (p + BitVec.ofNat 64 (32 + o) + BitVec.ofNat 64 j) :=
    fun ho j hj ↦ by rw [sites_hdr_off p rfl]; exact he _ (.inl ⟨_, by omega, rfl⟩)
  have foot : ∀ {q}, ((∃ j < 32 * fl, q = BitVec.ofNat 64 fp + BitVec.ofNat 64 j) ∨
      (∃ j < 4 * ll, q = BitVec.ofNat 64 lp + BitVec.ofNat 64 j) ∨
      ∃ i < fl, (∃ j < 8, q = BitVec.ofNat 64 (fp + 32 * i + 8) + BitVec.ofNat 64 j) ∨
        (∃ j < 8, q = BitVec.ofNat 64 (fp + 32 * i + 16) + BitVec.ofNat 64 j) ∨
        ∃ sp sl : Nat, WordAt d (BitVec.ofNat 64 (fp + 32 * i + 8)) 8 sp ∧
          WordAt d (BitVec.ofNat 64 (fp + 32 * i + 16)) 8 sl ∧
          ∃ j < sl, q = BitVec.ofNat 64 sp + BitVec.ofNat 64 j) → d'.get? q = d.get? q :=
    fun h ↦ he _ (.inr ⟨fp, fl, lp, ll, hfp, hfl, hlp, hll, h⟩)
  have mapped : ∀ {a : BitVec 64} {n : Nat}, Mapped d a n →
      (∀ j < n, d'.get? (a + BitVec.ofNat 64 j) = d.get? (a + BitVec.ofNat 64 j)) →
      Mapped d' a n :=
    fun hm he j hj ↦ by rw [he j hj]; exact hm j hj
  refine ⟨fp, fl, lp, ll, hfp.of_agree (hdr (o := 0) (by omega)),
    hfl.of_agree (hdr (o := 8) (by omega)), hlp.of_agree (hdr (o := 24) (by omega)),
    hll.of_agree (hdr (o := 32) (by omega)),
    mapped hmh fun j hj ↦ he _ (.inl ⟨j, hj, rfl⟩), hnh,
    mapped hmf fun j hj ↦ foot (.inl ⟨j, hj, rfl⟩), hnf,
    mapped hml fun j hj ↦ foot (.inr (.inl ⟨j, hj, rfl⟩)), hnl, fun i hi ↦ ?_⟩
  obtain ⟨sp, sl, hsp, hsl, hlt, hm, hnw⟩ := hn i hi
  exact ⟨sp, sl, hsp.of_agree fun j hj ↦ foot (.inr (.inr ⟨i, hi, .inl ⟨j, hj, rfl⟩⟩)),
    hsl.of_agree fun j hj ↦ foot (.inr (.inr ⟨i, hi, .inr (.inl ⟨j, hj, rfl⟩)⟩)), hlt,
    mapped hm fun j hj ↦ foot (.inr (.inr ⟨i, hi, .inr (.inr ⟨sp, sl, hsp, hsl, j, hj, rfl⟩)⟩)),
    hnw⟩

end

end ProverX64V3Clmul.Execute.SegWalk
