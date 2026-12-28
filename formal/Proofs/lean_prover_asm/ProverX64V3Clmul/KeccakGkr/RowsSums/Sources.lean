module

public import ProverX64V3Clmul.KeccakGkr.RowsSums.Job

/-!
# `rows_and_sums`' two row closures read only their bytes

`pairsSrc_local`, `openSrc_local`: what memory holds for a row closure depends only on the bytes it reads, which are mapped (`RowSrc.Local`).
-/

namespace ProverX64V3Clmul.KeccakGkr.RowsSums

open NativeRustcX64 ProverAsm.Runtime ProverAsm.FieldE

public section

theorem pairsSrc_local (cl pv pp cp : BitVec 64) (P n : Nat) (pairs : ℕ → Row) (c : F192) : (pairsSrc cl pv pp cp P n pairs c).Local := by
  constructor
  · rintro d d' h ⟨h1, h2, h4, h5, h6, n1, n2, n3, n4⟩
    have n3' := n3
    unfold NoWrap at n3'
    refine ⟨wordsAt_congr (fun q hq ↦ h q (.inl hq)) (by decide) h1, wordsAt_congr (fun q hq ↦ h q (.inr (.inl hq))) (by decide) h2, fun j hj i hi b hb ↦ ?_,
      f192sAt_congr (fun q hq ↦ h q (.inr (.inr (.inr hq)))) (by decide) h5, h6, n1, n2, n3, n4⟩
    refine (h _ (.inr (.inr (.inl ?_)))).trans (h4 j hj i hi b hb)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact inRange_ofNat (by omega) (by omega)
  · rintro d ⟨h1, h2, h4, h5, -⟩ q (hq | hq | hq | hq)
    · exact wordsAt_mapped h1 hq
    · exact wordsAt_mapped h2 hq
    · have hq' : (q - pp).toNat < 96 * P := hq
      have := h4 ((q - pp).toNat / 96) (by omega) ((q - pp).toNat % 96 / 24) (by omega) ((q - pp).toNat % 24) (by omega)
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 96 * ((q - pp).toNat / 96) + (24 * ((q - pp).toNat % 96 / 24) + (q - pp).toNat % 24) =
        (q - pp).toNat by omega, BarFix.at_off] at this
      rw [this]
      rfl
    · exact f192sAt_mapped h5 hq

theorem openSrc_local (A : OpenAddrs) (n : Nat) (I : OpenIn) : (openSrc A n I).Local := by
  constructor
  · rintro d d' h ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, c1, c2, c3, c4, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11⟩
    have b8 := n8; have b9 := n9; have b10 := n10; have b11 := n11
    unfold NoWrap at b8 b9 b10 b11
    refine ⟨wordsAt_congr (fun q hq ↦ h q (.inl hq)) (by decide) h1, wordsAt_congr (fun q hq ↦ h q (.inr (.inr (.inl hq)))) (by decide) h2,
      wordsAt_congr (fun q hq ↦ h q (.inr (.inr (.inr (.inl hq))))) (by decide) h3,
      wordsAt_congr (fun q hq ↦ h q (.inr (.inr (.inr (.inr (.inl hq)))))) (by decide) h4,
      wordsAt_congr (fun q hq ↦ h q (.inr (.inr (.inr (.inr (.inr (.inl hq))))))) (by decide) h5,
      f192sAt_congr (fun q hq ↦ h q (.inr (.inl hq))) (by decide) h6,
      f192sAt_congr (fun q hq ↦ h q (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl hq))))))))) (by omega) h7,
      f192sAt_congr (fun q hq ↦ h q (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl hq)))))))))) (by omega) h8,
      f192sAt_congr (fun q hq ↦ h q (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl hq))))))))))) (by omega) h9,
      f192sAt_congr (fun q hq ↦ h q (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (by
        rwa [show 24 * (2 * A.sumsN) = 48 * A.sumsN by omega] at hq))))))))))) ) (by omega) h10,
      f192sAt_congr (fun q hq ↦ h q (.inr (.inr (.inr (.inr (.inr (.inr (.inl hq)))))))) (by decide) h11,
      c1, c2, c3, c4, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11⟩
  · rintro d ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, -⟩ q (hq | hq | hq | hq | hq | hq | hq | hq | hq | hq | hq)
    · exact wordsAt_mapped h1 hq
    · exact f192sAt_mapped h6 hq
    · exact wordsAt_mapped h2 hq
    · exact wordsAt_mapped h3 hq
    · exact wordsAt_mapped h4 hq
    · exact wordsAt_mapped h5 hq
    · exact f192sAt_mapped h11 hq
    · exact f192sAt_mapped h7 hq
    · exact f192sAt_mapped h8 hq
    · exact f192sAt_mapped h9 hq
    · exact f192sAt_mapped h10 (by rwa [show 24 * (2 * A.sumsN) = 48 * A.sumsN by omega])

#guard_axioms pairsSrc_local
#guard_axioms openSrc_local

end

end ProverX64V3Clmul.KeccakGkr.RowsSums
