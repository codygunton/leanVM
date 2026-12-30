import ProverAsm.Wave0.Cert.Gen.Lk00
import ProverAsm.Wave0.Cert.Gen.Lk01
import ProverAsm.Wave0.Cert.Gen.Lk02
import ProverAsm.Wave0.Cert.Gen.Lk03
import ProverAsm.Wave0.Cert.Gen.Lk04
import ProverAsm.Wave0.Cert.Gen.Lk05
import ProverAsm.Wave0.Cert.Gen.Lk06
import ProverAsm.Wave0.Cert.Gen.Lk07
import ProverAsm.Wave0.Cert.Gen.Lk08
import ProverAsm.Wave0.Cert.Gen.Lk09
import ProverAsm.Wave0.Cert.Gen.Lk10
import ProverAsm.Wave0.Cert.Gen.Lk11
import ProverAsm.Wave0.Cert.Gen.Lk12
import ProverAsm.Wave0.Cert.Gen.Lk13
import ProverAsm.Wave0.Cert.Gen.Lk14
import ProverAsm.Wave0.Cert.Gen.Lk15
import ProverAsm.Wave0.Cert.Gen.Lk16
import ProverAsm.Wave0.Cert.Gen.Lk17
import ProverAsm.Wave0.Cert.Gen.Lk18
import ProverAsm.Wave0.Cert.Gen.Lk19
import ProverAsm.Wave0.Cert.Gen.Lk20
import ProverAsm.Wave0.Cert.Gen.Lk21
import ProverAsm.Wave0.Cert.Gen.Lk22
import ProverAsm.Wave0.Cert.Gen.Lk23
import ProverAsm.Wave0.Cert.Gen.Lk24
import ProverAsm.Wave0.Cert.Gen.Lk25
import ProverAsm.Wave0.Cert.Gen.Lk26

/-! Written by `w0-cert/gen.py`; do not edit. All the functions: the groups are the checker's own list. Depends on the pinned lists. -/

namespace Wave0.Cert

open Wave0.Host

#kernel_eq grp_all : (pinnedSpec.codeFns.zip lay0.codeAddrs).zip lay0.instrSizes =
  grp_0 ++ (grp_1 ++ (grp_2 ++ (grp_3 ++ (grp_4 ++ (grp_5 ++ (grp_6 ++ (grp_7 ++ (grp_8 ++ (grp_9 ++ (grp_10 ++ (grp_11 ++ (grp_12 ++ (grp_13 ++ (grp_14 ++ (grp_15 ++ (grp_16 ++ (grp_17 ++ (grp_18 ++ (grp_19 ++ (grp_20 ++ (grp_21 ++ (grp_22 ++ (grp_23 ++ (grp_24 ++ (grp_25 ++ (grp_26))))))))))))))))))))))))))

theorem blk_join {xs ys : List FnX} {i j k m n : Nat} (h : ∃ d, Nat.ble d m = true ∧ Blk xs i j d)
    (h' : ∃ d, Nat.ble d n = true ∧ Blk ys j k d) : ∃ d, Nat.ble d (m + n) = true ∧ Blk (xs ++ ys) i k d := by
  obtain ⟨d, hd, h⟩ := h
  obtain ⟨e, he, h'⟩ := h'
  exact ⟨d + e, Nat.ble_eq.mpr (Nat.add_le_add (Nat.ble_eq.mp hd) (Nat.ble_eq.mp he)), Block.append h h'⟩

theorem blk_all : ∃ d, Nat.ble d 540000 = true ∧
    Blk ((pinnedSpec.codeFns.zip lay0.codeAddrs).zip lay0.instrSizes) 0 23035 d := by
  rw [grp_all]
  exact blk_join blk_0 (blk_join blk_1 (blk_join blk_2 (blk_join blk_3 (blk_join blk_4 (blk_join blk_5 (blk_join blk_6 (blk_join blk_7 (blk_join blk_8 (blk_join blk_9 (blk_join blk_10 (blk_join blk_11 (blk_join blk_12 (blk_join blk_13 (blk_join blk_14 (blk_join blk_15 (blk_join blk_16 (blk_join blk_17 (blk_join blk_18 (blk_join blk_19 (blk_join blk_20 (blk_join blk_21 (blk_join blk_22 (blk_join blk_23 (blk_join blk_24 (blk_join blk_25 blk_26)))))))))))))))))))))))))

#print axioms blk_all

end Wave0.Cert
