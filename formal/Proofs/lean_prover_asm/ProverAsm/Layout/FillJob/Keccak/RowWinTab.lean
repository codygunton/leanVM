module

public import ProverAsm.Layout.FillJob.Keccak.RowConst
import ProverAsm.Heavy

/-!
# `KECCAK`'s rows: the windows' words are their tables' bytes

`winWs_ok`: the windows' words (`winWs`) are the read-only tables' (`cstOk`), checked in one pass over each table
(`cstRun`).
-/

namespace ProverAsm.Layout.FillJob.Keccak

open NativeRustcX64 NativeRustcX64.Sym

@[expose] public section

/-- The words `ws` of region `r`, from offset `o`, are the bytes `bs`, `8` a word. -/
def cstRun (r : Nat) : Nat → List Write → List UInt8 → Bool
  | _, [], _ => true
  | o, w :: ws, b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: bs => Nat.beq w.r r && Nat.beq w.off o && Nat.beq w.n 8
      &&
    (match w.v with
      | .lit n => [b0, b1, b2, b3, b4, b5, b6, b7] == (List.range 8).map (Sym.byteOf (BitVec.ofNat 64 n))
      | _ => false) && cstRun r (o + 8) ws bs
  | _, _, _ => false

end

public section

/-- A word's test in `cstOk`. -/
theorem cstRun_ok {r : Nat} (h7 : 7 ≤ r) (h21 : r < 21) : ∀ {ws : List Write} {o : Nat} {bs : List UInt8},
    cstRun r o ws bs = true → bs = (cstTab r).2.drop o → cstOk ws = true
  | [], _, _, _, _ => rfl
  | w :: ws, o, b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: bs, h, hb => by
    simp only [cstRun, Bool.and_eq_true, Nat.beq_eq] at h
    obtain ⟨⟨⟨⟨hr, ho⟩, hn⟩, hv⟩, h⟩ := h
    have hrest := cstRun_ok h7 h21 h (by
      rw [show o + 8 = o + 8 from rfl, ← List.drop_drop, ← hb]
      rfl)
    unfold cstOk at hrest ⊢
    rw [List.all_cons, hrest, Bool.and_true, hr, ho, hn]
    split at hv
    · rename_i n hvn
      simp only [h7, h21, decide_true, Bool.true_and, hvn]
      refine List.all_eq_true.mpr fun i hi => ?_
      have hi := List.mem_range.mp hi
      have e : (cstTab r).2[o + i]? = ((List.range 8).map (Sym.byteOf (BitVec.ofNat 64 n)))[i]? := by
        rw [← beq_iff_eq.mp hv, ← List.getElem?_drop, ← hb]
        rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 by omega) with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      rw [e]
      simp [hi]
    · cases hv

theorem cstOk_append {a b : List Write} (ha : cstOk a = true) (hb : cstOk b = true) : cstOk (a ++ b) = true := by
  unfold cstOk at ha hb ⊢
  rw [List.all_append, ha, hb]
  rfl

theorem win7_ok : cstRun 7 0 (winWs.take 243) (cstTab 7).2 = true := by decide +kernel
theorem win8_ok : cstRun 8 0 (winWs.drop 243) (cstTab 8).2 = true := by decide +kernel

/-- **The windows' words are their tables'.** -/
theorem winWs_ok : cstOk winWs = true := by
  rw [← List.take_append_drop 243 winWs]
  exact cstOk_append (cstRun_ok (by decide) (by decide) win7_ok rfl) (cstRun_ok (by decide) (by decide) win8_ok rfl)

end

end ProverAsm.Layout.FillJob.Keccak
