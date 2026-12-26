module

public import ProverAsm.Layout.X64.Build.Win5
public import ProverAsm.Layout.X64.Build.S4Fills

/-!
# `g_powers`' block is none of S2's

`g_powers`' buffer (ghost 22, `8 n` bytes, `n` ghost 26) holds `g^0, g^1, …` (`GPowAt`, `g = x`, the lane `2`). It is
not the output words' `Vec`s' block (ghost 98, 864 bytes) nor the input words' (ghost 99, 648): word `1` of those is
the first `Vec`'s buffer address, a multiple of `8`, and `g`'s lane is `2`. Nor is it the windows' block (ghost 173):
words `1` and `3` of that are the lengths of windows `0` and `1`, both the memory's (`Win5`), and `g`'s and `g^3`'s
lanes `2` and `8` differ (`gpow_ne3`).

`apart_of_bytes`: two ranges sharing no byte are `Apart`.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Model.Witness.Columns (Win gPowers)
open LeanVM.Parameters (K g)

@[expose] public section

/-- **Two ranges sharing no byte are apart**, both nonempty and not wrapping. -/
theorem apart_of_bytes {b b2 : BitVec 64} {n n2 : Nat} (hn : 0 < n) (hn2 : 0 < n2) (hnw : NoWrap b n)
    (hnw2 : NoWrap b2 n2) (h : ∀ q, InRange b n q → InRange b2 n2 q → False) : Apart b n b2 n2 := by
  by_contra hap
  obtain ⟨q, h1, h2⟩ := common_of_not_apart hn hn2 hap
  exact h q ((inRange_iff hnw).mpr h1) ((inRange_iff hnw2).mpr h2)

/-- **Two ranges sharing no byte are apart**, the first nonempty, the second `Solid`, neither wrapping. -/
theorem apart_of_solid {b b2 : BitVec 64} {n n2 : Nat} (hn : 0 < n) (hn2 : Solid b2 n2) (hnw : NoWrap b n)
    (hnw2 : NoWrap b2 n2) (h : ∀ q, InRange b n q → InRange b2 n2 q → False) : Apart b n b2 n2 := by
  rcases hn2 with hn2 | ⟨rfl, rfl⟩
  · exact apart_of_bytes hn hn2 hnw hnw2 h
  · exact apart_nil' b n

/-- Word `k` of `K`s in memory is a `usize`, its lane. -/
theorem usize_of_ks {d : DataMem} {a : BitVec 64} {xs : List K} (h : KsAt d a xs) {k : Nat}
    (hk : k < xs.length) : UsizeAt d (off a (8 * k)) xs[k].lane.toNat := by
  have hs := KsAt.slot h hk
  refine ⟨xs[k].lane.toNat_lt_size, fun i hi => ?_⟩
  have := hs.2 i (by simpa [K.toBytes, LeanVM.Protocol.KeccakHash.wordBytes] using hi)
  simpa [K.toBytes, UInt64.ofNat_toNat] using this

/-- Two `usize`s at one address are equal. -/
theorem usize_uniq {d : DataMem} {a : BitVec 64} {x y : Nat} (hx : UsizeAt d a x) (hy : UsizeAt d a y) : x = y :=
  (ProverAsm.Bus.X64.wordAt_of_usizeAt hx).2.symm.trans (ProverAsm.Bus.X64.wordAt_of_usizeAt hy).2

/-- Power `k` of `g` among `gPowers n`. -/
theorem gPowers_get {n k : Nat} (hk : k < n) :
    ∃ h : k < (gPowers n).toList.length, (gPowers n).toList[k] = g ^ k :=
  ⟨by simpa [gPowers] using hk, by simp [gPowers]⟩

theorem g1_lane : (g ^ 1).lane.toNat = 2 := by decide +kernel

theorem g3_lane : (g ^ 3).lane.toNat = 8 := by decide +kernel

/-- **`g_powers`' block is none of S2's three**: not the output or input words' `Vec`s (word `1` an aligned buffer
address, `g`'s lane `2`), not the windows (words `1` and `3` two windows' equal lengths, `g`'s and `g^3`'s lanes
differ). -/
theorem gpow_ne3 {a : BuildArgs} {M : Model4} {g' : Nat → BitVec 64} {d : MachineData} (hX : X4D a M g' d)
    (hWa : WinsAt d.dmem (g' 173) M.ba M.wins) (h5 : Win5 a M g') :
    (g' 22, 8 * (g' 26).toNat) ≠ (g' 98, 864) ∧ (g' 22, 8 * (g' 26).toNat) ≠ (g' 99, 648) ∧
      (g' 22, 8 * (g' 26).toNat) ≠ (g' 173, 16 * nCols) := by
  obtain ⟨⟨h26, hks⟩, ⟨-, -, hw, hv⟩, -, -⟩ := hX
  have word : ∀ k, k < a.run.span → UsizeAt d.dmem (off (g' 22) (8 * k)) (g ^ k).lane.toNat := fun k hk => by
    obtain ⟨hl, he⟩ := gPowers_get (n := a.run.span) hk
    have := usize_of_ks hks hl
    rwa [he] at this
  have vec : ∀ {base ptr : BitVec 64} {len : Nat}, VecAt d.dmem (off base 0) ptr len → base = g' 22 →
      1 < a.run.span → False := fun {base} {_ptr} {_len} hV hb hs => by
    obtain ⟨-, -, h8, -, -, -, -, hal⟩ := hV
    have h1 := word 1 hs
    rw [show off (off base 0) 8 = off (g' 22) (8 * 1) by rw [hb]; simp [off]] at h8
    have := usize_uniq h8 h1
    rw [g1_lane] at this
    omega
  refine ⟨fun he => ?_, fun he => ?_, fun he => ?_⟩
  · obtain ⟨h1, h2⟩ := Prod.mk.inj he
    exact vec (hw 0 (by decide)) h1.symm (by omega)
  · obtain ⟨h1, h2⟩ := Prod.mk.inj he
    exact vec (hv 0 (by decide)) h1.symm (by omega)
  · obtain ⟨h1, h2⟩ := Prod.mk.inj he
    have hs : 3 < a.run.span := by unfold nCols at h2; omega
    obtain ⟨hsz, hwa⟩ := hWa
    have hc : ∀ c, c < 2 → c < M.wins.size := fun c hc => by rw [hsz]; unfold nCols; omega
    have l0 := (hwa 0 (hc 0 (by decide))).1
    have l1 := (hwa 1 (hc 1 (by decide))).1
    rw [← h1, show 16 * 0 + 8 = 8 * 1 from rfl] at l0
    rw [← h1, show 16 * 1 + 8 = 8 * 3 from rfl] at l1
    have e0 := usize_uniq l0 (word 1 (by omega))
    have e1 := usize_uniq l1 (word 3 hs)
    have w0 := (h5 0 (by decide)).1
    have w1 := (h5 1 (by decide)).1
    have g0 : M.wins.getD 0 Win.empty = M.wins[0]'(hc 0 (by decide)) := by
      simp [Array.getD, hc 0 (by decide)]
    have g1 : M.wins.getD 1 Win.empty = M.wins[1]'(hc 1 (by decide)) := by
      simp [Array.getD, hc 1 (by decide)]
    rw [g0] at w0
    rw [g1] at w1
    rw [g1_lane] at e0
    rw [g3_lane] at e1
    omega

end

end ProverAsm.Layout.X64.Build
