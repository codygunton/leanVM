module

public import ProverX64V3Clmul.Runtime.RealRun.Rows.FinCommonOf

/-!
# The bytes that the two passes write are in `passCov` (`FinG.PassW`)

- `fixFold_good`: each fixup that `fixFold` decodes names a count inside a row of a chunk of the output's tables.
- `fx_chunk`: so each count of `(segOf s j).fx` is inside a chunk `c.rowsR`.
- `passW_cover`: `FinG.PassW q` gives a byte of a region of `passCov`, if the regions do not wrap around.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace ProverX64V3Clmul.Runtime.RealRun.Rows.Fin

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Pool.FinishCall ProverX64V3Clmul.Trace.Append ProverAsm.Statement.TranscriptTier
open ProverAsm.Statement.Commit (off)
open ProverX64V3Clmul.Runtime.RealRun.Rows.Append (Blk wb liveL)

public section

theorem foldl_inv {α β : Type} (f : β → α → β) (I : β → Prop) : ∀ (l : List α) (b : β), I b → (∀ b a, a ∈ l → I b → I (f b a)) → I (l.foldl f b)
  | [], _, hb, _ => hb
  | a :: l, b, hb, h => foldl_inv f I l (f b a) (h b a (List.mem_cons_self ..) hb) fun b a' ha' hb' ↦ h b a' (List.mem_cons_of_mem _ ha') hb'

/-- A count that a decoded fixup names: in row `row % 2^14` of chunk `row / 2^14` of table `t`. -/
def FxGood (tabs : Array (Array (Nat × Nat × BitVec 64))) (x : BitVec 64 × Nat) : Prop :=
  ∃ t row dp len e field, (tabs[t]?).bind (·[row / 2 ^ 14]?) = some (dp, len, e) ∧ row % 2 ^ 14 < len ∧
    ProverAsm.Runtime.FieldOk t field ∧ x.1 = BitVec.ofNat 64 (dp + ProverAsm.Runtime.rowSize t * (row % 2 ^ 14) + ProverAsm.Runtime.countOff t field)

theorem fieldOk_of {t field : Nat} (h : fieldOkB t field = true) : ProverAsm.Runtime.FieldOk t field := by
  unfold ProverAsm.Runtime.FieldOk fieldOkB at *
  by_cases h2 : t = 2
  · simp [h2]
  · by_cases h5 : t = 5
    · simp [h2, h5] at h ⊢; exact h
    · simp [h2, h5] at h ⊢; exact h

theorem fixFold_good (tabs : Array (Array (Nat × Nat × BitVec 64))) (f : Nat → UInt8) (m : Std.HashMap Nat (Nat × Nat)) (n : Nat) :
    ∀ x ∈ (fixFold tabs f m n).1.toList, FxGood tabs x := by
  unfold fixFold
  refine foldl_inv _ (fun st : Array (BitVec 64 × Nat) × Bool × Nat ↦ ∀ x ∈ st.1.toList, FxGood tabs x) _ _ (fun x hx ↦ by simp at hx) ?_
  rintro ⟨fx, pcOk, badF⟩ i - hI
  simp only
  split
  · split
    · rename_i hc
      intro x hx
      rw [Array.toList_push] at hx
      rcases List.mem_append.mp hx with hx | hx
      · exact hI x hx
      · have hx := List.mem_singleton.mp hx
        subst hx
        rw [Bool.and_eq_true, decide_eq_true_eq] at hc
        exact ⟨_, _, _, _, _, _, ‹_›, hc.2, fieldOk_of hc.1, rfl⟩
    · exact hI
  · exact hI

/-! ## From a decoded fixup to a chunk's rows -/

theorem all_idx {t : Nat} {tb : Tbl} (h : Tbl.all[t]? = some tb) : tb.idx = t := by
  unfold Tbl.all at h
  rcases t with _ | _ | _ | _ | _ | _ | t
  all_goals first
    | (simp at h; subst h; rfl)
    | (simp at h)

theorem inRange_sub {a q : BitVec 64} {N X : Nat} (hnw : NoWrap a N) (hX : X + 4 ≤ N) (h : InRange (a + BitVec.ofNat 64 X) 4 q) : InRange a N q := by
  have h1 : a.toNat + X < 2 ^ 64 := by unfold NoWrap at hnw; omega
  have e : (a + BitVec.ofNat 64 X).toNat = a.toNat + X := NativeRustcX64.Sym.toNat_add_ofNat _ _ h1
  have hnw' : NoWrap (a + BitVec.ofNat 64 X) 4 := by
    unfold NoWrap at hnw ⊢
    rw [e]
    omega
  rw [ProverX64V3Clmul.Runtime.inRange_iff hnw', e] at h
  rw [ProverX64V3Clmul.Runtime.inRange_iff hnw]
  omega

section
variable [Kraken.Labels] {s : Stop}

theorem fx_good_chunk {j : Nat} (hj : j < L s) {x : BitVec 64 × Nat} (hg : FxGood (tabsOf s j) x)
    (hnw : ∀ c ∈ chunks s, 0 < c.tb.kind.size * c.cl → NoWrap c.src (c.tb.kind.size * c.cl)) :
    ∃ c ∈ chunks s, ∀ q, InRange x.1 4 q → InRange c.src (c.tb.kind.size * c.cl) q := by
  obtain ⟨t, row, dp, len, e, field, hget, hrow, hfo, hx⟩ := hg
  unfold tabsOf at hget
  rcases hT : Tbl.all[t]? with _ | tb
  · simp [hT, List.getElem?_toArray, List.getElem?_map] at hget
  simp only [hT, List.getElem?_toArray, List.getElem?_map, Option.map_some, Option.bind_some] at hget
  obtain ⟨c, hc, he⟩ := Option.map_eq_some_iff.mp hget
  obtain ⟨hsrc, hcl, -⟩ : dp = c.src.toNat ∧ len = c.cl ∧ e = c.ent := by
    simp only [Prod.mk.injEq] at he
    exact ⟨he.1.symm, he.2.1.symm, he.2.2.symm⟩
  have hcm : c ∈ chunksOfOut s tb j := List.mem_of_getElem? hc
  have hctb : c.tb = tb := by
    unfold chunksOfOut at hcm
    obtain ⟨k, -, rfl⟩ := List.mem_map.mp hcm
    rfl
  have hcs : c ∈ chunks s := List.mem_flatMap.mpr ⟨tb, mem_all tb, List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj, hcm⟩⟩
  have hidx : tb.idx = t := all_idx hT
  have hsz : ProverAsm.Runtime.rowSize t = c.tb.kind.size := by rw [hctb, ← hidx]; exact rowSize_idx tb
  have hoff := countOff_le hfo
  refine ⟨c, hcs, fun q hq ↦ ?_⟩
  subst hcl
  subst hsrc
  have hmul : c.tb.kind.size * (row % 2 ^ 14 + 1) ≤ c.tb.kind.size * c.cl := Nat.mul_le_mul_left _ hrow
  rw [Nat.mul_succ] at hmul
  have hpos : 0 < c.tb.kind.size * c.cl := by
    rw [← hsz]
    refine Nat.mul_pos (by omega) (by omega)
  refine inRange_sub (hnw c hcs hpos) (X := ProverAsm.Runtime.rowSize t * (row % 2 ^ 14) + ProverAsm.Runtime.countOff t field) (by rw [hsz] at hoff ⊢; omega) ?_
  rw [hx] at hq
  rwa [show BitVec.ofNat 64 (c.src.toNat + ProverAsm.Runtime.rowSize t * (row % 2 ^ 14) + ProverAsm.Runtime.countOff t field) =
    c.src + BitVec.ofNat 64 (ProverAsm.Runtime.rowSize t * (row % 2 ^ 14) + ProverAsm.Runtime.countOff t field) by
      rw [Nat.add_assoc, BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]] at hq

theorem segOf_fx {j : Nat} {x : BitVec 64 × Nat} (hx : x ∈ (segOf s j).fx.toList) : FxGood (tabsOf s j) x := by
  unfold segOf at hx
  dsimp only at hx
  split at hx
  · simp at hx
  · split at hx
    · simp at hx
    · simp at hx
    · simp only at hx
      exact fixFold_good _ _ _ _ x hx

variable {Rc : Rec}

theorem finOf_fx (k : Nat) : (finOf Rc s).fx k = (segOf s k).fx.toList := rfl

/-- **`passCov` covers `PassW`**, if the regions that the passes write do not wrap around. -/
theorem passW_cover (hnw : ∀ r ∈ passCov s (chunks s), 0 < r.2 → NoWrap r.1 r.2) {q : BitVec 64} (hP : (finOf Rc s).PassW q) :
    InRegions (passCov s (chunks s)) q := by
  have hnwc : ∀ c ∈ chunks s, 0 < c.tb.kind.size * c.cl → NoWrap c.src (c.tb.kind.size * c.cl) := fun c hc ↦
    hnw c.rowsR (List.mem_append_left _ (List.mem_map.mpr ⟨c, hc, rfl⟩))
  rcases hP with ⟨k, hk, x, hx, hxq⟩ | ⟨j, hj, qq, -, hqq, hreg⟩
  · rw [finOf_fx] at hx
    obtain ⟨c, hcs, hc⟩ := fx_good_chunk (s := s) (j := k) hk (segOf_fx hx) hnwc
    exact ⟨c.rowsR, List.mem_append_left _ (List.mem_map.mpr ⟨c, hcs, rfl⟩), hc q hxq⟩
  · obtain ⟨hq1, hq2⟩ := hreg
    have hj' : j < P s := hj
    have hq1' : qq < L s + 1 := hq1
    have hq2' : InRange ((if qq = 0 then tot s else seg s (qq - 1)) + BitVec.ofNat 64 (4 * j)) 4 q := hq2
    by_cases h0 : qq = 0
    · simp only [h0, ↓reduceIte] at hq2'
      have hmem : (tot s, 4 * P s) ∈ passCov s (chunks s) := List.mem_append_right _ (List.mem_cons_self ..)
      exact ⟨_, hmem, inRange_sub (hnw _ hmem (by show 0 < 4 * P s; omega)) (by show 4 * j + 4 ≤ 4 * P s; omega) hq2'⟩
    · simp only [h0, ↓reduceIte] at hq2'
      have hmem : (seg s (qq - 1), 4 * P s) ∈ passCov s (chunks s) :=
        List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨qq - 1, List.mem_range.mpr (by omega), rfl⟩))
      exact ⟨_, hmem, inRange_sub (hnw _ hmem (by show 0 < 4 * P s; omega)) (by show 4 * j + 4 ≤ 4 * P s; omega) hq2'⟩

end

end

end ProverX64V3Clmul.Runtime.RealRun.Rows.Fin
