module

public import ProverX64V3Clmul.Runtime.RealRun.Rows.FinPassOf

/-!
# `FinBytes.pcKeep`: no pass writes a source row's pc

A fixup's count is in no pc (`fixFold`'s `pcOk`), and it is in one row of one chunk; the chunks are apart. The counts pass writes
none of the rows (`cntR` is apart from the chunks' rows).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace ProverX64V3Clmul.Runtime.RealRun.Rows.Fin

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Pool.FinishCall ProverX64V3Clmul.Trace.Append ProverAsm.Statement.TranscriptTier
open ProverAsm.Statement.Commit (off)
open ProverX64V3Clmul.Runtime.RealRun.Rows.Append (Blk wb liveL)

public section

/-- A count that a decoded fixup names, with the fixups' pc test. -/
def FxPc (tabs : Array (Array (Nat × Nat × BitVec 64))) (x : BitVec 64 × Nat) : Prop :=
  ∃ t row dp len e field, (tabs[t]?).bind (·[row / 2 ^ 14]?) = some (dp, len, e) ∧ row % 2 ^ 14 < len ∧
    ProverAsm.Runtime.FieldOk t field ∧ x.1 = BitVec.ofNat 64 (dp + ProverAsm.Runtime.rowSize t * (row % 2 ^ 14) + ProverAsm.Runtime.countOff t field) ∧
    (ProverAsm.Runtime.countOff t field + 4 ≤ (if t = 5 then 160 else 0) ∨ (if t = 5 then 160 else 0) + 4 ≤ ProverAsm.Runtime.countOff t field)

theorem fixFold_pc (tabs : Array (Array (Nat × Nat × BitVec 64))) (f : Nat → UInt8) (m : Std.HashMap Nat (Nat × Nat)) (n : Nat) :
    (fixFold tabs f m n).2.1 = true → ∀ x ∈ (fixFold tabs f m n).1.toList, FxPc tabs x := by
  unfold fixFold
  refine foldl_inv _ (fun st : Array (BitVec 64 × Nat) × Bool × Nat ↦ st.2.1 = true → ∀ x ∈ st.1.toList, FxPc tabs x) _ _ (fun _ x hx ↦ by simp at hx) ?_
  rintro ⟨fx, pcOk, badF⟩ i - hI
  simp only
  split
  · split
    · rename_i hc
      intro hpc x hx
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hpc
      rw [Array.toList_push] at hx
      rcases List.mem_append.mp hx with hx | hx
      · exact hI hpc.1 x hx
      · have hx := List.mem_singleton.mp hx
        subst hx
        rw [Bool.and_eq_true, decide_eq_true_eq] at hc
        exact ⟨_, _, _, _, _, _, ‹_›, hc.2, fieldOk_of hc.1, rfl, hpc.2⟩
    · exact hI
  · exact hI

section
variable [Kraken.Labels] {s : Stop}

theorem segOf_pc {j : Nat} (h : (segOf s j).pcOk = true) {x : BitVec 64 × Nat} (hx : x ∈ (segOf s j).fx.toList) : FxPc (tabsOf s j) x := by
  revert h hx
  unfold segOf
  split
  · simp
  · split
    · simp
    · simp
    · exact fixFold_pc _ _ _ _

theorem pc_idx (tb : Tbl) : (if tb.idx = 5 then 160 else 0) = tb.kind.pcOff := by cases tb <;> rfl

theorem pc_size (tb : Tbl) : tb.kind.pcOff + 4 ≤ tb.kind.size ∧ 0 < tb.kind.size := by cases tb <;> decide

/-- A nonempty region of the second list of `sepB` does not wrap around. -/
theorem sepB_nw_right {rs ts : List Blk} (h : sepB rs ts = true) {t : Blk} (ht : t ∈ ts) (hp : 0 < t.2) : NoWrap t.1 t.2 := by
  obtain ⟨i1, -⟩ := sepGo_of h
  have m : (t, false) ∈ ((rs.map (·, true) ++ ts.map (·, false)).filter fun x ↦ decide (0 < x.1.2)).mergeSort fun x y ↦ decide (x.1.1.toNat ≤ y.1.1.toNat) :=
    (List.mergeSort_perm _ _).mem_iff.mpr (List.mem_filter.mpr ⟨List.mem_append_right _ (List.mem_map.mpr ⟨t, ht, rfl⟩), decide_eq_true hp⟩)
  exact noWrap_of (i1 _ m).1

/-- A region of the first list of `sepB` does not wrap around. -/
theorem sepB_nw_left {rs ts : List Blk} (h : sepB rs ts = true) {t : Blk} (ht : t ∈ rs) (hp : 0 < t.2) : NoWrap t.1 t.2 := by
  obtain ⟨i1, -⟩ := sepGo_of h
  have m : (t, true) ∈ ((rs.map (·, true) ++ ts.map (·, false)).filter fun x ↦ decide (0 < x.1.2)).mergeSort fun x y ↦ decide (x.1.1.toNat ≤ y.1.1.toNat) :=
    (List.mergeSort_perm _ _).mem_iff.mpr (List.mem_filter.mpr ⟨List.mem_append_left _ (List.mem_map.mpr ⟨t, ht, rfl⟩), decide_eq_true hp⟩)
  exact noWrap_of (i1 _ m).1

/-- A decoded fixup with the pc test: a count inside a row of a chunk, off the row's pc. -/
theorem fx_pc_chunk {j : Nat} (hj : j < L s) {x : BitVec 64 × Nat} (hg : FxPc (tabsOf s j) x) :
    ∃ c ∈ chunks s, ∃ r < c.cl, ∃ o, o + 4 ≤ c.tb.kind.size ∧ x.1 = BitVec.ofNat 64 (c.src.toNat + c.tb.kind.size * r + o) ∧
      (o + 4 ≤ c.tb.kind.pcOff ∨ c.tb.kind.pcOff + 4 ≤ o) := by
  obtain ⟨t, row, dp, len, e, field, hget, hrow, hfo, hx, hpc⟩ := hg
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
  have hpcE : (if t = 5 then 160 else 0) = c.tb.kind.pcOff := by rw [hctb, ← hidx]; exact pc_idx tb
  have hoff := countOff_le hfo
  rw [hpcE] at hpc
  refine ⟨c, hcs, row % 2 ^ 14, by omega, ProverAsm.Runtime.countOff t field, by omega, ?_, hpc⟩
  rw [hx, hsrc, hsz]

variable {Rc : Rec}

/-- A byte of a chunk's rows is at the addresses of its row: the words of a count and of a pc, as naturals. -/
theorem inRange_nat {a : BitVec 64} {N : Nat} (hnw : NoWrap a N) {q : BitVec 64} :
    InRange a N q ↔ a.toNat ≤ q.toNat ∧ q.toNat < a.toNat + N := ProverX64V3Clmul.Runtime.inRange_iff hnw

theorem ofNat_nat {a : BitVec 64} {N A : Nat} (hnw : NoWrap a N) (hA : A < N) : (BitVec.ofNat 64 (a.toNat + A)).toNat = a.toNat + A := by
  unfold NoWrap at hnw
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by omega)

theorem slot_cntR (hnw : ∀ r ∈ cntR s, 0 < r.2 → NoWrap r.1 r.2) {q : BitVec 64} {j qq : Nat} (hj : j < P s) (hq1 : qq < L s + 1)
    (hq2 : InRange ((if qq = 0 then tot s else seg s (qq - 1)) + BitVec.ofNat 64 (4 * j)) 4 q) : InRegions (cntR s) q := by
  by_cases h0 : qq = 0
  · simp only [h0, ↓reduceIte] at hq2
    have hmem : (tot s, 4 * P s) ∈ cntR s := List.mem_cons_self ..
    exact ⟨_, hmem, inRange_sub (hnw _ hmem (by show 0 < 4 * P s; omega)) (by show 4 * j + 4 ≤ 4 * P s; omega) hq2⟩
  · simp only [h0, ↓reduceIte] at hq2
    have hmem : (seg s (qq - 1), 4 * P s) ∈ cntR s :=
      List.mem_cons_of_mem _ (List.mem_map.mpr ⟨qq - 1, List.mem_range.mpr (by omega), rfl⟩)
    exact ⟨_, hmem, inRange_sub (hnw _ hmem (by show 0 < 4 * P s; omega)) (by show 4 * j + 4 ≤ 4 * P s; omega) hq2⟩

/-- **`pcKeep`**: no pass writes a pc of a source row. -/
theorem pcKeep_chunk (hpc1 : (segs s).all (·.pcOk) = true) (hpc2 : sepSelfB ((chunks s).map Chunk.rowsR) = true)
    (hpc3 : sepB ((chunks s).map Chunk.rowsR) (cntR s) = true) {c0 : Chunk} (hc0 : c0 ∈ chunks s) {i : Nat} (hi : i < c0.cl) {b : Nat} (hb : b < 4) :
    ¬ (finOf Rc s).PassW (c0.src + BitVec.ofNat 64 (c0.tb.kind.size * i) + BitVec.ofNat 64 c0.tb.kind.pcOff + BitVec.ofNat 64 b) := by
  have hps := pc_size c0.tb
  have hmr : c0.rowsR ∈ (chunks s).map Chunk.rowsR := List.mem_map.mpr ⟨c0, hc0, rfl⟩
  have hmul : c0.tb.kind.size * i + c0.tb.kind.size ≤ c0.tb.kind.size * c0.cl := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hi
  have hpos : 0 < c0.rowsR.2 := by
    show 0 < c0.tb.kind.size * c0.cl
    exact Nat.mul_pos hps.2 (by omega)
  have hnw0 : NoWrap c0.src (c0.tb.kind.size * c0.cl) := sepB_nw_left hpc3 hmr hpos
  have hnwc : ∀ r ∈ cntR s, 0 < r.2 → NoWrap r.1 r.2 := fun r hr hp ↦ sepB_nw_right hpc3 hr hp
  have hnwAll : ∀ c ∈ chunks s, 0 < c.tb.kind.size * c.cl → NoWrap c.src (c.tb.kind.size * c.cl) := fun c hc hp ↦
    sepB_nw_left hpc3 (List.mem_map.mpr ⟨c, hc, rfl⟩) hp
  have e : c0.src + BitVec.ofNat 64 (c0.tb.kind.size * i) + BitVec.ofNat 64 c0.tb.kind.pcOff + BitVec.ofNat 64 b =
      c0.src + BitVec.ofNat 64 (c0.tb.kind.size * i + c0.tb.kind.pcOff + b) := by
    simp only [BitVec.ofNat_add, BitVec.add_assoc]
  have hqn : (c0.src + BitVec.ofNat 64 (c0.tb.kind.size * i + c0.tb.kind.pcOff + b)).toNat = c0.src.toNat + (c0.tb.kind.size * i + c0.tb.kind.pcOff + b) := by
    refine NativeRustcX64.Sym.toNat_add_ofNat _ _ ?_
    unfold NoWrap at hnw0
    omega
  rw [e]
  set q := c0.src + BitVec.ofNat 64 (c0.tb.kind.size * i + c0.tb.kind.pcOff + b) with hqdef
  have hq0 : InRange c0.src (c0.tb.kind.size * c0.cl) q := by
    rw [inRange_nat hnw0, hqn]
    omega
  rintro (⟨k, hk, x, hx, hxq⟩ | ⟨j, hj, qq, -, hqq, hreg⟩)
  · rw [finOf_fx] at hx
    have hpk : (segOf s k).pcOk = true := List.all_eq_true.mp hpc1 (segOf s k) (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩)
    obtain ⟨c, hcs, r, hr, o, ho, hxe, hpo⟩ := fx_pc_chunk hk (segOf_pc hpk hx)
    have hpos' : 0 < c.rowsR.2 := by
      show 0 < c.tb.kind.size * c.cl
      exact Nat.mul_pos (pc_size c.tb).2 (by omega)
    have hnw' := hnwAll c hcs hpos'
    have hmul' : c.tb.kind.size * r + c.tb.kind.size ≤ c.tb.kind.size * c.cl := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hr
    have hxn : x.1.toNat = c.src.toNat + (c.tb.kind.size * r + o) := by
      rw [hxe, Nat.add_assoc]
      exact ofNat_nat hnw' (by omega)
    have hxnw : NoWrap x.1 4 := by
      unfold NoWrap at hnw' ⊢
      omega
    rw [inRange_nat hxnw, hxn] at hxq
    by_cases hcc : c = c0
    · subst hcc
      rw [hqn] at hxq
      have hs := (pc_size c.tb).1
      rcases lt_trichotomy r i with h | h | h
      · have := Nat.mul_le_mul_left c.tb.kind.size (show r + 1 ≤ i from h)
        rw [Nat.mul_succ] at this
        omega
      · subst h
        omega
      · have := Nat.mul_le_mul_left c.tb.kind.size (show i + 1 ≤ r from h)
        rw [Nat.mul_succ] at this
        omega
    · have hq1 : InRange c.src (c.tb.kind.size * c.cl) q := by
        rw [inRange_nat hnw']
        rw [hqn] at hxq ⊢
        have := Nat.mul_le_mul_left c.tb.kind.size (show r + 1 ≤ c.cl from hr)
        rw [Nat.mul_succ] at this
        omega
      let R : Chunk → Chunk → Prop := fun a b ↦ ∀ q, InRange a.rowsR.1 a.rowsR.2 q → ¬ InRange b.rowsR.1 b.rowsR.2 q
      have pw : (chunks s).Pairwise R := List.pairwise_map.mp (sepSelfB_of hpc2)
      have : Std.Symm R := ⟨fun a b hab q h1 h2 ↦ hab q h2 h1⟩
      exact (pw.forall hcs hc0 hcc) q hq1 hq0
  · obtain ⟨hq1, hq2⟩ := hreg
    obtain ⟨u, hu, hux⟩ := slot_cntR hnwc hj hq1 hq2
    exact sepQ hpc3 hmr hq0 hu hux

end

end

end ProverX64V3Clmul.Runtime.RealRun.Rows.Fin
