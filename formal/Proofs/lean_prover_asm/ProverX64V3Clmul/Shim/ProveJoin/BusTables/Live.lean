import ProverX64V3Clmul.Shim.ProveJoin.BusTables.Next
import ProverX64V3Clmul.Shim.StartK.Witness
import ProverAsm.Heavy

/-!
# The live words of `prove_execution`'s frame stay

`LiveWords` names what the frame still has for the code from the bus to the return. `liveWords_keep`: it holds in each memory that has the same bytes in `liveFrame`, the words of the frame that it speaks of, and in its blocks,
and that still has the columns. So a stretch has to show only that it writes none of these.
-/

namespace ProverX64V3Clmul.Shim.ProveJoin.BusTables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Bus.X64.BodyKit ProverX64V3Clmul.Shim.ProveJoin.Rows
open ProverAsm.Contract.Bus.Balance LeanVM.Prover
open ProverX64V3Clmul.DropGlue (vecFree vecVecFree vecVecReads)

/-- **The ranges of the frame that `LiveWords` reads**: offset and size. -/
def liveFrame : List (Nat × Nat) := [(96, 8), (120, 8), (128, 8), (144, 8), (904, 8), (912, 8), (1264, 72), (1336, 8), (1816, 8), (1848, 48), (1896, 208), (2112, 24)]

section
variable [Kraken.Labels] {own own' others others' : List (BitVec 64 × Nat)} {x : ProverAsm.Statement.Input} {W : Witness} {a : BalanceArgs} {mx m m' : MachineData} {b : LiveBlocks}

omit [Kraken.Labels] in
theorem xf_add (mx : MachineData) (o i : Nat) : xf mx (o + i) = xf mx o + BitVec.ofNat 64 i := by
  unfold xf
  rw [BitVec.ofNat_add, ← BitVec.add_assoc]

/-- **`LiveWords` in a later memory.** -/
theorem liveWords_keep (h : LiveWords own others x W a mx b m) (hf : ∀ r ∈ liveFrame, ∀ i < r.2, m'.dmem.get? (xf mx (r.1 + i)) = m.dmem.get? (xf mx (r.1 + i)))
    (hb : OwnSame (b.all a.cols.length) m.dmem m'.dmem) (hc : ∀ i (h : i < a.cols.length), KsAt m'.dmem (a.colBufs.getD i 0) a.cols[i])
    (ho : ∀ c ∈ b.all a.cols.length, c ∈ own') (hn : others'.Nodup) (hd : ∀ c ∈ others', c ∉ b.all a.cols.length) : LiveWords own' others' x W a mx b m' := by
  -- the frame's bytes, by offset from a place in a range
  have fr : ∀ r ∈ liveFrame, ∀ o n, r.1 ≤ o → o + n ≤ r.1 + r.2 → ∀ i < n, m'.dmem.get? (xf mx o + BitVec.ofNat 64 i) = m.dmem.get? (xf mx o + BitVec.ofNat 64 i) := fun r hr o n h1 h2 i hi ↦ by
    have := hf r hr (o - r.1 + i) (by omega)
    rwa [show r.1 + (o - r.1 + i) = o + i by omega, xf_add] at this
  have word : ∀ r ∈ liveFrame, ∀ o {v}, r.1 ≤ o → o + 8 ≤ r.1 + r.2 → WordAt m.dmem (xf mx o) 8 v → WordAt m'.dmem (xf mx o) 8 v := fun r hr o v h1 h2 hw ↦ hw.of_agree (fr r hr o 8 h1 h2)
  have blk : ∀ c ∈ b.all a.cols.length, ∀ i < c.2, m'.dmem.get? (c.1 + BitVec.ofNat 64 i) = m.dmem.get? (c.1 + BitVec.ofNat 64 i) := fun c hc i hi ↦ hb c hc _ (inRange_lt' hi)
  have hsp : (b.spans, 96) ∈ b.all a.cols.length := List.mem_cons_self
  have hsl : (b.slices, 16 * a.cols.length) ∈ b.all a.cols.length := List.mem_cons_of_mem _ List.mem_cons_self
  have hco : ∀ c ∈ b.columns, c ∈ b.all a.cols.length := fun c hc ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _ hc)))
  have hla : ∀ c ∈ b.layout, c ∈ b.all a.cols.length := fun c hc ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ hc))
  have usize : ∀ {p : BitVec 64} {v n : Nat}, (∀ i < n, m'.dmem.get? (p + BitVec.ofNat 64 i) = m.dmem.get? (p + BitVec.ofNat 64 i)) → ∀ o, o + 8 ≤ n → UsizeAt m.dmem (off p o) v → UsizeAt m'.dmem (off p o) v :=
    fun hs o hon hu ↦ ProverAsm.Bus.X64.UsizeAt.of_eq hu fun i hi ↦ by
      have := hs (o + i) (by omega)
      rwa [off, BitVec.add_assoc, ← BitVec.ofNat_add]
  have vv : ∀ o, 1848 ≤ o → o + 24 ≤ 1896 → (∀ r ∈ vecVecReads m.dmem (xf mx o), ∃ c ∈ b.columns, Shim.Drop.Within r.1 r.2 c.1 c.2) →
      vecVecFree m'.dmem (xf mx o) = vecVecFree m.dmem (xf mx o) ∧ vecVecReads m'.dmem (xf mx o) = vecVecReads m.dmem (xf mx o) ∧ (DropGlue.VecOk m.dmem (xf mx o) → DropGlue.VecOk m'.dmem (xf mx o)) := fun o h1 h2 hr ↦ by
    have hA : Shim.StartK.AgreeAt m.dmem m'.dmem (xf mx o) 24 := fr (1848, 48) (by simp [liveFrame]) o 24 h1 h2
    have hR : ∀ r ∈ vecVecReads m.dmem (xf mx o), Shim.StartK.AgreeAt m.dmem m'.dmem r.1 r.2 := fun r hr' i hi ↦ by
      obtain ⟨c, hc, hw1, hw2⟩ := hr r hr'
      have e : r.1 = c.1 + BitVec.ofNat 64 (r.1.toNat - c.1.toNat) := by
        apply BitVec.eq_of_toNat_eq
        have := r.1.isLt
        rw [toNat_add_ofNat _ _ (by omega)]
        omega
      rw [e, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact blk c (hco c hc) _ (by omega)
    obtain ⟨e1, e2⟩ := Shim.StartK.vecVecFree_congr hA hR
    refine ⟨e1, e2, fun hv ↦ ?_⟩
    unfold DropGlue.VecOk at hv ⊢
    rwa [hA.field (k := 2) (by omega), hA.field (k := 0) (by omega)]
  obtain ⟨c1, c2, c3, c4⟩ := h.columns
  obtain ⟨v1, v2, v3⟩ := vv 1848 (by omega) (by omega) fun r hr ↦ c4 r (List.mem_append_left _ hr)
  obtain ⟨w1, w2, w3⟩ := vv 1872 (by omega) (by omega) fun r hr ↦ c4 r (List.mem_append_right _ hr)
  have own3 : ∀ s < 3, vecFree m'.dmem (xf mx (1264 + 24 * s)) = vecFree m.dmem (xf mx (1264 + 24 * s)) := fun s hs ↦
    Shim.StartK.vecFree_congr (fr (1264, 72) (by simp [liveFrame]) (1264 + 24 * s) 16 (by simp only; omega) (by simp only; omega))
  refine
    { spans := ⟨word (96, 8) (by simp [liveFrame]) 96 le_rfl le_rfl h.spans.1, fun i hi ↦ ?_⟩
      slices := ⟨word (120, 8) (by simp [liveFrame]) 120 le_rfl le_rfl h.slices.1, word (144, 8) (by simp [liveFrame]) 144 le_rfl le_rfl h.slices.2.1, h.slices.2.2.1, h.slices.2.2.2.1, fun i hi ↦ ?_⟩
      aligned := h.aligned
      owners := h.owners.trans (congrArg List.flatten (List.map_congr_left fun s hs ↦ (own3 s (List.mem_range.mp hs)).symm))
      columns := ⟨by rw [v1, w1]; exact c1, v3 c2, w3 c3, by rw [v2, w2]; exact c4⟩
      virtual := h.virtual
      layout := ⟨fun d hd ↦ h.layout.1 d fun p hp ↦ (hd p hp).trans ?_, h.layout.2⟩
      shape := ⟨word (2112, 24) (by simp [liveFrame]) 2112 (by omega) (by simp only; omega) h.shape.1, word (2112, 24) (by simp [liveFrame]) 2120 (by omega) (by simp only; omega) h.shape.2.1,
        word (2112, 24) (by simp [liveFrame]) 2128 (by omega) (by simp only; omega) h.shape.2.2⟩
      input := fun p hp ↦ word (p.1, 8) ?_ p.1 le_rfl le_rfl (h.input p hp)
      result := word (1816, 8) (by simp [liveFrame]) 1816 le_rfl le_rfl h.result
      held := ⟨ho, h.held.2.1, hn, hd⟩ }
  · have h6 : ProverAsm.Model.Bus.Balance.tableSpans.length = 6 := rfl
    obtain ⟨u1, u2⟩ := h.spans.2 i hi
    exact ⟨usize (blk _ hsp) _ (by simp only; omega) u1, usize (blk _ hsp) _ (by simp only; omega) u2⟩
  · obtain ⟨u1, u2, u3, u4, -⟩ := h.slices.2.2.2.2 i hi
    exact ⟨usize (blk _ hsl) _ (by simp only; omega) u1, usize (blk _ hsl) _ (by simp only; omega) u2, u3, u4, hc i hi⟩
  · rcases hp with hp | ⟨c, hc', hp⟩
    · have := fr (1896, 208) (by simp [liveFrame]) 1896 208 le_rfl le_rfl _ hp
      rwa [eq_add_off] at this
    · exact hb c (hla c hc') p hp
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> simp [liveFrame]

end

#guard_axioms liveWords_keep

end ProverX64V3Clmul.Shim.ProveJoin.BusTables
