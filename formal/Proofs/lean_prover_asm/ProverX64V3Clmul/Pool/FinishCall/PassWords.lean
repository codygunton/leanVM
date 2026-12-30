module

public import ProverX64V3Clmul.Pool.FinishCall.PartsRead

/-!
# The rows' counts and the offsets after `finish`'s passes, from `L567`'s memory (x86-64)

`readParts` (`PartsRead`) is what the outputs hold after both passes. Here are its words that the passes write, in terms of the
memory at `L567`:

- `count_word`: a row's count is the old one plus the deltas of its output's fixups at its address, modulo `2 ^ 32`;
- `off_word`: output `j`'s offset for a pc is the run's count of it plus those of the outputs before `j`;
- `tot_word`: the run's count of a pc is increased by every output's.

Every other byte of the rows is `L567`'s (`Here.row_same`).
-/

namespace ProverX64V3Clmul.Pool.FinishCall

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec
open ProverX64V3Clmul.Pool.Fixups (segFix_same wordOfN_lt)
open ProverX64V3Clmul.Trace.Append (Tbl inBlock_inRange)
open ProverX64V3Clmul.Trace.Append.Body (inRange_of_add)

@[expose] public section

/-- What segment `k`'s fixups add to the count at `a`. -/
def FinG.added (F : FinG) (k : Nat) (a : BitVec 64) : Nat := (((F.fx k).filter fun x ↦ x.1 = a).map (·.2)).sum

end

public section

/-! ## A fixup's read-modify-write -/

theorem rmw32_word (a : BitVec 64) (δ : Nat) (d : DataMem) : WordAt (rmw32 a δ d) a 4 ((wordOf d a 4 + δ) % 2 ^ 32) :=
  wordAt_of_digits (Nat.mod_lt _ (by decide)) fun i hi ↦ by
    have e : (a + BitVec.ofNat 64 i - a).toNat = i := by
      rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [get?_rmw32, ite_eq_left (show InRange a 4 _ by unfold InRange; rw [e]; exact hi), e, u32Byte_mod _ _ hi]

/-- **A word after read-modify-writes of words that are it or apart from it**: their deltas added. -/
theorem rmws_word (a : BitVec 64) : ∀ (l : List (BitVec 64 × Nat)),
    (∀ x ∈ l, x.1 = a ∨ ∀ p, InRange a 4 p → ¬ InRange x.1 4 p) → ∀ d : DataMem, Mapped d a 4 →
      WordAt (l.foldl (fun d x ↦ rmw32 x.1 x.2 d) d) a 4 ((wordOf d a 4 + ((l.filter fun x ↦ x.1 = a).map (·.2)).sum) % 2 ^ 32)
  | [], _, d, hm => by
    have hlt : wordOf d a 4 < 2 ^ 32 := wordOfN_lt d a 4
    show WordAt d a 4 ((wordOf d a 4 + 0) % 2 ^ 32)
    rw [Nat.add_zero, Nat.mod_eq_of_lt hlt]
    exact wordAt_self hm
  | x :: l, hl, d, hm => by
    have ih := rmws_word a l (fun y hy ↦ hl y (List.mem_cons_of_mem _ hy)) (rmw32 x.1 x.2 d)
    rcases Classical.em (x.1 = a) with e | e
    · have hw := rmw32_word x.1 x.2 d
      rw [e] at hw ih
      have := ih hw.1
      rw [hw.2, Nat.mod_add_mod] at this
      simpa [List.foldl_cons, e, Nat.add_assoc] using this
    · have hs : ∀ i < 4, (rmw32 x.1 x.2 d).get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i) := fun i hi ↦ by
        rw [get?_rmw32, ite_eq_right ((hl x List.mem_cons_self).resolve_left e _ (inRange_ofLt hi))]
      have hw := (wordAt_self hm).of_agree (d' := rmw32 x.1 x.2 d) hs
      have := ih hw.1
      rw [hw.2] at this
      simpa [List.foldl_cons, e] using this

theorem scan_getD : ∀ (cs : List Nat) (tot j : Nat), j < cs.length →
    (scanCounts tot cs).2.getD j 0 = tot + (cs.take j).sum
  | [], _, _, h => by simp at h
  | c :: cs, tot, 0, _ => by rw [scanCounts_cons]; simp
  | c :: cs, tot, j + 1, h => by
    rw [scanCounts_cons, List.getD_cons_succ, scan_getD cs (tot + c) j (by simpa using h), List.take_succ_cons, List.sum_cons]
    omega

namespace FinG

variable [Kraken.Labels] {F : FinG} {rt : Runtime} {σ1 σ2 : RtState} {l1 l2 : Nat → BitVec 64 × Nat} {m1 m2 : DataMem}
  {b rs : BitVec 64} {sb : BitVec 64 → Prop} {obl : Nat → List (BitVec 64 × Nat)}

omit [Kraken.Labels] in
/-- A count's place and a row's size are multiples of `4`. -/
theorem countOff_mod (t i : Nat) : countOff t i % 4 = 0 ∧ rowSize t % 4 = 0 := by
  unfold countOff rowSize
  split_ifs <;> omega

/-! ## The passes' words are apart -/

/-- **The count pass writes no byte of a chunk of rows.** -/
theorem OutsHeap.chunk_cnt (o : F.OutsHeap obl) (e : F.FinEntry) (h : F.FinPre rt) (hc : F.CntPre rs) {tb : Tbl} {k c : Nat}
    (hk : k < F.L) (hc' : c < F.A.nc tb k) {q : BitVec 64} (hin : InRange (F.A.src tb k c) tb.cb q) : ¬ F.CntW q := by
  rintro ⟨i, hi, n, -, hn, -, hw⟩
  have hw' : InRange (countAddr F.tot F.seg i n) 4 q := hw
  have hP : F.P ≠ 0 := by omega
  have hB := o.obl_mem hk (o.chunk tb k hk c hc')
  have live : ∀ {b'}, b' ∈ F.A.Bs → b' ∈ F.σ.live := fun hb' ↦ h.blks.live _ (List.mem_append_right _ hb')
  have hnw := hc.totNw
  unfold countAddr at hw'
  split at hw'
  · obtain ⟨b', hl', hn', hI⟩ := e.tot hP
    have := live_eq h.live hl' (live hB) (inBlock_inRange hI (h.live.2.2 b' hl').2.1
      (inRange_of_add hw' (N := 4 * F.P) (by omega) (by omega))) hin
    exact hn' (List.mem_append_right _ (this ▸ hB))
  · have hn1 : n - 1 < F.L := by omega
    rw [hc.seg _ hn1] at hw'
    obtain ⟨N, hN, hle⟩ := e.cnts _ hn1 hP
    have h63 := (h.app_pos (List.mem_append_right _ hN)).2
    dsimp only at h63
    have := live_eq h.live (live hN) (live hB) (inRange_of_add hw' (N := N) (by omega) (by omega)) hin
    exact o.cntOff hP _ hn1 tb k hk c hc' (congrArg Prod.fst this)

/-- **The fixups write no count of the count pass.** -/
theorem OutsHeap.cnt_seg (o : F.OutsHeap obl) (e : F.FinEntry) (h : F.FinPre rt) (hx : F.FixPre sb) (hc : F.CntPre rs)
    {q : BitVec 64} (hq : F.CntW q) {k : Nat} (hk : k < F.L) : ¬ segReg F.fx k q := fun hs ↦ by
  obtain ⟨tb, c, hc', hin⟩ := seg_in h hx hk hs
  exact o.chunk_cnt e h hc hk hc' (o.chunk_in h hk hc' hin) hq

/-! ## The rows' counts -/

/-- **A row's count after both passes**: the old one plus its fixups. -/
theorem count_word (o : F.OutsHeap obl) (e : F.FinEntry) (h : F.FinPre rt) (hx : F.FixPre sb) (hc : F.CntPre rs)
    (hF : F.FixOut rt σ1 l1 m1) (hC : F.CntOut rt σ1 l1 m1 σ2 l2 m2 b) {tb : Tbl} {j c i f : Nat} (hj : j < F.L)
    (hc' : c < F.A.nc tb j) (hi : i < F.A.cl tb j c) (hf : FieldOk tb.idx f) {a : BitVec 64}
    (ha : a = F.A.src tb j c + BitVec.ofNat 64 (tb.kind.size * i + countOff tb.idx f)) :
    WordAt m2 a 4 ((wordOf F.d a 4 + F.added j a) % 2 ^ 32) := by
  have hco := countOff_le hf
  rw [rowSize_idx] at hco
  have hr : tb.kind.size * i + tb.kind.size ≤ tb.kind.size * F.A.cl tb j c := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hi
  have live : ∀ {b'}, b' ∈ F.A.Bs → b' ∈ F.σ.live := fun hb' ↦ h.blks.live _ (List.mem_append_right _ hb')
  -- The word's bytes are a row's, in the chunk's block.
  have row : ∀ b < 4, F.Firm (a + BitVec.ofNat 64 b) := fun b hb ↦ by
    have := h.src_in hj hc' hi (b := countOff tb.idx f + b) (by omega)
    rwa [add_ofNat_add_ofNat, ← Nat.add_assoc, ← add_ofNat_add_ofNat, ← ha] at this
  have hlive := live (o.obl_mem hj (o.chunk tb j hj c hc'))
  have h63 := (h.app_pos (List.mem_append_right _ (o.obl_mem hj (o.chunk tb j hj c hc')))).2
  dsimp only at h63
  obtain ⟨bs, hbs, hBs⟩ := h.blks.srcB tb j hj c hc'
  have hbs63 := (h.app_pos (List.mem_append_right _ hbs)).2
  have hbsz := inBlock_size hBs
  have inB : ∀ {p}, InRange a 4 p → InRange (F.A.src tb j c) tb.cb p := fun hp ↦ by
    rw [ha] at hp
    exact o.chunk_in h hj hc' (inRange_of_add hp (by omega) (by omega))
  have sz4 := (countOff_mod tb.idx 0).2
  rw [rowSize_idx] at sz4
  -- A fixup of the output is of this word or apart from it.
  have sep : ∀ x ∈ F.fx j, x.1 = a ∨ ∀ p, InRange a 4 p → ¬ InRange x.1 4 p := fun x hxm ↦ by
    obtain ⟨tb', c', hc2, r, hr', f', hf', hxa⟩ := seg_at h hx hj hxm
    refine Classical.or_iff_not_imp_left.mpr fun hne p hp hp' ↦ hne ?_
    obtain ⟨t', c2, hc3, hin⟩ := seg_in h hx hj ⟨x, hxm, hp'⟩
    have hco' := countOff_le hf'
    rw [rowSize_idx] at hco'
    have hr2 : tb'.kind.size * r + tb'.kind.size ≤ tb'.kind.size * F.A.cl tb' j c' := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hr'
    obtain ⟨bs', hbs', hBs'⟩ := h.blks.srcB tb' j hj c' hc2
    have hb63 := (h.app_pos (List.mem_append_right _ hbs')).2
    have hbz := inBlock_size hBs'
    have hinx := hp'
    rw [hxa] at hinx
    have hsame := live_eq h.live (live (o.obl_mem hj (o.chunk tb' j hj c' hc2))) hlive
      (o.chunk_in h hj hc2 (inRange_of_add hinx (by omega) (by omega))) (inB hp)
    have es : F.A.src tb' j c' = F.A.src tb j c := congrArg Prod.fst hsame
    have h4 := (countOff_mod tb.idx f).1
    have h4' := (countOff_mod tb'.idx f').1
    have s4 := (countOff_mod tb'.idx 0).2
    rw [rowSize_idx] at s4
    rw [hxa, ha, es]
    rw [es] at hinx
    rw [ha] at hp
    have m1' : (tb.kind.size * i + countOff tb.idx f) % 4 = 0 := by
      rw [Nat.add_mod, Nat.mul_mod, sz4, h4]; simp
    have m2' : (tb'.kind.size * r + countOff tb'.idx f') % 4 = 0 := by
      rw [Nat.add_mod, Nat.mul_mod, s4, h4']; simp
    have hu : tb.kind.size * i + countOff tb.idx f < 2 ^ 63 := by omega
    have hv : tb'.kind.size * r + countOff tb'.idx f' < 2 ^ 63 := by omega
    generalize tb.kind.size * i + countOff tb.idx f = u at *
    generalize tb'.kind.size * r + countOff tb'.idx f' = v at *
    generalize F.A.src tb j c = s at *
    have key : ∀ {w : Nat}, w < 2 ^ 63 → InRange (s + BitVec.ofNat 64 w) 4 p →
        w ≤ (p - s).toNat ∧ (p - s).toNat < w + 4 ∨ (p - s).toNat + 2 ^ 64 < w + 4 := fun {w} hw hq ↦ by
      unfold InRange at hq
      have e1 : p - (s + BitVec.ofNat 64 w) = p - s - BitVec.ofNat 64 w := by rw [BitVec.sub_sub]
      rw [e1, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show w < 2 ^ 64 by omega)] at hq
      have := (p - s).isLt
      omega
    have k1 := key hu hp
    have k2 := key hv hinx
    have : u = v := by omega
    rw [this]
  -- No other output's fixup is here.
  have other : ∀ k < F.L, k ≠ j → ∀ p, InRange a 4 p → ¬ segReg F.fx k p := fun k hk hne p hp hs ↦ by
    obtain ⟨t', c2, hc3, hin⟩ := seg_in h hx hk hs
    have := live_eq h.live (live (o.obl_mem hk (o.chunk t' k hk c2 hc3))) hlive (o.chunk_in h hk hc3 hin) (inB hp)
    exact o.obl_ne hk hj hne (o.chunk t' k hk c2 hc3) (this ▸ o.chunk tb j hj c hc')
  refine (rmws_word a (F.fx j) sep F.d fun b hb ↦ (row b hb).m).of_agree fun b hb ↦ ?_
  have hp : InRange a 4 (a + BitVec.ofNat 64 b) := inRange_ofLt hb
  obtain ⟨g0, g1⟩ := hF.not_fixG (row b hb).toStill
  rw [hC.same _ (not_or.mpr ⟨g1, o.chunk_cnt e h hc hj hc' (inB hp)⟩)]
  show m1.get? _ = (segFix F.fx j F.d).get? _
  by_cases hs : segReg F.fx j (a + BitVec.ofNat 64 b)
  · exact (hF.bytes _ g0).1 j hj hs
  · rw [segFix_same F.fx j F.d _ hs]
    refine (hF.bytes _ g0).2 fun k hk hs' ↦ ?_
    by_cases hkj : k = j
    · exact hs (hkj ▸ hs')
    · exact other k hk hkj _ hp hs'

/-! ## The offsets -/

/-- **The counts that the count pass reads are `L567`'s.** -/
theorem cnt_old (o : F.OutsHeap obl) (e : F.FinEntry) (h : F.FinPre rt) (hx : F.FixPre sb) (hc : F.CntPre rs)
    (hF : F.FixOut rt σ1 l1 m1) {i : Nat} (hi : i < F.P) {n : Nat} (hn : n < F.L + 1) :
    wordOf m1 (countAddr F.tot F.seg i n) 4 = wordOf F.d (countAddr F.tot F.seg i n) 4 := by
  have hw : ∀ b < 4, F.CntW (countAddr F.tot F.seg i n + BitVec.ofNat 64 b) := fun b hb ↦
    ⟨i, hi, n, Nat.zero_le _, by omega, hn, inRange_ofLt hb⟩
  exact ((wordAt_self fun b hb ↦ (hc.cnt _ (hw b hb)).m).of_agree fun b hb ↦
    (hF.bytes _ (hF.not_fixG (hc.cnt _ (hw b hb))).1).2 fun k hk ↦ o.cnt_seg e h hx hc (hw b hb) hk).2

/-- **Output `j`'s offset for pc `i` after both passes**: the run's count of the pc and those of the outputs before `j`. -/
theorem off_word (o : F.OutsHeap obl) (e : F.FinEntry) (h : F.FinPre rt) (hx : F.FixPre sb) (hc : F.CntPre rs)
    (hF : F.FixOut rt σ1 l1 m1) (hC : F.CntOut rt σ1 l1 m1 σ2 l2 m2 b) {j i : Nat} (hj : j < F.L) (hi : i < F.P) :
    WordAt m2 (F.A.op j + BitVec.ofNat 64 (4 * i)) 4 ((wordOf F.d (F.tot + BitVec.ofNat 64 (4 * i)) 4 +
      ((List.range j).map fun k ↦ wordOf F.d (F.A.op k + BitVec.ofNat 64 (4 * i)) 4).sum) % 2 ^ 32) := by
  have hw := hC.counts i hi (j + 1) (by omega)
  have ea : ∀ {k}, k < F.L → countAddr F.tot F.seg i (k + 1) = F.A.op k + BitVec.ofNat 64 (4 * i) := fun {k} hk ↦ by
    rw [countAddr, ite_eq_right (Nat.succ_ne_zero k), Nat.add_sub_cancel, hc.seg k hk]
  have e0 : countAddr F.tot F.seg i 0 = F.tot + BitVec.ofNat 64 (4 * i) := by rw [countAddr, ite_eq_left rfl]
  have ev : (slotNew F.tot F.seg F.L i m1).getD (j + 1) 0 = wordOf F.d (F.tot + BitVec.ofNat 64 (4 * i)) 4 +
      ((List.range j).map fun k ↦ wordOf F.d (F.A.op k + BitVec.ofNat 64 (4 * i)) 4).sum := by
    show (scanCounts _ _).2.getD j 0 = _
    rw [scan_getD _ _ _ (by simp [countSlotVals]; exact hj)]
    simp only [countSlotVals]
    rw [← List.map_take, List.take_range, Nat.min_eq_left (Nat.le_of_lt hj), cnt_old o e h hx hc hF hi (Nat.succ_pos _), e0]
    congr 2
    refine List.map_congr_left fun k hk ↦ ?_
    have hk' : k < F.L := Nat.lt_trans (List.mem_range.mp hk) hj
    rw [cnt_old o e h hx hc hF hi (by omega), ea hk']
  rwa [ea hj, ev] at hw

/-- **The run's count of pc `i` after both passes**: the old one and every output's. -/
theorem tot_word (o : F.OutsHeap obl) (e : F.FinEntry) (h : F.FinPre rt) (hx : F.FixPre sb) (hc : F.CntPre rs)
    (hF : F.FixOut rt σ1 l1 m1) (hC : F.CntOut rt σ1 l1 m1 σ2 l2 m2 b) {i : Nat} (hi : i < F.P) :
    WordAt m2 (F.tot + BitVec.ofNat 64 (4 * i)) 4 ((wordOf F.d (F.tot + BitVec.ofNat 64 (4 * i)) 4 +
      ((List.range F.L).map fun k ↦ wordOf F.d (F.A.op k + BitVec.ofNat 64 (4 * i)) 4).sum) % 2 ^ 32) := by
  have hw := hC.counts i hi 0 (Nat.succ_pos _)
  have ea : ∀ {k}, k < F.L → countAddr F.tot F.seg i (k + 1) = F.A.op k + BitVec.ofNat 64 (4 * i) := fun {k} hk ↦ by
    rw [countAddr, ite_eq_right (Nat.succ_ne_zero k), Nat.add_sub_cancel, hc.seg k hk]
  have e0 : countAddr F.tot F.seg i 0 = F.tot + BitVec.ofNat 64 (4 * i) := by rw [countAddr, ite_eq_left rfl]
  have ev : (slotNew F.tot F.seg F.L i m1).getD 0 0 = wordOf F.d (F.tot + BitVec.ofNat 64 (4 * i)) 4 +
      ((List.range F.L).map fun k ↦ wordOf F.d (F.A.op k + BitVec.ofNat 64 (4 * i)) 4).sum := by
    show (scanCounts _ _).1 = _
    rw [scanCounts_fst]
    simp only [countSlotVals]
    rw [cnt_old o e h hx hc hF hi (Nat.succ_pos _), e0]
    congr 2
    refine List.map_congr_left fun k hk ↦ ?_
    have hk' : k < F.L := List.mem_range.mp hk
    rw [cnt_old o e h hx hc hF hi (by omega), ea hk']
  rwa [e0, ev] at hw

end FinG

end

end ProverX64V3Clmul.Pool.FinishCall

#guard_axioms ProverX64V3Clmul.Pool.FinishCall.rmws_word
#guard_axioms ProverX64V3Clmul.Pool.FinishCall.FinG.OutsHeap.chunk_cnt
#guard_axioms ProverX64V3Clmul.Pool.FinishCall.FinG.count_word
#guard_axioms ProverX64V3Clmul.Pool.FinishCall.FinG.off_word
#guard_axioms ProverX64V3Clmul.Pool.FinishCall.FinG.tot_word
