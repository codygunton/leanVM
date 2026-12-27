module

public import ProverX64V3Clmul.Pool.FinishCall.WitnessTwo.Image

/-!
# The witness of `finish`'s two passes: the places of its bytes

Each region that the hypotheses name is an interval of addresses (`…_iff`), so that two regions are apart by arithmetic.
`still`, `firm`: a byte at a place that only the two passes may write.
-/

namespace ProverX64V3Clmul.Pool.FinishCall.WitnessTwo

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Trace.Append (Tbl InLive Parts)

@[expose] public section

attribute [local instance] witLabels

variable {L s : Nat}

/-- An address in a region, as numbers. -/
theorem rg {a q : BitVec 64} {n : Nat} (h : InRange a n q) (hn : a.toNat + n ≤ 2 ^ 64) :
    a.toNat ≤ q.toNat ∧ q.toNat < a.toNat + n := (ProverX64V3Clmul.Runtime.inRange_iff hn).1 h

/-- A region at an offset of output `j`'s items. -/
theorem irg {j o n : Nat} (hj : j < 65) (ho : o + n ≤ 1024) {q : BitVec 64} (h : InRange (BitVec.ofNat 64 (0x40000 + 1024 * j + o)) n q) :
    0x40000 + 1024 * j + o ≤ q.toNat ∧ q.toNat < 0x40000 + 1024 * j + o + n := by
  have e : (BitVec.ofNat 64 (0x40000 + 1024 * j + o)).toNat = 0x40000 + 1024 * j + o := by rw [BitVec.toNat_ofNat]; omega
  have := rg h (by omega)
  omega

/-- A byte of such a region. -/
theorem iin {j o n : Nat} (hj : j < 65) (ho : o + n ≤ 1024) {q : BitVec 64}
    (h : 0x40000 + 1024 * j + o ≤ q.toNat ∧ q.toNat < 0x40000 + 1024 * j + o + n) : InRange (BitVec.ofNat 64 (0x40000 + 1024 * j + o)) n q := by
  have e : (BitVec.ofNat 64 (0x40000 + 1024 * j + o)).toNat = 0x40000 + 1024 * j + o := by rw [BitVec.toNat_ofNat]; omega
  exact (ProverX64V3Clmul.Runtime.inRange_iff (by omega)).2 (by omega)

theorem two {i : Nat} (h : i < 2) : i = 0 ∨ i = 1 := by omega

/-! ## The threads -/

theorem cell_iff {i : Nat} (hi : i < 2) {q : BitVec 64} (h : InRange (scratchCell (tls i) 0) scratchCellBytes q) :
    (i = 0 ∧ 0x10300 ≤ q.toNat ∧ q.toNat < 0x10328) ∨ (i = 1 ∧ 0x10400 ≤ q.toNat ∧ q.toNat < 0x10428) := by
  rcases two hi with rfl | rfl
  · exact .inl ⟨rfl, rg (a := 0x10300#64) (n := 40) h (by decide)⟩
  · exact .inr ⟨rfl, rg (a := 0x10400#64) (n := 40) h (by decide)⟩

theorem wid_iff {i : Nat} (hi : i < 2) {q : BitVec 64} (h : InRange (tls i + addrOf workerIdDtpoffLabel) 8 q) :
    (i = 0 ∧ 0x10340 ≤ q.toNat ∧ q.toNat < 0x10348) ∨ (i = 1 ∧ 0x10440 ≤ q.toNat ∧ q.toNat < 0x10448) := by
  rw [a_wid] at h
  rcases two hi with rfl | rfl
  · exact .inl ⟨rfl, rg (a := 0x10340#64) (n := 8) h (by decide)⟩
  · exact .inr ⟨rfl, rg (a := 0x10440#64) (n := 8) h (by decide)⟩

theorem locals_iff {i : Nat} (h0 : 0 < i) (hi : i < 2) {l : Label × Nat} (hl : l ∈ startLocals) {q : BitVec 64}
    (h : InRange (tls i + addrOf l.1) l.2 q) : 0x10448 ≤ q.toNat ∧ q.toNat < 0x10488 := by
  obtain rfl : i = 1 := by omega
  have hb := a_locals l hl
  have e : tls 1 = 0x10400#64 := rfl
  rw [e] at h
  generalize addrOf l.1 = a at *
  have ea : (0x10400#64 + a).toNat = 0x10400 + a.toNat := by bv_omega
  have := rg h (by rw [ea]; omega)
  rw [ea] at this
  omega

theorem word_iff {i : Nat} (hi : i < 2) {q : BitVec 64} (h : ThreadWord tls i q) :
    (0x10340 ≤ q.toNat ∧ q.toNat < 0x10348) ∨ (0x10440 ≤ q.toNat ∧ q.toNat < 0x10488) := by
  rcases h with h | ⟨h0, l, hl, h⟩
  · have := wid_iff hi h; omega
  · have := locals_iff h0 hi hl h; omega

theorem start_iff {s : RtState} (ht : s.thr = thr) {q : BitVec 64} (h : StartMem s 2 tls q) :
    (0x10448 ≤ q.toNat ∧ q.toNat < 0x10488) ∨ (0x10660 ≤ q.toNat ∧ q.toNat < 0x10690) ∨
      (0x12400 ≤ q.toNat ∧ q.toNat < 0x12430) := by
  rcases h with ⟨i, h0, hi, h | ⟨l, hl, h⟩⟩ | ⟨l, hl, h⟩
  · rw [ht] at h
    have := rg (a := 0x12400#64) (n := 48) h (by decide)
    exact .inr (.inr this)
  · exact .inl (locals_iff h0 hi hl h)
  · have hb := a_statics l hl
    have := rg h (by omega)
    omega

theorem late_iff {s : RtState} (ht : s.thr = thr) {q : BitVec 64} (h : LateMem s 2 tls q) :
    (0x10440 ≤ q.toNat ∧ q.toNat < 0x10488) ∨ (0x10660 ≤ q.toNat ∧ q.toNat < 0x10690) ∨
      (0x12400 ≤ q.toNat ∧ q.toNat < 0x12430) := by
  rcases h with h | ⟨i, h0, hi, h⟩
  · have := start_iff ht h; omega
  · have := wid_iff hi h; omega

theorem ro_iff {q : BitVec 64} (h : ThreadRo q) :
    (0x10700 ≤ q.toNat ∧ q.toNat < 0x107B0) ∨ (0x10D80 ≤ q.toNat ∧ q.toNat < 0x10DB0) := by
  rcases h with (⟨l, hl, h⟩ | h | h) | ⟨l, hl, h⟩
  · have hb := a_tgot l hl
    have := rg h (by omega)
    omega
  · rw [a_startVt] at h
    have := rg (a := 0x10700#64) (n := 32) h (by decide)
    simp only [BitVec.toNat_ofNat] at this
    omega
  · rw [a_handleVt] at h
    have := rg (a := 0x10740#64) (n := 40) h (by decide)
    simp only [BitVec.toNat_ofNat] at this
    omega
  · have hb := a_idx l hl
    have := rg h (by omega)
    omega

/-- A byte of worker `i`'s lines. -/
theorem line_iff {i : Nat} {q : BitVec 64} (h : InRange (lineBlock (lns s i)).1 (lineBlock (lns s i)).2 q) :
    i = 1 ∧ ((s = 1 ∧ 0x58400 ≤ q.toNat ∧ q.toNat < 0x58440) ∨ (s = 2 ∧ 0x58440 ≤ q.toNat ∧ q.toNat < 0x584C0)) := by
  unfold lns line1 lineBlock lineBytes at h
  by_cases hi : i = 1
  · refine ⟨hi, ?_⟩
    rw [ite_eq_left hi] at h
    by_cases h1 : s = 1
    · rw [ite_eq_left h1] at h
      exact .inl ⟨h1, rg (a := 0x58400#64) (n := 64) h (by decide)⟩
    · by_cases h2 : s = 2
      · rw [ite_eq_right h1, ite_eq_left h2] at h
        exact .inr ⟨h2, rg (a := 0x58440#64) (n := 128) h (by decide)⟩
      · rw [ite_eq_right h1, ite_eq_right h2] at h
        exact absurd h (Nat.not_lt_zero _)
  · rw [ite_eq_right hi] at h
    exact absurd h (Nat.not_lt_zero _)

theorem no_line {i : Nat} {q : BitVec 64} : ¬ InRange (lineBlock (lns 0 i)).1 (lineBlock (lns 0 i)).2 q := fun h ↦ by
  have := line_iff h; omega

theorem own_iff {q : BitVec 64} (h : (sig L s).own q) :
    (0x10490 ≤ q.toNat ∧ q.toNat < 0x10498) ∨ (0x58000 ≤ q.toNat ∧ q.toNat < 0x59000 ∧ ¬ Taken L s q.toNat) := h

/-- A byte off the runtime's state at `L567`. -/
theorem offRt {q : BitVec 64} (ho : ¬ (0x10490 ≤ q.toNat ∧ q.toNat < 0x10498) ∧ (q.toNat < 0x58000 ∨ 0x59000 ≤ q.toNat))
    (hg : q.toNat < 0x10D00 ∨ 0x10D68 ≤ q.toNat)
    (hc : ¬ (0x10300 ≤ q.toNat ∧ q.toNat < 0x10328) ∧ ¬ (0x10400 ≤ q.toNat ∧ q.toNat < 0x10428)) :
    OffRt (sig L 0) 2 tls 0 (lns 0) q :=
  ⟨fun h ↦ by have := own_iff h; omega, gotApart1 hg, fun i hi hs ↦ hs.elim (fun h ↦ by have := cell_iff hi h; omega) no_line⟩

/-! ## The pool -/

theorem once0 : WordAt (mem L s) (onceAddr 0x12300#64 0) 4 3 := by w_at
theorem hand1 : threadOf (mem L s) 0x12300#64 1 = 0x12400#64 := by
  have h : WordAt (mem L s) (0x12300#64 + BitVec.ofNat 64 (workerBytes * 1)) 8 0x12400 := by w_at
  unfold threadOf
  rw [h.2]

theorem pool_iff {q : BitVec 64} (h : PoolMem 0x12000#64 0x12300#64 2 (mem L s) q) :
    (0x12000 ≤ q.toNat ∧ q.toNat < 0x12280) ∨ (0x12300 ≤ q.toNat ∧ q.toNat < 0x12330) ∨
      (0x12428 ≤ q.toNat ∧ q.toNat < 0x1242C) := by
  rcases h with ⟨-, h | h | ⟨i, hi, hw, h⟩⟩
  · exact .inl (rg (a := 0x12000#64) (n := 640) h (by decide))
  · exact .inr (.inl (rg (a := 0x12300#64) (n := 48) h (by decide)))
  · rcases two hi with rfl | rfl
    · exact absurd (hw.2.symm.trans once0.2) (by decide)
    · have e : BitVec.ofNat 64 (wordOf (mem L s) (0x12300#64 + BitVec.ofNat 64 (workerBytes * 1)) 8) = 0x12400#64 := hand1
      rw [e] at h
      exact .inr (.inr (rg (a := 0x12428#64) (n := 4) h (by decide)))

/-! ## The blocks, the image -/

theorem item_bound {x : Nat × Nat} (h : x ∈ itemOff) : x.1 + x.2 ≤ 1024 ∧ 0 < x.2 := by revert x; decide

/-- The live blocks, by kind. -/
theorem mem_blocks {b : BitVec 64 × Nat} : b ∈ blocks L s ↔ b ∈ heap L s ∨ b = (0x12000#64, 640) ∨ b = (0x12300#64, 48) ∨ b = (0x12400#64, 48) ∨
    b = (0x30000#64, 584 * L) ∨ ∃ j < L, ∃ x ∈ itemOff, b = itemB j x := by
  simp only [blocks, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc, List.mem_flatMap, List.mem_range, List.mem_map]
  constructor
  · rintro (h | h | h | h | h | ⟨j, hj, x, hx, rfl⟩)
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr (.inl h)))
    · exact .inr (.inr (.inr (.inr (.inl h))))
    · exact .inr (.inr (.inr (.inr (.inr ⟨j, hj, x, hx, rfl⟩))))
  · rintro (h | h | h | h | h | ⟨j, hj, x, hx, rfl⟩)
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr (.inl h)))
    · exact .inr (.inr (.inr (.inr (.inl h))))
    · exact .inr (.inr (.inr (.inr (.inr ⟨j, hj, x, hx, rfl⟩))))

/-- A heap block's place. -/
theorem heap_bound (hL : 0 < L ∧ L ≤ 65) {b : BitVec 64 × Nat} (h : b ∈ heap L s) :
    0x58000 ≤ b.1.toNat ∧ b.1.toNat + b.2 ≤ 0x59000 ∧ 0 < b.2 ∧ ∀ n, b.1.toNat ≤ n → n < b.1.toNat + b.2 → Taken L s n := by
  unfold heap at h
  unfold Taken
  by_cases h1 : s = 1
  · rw [ite_eq_left h1, List.mem_singleton] at h
    subst h
    exact ⟨by decide, by decide, by decide, fun n a b ↦ .inl ⟨h1, a, b⟩⟩
  · by_cases h2 : s = 2
    · rw [ite_eq_right h1, ite_eq_left h2] at h
      rcases List.mem_cons.1 h with rfl | h
      · simp only [BitVec.toNat_ofNat]
        exact ⟨by omega, by omega, by omega, fun n a b ↦ .inr ⟨h2, by omega⟩⟩
      · rw [List.mem_singleton] at h
        subst h
        exact ⟨by decide, by decide, by decide, fun n a b ↦ .inr ⟨h2, .inr ⟨a, b⟩⟩⟩
    · rw [ite_eq_right h1, ite_eq_right h2] at h
      cases h

theorem itemB_toNat {j : Nat} (hj : j < 65) {x : Nat × Nat} (hx : x ∈ itemOff) : (itemB j x).1.toNat = 0x40000 + 1024 * j + x.1 := by
  have := item_bound hx
  rw [itemB, BitVec.toNat_ofNat]
  omega

/-- A live block's place: the heap's blocks, the pool's, the outputs', what they point to. -/
theorem block_bound (hL : 0 < L ∧ L ≤ 65) {b : BitVec 64 × Nat} (h : b ∈ blocks L s) :
    0 < b.2 ∧ ((0x58000 ≤ b.1.toNat ∧ b.1.toNat + b.2 ≤ 0x59000 ∧ ∀ n, b.1.toNat ≤ n → n < b.1.toNat + b.2 → Taken L s n) ∨
      (0x12000 ≤ b.1.toNat ∧ b.1.toNat + b.2 ≤ 0x12430) ∨ (0x30000 ≤ b.1.toNat ∧ b.1.toNat + b.2 ≤ 0x50400)) := by
  rcases mem_blocks.1 h with h | rfl | rfl | rfl | rfl | ⟨j, hj, x, hx, rfl⟩
  · have := heap_bound hL h
    exact ⟨this.2.2.1, .inl ⟨this.1, this.2.1, this.2.2.2⟩⟩
  · exact ⟨by decide, .inr (.inl (by decide))⟩
  · exact ⟨by decide, .inr (.inl (by decide))⟩
  · exact ⟨by decide, .inr (.inl (by decide))⟩
  · simp only [BitVec.toNat_ofNat]
    omega
  · have := item_bound hx
    rw [itemB_toNat (by omega) hx]
    show 0 < x.2 ∧ (_ ∨ _ ∨ (_ ∧ _ + x.2 ≤ _))
    omega

theorem live_iff (hL : 0 < L ∧ L ≤ 65) {q : BitVec 64} (h : InLive (sig L s) q) :
    (0x12000 ≤ q.toNat ∧ q.toNat < 0x12430) ∨ (0x30000 ≤ q.toNat ∧ q.toNat < 0x50400) ∨ (0x58000 ≤ q.toNat ∧ q.toNat < 0x59000 ∧ Taken L s q.toNat) := by
  obtain ⟨b, hb, hq⟩ := h
  have h' := (block_bound hL hb).2
  have := rg hq (by omega)
  rcases h' with ⟨h1, h2, h3⟩ | h' | h'
  · exact .inr (.inr ⟨by omega, by omega, h3 _ this.1 this.2⟩)
  · exact .inl (by omega)
  · exact .inr (.inl (by omega))

/-- `RowSet::append`'s blocks are live. -/
theorem mem_bs {b : BitVec 64 × Nat} : b ∈ (A L).Bs ↔ b = (0x30000#64, 584 * L) ∨ ∃ j < L, ∃ x ∈ itemOff.take 3, b = itemB j x := by
  simp only [A, List.mem_cons, List.mem_flatMap, List.mem_range, List.mem_map]
  exact or_congr_right ⟨fun ⟨j, hj, x, hx, e⟩ ↦ ⟨j, hj, x, hx, e.symm⟩, fun ⟨j, hj, x, hx, e⟩ ↦ ⟨j, hj, x, hx, e.symm⟩⟩

theorem bs_live {b : BitVec 64 × Nat} (h : b ∈ (A L).Bs) : b ∈ blocks L s :=
  mem_blocks.2 (.inr (.inr (.inr (.inr ((mem_bs.1 h).imp_right fun ⟨j, hj, x, hx, e⟩ ↦ ⟨j, hj, x, List.mem_of_mem_take hx, e⟩)))))

theorem bs_iff (hL : 0 < L ∧ L ≤ 65) {q : BitVec 64} {b : BitVec 64 × Nat} (hb : b ∈ (A L).Bs) (h : InRange b.1 b.2 q) :
    0x30000 ≤ q.toNat ∧ q.toNat < 0x50400 := by
  rcases mem_bs.1 hb with rfl | ⟨j, hj, x, hx, rfl⟩
  · have := rg h (by simp only [BitVec.toNat_ofNat]; omega)
    simp only [BitVec.toNat_ofNat] at this
    omega
  · have hx := List.mem_of_mem_take hx
    have h1 := item_bound hx
    have h2 := itemB_toNat (j := j) (by omega) hx
    have := rg h (by rw [h2]; show _ + x.2 ≤ _; omega)
    rw [h2] at this
    have : (itemB j x).2 = x.2 := rfl
    omega

theorem stk_iff {q : BitVec 64} (h : stk 0x20000#64 568 q) : 0x1FDC0 ≤ q.toNat ∧ q.toNat < 0x20990 := by
  unfold stk InRange at h; bv_omega

theorem statics_iff {q : BitVec 64} (h : Statics q) : 0x10600 ≤ q.toNat ∧ q.toNat < 0x10648 := by
  rcases h with h | h | h
  · rw [a_topo] at h
    have := rg (a := 0x10600#64) (n := 20) h (by decide); simp only [BitVec.toNat_ofNat] at this; omega
  · rw [a_pool] at h
    have := rg (a := 0x10620#64) (n := 12) h (by decide); simp only [BitVec.toNat_ofNat] at this; omega
  · rw [a_panic] at h
    have := rg (a := 0x10640#64) (n := 8) h (by decide); simp only [BitVec.toNat_ofNat] at this; omega

theorem vt_iff (tb : Tbl) {q : BitVec 64} (h : InRange (tb.vt + BitVec.ofNat 64 vtableCall) 8 q) :
    0x10A00 ≤ q.toNat ∧ q.toNat < 0x10B80 := by
  rw [a_tbl] at h
  have hi := tb.idx_le
  have e : (BitVec.ofNat 64 (0x10A00 + 0x40 * tb.idx) + BitVec.ofNat 64 vtableCall).toNat = 0x10A28 + 0x40 * tb.idx := by
    unfold vtableCall; bv_omega
  have := rg h (by rw [e]; omega)
  rw [e] at this
  omega

theorem tlsld_iff {q : BitVec 64} (h : InRange (addrOf inTaskTlsld) 16 q) : 0x10C00 ≤ q.toNat ∧ q.toNat < 0x10C10 := by
  rw [a_tlsld] at h
  exact rg (a := 0x10C00#64) (n := 16) h (by decide)

theorem it_eq : (F L).it = 0x10348#64 := by
  show tls 0 + addrOf inTaskDtpoffLabel = _
  rw [a_inTask]; rfl

theorem it_iff {q : BitVec 64} (h : InRange (F L).it 1 q) : q.toNat = 0x10348 := by
  rw [it_eq] at h
  have := rg (a := 0x10348#64) (n := 1) h (by decide)
  simp only [BitVec.toNat_ofNat] at this
  omega

/-! ## The rows and the counts -/

theorem nc_iff {tb : Tbl} {j c : Nat} (h : c < (A L).nc tb j) : tb = .xor ∧ c = 0 := by
  cases tb <;> simp [A] at h ⊢
  exact h

theorem vec_eq (pp : BitVec 64) (j : Nat) : ((A L).Q 0x30000#64 L pp .xor).vec j 0 = BitVec.ofNat 64 (0x40000 + 1024 * j + 0x40) := by
  simp [ASrc.Q, Parts.vec, A]

/-- An address past one of an output's items. -/
theorem ioff (j o i : Nat) : BitVec.ofNat 64 (0x40000 + 1024 * j + o) + BitVec.ofNat 64 i = BitVec.ofNat 64 (0x40000 + 1024 * j + (o + i)) := by
  rw [← BitVec.ofNat_add, Nat.add_assoc]

/-- The bytes that output `j`'s fixup writes: its row's first count. -/
theorem seg_iff {j : Nat} (hj : j < 65) {q : BitVec 64} (h : segReg (F L).fx j q) :
    0x40000 + 1024 * j + 0x88 ≤ q.toNat ∧ q.toNat < 0x40000 + 1024 * j + 0x8C := by
  obtain ⟨x, hx, hq⟩ := h
  rw [show (F L).fx j = [(BitVec.ofNat 64 (0x40000 + 1024 * j + 0x88), 3 + j)] from rfl, List.mem_singleton] at hx
  subst hx
  exact irg (o := 0x88) (n := 4) hj (by decide) hq

/-- The addresses of the pc's counts: the run's, then each output's. -/
theorem count0 : countAddr (F L).tot (F L).seg 0 0 = 0x10E00#64 := rfl
theorem countS (j : Nat) : countAddr (F L).tot (F L).seg 0 (j + 1) = BitVec.ofNat 64 (0x40000 + 1024 * j + 0) := by
  show BitVec.ofNat 64 (0x40000 + 1024 * j + 0) + BitVec.ofNat 64 (4 * 0) = _
  rw [Nat.mul_zero, BitVec.add_zero]

/-- The bytes that the count pass writes. -/
theorem slot_iff (hL : 0 < L ∧ L ≤ 65) {j : Nat} (hj : j < 1) {q : BitVec 64} (h : slotReg (F L).tot (F L).seg L j q) :
    (0x10E00 ≤ q.toNat ∧ q.toNat < 0x10E04) ∨ ∃ j < L, 0x40000 + 1024 * j ≤ q.toNat ∧ q.toNat < 0x40000 + 1024 * j + 4 := by
  obtain rfl : j = 0 := by omega
  obtain ⟨x, -, hx, -, hq⟩ := h
  replace hq : InRange (countAddr (F L).tot (F L).seg 0 x) 4 q := hq
  rcases x with _ | j
  · rw [count0] at hq
    exact .inl (rg (a := 0x10E00#64) (n := 4) hq (by decide))
  · rw [countS] at hq
    exact .inr ⟨j, by omega, irg (o := 0) (n := 4) (by omega) (by decide) hq⟩

theorem slot_of {q : BitVec 64} (hL : 0 < L ∧ L ≤ 65)
    (h : (0x10E00 ≤ q.toNat ∧ q.toNat < 0x10E04) ∨ ∃ j < L, 0x40000 + 1024 * j ≤ q.toNat ∧ q.toNat < 0x40000 + 1024 * j + 4) :
    slotReg (F L).tot (F L).seg L 0 q := by
  rcases h with h | ⟨j, hj, h⟩
  · refine ⟨0, Nat.le_refl _, by omega, by omega, ?_⟩
    show InRange (countAddr (F L).tot (F L).seg 0 0) 4 q
    rw [count0]
    exact (ProverX64V3Clmul.Runtime.inRange_iff (a := 0x10E00#64) (n := 4) (by decide)).2 h
  · refine ⟨j + 1, Nat.zero_le _, by omega, by omega, ?_⟩
    show InRange (countAddr (F L).tot (F L).seg 0 (j + 1)) 4 q
    rw [countS]
    exact iin (o := 0) (by omega) (by decide) h

/-- The bytes that a pass writes, by address. -/
def PassAt (L n : Nat) : Prop :=
  (0x10E00 ≤ n ∧ n < 0x10E04) ∨ ∃ j < L, (0x40000 + 1024 * j ≤ n ∧ n < 0x40000 + 1024 * j + 4) ∨
    (0x40000 + 1024 * j + 0x88 ≤ n ∧ n < 0x40000 + 1024 * j + 0x8C)

theorem pass_iff (hL : 0 < L ∧ L ≤ 65) {q : BitVec 64} (h : (F L).PassW q) : PassAt L q.toNat := by
  rcases h with ⟨k, hk, h⟩ | ⟨j, hj, h⟩
  · have hk : k < L := hk
    exact .inr ⟨k, hk, .inr (seg_iff (by omega) h)⟩
  · exact (slot_iff hL hj h).imp_right fun ⟨j, hj, h⟩ ↦ ⟨j, hj, .inl h⟩

/-- A byte off the passes' words, below the outputs' items or in item bytes that they do not write. -/
theorem not_pass {n : Nat} (h : (n < 0x40000 ∧ ¬ (0x10E00 ≤ n ∧ n < 0x10E04)) ∨
    ((n - 0x40000) % 1024 ≥ 4 ∧ ¬ (0x88 ≤ (n - 0x40000) % 1024 ∧ (n - 0x40000) % 1024 < 0x8C) ∧ 0x40000 ≤ n)) : ¬ PassAt L n := by
  rintro (h' | ⟨j, -, h'⟩) <;> omega

/-- The addresses of the bytes that only the two passes may write before the call. -/
def FirmAt (n : Nat) : Prop :=
  (0x10340 ≤ n ∧ n < 0x10348) ∨ (0x10600 ≤ n ∧ n < 0x10660) ∨ (0x10700 ≤ n ∧ n < 0x10D00) ∨
    (0x10D80 ≤ n ∧ n < 0x10F00) ∨ (0x10F18 ≤ n ∧ n < 0x12000) ∨ (0x30000 ≤ n ∧ n < 0x58000)

theorem still {q : BitVec 64} (h : FirmAt q.toNat ∨ (0x10F00 ≤ q.toNat ∧ q.toNat < 0x10F18)) : (F L).Still q := by
  unfold FirmAt at h
  exact
  { m := mapped (by omega) (by omega)
    off := offRt (by omega) (by omega) (by omega)
    stk := fun hs ↦ by have := stk_iff hs; omega
    it := fun hi ↦ by have := it_iff hi; omega
    pool := fun _ ↦ ⟨fun hp ↦ by have := pool_iff hp; omega, fun hl ↦ by have := late_iff (s := sig L 0) rfl hl; omega⟩ }

theorem no_steps {q : BitVec 64} : ¬ InRegions ((F L).h0.block 200) q := fun ⟨b, hb, _⟩ ↦ by
  rw [show (F L).h0.block 200 = [] from rfl] at hb; cases hb

theorem sv_iff {q : BitVec 64} (h : InRange (F L).sv 24 q) : 0x10F00 ≤ q.toNat ∧ q.toNat < 0x10F18 :=
  rg (a := 0x10F00#64) (n := 24) h (by decide)

theorem firm {q : BitVec 64} (h : FirmAt q.toNat) : (F L).Firm q where
  toStill := still (.inl h)
  steps := no_steps
  sv := fun hs ↦ by have := sv_iff hs; unfold FirmAt at h; omega

/-- The sources' rows and offsets. -/
theorem src_iff (hL : 0 < L ∧ L ≤ 65) {q : BitVec 64} (h : (F L).SrcReads q) : 0x40000 ≤ q.toNat ∧ q.toNat < 0x50400 := by
  obtain ⟨tb, j, hj, c, hc, h⟩ := h
  obtain ⟨rfl, rfl⟩ := nc_iff hc
  have hj : j < L := hj
  rcases h with h | h
  · have := irg (j := j) (o := 0x80) (n := 24) (by omega) (by decide) h; omega
  · have := irg (j := j) (o := 0) (n := 4) (by omega) (by decide) h; omega

/-- The outputs. -/
theorem out_iff (hL : 0 < L ∧ L ≤ 65) {q : BitVec 64} (h : InRange 0x30000#64 (584 * L) q) : 0x30000 ≤ q.toNat ∧ q.toNat < 0x39448 := by
  have := rg h (by simp only [BitVec.toNat_ofNat]; omega)
  simp only [BitVec.toNat_ofNat] at this
  omega

/-- The other bytes that `RowSet::append` or the way to it reads. -/
theorem reads_iff (hL : 0 < L ∧ L ≤ 65) {q : BitVec 64} (h : (F L).Reads q) :
    (0x10340 ≤ q.toNat ∧ q.toNat < 0x10348) ∨ (0x10600 ≤ q.toNat ∧ q.toNat < 0x10648) ∨
      (0x10A00 ≤ q.toNat ∧ q.toNat < 0x10C10) ∨ (0x10F40 ≤ q.toNat ∧ q.toNat < 0x11000) ∨ (0x30000 ≤ q.toNat ∧ q.toNat < 0x39448) ∨
      ∃ j < 65, 0x40000 + 1024 * j + 0x48 ≤ q.toNat ∧ q.toNat < 0x40000 + 1024 * j + 0x58 := by
  rcases h with h | ⟨tb, c, hc, -⟩ | ⟨tb, h⟩ | h | h | h | ⟨tb, j, hj, c, hc, h⟩ | h
  · have := rg (a := 0x10F40#64) (n := 192) h (by decide); simp only [BitVec.toNat_ofNat] at this; omega
  · exact absurd hc (Nat.not_lt_zero _)
  · have := vt_iff tb h; omega
  · have := tlsld_iff h; omega
  · have := statics_iff h; omega
  · have := rg (a := 0x10340#64) (n := 8) h (by decide); simp only [BitVec.toNat_ofNat] at this; omega
  · obtain ⟨rfl, rfl⟩ := nc_iff hc
    have hj : j < L := hj
    replace h : InRange (((A L).Q 0x30000#64 L 0 .xor).vec j 0 + BitVec.ofNat 64 8) 16 q := h
    rw [vec_eq, ioff] at h
    exact .inr (.inr (.inr (.inr (.inr ⟨j, by omega, irg (by omega) (by decide) h⟩))))
  · have := out_iff hL h; omega

/-- **The witness reaches the fixups' words**: a byte that output `j`'s fixup writes is one of a row that `RowSet::append`
reads. -/
theorem fix_read (hL : 0 < L ∧ L ≤ 65) {j : Nat} (hj : j < L) : segReg (F L).fx j (BitVec.ofNat 64 (0x40000 + 1024 * j + 0x88)) ∧
    (F L).SrcReads (BitVec.ofNat 64 (0x40000 + 1024 * j + 0x88)) := by
  have e : (BitVec.ofNat 64 (0x40000 + 1024 * j + 0x88)).toNat = 0x40000 + 1024 * j + 0x88 := by rw [BitVec.toNat_ofNat]; omega
  exact ⟨⟨_, List.mem_singleton_self _, iin (by omega) (by decide) (by omega)⟩, .xor, j, hj, 0, by simp [F, A],
    .inl (iin (j := j) (o := 0x80) (n := 24) (by omega) (by decide) (by omega))⟩

/-- **The witness reaches the count pass's words**: a byte that it writes for output `j` is one of the offsets that
`RowSet::append` reads. -/
theorem slot_read (hL : 0 < L ∧ L ≤ 65) {j : Nat} (hj : j < L) : slotReg (F L).tot (F L).seg (F L).L 0 (BitVec.ofNat 64 (0x40000 + 1024 * j + 0)) ∧
    (F L).SrcReads (BitVec.ofNat 64 (0x40000 + 1024 * j + 0)) := by
  have e : (BitVec.ofNat 64 (0x40000 + 1024 * j + 0)).toNat = 0x40000 + 1024 * j + 0 := by rw [BitVec.toNat_ofNat]; omega
  exact ⟨slot_of hL (.inr ⟨j, hj, by omega⟩), .xor, j, hj, 0, by simp [F, A],
    .inr (iin (j := j) (o := 0) (n := 4) (by omega) (by decide) (by omega))⟩

end

end ProverX64V3Clmul.Pool.FinishCall.WitnessTwo
