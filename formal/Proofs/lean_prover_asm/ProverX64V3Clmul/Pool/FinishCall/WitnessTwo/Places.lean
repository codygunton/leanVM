module

public import ProverX64V3Clmul.Pool.FinishCall.WitnessTwo.Image

/-!
# The witness of `RowSet::append`'s call after both passes: the places of its bytes

Each region that the hypotheses name is an interval of addresses (`…_iff`), so that two regions are apart by arithmetic.
`still`, `firm`: a byte at a place that only the two passes may write.
-/

namespace ProverX64V3Clmul.Pool.FinishCall.WitnessTwo

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Trace.Append (Tbl InLive Parts)

@[expose] public section

attribute [local instance] witLabels

/-- An address in a region, as numbers. -/
theorem rg {a q : BitVec 64} {n : Nat} (h : InRange a n q) (hn : a.toNat + n ≤ 2 ^ 64) :
    a.toNat ≤ q.toNat ∧ q.toNat < a.toNat + n := (ProverX64V3Clmul.Runtime.inRange_iff hn).1 h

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

theorem no_line {i : Nat} {q : BitVec 64} : ¬ InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 q := fun h ↦ by
  simp [lineBlock, InRange] at h

/-- A byte off the runtime's state. -/
theorem offRt {q : BitVec 64} (ho : ¬ σ.own q) (hg : q.toNat < 0x10D00 ∨ 0x10D68 ≤ q.toNat)
    (hc : ¬ (0x10300 ≤ q.toNat ∧ q.toNat < 0x10328) ∧ ¬ (0x10400 ≤ q.toNat ∧ q.toNat < 0x10428)) :
    OffRt σ 2 tls 0 lines q :=
  ⟨ho, gotApart1 hg, fun i hi hs ↦ hs.elim (fun h ↦ by have := cell_iff hi h; omega) no_line⟩

/-! ## The pool -/

theorem once0 : WordAt mem (onceAddr 0x12300#64 0) 4 3 := by w_at
theorem hand1 : threadOf mem 0x12300#64 1 = 0x12400#64 := by
  have h : WordAt mem (0x12300#64 + BitVec.ofNat 64 (workerBytes * 1)) 8 0x12400 := by w_at
  unfold threadOf
  rw [h.2]

theorem pool_iff {q : BitVec 64} (h : PoolMem 0x12000#64 0x12300#64 2 mem q) :
    (0x12000 ≤ q.toNat ∧ q.toNat < 0x12280) ∨ (0x12300 ≤ q.toNat ∧ q.toNat < 0x12330) ∨
      (0x12428 ≤ q.toNat ∧ q.toNat < 0x1242C) := by
  rcases h with ⟨-, h | h | ⟨i, hi, hw, h⟩⟩
  · exact .inl (rg (a := 0x12000#64) (n := 640) h (by decide))
  · exact .inr (.inl (rg (a := 0x12300#64) (n := 48) h (by decide)))
  · rcases two hi with rfl | rfl
    · exact absurd (hw.2.symm.trans once0.2) (by decide)
    · have e : BitVec.ofNat 64 (wordOf mem (0x12300#64 + BitVec.ofNat 64 (workerBytes * 1)) 8) = 0x12400#64 := hand1
      rw [e] at h
      exact .inr (.inr (rg (a := 0x12428#64) (n := 4) h (by decide)))

/-! ## The blocks, the image -/

theorem live_iff {q : BitVec 64} (h : InLive σ q) :
    (0x11000 ≤ q.toNat ∧ q.toNat < 0x12430) ∨ (0x13800 ≤ q.toNat ∧ q.toNat < 0x139C8) := by
  obtain ⟨b, hb, hq⟩ := h
  simp only [σ, blocks, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (have := rg hq (by decide); simp only [BitVec.toNat_ofNat] at this; omega)

theorem bs_iff {q : BitVec 64} {b : BitVec 64 × Nat} (hb : b ∈ A.Bs) (h : InRange b.1 b.2 q) :
    0x11000 ≤ q.toNat ∧ q.toNat < 0x11758 := by
  simp only [A, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (have := rg h (by decide); simp only [BitVec.toNat_ofNat] at this; omega)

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

theorem it_eq : F.it = 0x10348#64 := by
  show tls 0 + addrOf inTaskDtpoffLabel = _
  rw [a_inTask]; rfl

theorem it_iff {q : BitVec 64} (h : InRange F.it 1 q) : q.toNat = 0x10348 := by
  rw [it_eq] at h
  have := rg (a := 0x10348#64) (n := 1) h (by decide)
  simp only [BitVec.toNat_ofNat] at this
  omega

/-! ## The rows and the counts -/

theorem nc_iff {tb : Tbl} {j c : Nat} (h : c < A.nc tb j) : tb = .xor ∧ c = 0 := by
  cases tb <;> simp [A] at h ⊢
  exact h

theorem vec_eq (pp : BitVec 64) (j : Nat) : (A.Q 0x11000#64 2 pp .xor).vec j 0 = BitVec.ofNat 64 (0x11600 + 0x40 * j) := by
  simp [ASrc.Q, Parts.vec, A]

/-- The bytes that the fixups write: each row's first count. -/
theorem seg_iff {k : Nat} (hk : k < 2) {q : BitVec 64} (h : segReg F.fx k q) :
    (k = 0 ∧ 0x11708 ≤ q.toNat ∧ q.toNat < 0x1170C) ∨ (k = 1 ∧ 0x11748 ≤ q.toNat ∧ q.toNat < 0x1174C) := by
  obtain ⟨x, hx, hq⟩ := h
  rw [show F.fx k = [(BitVec.ofNat 64 (0x11708 + 0x40 * k), 3 + k)] from rfl, List.mem_singleton] at hx
  subst hx
  rcases two hk with rfl | rfl
  · exact .inl ⟨rfl, rg (a := 0x11708#64) (n := 4) hq (by decide)⟩
  · exact .inr ⟨rfl, rg (a := 0x11748#64) (n := 4) hq (by decide)⟩

/-- The addresses of the pc's counts: the run's, then each output's. -/
theorem count0 : countAddr F.tot F.seg 0 0 = 0x10E00#64 := by decide
theorem count1 : countAddr F.tot F.seg 0 1 = 0x11500#64 := by decide
theorem count2 : countAddr F.tot F.seg 0 2 = 0x11540#64 := by decide

/-- The bytes that the count pass writes. -/
theorem slot_iff {j : Nat} (hj : j < 1) {q : BitVec 64} (h : slotReg F.tot F.seg 2 j q) :
    (0x10E00 ≤ q.toNat ∧ q.toNat < 0x10E04) ∨ (0x11500 ≤ q.toNat ∧ q.toNat < 0x11504) ∨
      (0x11540 ≤ q.toNat ∧ q.toNat < 0x11544) := by
  obtain rfl : j = 0 := by omega
  obtain ⟨x, -, hx, -, hq⟩ := h
  replace hq : InRange (countAddr F.tot F.seg 0 x) 4 q := hq
  rcases (show x = 0 ∨ x = 1 ∨ x = 2 by omega) with rfl | rfl | rfl
  · rw [count0] at hq; exact .inl (rg (a := 0x10E00#64) (n := 4) hq (by decide))
  · rw [count1] at hq; exact .inr (.inl (rg (a := 0x11500#64) (n := 4) hq (by decide)))
  · rw [count2] at hq; exact .inr (.inr (rg (a := 0x11540#64) (n := 4) hq (by decide)))

/-- The bytes that a pass writes, by address. -/
def PassAt (n : Nat) : Prop :=
  (0x11708 ≤ n ∧ n < 0x1170C) ∨ (0x11748 ≤ n ∧ n < 0x1174C) ∨ (0x10E00 ≤ n ∧ n < 0x10E04) ∨
    (0x11500 ≤ n ∧ n < 0x11504) ∨ (0x11540 ≤ n ∧ n < 0x11544)

theorem pass_iff {q : BitVec 64} (h : F.PassW q) : PassAt q.toNat := by
  unfold PassAt
  rcases h with ⟨k, hk, h⟩ | ⟨j, hj, h⟩
  · have := seg_iff hk h; omega
  · have := slot_iff hj h; omega

/-- The addresses of the bytes that only the two passes may write before the call. -/
def FirmAt (n : Nat) : Prop :=
  (0x10340 ≤ n ∧ n < 0x10348) ∨ (0x10600 ≤ n ∧ n < 0x10660) ∨ (0x10700 ≤ n ∧ n < 0x10D00) ∨
    (0x10D80 ≤ n ∧ n < 0x10F00) ∨ (0x10F18 ≤ n ∧ n < 0x12000) ∨ (0x13800 ≤ n ∧ n < 0x14000)

theorem still {q : BitVec 64} (h : FirmAt q.toNat ∨ (0x10F00 ≤ q.toNat ∧ q.toNat < 0x10F18)) : F.Still q := by
  unfold FirmAt at h
  exact
  { m := m_low (by omega) (by omega)
    off := offRt (fun ho ↦ by have ho : _ ∨ _ := ho; omega) (by omega) (by omega)
    stk := fun hs ↦ by have := stk_iff hs; omega
    it := fun hi ↦ by have := it_iff hi; omega
    pool := fun _ ↦ ⟨fun hp ↦ by have := pool_iff hp; omega, fun hl ↦ by have := late_iff rfl hl; omega⟩ }

theorem no_steps {q : BitVec 64} : ¬ InRegions (F.h0.block 200) q := fun ⟨b, hb, _⟩ ↦ by
  rw [show F.h0.block 200 = [] from rfl] at hb; cases hb

theorem sv_iff {q : BitVec 64} (h : InRange F.sv 24 q) : 0x10F00 ≤ q.toNat ∧ q.toNat < 0x10F18 :=
  rg (a := 0x10F00#64) (n := 24) h (by decide)

theorem firm {q : BitVec 64} (h : FirmAt q.toNat) : F.Firm q where
  toStill := still (.inl h)
  steps := no_steps
  sv := fun hs ↦ by have := sv_iff hs; unfold FirmAt at h; omega

/-- The sources' rows and offsets. -/
theorem src_iff {q : BitVec 64} (h : F.SrcReads q) :
    (0x11500 ≤ q.toNat ∧ q.toNat < 0x11544) ∨ (0x11700 ≤ q.toNat ∧ q.toNat < 0x11758) := by
  obtain ⟨tb, j, hj, c, hc, h⟩ := h
  obtain ⟨rfl, rfl⟩ := nc_iff hc
  rcases two hj with rfl | rfl <;> rcases h with h | h
  · have := rg (a := 0x11700#64) (n := 24) h (by decide); simp only [BitVec.toNat_ofNat] at this; omega
  · have := rg (a := 0x11500#64) (n := 4) h (by decide); simp only [BitVec.toNat_ofNat] at this; omega
  · have := rg (a := 0x11740#64) (n := 24) h (by decide); simp only [BitVec.toNat_ofNat] at this; omega
  · have := rg (a := 0x11540#64) (n := 4) h (by decide); simp only [BitVec.toNat_ofNat] at this; omega

/-- The other bytes that `RowSet::append` or the way to it reads. -/
theorem reads_iff {q : BitVec 64} (h : F.Reads q) :
    (0x10340 ≤ q.toNat ∧ q.toNat < 0x10348) ∨ (0x10600 ≤ q.toNat ∧ q.toNat < 0x10648) ∨
      (0x10A00 ≤ q.toNat ∧ q.toNat < 0x10C10) ∨ (0x10F40 ≤ q.toNat ∧ q.toNat < 0x11490) ∨
      (0x11600 ≤ q.toNat ∧ q.toNat < 0x11658) := by
  rcases h with h | ⟨tb, c, hc, -⟩ | ⟨tb, h⟩ | h | h | h | ⟨tb, j, hj, c, hc, h⟩ | h
  · have := rg (a := 0x10F40#64) (n := 192) h (by decide); simp only [BitVec.toNat_ofNat] at this; omega
  · exact absurd hc (Nat.not_lt_zero _)
  · have := vt_iff tb h; omega
  · have := tlsld_iff h; omega
  · have := statics_iff h; omega
  · have := rg (a := 0x10340#64) (n := 8) h (by decide); simp only [BitVec.toNat_ofNat] at this; omega
  · obtain ⟨rfl, rfl⟩ := nc_iff hc
    replace h : InRange ((A.Q 0x11000#64 2 0 .xor).vec j 0 + 8#64) 16 q := h
    rw [vec_eq] at h
    rcases two hj with rfl | rfl
    · have := rg (a := 0x11608#64) (n := 16) h (by decide); simp only [BitVec.toNat_ofNat] at this; omega
    · have := rg (a := 0x11648#64) (n := 16) h (by decide); simp only [BitVec.toNat_ofNat] at this; omega
  · have := rg (a := 0x11000#64) (n := 1168) h (by decide); simp only [BitVec.toNat_ofNat] at this; omega

/-- **The witness reaches the fixups' words**: a byte that output `j`'s fixup writes is one of a row that `RowSet::append`
reads. -/
theorem fix_read {j : Nat} (hj : j < 2) : segReg F.fx j (BitVec.ofNat 64 (0x11708 + 0x40 * j)) ∧
    F.SrcReads (BitVec.ofNat 64 (0x11708 + 0x40 * j)) := by
  refine ⟨⟨_, List.mem_singleton_self _, by simp [InRange]⟩, .xor, j, hj, 0, by simp [F, A], .inl ?_⟩
  show InRange (BitVec.ofNat 64 (0x11700 + 0x40 * j)) 24 _
  unfold InRange; bv_omega

/-- **The witness reaches the count pass's words**: a byte that it writes for output `j` is one of the offsets that
`RowSet::append` reads. -/
theorem slot_read {j : Nat} (hj : j < 2) : slotReg F.tot F.seg F.L 0 (BitVec.ofNat 64 (0x11500 + 0x40 * j)) ∧
    F.SrcReads (BitVec.ofNat 64 (0x11500 + 0x40 * j)) := by
  refine ⟨⟨j + 1, by omega, by show j + 1 < 0 + (2 + 1); omega, by show j + 1 < 2 + 1; omega, ?_⟩, .xor, j, hj, 0, by simp [F, A],
    .inr ?_⟩
  · show InRange (countAddr F.tot F.seg 0 (j + 1)) 4 _
    rcases two hj with rfl | rfl
    · rw [count1]; unfold InRange; decide
    · rw [count2]; unfold InRange; decide
  · show InRange (BitVec.ofNat 64 (0x11500 + 0x40 * j)) 4 _
    simp [InRange]

end

end ProverX64V3Clmul.Pool.FinishCall.WitnessTwo
