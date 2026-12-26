module

public import ProverX64V3Clmul.Pool.FinishCall.Witness
public import ProverX64V3Clmul.Pool.FinishCall.AtSite
import ProverAsm.Heavy

/-!
# The witness of `finish` with rows: its memory

The memory of `WitnessRows` (`mem`), its words, the runtime, the scratches, the fixup and the caller's values,
and what each byte that `finish` names is: by place (`..._iff`).
-/

namespace ProverX64V3Clmul.Pool.FinishCall.WitnessRows

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Pool.FinishCall
open ProverX64V3Clmul.Pool.FinishCall.Witness (witLabels a_topo a_pool a_panic a_jt a_arm a_fixVt a_cntVt a_tlsld
  a_dtpoff a_tbl l_fixTr l_cntTr l_tblTr l_syms got_labels gotAddr_add gotApart gotApart1 wR wIt wCell wRs wSv
  wRows wrt not_stk stk_iff not_it statics_iff)
open ProverX64V3Clmul.Trace.Append (Tbl xorIt InLive Parts)
open ProverAsm.Model.Segments (Segment Over RawTable foldHash h2)

@[expose] public section

attribute [local instance] witLabels

/-! ## The memory -/

/-- The low bytes' words, by offset from `0x10000`; every other byte `0`, but the overlay's control bytes. -/
def words : List (Nat × Nat) :=
  [(0x220, 0x10E00), (0x228, 1), (0x600, 2), (0x620, 0x12000), (0xE00, 5), (0x1020, 0x11300), (0x1028, 1),
    (0x1038, 0x11400), (0x1040, 1), (0x1140, 0x11600), (0x1148, 1), (0x1198, 0x11800), (0x11A0, 1), (0x11B0, 1),
    (0x1300, 2), (0x1400, 1), (0x1408, 0x11500), (0x1410, 1), (0x1508, 4), (0x1510, 2 ^ 32), (0x17F8, 3 * 2 ^ 32),
    (0x2240, 0x12300), (0x2248, 2), (0x2308, 1), (0x2320, 1)]

/-- The low bytes' byte `k`, from `0x10000`. -/
def lowByte (k : Nat) : UInt8 :=
  if 0x1801 ≤ k ∧ k < 0x1811 then 0xFF
  else ((words.find? fun w ↦ w.1 ≤ k && decide (k < w.1 + 8)).map fun w ↦ UInt8.ofNat (w.2 / 256 ^ (k - w.1))).getD 0

/-- The frame's words, by offset from `R`. -/
def frameVal (o : Nat) : Nat :=
  if o = 16 then 1 else if o = 24 then 0x11000 else if o = 64 then 0x10100 else if o = 104 then 0x11248
  else if o = 120 then 0x10200 else if o = 272 then 0x10400 else if o = 984 then 2 ^ 55 - 2
  else if o = 992 then 0x10500 else 0

/-- The stack's byte `k`, from `R - 376`. -/
def stkByte (k : Nat) : UInt8 := UInt8.ofNat (frameVal ((k - 376) / 8 * 8) / 256 ^ ((k - 376) % 8))

/-- The memory with its value, opaque: the kernel compares two facts about it by their addresses and never
runs the writes. -/
opaque memBox : { d : DataMem // d = writeBytes (writeBytes ∅ 0x10000#64 lowByte 0x3000) 0x1FE88#64 stkByte 2824 } :=
  ⟨_, rfl⟩

/-- The memory: the low bytes and the stack. -/
def mem : DataMem := memBox.1

theorem mem_eq : mem = writeBytes (writeBytes ∅ 0x10000#64 lowByte 0x3000) 0x1FE88#64 stkByte 2824 := memBox.2

theorem get_stk {q : BitVec 64} (h1 : 0x1FE88 ≤ q.toNat) (h2 : q.toNat < 0x20990) :
    mem.get? q = some (stkByte (q.toNat - 0x1FE88)) := by
  have e : (q - 0x1FE88#64).toNat = q.toNat - 0x1FE88 := by bv_omega
  rw [mem_eq, get?_writeBytes _ _ _ _ _ (by decide), e, ite_eq_left (by omega)]

theorem get_low {q : BitVec 64} (h1 : 0x10000 ≤ q.toNat) (h2 : q.toNat < 0x13000) :
    mem.get? q = some (lowByte (q.toNat - 0x10000)) := by
  have e : (q - 0x10000#64).toNat = q.toNat - 0x10000 := by bv_omega
  have e' : ¬ (q - 0x1FE88#64).toNat < 2824 := by bv_omega
  rw [mem_eq, get?_writeBytes _ _ _ _ _ (by decide), ite_eq_right e', get?_writeBytes _ _ _ _ _ (by decide), e,
    ite_eq_left (by omega)]

theorem m_low {q : BitVec 64} (h1 : 0x10000 ≤ q.toNat) (h2 : q.toNat < 0x13000) : (mem.get? q).isSome := by
  rw [get_low h1 h2]; rfl

theorem m_stk {q : BitVec 64} (h1 : 0x1FE88 ≤ q.toNat) (h2 : q.toNat < 0x20990) : (mem.get? q).isSome := by
  rw [get_stk h1 h2]; rfl

/-- **A word of the low bytes**, its bytes checked. -/
theorem word {a : BitVec 64} {n v : Nat} (h1 : 0x10000 ≤ a.toNat) (h2 : a.toNat + n ≤ 0x13000) (hv : v < 256 ^ n)
    (h : ∀ i < n, lowByte (a.toNat - 0x10000 + i) = UInt8.ofNat (v / 256 ^ i)) : WordAt mem a n v :=
  wordAt_of_digits hv fun i hi ↦ by
    have e : (a + BitVec.ofNat 64 i).toNat = a.toNat + i := by bv_omega
    rw [get_low (by omega) (by omega), e, ← h i hi, show a.toNat + i - 0x10000 = a.toNat - 0x10000 + i by omega]

/-- A word of the low bytes at a literal address. -/
local macro "w_at" : tactic => `(tactic| exact word (by decide) (by decide) (by decide) (by decide))

theorem wordFrame {o v : Nat} (ho : o % 8 = 0) (hlt : o + 8 ≤ 2448) (hv : frameVal o = v) (hv' : v < 2 ^ 64) :
    WordAt mem (0x20000#64 + BitVec.ofNat 64 o) 8 v :=
  wordAt_of_digits (by simpa using hv') fun i hi ↦ by
    have e : (0x20000#64 + BitVec.ofNat 64 o + BitVec.ofNat 64 i).toNat = 0x20000 + o + i := by bv_omega
    rw [get_stk (by omega) (by omega), e, stkByte,
      show (0x20000 + o + i - 0x1FE88 - 376) / 8 * 8 = o by omega,
      show (0x20000 + o + i - 0x1FE88 - 376) % 8 = i by omega, hv]

/-! ## The values -/

/-- The runtime owns nothing; the outputs' block, its counts', its chunks' `Vec`'s, its rows', the `Pool`
and its workers are live. -/
def σ : RtState := ⟨fun _ ↦ False, [(0x11000#64, 584), (0x11300#64, 4), (0x11400#64, 24), (0x11500#64, 24),
  (0x12000#64, poolBytes), (0x12300#64, workerBytes * 2)],
  fun i ↦ if i = 0 then 0x10300#64 else 0x10340#64, fun _ ↦ 0, fun _ ↦ 0⟩

/-- The two workers' thread-local storage. -/
def tbs (i : Nat) : BitVec 64 := if i = 0 then 0x10300#64 else 0x10340#64

abbrev lines : Nat → BitVec 64 × Nat := fun _ ↦ (0#64, 0)

/-- The output's one fixup: `3` on its row's first count. -/
abbrev fx : Nat → List (BitVec 64 × Nat) := fun _ ↦ [(0x11508#64, 3)]

/-- The output's counts. -/
abbrev seg : Nat → BitVec 64 := fun _ ↦ 0x11300#64

/-- The overlay's cell: its count was short by `3`. -/
noncomputable def over : Over := ⟨ProverAsm.Model.Execute.Cell.unwritten, 0, 3⟩

/-- The overlay's table: two buckets, the first full, with the cell `0`. -/
noncomputable def table : RawTable Over := ⟨1, 1, fun j ↦ if j = 0 then 0 else 0xFF, fun _ ↦ 0, fun _ ↦ over⟩

/-- The output's segment: the fixup of row `0` of `XOR`, count `0`, on the cell `0`. -/
noncomputable def segment : Segment where
  own := ((0, 0), (0, 0))
  next := (0, 0)
  parLo := 0
  seeds := []
  overlay c := if c = 0 then some over else none
  overlayKeys := [0]
  links _ := []
  events := #[]
  fixups := #[⟨0, 0, 0, 0⟩]
  pending := #[]
  nbump := 0
  rows t := if t = 0 then 1 else 0
  used := 0
  counts := 0
  abandoned := false
  cache _ := none

/-- The output's tables' chunks' `Vec`s: `XOR`'s of one chunk. -/
def cp (t : Nat) : BitVec 64 := if t = 0 then 0x11400#64 else 0#64
def nch (t : Nat) : Nat := if t = 0 then 1 else 0

/-- The bytes the fixups read. -/
abbrev sb : BitVec 64 → Prop := SegFixupsReads 0x11000#64 0x11600#64 0x11800#64 1 1 cp nch

/-- The caller's values: an empty `RowSet`; one output with one `XOR` row, whose bytes after the two passes
are its first count `7` and its `bytecode_read` `6`. -/
def A : ASrc where
  start _ := 0
  hc0 _ := ⟨0#64, 0#64⟩
  c0 _ := 0
  cp0 _ _ := 0#64
  op _ := 0x11300#64
  ol _ := 1
  cp tb _ := if tb = .xor then 0x11400#64 else 0#64
  nc tb _ := if tb = .xor then 1 else 0
  cl _ _ _ := 1
  src _ _ _ := 0x11500#64
  bytes _ _ b := if b = 8 then 7 else if b = 20 then 6 else 0
  Bs := [(0x11000#64, 584), (0x11300#64, 4), (0x11400#64, 24), (0x11500#64, 24)]

/-! ## The bytes, by place -/

/-- The pool's and the workers' bytes. -/
def InPool (q : BitVec 64) : Prop :=
  (0x12000 ≤ q.toNat ∧ q.toNat < 0x12280) ∨ (0x12300 ≤ q.toNat ∧ q.toNat < 0x12330)

theorem cell_iff {i : Nat} {q : BitVec 64} (h : InRange (scratchCell (tbs i) 0) scratchCellBytes q) :
    (0x10300 ≤ q.toNat ∧ q.toNat < 0x10328) ∨ (0x10340 ≤ q.toNat ∧ q.toNat < 0x10368) := by
  unfold scratchCell tbs scratchCellBytes InRange at h
  split at h <;> bv_omega

/-- A byte off the runtime's state: not in the GOT, in no scratch's cell. -/
theorem offRt {q : BitVec 64} (hg : q.toNat < 0x10D00 ∨ 0x10D68 ≤ q.toNat)
    (hc : q.toNat < 0x10300 ∨ 0x10368 ≤ q.toNat) : OffRt σ 2 tbs 0 lines q := by
  refine ⟨fun h ↦ h, gotApart1 hg, fun i hi hs ↦ ?_⟩
  rcases hs with hs | hs
  · have := cell_iff hs; omega
  · simp [lineBlock, InRange] at hs

theorem once {i : Nat} (hi : i < 2) : WordAt mem (0x12300#64 + BitVec.ofNat 64 (workerBytes * i + workerOnce)) 4 1 := by
  match i, hi with
  | 0, _ => w_at
  | 1, _ => w_at

theorem poolMem_iff {q : BitVec 64} (h : PoolMem 0x12000#64 0x12300#64 2 mem q) : InPool q := by
  rcases h with ⟨-, h | h | ⟨i, hi, hw, -⟩⟩
  · unfold poolBytes InRange at h; exact .inl (by bv_omega)
  · unfold workerBytes InRange at h; exact .inr (by bv_omega)
  · exact absurd (hw.2.symm.trans (once hi).2) (by decide)

theorem poolAt : PoolAt 0x12000#64 0x12300#64 2 mem := by
  unfold PoolAt NoPanic
  rw [a_pool, a_panic]
  refine ⟨by w_at, by w_at, fun i hi ↦ ?_, by unfold NoWrap; decide, by w_at, by w_at, by w_at, by w_at, by w_at,
    fun i hi ↦ ?_, by unfold NoWrap; decide, fun q hq ↦ ?_, by w_at⟩
  · unfold poolBytes at hi; exact m_low (by bv_omega) (by bv_omega)
  · unfold workerBytes at hi; exact m_low (by bv_omega) (by bv_omega)
  · have := poolMem_iff hq; unfold InPool at this; exact m_low (by omega) (by omega)

theorem not_pool {q : BitVec 64} (h : ¬ InPool q) {p wp : BitVec 64} (hp : PoolAt p wp 2 mem) :
    ¬ PoolMem p wp 2 mem q := fun hq ↦ by
  obtain ⟨rfl, rfl⟩ := poolAt_unique hp poolAt
  exact h (poolMem_iff hq)

/-- The fixup's word. -/
theorem segReg_iff {k : Nat} {q : BitVec 64} (h : segReg fx k q) : 0x11508 ≤ q.toNat ∧ q.toNat < 0x1150C := by
  obtain ⟨x, hx, hq⟩ := h
  rw [List.mem_singleton] at hx
  subst hx
  unfold InRange at hq
  bv_omega

theorem addr0 : countAddr 0x10E00#64 seg 0 0 = 0x10E00#64 := by decide
theorem addr1 : countAddr 0x10E00#64 seg 0 1 = 0x11300#64 := by decide

/-- The two counts' words. -/
theorem slotReg_iff {j : Nat} (hj : j < 1) {q : BitVec 64} (h : slotReg 0x10E00#64 seg 1 j q) :
    (0x10E00 ≤ q.toNat ∧ q.toNat < 0x10E04) ∨ (0x11300 ≤ q.toNat ∧ q.toNat < 0x11304) := by
  obtain rfl : j = 0 := by omega
  obtain ⟨x, -, -, hx, hq⟩ := h
  replace hq : InRange (countAddr 0x10E00#64 seg 0 x) 4 q := hq
  match x, hx with
  | 0, _ => rw [addr0] at hq; unfold InRange at hq; exact .inl (by bv_omega)
  | 1, _ => rw [addr1] at hq; unfold InRange at hq; exact .inr (by bv_omega)

/-- **A byte only the two passes may write.** -/
theorem still {q : BitVec 64} (h1 : 0x10000 ≤ q.toNat) (h2 : q.toNat < 0x13000)
    (hg : q.toNat < 0x10D00 ∨ 0x10D68 ≤ q.toNat) (hc : q.toNat < 0x10300 ∨ 0x10368 ≤ q.toNat)
    (hi : q.toNat ≠ 0x10100) (hp : ¬ InPool q) : Still wR 368 wIt 2 σ tbs 0 lines mem q :=
  ⟨m_low h1 h2, offRt hg hc, not_stk (by omega), not_it hi, fun _ _ _ h ↦ not_pool hp h⟩

/-- **A quiet byte.** -/
theorem quiet {q : BitVec 64} (h1 : 0x10000 ≤ q.toNat) (h2 : q.toNat < 0x13000)
    (hg : q.toNat < 0x10D00 ∨ 0x10D68 ≤ q.toNat) (hc : q.toNat < 0x10300 ∨ 0x10368 ≤ q.toNat)
    (hi : q.toNat ≠ 0x10100) (hp : ¬ InPool q) (hs : q.toNat < 0x11508 ∨ 0x1150C ≤ q.toNat)
    (ht : q.toNat < 0x10E00 ∨ 0x10E04 ≤ q.toNat) (ho : q.toNat < 0x11300 ∨ 0x11304 ≤ q.toNat) :
    Quiet wR 368 wIt 2 σ tbs 0 lines fx 1 0x10E00#64 seg 1 mem q :=
  let h := still h1 h2 hg hc hi hp
  ⟨h.m, h.off, h.stk, h.it, h.pool, fun _ _ h ↦ by have := segReg_iff h; omega,
    fun _ hj h ↦ by have := slotReg_iff hj h; omega⟩

theorem live_iff {q : BitVec 64} (h : InLive σ q) : (0x11000 ≤ q.toNat ∧ q.toNat < 0x11248) ∨
    (0x11300 ≤ q.toNat ∧ q.toNat < 0x11304) ∨ (0x11400 ≤ q.toNat ∧ q.toNat < 0x11418) ∨
    (0x11500 ≤ q.toNat ∧ q.toNat < 0x11518) ∨ InPool q := by
  obtain ⟨b, hb, hq⟩ := h
  simp only [σ, List.mem_cons, List.not_mem_nil, or_false] at hb
  unfold InPool
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;> unfold InRange at hq <;>
    simp only [poolBytes, workerBytes] at hq <;> bv_omega

/-- What the fixups read. -/
theorem sb_iff {q : BitVec 64} (h : sb q) : (0x11000 ≤ q.toNat ∧ q.toNat < 0x11248) ∨
    (0x11400 ≤ q.toNat ∧ q.toNat < 0x11418) ∨ (0x11600 ≤ q.toNat ∧ q.toNat < 0x1160C) ∨
    (0x117A0 ≤ q.toNat ∧ q.toNat < 0x11811) := by
  rcases h with h | h | ⟨t, ht, h⟩ | ⟨i, hi, h⟩ | ⟨j, hj, h⟩ | ⟨-, i, hi, h | h⟩ | ⟨t, ht, e, he, h⟩
  · unfold InRange at h; bv_omega
  · unfold InRange at h; bv_omega
  · unfold InRange at h; bv_omega
  · unfold InRange at h; bv_omega
  · obtain ⟨h1, rfl⟩ := h; bv_omega
  · have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl <;> unfold bucketAt InRange at h <;> bv_omega
  · have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl <;> unfold bucketAt InRange at h <;> bv_omega
  · unfold nch at he
    unfold cp at h
    split at he
    · next h0 => rw [ite_eq_left h0] at h; unfold InRange at h; bv_omega
    · omega

theorem vt_at (tb : Tbl) {q : BitVec 64} (h : InRange (tb.vt + BitVec.ofNat 64 vtableCall) 8 q) :
    0x10A00 ≤ q.toNat ∧ q.toNat < 0x10C00 := by
  rw [a_tbl] at h
  have := Trace.Append.Tbl.idx_le tb
  unfold InRange at h
  simp only [vtableCall] at h
  bv_omega

theorem nc_iff {tb : Tbl} {j c : Nat} (h : c < A.nc tb j) : tb = .xor ∧ c = 0 := by
  cases tb <;> simp [A] at h ⊢
  exact h

theorem vec_eq (j : Nat) : (A.Q 0x11000#64 1 0 .xor).vec j 0 = 0x11400#64 := by
  simp [ASrc.Q, Parts.vec, A]

/-- The bytes `RowSet::append` reads as the caller left them. -/
theorem reads_iff {q : BitVec 64} (h : A.Reads wRows 0x11000#64 1 wCell q) :
    (0x10110 ≤ q.toNat ∧ q.toNat < 0x10118) ∨ (0x10500 ≤ q.toNat ∧ q.toNat < 0x10C10) ∨
      (0x11408 ≤ q.toNat ∧ q.toNat < 0x11418) := by
  rcases h with h | ⟨tb, c, hc, -⟩ | ⟨tb, h⟩ | h | h | h | ⟨tb, j, hj, c, hc, h⟩ | ⟨tb, j, hj, c, hc, h⟩
  · unfold InRange at h; bv_omega
  · exact absurd hc (Nat.not_lt_zero _)
  · have := vt_at tb h; omega
  · rw [a_tlsld] at h; unfold InRange at h; bv_omega
  · have := statics_iff h; omega
  · unfold InRange at h; bv_omega
  · obtain ⟨rfl, rfl⟩ := nc_iff hc
    rw [vec_eq] at h; unfold InRange at h; bv_omega
  · obtain ⟨rfl, rfl⟩ := nc_iff hc
    rw [vec_eq] at h; unfold InRange at h; bv_omega

/-- The row's bytes and the offset's. -/
theorem src_iff {q : BitVec 64} (h : A.SrcReads 1 q) :
    (0x11500 ≤ q.toNat ∧ q.toNat < 0x11518) ∨ (0x11300 ≤ q.toNat ∧ q.toNat < 0x11304) := by
  obtain ⟨tb, j, hj, c, hc, h⟩ := h
  obtain ⟨rfl, rfl⟩ := nc_iff hc
  rcases h with h | h
  · replace h : InRange 0x11500#64 24 q := h
    unfold InRange at h; bv_omega
  · replace h : InRange 0x11300#64 4 q := h
    unfold InRange at h; bv_omega

/-- **The witness reaches the fixups' overlap**: a byte the fixup writes is one `RowSet::append` reads. -/
theorem fix_read : segReg fx 0 0x11508#64 ∧ A.SrcReads 1 0x11508#64 :=
  ⟨⟨_, List.mem_singleton_self _, by unfold InRange; decide⟩, .xor, 0, by decide, 0, by decide,
    .inl (show InRange 0x11500#64 24 0x11508#64 by unfold InRange; decide)⟩

/-- **The witness reaches the count pass's overlap**: a byte it writes is one `RowSet::append` reads. -/
theorem slot_read : slotReg 0x10E00#64 seg 1 0 0x11300#64 ∧ A.SrcReads 1 0x11300#64 :=
  ⟨⟨1, by decide, by decide, by decide, show InRange (countAddr 0x10E00#64 seg 0 1) 4 0x11300#64 by
      rw [addr1]; unfold InRange; decide⟩, .xor, 0, by decide, 0, by decide,
    .inr (show InRange 0x11300#64 4 0x11300#64 by unfold InRange; decide)⟩

end

end ProverX64V3Clmul.Pool.FinishCall.WitnessRows
