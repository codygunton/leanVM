module

public import ProverX64V3Clmul.Pool.FinishCall.WitnessTwo.Posts
public import ProverX64V3Clmul.Pool.FinishCall.CntPre

/-!
# The witness of the first pass's premises

`fixPre`: what `first_pass` asks at `L567` besides `FinPre` holds of the witness: each output has one fixup, on its row's first count, and an
overlay's table of two buckets that gives the fixup's cell the delta `3 + j`.

`cntPre`: what the count pass asks at `L567` besides these holds of the witness, with `seg` the outputs' offsets' words.

`pooled_premises_hold`: with `L = 65` the pass is TWO tasks, the outputs `0` to `63` and the output `64`, so with two threads the code dispatches them on
the pool (`Head`); the premises of `first_pass`, of the count pass and of `append_call_of_passes` hold together for this one context, with the fixups' and the count
pass's words in both tasks' outputs. `inline_premises_hold`: the same with `L = 2`, one task, which the code runs in place.

In both the program has ONE pc, so the count pass scans in place. The count pass's dispatch, for `4097` pcs and two threads or more, HAS NO WITNESS.

This is a STATIC witness: three states that meet the premises. It is not a run through the two passes. It shows that the premises can hold together; it
does not show that the code can be placed so, that a real run reaches these states, or that `DrainSpecMachine` holds.
-/

namespace ProverX64V3Clmul.Pool.FinishCall.WitnessTwo

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Segments (Segment Over RawTable foldHash h2)

@[expose] public section

attribute [local instance] witLabels

variable {L s : Nat}

/-! ## The segments -/

/-- Output `j`'s overlay's cell: its count was short by `3 + j`. -/
noncomputable def over (j : Nat) : Over := ⟨ProverAsm.Model.Execute.Cell.unwritten, 0, 3 + j⟩

/-- Its overlay's table: two buckets, the first full, with the cell `0`. -/
noncomputable def table (j : Nat) : RawTable Over := ⟨1, 1, fun i ↦ if i = 0 then 0 else 0xFF, fun _ ↦ 0, fun _ ↦ over j⟩

/-- Its segment: the fixup of row `0` of `XOR`, count `0`, on the cell `0`. -/
noncomputable def segment (j : Nat) : Segment where
  own := ((0, 0), (0, 0))
  next := (0, 0)
  parLo := 0
  seeds := []
  overlay c := if c = 0 then some (over j) else none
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

/-- Its fixups, its table's control bytes, its tables' chunks' `Vec`s: `XOR`'s of one chunk. -/
def fp (j : Nat) : BitVec 64 := BitVec.ofNat 64 (0x40000 + 1024 * j + 0x100)
def ctrl (j : Nat) : BitVec 64 := BitVec.ofNat 64 (0x40000 + 1024 * j + 0x1A0)
def cp (j t : Nat) : BitVec 64 := if t = 0 then BitVec.ofNat 64 (0x40000 + 1024 * j + 0x40) else 0#64
def nch (t : Nat) : Nat := if t = 0 then 1 else 0

/-- What the trampoline reads of the segments. -/
def sb (L : Nat) (q : BitVec 64) : Prop :=
  ∃ j < L, SegFixupsReads (0x30000#64 + BitVec.ofNat 64 (584 * j)) (fp j) (ctrl j) 1 1 (cp j) nch q

theorem table_rep (j : Nat) : (table j).Rep (segment j).overlay where
  full i hi hf := by
    by_cases h0 : i = 0
    · subst h0; rfl
    · exfalso
      revert hf
      show ¬ ((if i = 0 then (0 : UInt8) else 0xFF).toNat < 0x80)
      rw [ite_eq_right h0]; decide
  reach k v h := by
    by_cases hk : k = 0
    · subst hk
      refine ⟨0, Nat.zero_lt_succ _, 0, by decide, ?_, rfl, fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩
      have e : (table j).probeAt (foldHash 0) 0 = 0 := by show foldHash 0 &&& 1 = 0; decide
      rw [e]
      show (0 : UInt8) = h2 (foldHash 0)
      decide
    · exfalso
      revert h
      show ¬ ((if k = 0 then some (over j) else none) = some v)
      rw [ite_eq_right hk]; simp
  items h := absurd (show (1 : Nat) = 0 from h) (by decide)

/-- A word of output `j`. -/
theorem seg8 (hL : 0 < L ∧ L ≤ 65) {j : Nat} (hj : j < L) (o : Nat) {v : Nat} (ho : o % 8 = 0 ∧ o < 584) (hv : v < 2 ^ 64) (e : outVal j o = v) :
    WordAt (mem L 0) (0x30000#64 + BitVec.ofNat 64 (584 * j) + BitVec.ofNat 64 o) 8 v :=
  out8 o (by omega) (out_toNat hL hj o ho.2) ho hv e

/-- The control bytes. -/
theorem ctrl_bytes (hL : 0 < L ∧ L ≤ 65) {j i : Nat} (hj : j < L) (hi : i < 18) :
    (mem L 0).get? (ctrl j + BitVec.ofNat 64 i) = some (if i = 0 then 0 else 0xFF) := by
  have e : (ctrl j + BitVec.ofNat 64 i).toNat = 0x40000 + 1024 * j + 0x1A0 + i := by unfold ctrl; bv_omega
  rw [get_mem (by omega) (by omega), byteAt, e, show (0x40000 + 1024 * j + 0x1A0 + i) / 8 * 8 = 0x40000 + 1024 * j + (0x1A0 + 8 * (i / 8)) by omega,
    show (0x40000 + 1024 * j + 0x1A0 + i) % 8 = i % 8 by omega, val_item (by omega) (by omega)]
  have h : itemVal L 0 j (0x1A0 + 8 * (i / 8)) = if i / 8 = 0 then 2 ^ 64 - 2 ^ 8 else if i / 8 = 1 then 2 ^ 64 - 1 else 2 ^ 16 - 1 := by
    rcases (show i / 8 = 0 ∨ i / 8 = 1 ∨ i / 8 = 2 by omega) with e | e | e <;> rw [e] <;> rfl
  rw [h]
  have : ∀ i < 18, UInt8.ofNat ((if i / 8 = 0 then 2 ^ 64 - 2 ^ 8 else if i / 8 = 1 then 2 ^ 64 - 1 else 2 ^ 16 - 1) / 256 ^ (i % 8)) =
      if i = 0 then 0 else 0xFF := by decide +kernel
  rw [this i hi]

/-- A word of a table's buckets: a delta, or `0`. -/
theorem bucket_toNat {j i : Nat} (hj : j < 65) (hi : i < 2) : (bucketAt (ctrl j) i).toNat = 0x40000 + 1024 * j + (0x170 - 48 * i) := by
  unfold bucketAt ctrl; bv_omega

theorem delta_val (j : Nat) : (3 + j) * 2 ^ 32 / 256 ^ 4 % 256 ^ 4 = (3 + j) % 2 ^ 32 := by
  rw [show 256 ^ 4 = 2 ^ 32 by decide, Nat.mul_div_cancel _ (by decide)]

/-- Output `j` holds its segment's fixup and overlay. -/
theorem segFixups (hL : 0 < L ∧ L ≤ 65) {j : Nat} (hj : j < L) : SegFixupsAt (mem L 0) (0x30000#64 + BitVec.ofNat 64 (584 * j)) (segment j) (fp j) (ctrl j)
    (table j) (cp j) nch (fun _ ↦ BitVec.ofNat 64 (0x40000 + 1024 * j + 0x88)) ((F L).fx j) where
  vecPtr := by
    have := it_toNat hL hj 0x100 (by decide)
    rw [fp, this]
    exact seg8 hL hj 320 (by decide) (by omega) rfl
  vecLen := seg8 hL hj 328 (by decide) (by show 1 < _; decide) rfl
  fpLow := by
    have := it_toNat hL hj 0x100 (by decide)
    show (fp j).toNat + 12 * 1 < _
    rw [fp, this]
    omega
  fixup i hi := by
    obtain rfl : i = 0 := by have : i < 1 := hi; omega
    have e : ∀ k ≤ 9, (fp j + BitVec.ofNat 64 (12 * 0) + BitVec.ofNat 64 k).toNat = 0x40000 + 1024 * j + (0x100 + k) := fun k hk ↦ by unfold fp; bv_omega
    have e0 : (fp j + BitVec.ofNat 64 (12 * 0)).toNat = 0x40000 + 1024 * j + (0x100 + 0) := by unfold fp; bv_omega
    refine ⟨?_, ?_, ?_, ?_, by show 0 < 6; decide⟩
    · exact itemN (j := j) 0x100 0 (by omega) e0 (by decide) (by decide) (by rw [show itemVal L 0 j 0x100 = 0 from rfl]; rfl)
    · exact itemN (j := j) 0x100 4 (by omega) (e 4 (by decide)) (by decide) (by decide) (by rw [show itemVal L 0 j 0x100 = 0 from rfl]; rfl)
    · exact itemN (j := j) 0x108 0 (by omega) (e 8 (by decide)) (by decide) (by decide) (by rw [show itemVal L 0 j 0x108 = 0 from rfl]; rfl)
    · exact itemN (j := j) 0x108 1 (by omega) (e 9 (by decide)) (by decide) (by decide) (by rw [show itemVal L 0 j 0x108 = 0 from rfl]; rfl)
  table :=
    { ptr := by
        have := it_toNat hL hj 0x1A0 (by decide)
        rw [ctrl, this]
        exact seg8 hL hj 408 (by decide) (by omega) rfl
      mask := by
        have := out_toNat hL hj 416 (by decide)
        exact out8 (j := j) 416 (by omega) (by rw [← this, BitVec.add_assoc]; rfl) (by decide) (by show 1 < _; decide) rfl
      items := by
        have := out_toNat hL hj 432 (by decide)
        exact out8 (j := j) 432 (by omega) (by rw [← this, BitVec.add_assoc]; rfl) (by decide) (by show 1 < _; decide) rfl
      ctrlBytes := fun i hi ↦ ctrl_bytes hL hj hi
      key := fun i hi ↦ by
        have hi' : i < 2 := Nat.lt_succ_of_le hi
        have e := bucket_toNat (j := j) (by omega) hi'
        show WordAt (mem L 0) _ 4 0
        rcases two hi' with rfl | rfl
        · exact itemN (j := j) 0x170 0 (by omega) e (by decide) (by decide) (by rw [show itemVal L 0 j 0x170 = 0 from rfl]; rfl)
        · exact itemN (j := j) 0x140 0 (by omega) e (by decide) (by decide) (by rw [show itemVal L 0 j 0x140 = 0 from rfl]; rfl)
      delta := fun i hi ↦ by
        have hi' : i < 2 := Nat.lt_succ_of_le hi
        have e := bucket_toNat (j := j) (by omega) hi'
        have e' : (bucketAt (ctrl j) i + 44#64).toNat = 0x40000 + 1024 * j + (0x170 - 48 * i) + 44 := by bv_omega
        show WordAt (mem L 0) _ 4 ((3 + j) % 2 ^ 32)
        rcases two hi' with rfl | rfl
        · exact itemN (j := j) 0x198 4 (by omega) (by omega) (by decide) (by decide)
            (by rw [show itemVal L 0 j 0x198 = (3 + j) * 2 ^ 32 from rfl]; exact delta_val j)
        · exact itemN (j := j) 0x168 4 (by omega) (by omega) (by decide) (by decide)
            (by rw [show itemVal L 0 j 0x168 = (3 + j) * 2 ^ 32 from rfl]; exact delta_val j) }
  rep := table_rep j
  chunks t ht := by
    have hv := it_toNat hL hj 0x40 (by decide)
    have : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨?_, seg8 hL hj 64 (by decide) (by decide) rfl⟩
      show WordAt (mem L 0) _ 8 (BitVec.ofNat 64 (0x40000 + 1024 * j + 0x40)).toNat
      rw [hv]
      exact seg8 hL hj 56 (by decide) (by omega) rfl
    · exact ⟨seg8 hL hj 88 (v := 0) (by decide) (by decide) rfl, seg8 hL hj 96 (v := 0) (by decide) (by decide) rfl⟩
    · exact ⟨seg8 hL hj 120 (v := 0) (by decide) (by decide) rfl, seg8 hL hj 128 (v := 0) (by decide) (by decide) rfl⟩
    · exact ⟨seg8 hL hj 152 (v := 0) (by decide) (by decide) rfl, seg8 hL hj 160 (v := 0) (by decide) (by decide) rfl⟩
    · exact ⟨seg8 hL hj 184 (v := 0) (by decide) (by decide) rfl, seg8 hL hj 192 (v := 0) (by decide) (by decide) rfl⟩
    · exact ⟨seg8 hL hj 216 (v := 0) (by decide) (by decide) rfl, seg8 hL hj 224 (v := 0) (by decide) (by decide) rfl⟩
  count i hi := by
    obtain rfl : i = 0 := by have : i < 1 := hi; omega
    show CountAt (mem L 0) (cp j 0) 1 ⟨0, 0, 0, 0⟩ _
    have e : ∀ k, cp j 0 + BitVec.ofNat 64 k = BitVec.ofNat 64 (0x40000 + 1024 * j + (0x40 + k)) := fun k ↦ ioff j 0x40 k
    refine ⟨by decide, by unfold FieldOk; decide, 0x40000 + 1024 * j + 0x80, 1, ?_, ?_, by decide, rfl⟩
    · show WordAt (mem L 0) (cp j 0 + BitVec.ofNat 64 8) 8 _
      rw [e]
      exact item8 0x48 (by omega) (it_toNat hL hj _ (by decide)) (by decide) (by omega) rfl
    · show WordAt (mem L 0) (cp j 0 + BitVec.ofNat 64 16) 8 _
      rw [e]
      exact item8 0x50 (by omega) (it_toNat hL hj _ (by decide)) (by decide) (by decide) rfl
  cell i hi := by
    obtain rfl : i = 0 := by have : i < 1 := hi; omega
    rfl
  list := by
    show [(BitVec.ofNat 64 (0x40000 + 1024 * j + 0x88), 3 + j)] = [(BitVec.ofNat 64 (0x40000 + 1024 * j + 0x88), (3 + j) % 2 ^ 32)]
    rw [Nat.mod_eq_of_lt (by omega)]

/-! ## The places -/

/-- What the trampoline reads of the segments, by address: the outputs, and of what output `j` points to its chunks' `Vec`, its fixup and its table. -/
def SegAt (n : Nat) : Prop :=
  (0x30000 ≤ n ∧ n < 0x39448) ∨ ∃ j < 65, (0x40000 + 1024 * j + 0x48 ≤ n ∧ n < 0x40000 + 1024 * j + 0x58) ∨
    (0x40000 + 1024 * j + 0x100 ≤ n ∧ n < 0x40000 + 1024 * j + 0x1C0)

theorem sb_iff (hL : 0 < L ∧ L ≤ 65) {q : BitVec 64} (h : sb L q) : SegAt q.toNat := by
  obtain ⟨j, hj, h⟩ := h
  have eo : ∀ k ≤ 440, (0x30000#64 + BitVec.ofNat 64 (584 * j) + BitVec.ofNat 64 k).toNat = 0x30000 + 584 * j + k := fun k hk ↦ by bv_omega
  rcases h with h | h | ⟨t, ht, h⟩ | ⟨i, hi, h⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, h | h⟩ | ⟨t, ht, c, hc, h⟩
  · have h : InRange (0x30000#64 + BitVec.ofNat 64 (584 * j) + BitVec.ofNat 64 320) 16 q := h
    have := rg h (by rw [eo _ (by decide)]; omega)
    rw [eo _ (by decide)] at this
    exact .inl (by omega)
  · have h : InRange (0x30000#64 + BitVec.ofNat 64 (584 * j) + BitVec.ofNat 64 408) 32 q := h
    have := rg h (by rw [eo _ (by decide)]; omega)
    rw [eo _ (by decide)] at this
    exact .inl (by omega)
  · have := rg h (by rw [eo _ (by omega)]; omega)
    rw [eo _ (by omega)] at this
    exact .inl (by omega)
  · obtain rfl : i = 0 := by omega
    have e : (fp j + BitVec.ofNat 64 (12 * 0)).toNat = 0x40000 + 1024 * j + 0x100 := by unfold fp; bv_omega
    have := rg h (by rw [e]; omega)
    rw [e] at this
    exact .inr ⟨j, by omega, .inr (by omega)⟩
  · have e : (ctrl j + BitVec.ofNat 64 i).toNat = 0x40000 + 1024 * j + 0x1A0 + i := by unfold ctrl; bv_omega
    rw [e]
    exact .inr ⟨j, by omega, .inr (by omega)⟩
  · have e := bucket_toNat (j := j) (i := i) (by omega) (by omega)
    have := rg h (by rw [e]; omega)
    rw [e] at this
    exact .inr ⟨j, by omega, .inr (by omega)⟩
  · have e' := bucket_toNat (j := j) (i := i) (by omega) (by omega)
    have e : (bucketAt (ctrl j) i + 44#64).toNat = 0x40000 + 1024 * j + (0x170 - 48 * i) + 44 := by bv_omega
    have := rg h (by rw [e]; omega)
    rw [e] at this
    exact .inr ⟨j, by omega, .inr (by omega)⟩
  · obtain rfl : t = 0 := by unfold nch at hc; split at hc <;> omega
    obtain rfl : c = 0 := Nat.lt_one_iff.1 hc
    have h : InRange (cp j 0 + BitVec.ofNat 64 8) 16 q := h
    rw [show cp j 0 + BitVec.ofNat 64 8 = BitVec.ofNat 64 (0x40000 + 1024 * j + (0x40 + 8)) from ioff j 0x40 8] at h
    exact .inr ⟨j, by omega, .inl (irg (by omega) (by decide) h)⟩

theorem fixReads_iff (hL : 0 < L ∧ L ≤ 65) {q : BitVec 64} (h : (F L).FixReads (sb L) q) :
    SegAt q.toNat ∨ (0x10980 ≤ q.toNat ∧ q.toNat < 0x10998) := by
  rcases h with h | h | h
  · exact .inl (.inl (out_iff hL h))
  · exact .inl (sb_iff hL h)
  · rw [a_jt] at h
    exact .inr (rg (a := 0x10980#64) (n := 24) h (by decide))

theorem fixWrites_iff (hL : 0 < L ∧ L ≤ 65) {q : BitVec 64} (h : (F L).FixWrites q) :
    ∃ j < L, 0x40000 + 1024 * j + 0x88 ≤ q.toNat ∧ q.toNat < 0x40000 + 1024 * j + 0x8C := by
  obtain ⟨k, hk, h⟩ := h
  have hk : k < L := hk
  exact ⟨k, hk, seg_iff (by omega) h⟩

theorem job_iff (hL : 0 < L ∧ L ≤ 65) {q : BitVec 64} (h : (F L).FixReads (sb L) q ∨ (F L).FixWrites q) :
    (0x10980 ≤ q.toNat ∧ q.toNat < 0x10998) ∨ (0x30000 ≤ q.toNat ∧ q.toNat < 0x58000) := by
  rcases h with h | h
  · rcases fixReads_iff hL h with (h | ⟨j, hj, h⟩) | h
    · exact .inr (by omega)
    · exact .inr (by omega)
    · exact .inl h
  · obtain ⟨j, hj, h⟩ := fixWrites_iff hL h
    exact .inr (by omega)

theorem a_fixVt : addrOf Fix.fixVt = 0x10900#64 := by rw [addrOf_eq]; decide +kernel
theorem l_fixTr : Kraken.label! finishFixupsTrampoline = 0 := by rw [label!_eq]; decide +kernel

/-! ## The premises -/

/-- **What the fixups' pass needs at `L567` besides `FinPre`** holds of the witness. -/
theorem fixPre (hL : 0 < L ∧ L ≤ 65) : (F L).FixPre (sb L) where
  wIt := by rw [it_eq]; exact wordFrame (by decide) rfl (by decide)
  rLow := by show (0x20000#64).toNat + 2448 ≤ _; decide
  outLow := by show (0x30000#64).toNat + 584 * L < _; simp only [BitVec.toNat_ofNat]; omega
  segs k hk := ⟨segment k, fp k, ctrl k, table k, cp k, nch, _, segFixups hL hk, fun _ hq ↦ .inr (.inl ⟨k, hk, hq⟩)⟩
  jt i hi := by
    unfold JTEntryAt
    rw [a_jt, a_arm i hi]
    have e : (0x10980#64 + BitVec.ofNat 64 (4 * i)).toNat = 0x10980 + 4 * i := by bv_omega
    exact ⟨0, wzero (lo := 0x10980) (N := 24) (by omega) (by omega) (by decide +kernel), by decide⟩
  apart k k' hk hk' hn q h h' := by
    have hk : k < L := hk
    have hk' : k' < L := hk'
    have := seg_iff (by omega) h
    have := seg_iff (by omega) h'
    omega
  reads q h h' := by
    obtain ⟨j, hj, hw⟩ := fixWrites_iff hL h'
    rcases fixReads_iff hL h with (h | ⟨j', hj', h | h⟩) | h <;> omega
  still q h := still (.inl (by have := job_iff hL h; unfold FirmAt; omega))
  low q h := by have := job_iff hL h; omega
  pool _ q h h' := by have := job_iff hL h; have := pool_bytes h'; omega
  vt := by rw [a_fixVt, l_fixTr]; show WordAt (mem L 0) _ 8 0; w_at
  vtNw := by rw [a_fixVt]; unfold NoWrap; decide
  vtOff q h := by
    rw [a_fixVt] at h
    have := rg (a := 0x10928#64) (n := 8) h (by decide)
    simp only [BitVec.toNat_ofNat] at this
    exact ⟨still (.inl (by unfold FirmAt; omega)), fun h ↦ not_pass (by omega) (pass_iff hL h), fun h ↦ by have := scr_iff h; omega⟩

theorem a_cntVt : addrOf Cnt.cntVt = 0x10940#64 := by rw [addrOf_eq]; decide +kernel
theorem l_cntTr : Kraken.label! finishCountsTrampoline = 0 := by rw [label!_eq]; decide +kernel

/-- The counts' addresses: the run's, then each output's. -/
theorem count_toNat {q : Nat} (hq : q < 66) :
    (countAddr (F L).tot (F L).seg 0 q).toNat = if q = 0 then 0x10E00 else 0x40000 + 1024 * (q - 1) := by
  rcases q with _ | j
  · rw [count0]; rfl
  · rw [countS, BitVec.toNat_ofNat, ite_eq_right (Nat.succ_ne_zero j), Nat.add_sub_cancel]
    omega

/-- The bytes that the count pass writes, by address. -/
theorem cntW_iff (hL : 0 < L ∧ L ≤ 65) {q : BitVec 64} (h : (F L).CntW q) :
    (0x10E00 ≤ q.toNat ∧ q.toNat < 0x10E04) ∨ (0x40000 ≤ q.toNat ∧ q.toNat < 0x50400) := by
  obtain ⟨j, hj, h⟩ := h
  rcases slot_iff hL hj h with h | ⟨i, hi, h⟩
  · exact .inl h
  · clear hj
    exact .inr (by omega)

/-- **What the count pass needs at `L567` besides `FinPre` and `FixPre`** holds of the witness; the run's state is at `0x10E80`. -/
theorem cntPre (hL : 0 < L ∧ L ≤ 65) : (F L).CntPre 0x10E80#64 where
  wRs := by show WordAt (mem L 0) _ 8 0x10E80; exact wordFrame (by decide) rfl (by decide)
  rsTot := by show WordAt (mem L 0) 0x10EA0#64 8 0x10E00; w_at
  rsP := by show WordAt (mem L 0) 0x10EA8#64 8 1; w_at
  rsNw := by unfold NoWrap; decide
  rsFirm q h := by
    have := rg (a := 0x10EA0#64) (n := 16) h (by decide)
    simp only [BitVec.toNat_ofNat] at this
    exact ⟨still (.inl (by unfold FirmAt; omega)), fun h ↦ not_pass (by omega) (pass_iff hL h)⟩
  seg _ _ := rfl
  apart :=
    { apart := fun j j' q q' hj hj' hq hq' hne p h h' ↦ by
        have hj : j < 1 := hj
        have hj' : j' < 1 := hj'
        have hq : q < L + 1 := hq
        have hq' : q' < L + 1 := hq'
        obtain rfl : j = 0 := by omega
        obtain rfl : j' = 0 := by omega
        have e := count_toNat (L := L) (q := q) (by omega)
        have e' := count_toNat (L := L) (q := q') (by omega)
        have hn : q ≠ q' := fun e ↦ hne (by rw [e])
        have h1 := rg h (by rw [e]; split <;> omega)
        have h2 := rg h' (by rw [e']; split <;> omega)
        rw [e] at h1
        rw [e'] at h2
        split at h1 <;> split at h2 <;> omega
      cell := fun j hj q hq i hi h ↦ by
        have hj : j < 1 := hj
        have hq : q < L + 1 := hq
        obtain rfl : j = 0 := by omega
        have e := count_toNat (L := L) (q := q) (by omega)
        have h1 := rg h (by rw [e]; split <;> omega)
        have h2 : ((F L).cell + BitVec.ofNat 64 i).toNat = 0x10340 + i := by show (0x10340#64 + BitVec.ofNat 64 i).toNat = _; bv_omega
        rw [e, h2] at h1
        split at h1 <;> omega }
  totNw := by show (0x10E00#64).toNat + 4 * 1 < _; decide
  cntNw j hj q hq := by
    have hj : j < 1 := hj
    have hq : q < L + 1 := hq
    obtain rfl : j = 0 := by omega
    rw [count_toNat (by omega)]
    split <;> omega
  cnt q h := by
    have := cntW_iff hL h
    exact still (.inl (by unfold FirmAt; omega))
  cntPool _ q h h' := by
    have := cntW_iff hL h
    have := pool_bytes h'
    omega
  vt := by rw [a_cntVt, l_cntTr]; show WordAt (mem L 0) _ 8 0; w_at
  vtNw := by rw [a_cntVt]; unfold NoWrap; decide
  vtOff q h := by
    rw [a_cntVt] at h
    have := rg (a := 0x10968#64) (n := 8) h (by decide)
    simp only [BitVec.toNat_ofNat] at this
    exact ⟨still (.inl (by unfold FirmAt; omega)), fun h ↦ not_pass (by omega) (pass_iff hL h), fun h ↦ by have := scr_iff h; omega⟩

/-- Worker `1` has started. -/
theorem started : WordAt (mem L 0) (onceAddr 0x12300#64 1) 4 0 := by w_at

/-- The machine at `L567`: `mem L 0`, RSP the frame. -/
def m567 (L : Nat) : MachineData where
  regs := { rsp := 0x20000 }
  dmem := mem L 0

/-- **The premises of `first_pass` hold together** on the memory and the numbers, for any count of outputs from `1` to `65`: two threads, worker `1`
started, each output with one fixup that adds `3 + j` to the first count of its row. -/
theorem first_premises_hold (hL : 0 < L ∧ L ≤ 65) : (F L).T = 2 ∧ WordAt (F L).d (onceAddr (F L).wp 1) 4 0 ∧ (F L).L = L ∧
    (∀ j < L, (F L).fx j = [(BitVec.ofNat 64 (0x40000 + 1024 * j + 0x88), 3 + j)]) ∧ 208 ≤ (F L).Sd ∧ rt.budget ≤ (F L).Sd ∧ (F L).FinPre rt ∧
    (F L).FixPre (sb L) ∧ reg (m567 L) .rsp = (F L).R ∧ (m567 L).df = false ∧ (m567 L).dmem = (F L).d :=
  ⟨rfl, started, rfl, fun _ _ ↦ rfl, Nat.le_refl _, Nat.zero_le _, finPre hL, fixPre hL, rfl, rfl, rfl⟩

/-- 65 outputs are two tasks, of 64 outputs each at most: `0` to `63`, and `64`. -/
theorem two_tasks : (F 65).nT = 2 ∧ ((F 65).fixF (sb 65)).w = 64 := by decide

/-- Two outputs are one task. -/
theorem one_task : (F 2).nT = 1 := by decide

/-- **The witness of the pooled path**: one context, `F 65`, of two threads and two tasks, for which the premises of `first_pass` on the memory and the
numbers, and those of the count pass and of `append_call_of_passes` on the memory, hold together, the three stages distinct. In each task an output (`0` of the first, `64` of
the second; each other one too) has a fixup's word and a count's word that `RowSet::append` reads. -/
theorem pooled_premises_hold : (F 65).nT = 2 ∧ 2 ≤ (F 65).T ∧ WordAt (F 65).d (onceAddr (F 65).wp 1) 4 0 ∧ 208 ≤ (F 65).Sd ∧ rt.budget ≤ (F 65).Sd ∧
    (F 65).FinPre rt ∧ (F 65).FixPre (sb 65) ∧ (F 65).CntPre 0x10E80#64 ∧ (F 65).SrcPcs ∧ (F 65).FixOut rt (sig 65 1) (lns 1) (mem 65 1) ∧
    (F 65).CntOut rt (sig 65 1) (lns 1) (mem 65 1) (sig 65 2) (lns 2) (mem 65 2) 0x58000#64 ∧
    ((F 65).d ≠ mem 65 1 ∧ mem 65 1 ≠ mem 65 2 ∧ (F 65).d ≠ mem 65 2) ∧
    (∀ j ∈ [0, 64], (∃ q, segReg (F 65).fx j q ∧ (F 65).SrcReads q) ∧ ∃ q, slotReg (F 65).tot (F 65).seg (F 65).L 0 q ∧ (F 65).SrcReads q) :=
  have hL : 0 < 65 ∧ 65 ≤ 65 := by decide
  ⟨two_tasks.1, Nat.le_refl _, started, Nat.le_refl _, Nat.zero_le _, finPre hL, fixPre hL, cntPre hL, pcs hL, fixOut hL, cntOut hL, (stages_differ hL).1, fun j hj ↦
    have hj : j < 65 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hj; omega
    ⟨⟨_, fix_read hL hj⟩, _, slot_read hL hj⟩⟩

/-- **The witness of the path in place**: the same premises with two outputs, one task. -/
theorem inline_premises_hold : (F 2).nT = 1 ∧ 208 ≤ (F 2).Sd ∧ rt.budget ≤ (F 2).Sd ∧ (F 2).FinPre rt ∧ (F 2).FixPre (sb 2) ∧ (F 2).CntPre 0x10E80#64 ∧ (F 2).SrcPcs ∧
    (F 2).FixOut rt (sig 2 1) (lns 1) (mem 2 1) ∧ (F 2).CntOut rt (sig 2 1) (lns 1) (mem 2 1) (sig 2 2) (lns 2) (mem 2 2) 0x58000#64 :=
  have hL : 0 < 2 ∧ 2 ≤ 65 := by decide
  ⟨one_task, Nat.le_refl _, Nat.zero_le _, finPre hL, fixPre hL, cntPre hL, pcs hL, fixOut hL, cntOut hL⟩

end

#guard_axioms first_premises_hold
#guard_axioms pooled_premises_hold
#guard_axioms inline_premises_hold

end ProverX64V3Clmul.Pool.FinishCall.WitnessTwo
