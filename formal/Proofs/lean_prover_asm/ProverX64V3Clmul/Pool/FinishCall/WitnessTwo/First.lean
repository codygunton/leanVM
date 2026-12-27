module

public import ProverX64V3Clmul.Pool.FinishCall.WitnessTwo.Pre
public import ProverX64V3Clmul.Pool.FinishCall.FirstPass

/-!
# The witness of the first pass's premises

`fixPre`: what `first_pass` asks at `L567` besides `FinPre` holds of the witness: each output has one fixup, on its row's first count, and an
overlay's table of two buckets that gives the fixup's cell the delta `3 + j`.

`first_premises_hold`: the premises of `first_pass` on the memory and the numbers hold together. The code's placement and the pool's contract are not
among the claims. With two outputs the pass is ONE task (`one_task`: a task has at least 64 outputs, or all of them), so the code runs this
witness's fixups in place, whatever `T`; a dispatch needs 65 outputs or more.
-/

namespace ProverX64V3Clmul.Pool.FinishCall.WitnessTwo

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Segments (Segment Over RawTable foldHash h2)

@[expose] public section

attribute [local instance] witLabels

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
def fp (j : Nat) : BitVec 64 := BitVec.ofNat 64 (0x11800 + 0x100 * j)
def ctrl (j : Nat) : BitVec 64 := BitVec.ofNat 64 (0x118C0 + 0x100 * j)
def cp (j t : Nat) : BitVec 64 := if t = 0 then BitVec.ofNat 64 (0x11600 + 0x40 * j) else 0#64
def nch (t : Nat) : Nat := if t = 0 then 1 else 0

/-- What the trampoline reads of the segments. -/
def sb (q : BitVec 64) : Prop :=
  ∃ j < 2, SegFixupsReads (0x11000#64 + BitVec.ofNat 64 (584 * j)) (fp j) (ctrl j) 1 1 (cp j) nch q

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

/-- The control bytes. -/
theorem ctrl_bytes {j i : Nat} (hj : j < 2) (hi : i < 18) : mem.get? (ctrl j + BitVec.ofNat 64 i) = some (if i = 0 then 0 else 0xFF) := by
  have e : (ctrl j + BitVec.ofNat 64 i).toNat = 0x118C0 + 0x100 * j + i := by unfold ctrl; bv_omega
  rw [get_low (by omega) (by omega), e, show 0x118C0 + 0x100 * j + i - 0x10000 = 0x18C0 + 0x100 * j + i by omega]
  have : ∀ j < 2, ∀ i < 18, lowByte (0x18C0 + 0x100 * j + i) = if i = 0 then 0 else 0xFF := by decide +kernel
  rw [this j hj i hi]

/-- Output `j` holds its segment's fixup and overlay. -/
theorem segFixups {j : Nat} (hj : j < 2) : SegFixupsAt mem (0x11000#64 + BitVec.ofNat 64 (584 * j)) (segment j) (fp j) (ctrl j) (table j) (cp j) nch
    (fun _ ↦ BitVec.ofNat 64 (0x11708 + 0x40 * j)) (F.fx j) where
  vecPtr := by rcases two hj with rfl | rfl <;> w_at
  vecLen := by show WordAt mem _ 8 1; rcases two hj with rfl | rfl <;> w_at
  fpLow := by show _ + 12 * 1 < _; rcases two hj with rfl | rfl <;> decide
  fixup i hi := by
    obtain rfl : i = 0 := by have : i < 1 := hi; omega
    refine ⟨?_, ?_, ?_, ?_, by show 0 < 6; decide⟩
    · show WordAt mem _ 4 0; rcases two hj with rfl | rfl <;> w_at
    · show WordAt mem _ 4 0; rcases two hj with rfl | rfl <;> w_at
    · show WordAt mem _ 1 0; rcases two hj with rfl | rfl <;> w_at
    · show WordAt mem _ 1 0; rcases two hj with rfl | rfl <;> w_at
  table :=
    { ptr := by rcases two hj with rfl | rfl <;> w_at
      mask := by show WordAt mem _ 8 1; rcases two hj with rfl | rfl <;> w_at
      items := by show WordAt mem _ 8 1; rcases two hj with rfl | rfl <;> w_at
      ctrlBytes := fun i hi ↦ ctrl_bytes hj hi
      key := fun i hi ↦ by
        show WordAt mem _ 4 0
        have hi' : i < 2 := Nat.lt_succ_of_le hi
        rcases two hj with rfl | rfl <;> rcases two hi' with rfl | rfl <;> w_at
      delta := fun i hi ↦ by
        show WordAt mem _ 4 ((3 + j) % 2 ^ 32)
        have hi' : i < 2 := Nat.lt_succ_of_le hi
        rcases two hj with rfl | rfl <;> rcases two hi' with rfl | rfl <;> w_at }
  rep := table_rep j
  chunks t ht := by
    have : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 := by omega
    rcases two hj with rfl | rfl <;> rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by w_at, by w_at⟩
  count i hi := by
    obtain rfl : i = 0 := by have : i < 1 := hi; omega
    show CountAt mem (cp j 0) 1 ⟨0, 0, 0, 0⟩ _
    refine ⟨by decide, by unfold FieldOk; decide, 0x11700 + 0x40 * j, 1, ?_, ?_, by decide, ?_⟩
    · rcases two hj with rfl | rfl <;> w_at
    · rcases two hj with rfl | rfl <;> w_at
    · rcases two hj with rfl | rfl <;> decide
  cell i hi := by
    obtain rfl : i = 0 := by have : i < 1 := hi; omega
    rfl
  list := by rcases two hj with rfl | rfl <;> rfl

/-! ## The places -/

theorem reads_out {q : BitVec 64} (h : InRange F.base (584 * F.L) q) : 0x11000 ≤ q.toNat ∧ q.toNat < 0x11490 :=
  rg (a := 0x11000#64) (n := 1168) h (by decide)

/-- What the trampoline reads of the segments, by address. -/
def SegAt (n : Nat) : Prop :=
  (0x11000 ≤ n ∧ n < 0x11490) ∨ (0x11600 ≤ n ∧ n < 0x11658) ∨ (0x11800 ≤ n ∧ n < 0x11A00)

theorem sb_iff {q : BitVec 64} (h : sb q) : SegAt q.toNat := by
  unfold SegAt
  obtain ⟨j, hj, h⟩ := h
  have eo : ∀ k ≤ 440, (0x11000#64 + BitVec.ofNat 64 (584 * j) + BitVec.ofNat 64 k).toNat = 0x11000 + 584 * j + k := fun k hk ↦ by bv_omega
  rcases h with h | h | ⟨t, ht, h⟩ | ⟨i, hi, h⟩ | ⟨i, hi, rfl⟩ | ⟨i, hi, h | h⟩ | ⟨t, ht, c, hc, h⟩
  · have h : InRange (0x11000#64 + BitVec.ofNat 64 (584 * j) + BitVec.ofNat 64 320) 16 q := h
    have := rg h (by rw [eo _ (by decide)]; omega)
    rw [eo _ (by decide)] at this
    omega
  · have h : InRange (0x11000#64 + BitVec.ofNat 64 (584 * j) + BitVec.ofNat 64 408) 32 q := h
    have := rg h (by rw [eo _ (by decide)]; omega)
    rw [eo _ (by decide)] at this
    omega
  · have := rg h (by rw [eo _ (by omega)]; omega)
    rw [eo _ (by omega)] at this
    omega
  · obtain rfl : i = 0 := by omega
    have e : (fp j + BitVec.ofNat 64 (12 * 0)).toNat = 0x11800 + 0x100 * j := by unfold fp; bv_omega
    have := rg h (by rw [e]; omega)
    rw [e] at this
    omega
  · have e : (ctrl j + BitVec.ofNat 64 i).toNat = 0x118C0 + 0x100 * j + i := by unfold ctrl; bv_omega
    rw [e]
    omega
  · have e : (bucketAt (ctrl j) i).toNat = 0x118C0 + 0x100 * j - 48 * (i + 1) := by unfold bucketAt ctrl; bv_omega
    have := rg h (by rw [e]; omega)
    rw [e] at this
    omega
  · have e : (bucketAt (ctrl j) i + 44#64).toNat = 0x118C0 + 0x100 * j - 48 * (i + 1) + 44 := by unfold bucketAt ctrl; bv_omega
    have := rg h (by rw [e]; omega)
    rw [e] at this
    omega
  · obtain rfl : t = 0 := by unfold nch at hc; split at hc <;> omega
    obtain rfl : c = 0 := Nat.lt_one_iff.1 hc
    have e : (cp j 0 + BitVec.ofNat 64 (24 * 0 + 8)).toNat = 0x11608 + 0x40 * j := by
      show (BitVec.ofNat 64 (0x11600 + 0x40 * j) + BitVec.ofNat 64 (24 * 0 + 8)).toNat = _
      bv_omega
    have := rg h (by rw [e]; omega)
    rw [e] at this
    omega

theorem fixReads_iff {q : BitVec 64} (h : F.FixReads sb q) : SegAt q.toNat ∨ (0x10980 ≤ q.toNat ∧ q.toNat < 0x10998) := by
  rcases h with h | h | h
  · have := reads_out h
    unfold SegAt; omega
  · exact .inl (sb_iff h)
  · rw [a_jt] at h
    exact .inr (rg (a := 0x10980#64) (n := 24) h (by decide))

theorem fixWrites_iff {q : BitVec 64} (h : F.FixWrites q) :
    (0x11708 ≤ q.toNat ∧ q.toNat < 0x1170C) ∨ (0x11748 ≤ q.toNat ∧ q.toNat < 0x1174C) := by
  obtain ⟨k, hk, h⟩ := h
  have := seg_iff hk h
  omega

theorem job_iff {q : BitVec 64} (h : F.FixReads sb q ∨ F.FixWrites q) :
    (0x10980 ≤ q.toNat ∧ q.toNat < 0x10998) ∨ (0x11000 ≤ q.toNat ∧ q.toNat < 0x12000) := by
  rcases h with h | h
  · have := fixReads_iff h
    unfold SegAt at this; omega
  · have := fixWrites_iff h
    omega

theorem a_fixVt : addrOf Fix.fixVt = 0x10900#64 := by rw [addrOf_eq]; decide +kernel
theorem l_fixTr : Kraken.label! finishFixupsTrampoline = 0 := by rw [label!_eq]; decide +kernel

/-! ## The premises -/

/-- **What the fixups' pass needs at `L567` besides `FinPre`** holds of the witness. -/
theorem fixPre : F.FixPre sb where
  wIt := by rw [it_eq]; exact wordFrame (by decide) (by decide) (by decide) (by decide)
  rLow := by decide
  outLow := by decide
  segs k hk := ⟨segment k, fp k, ctrl k, table k, cp k, nch, _, segFixups hk, fun _ hq ↦ .inr (.inl ⟨k, hk, hq⟩)⟩
  jt i hi := by
    unfold JTEntryAt
    rw [a_jt, a_arm i hi]
    refine ⟨0, ?_, by decide⟩
    have e : (0x10980#64 + BitVec.ofNat 64 (4 * i)).toNat = 0x10980 + 4 * i := by bv_omega
    refine word (by omega) (by omega) (by decide) fun j hj ↦ ?_
    rw [e, show 0x10980 + 4 * i - 0x10000 + j = 0x980 + (4 * i + j) by omega]
    have : ∀ n < 24, lowByte (0x980 + n) = 0 := by decide +kernel
    rw [this _ (by omega)]
    simp
  apart k k' hk hk' hn q h h' := by
    have := seg_iff hk h
    have := seg_iff hk' h'
    omega
  reads q h h' := by
    have := fixReads_iff h
    have := fixWrites_iff h'
    unfold SegAt at *
    omega
  still q h := still (.inl (by have := job_iff h; unfold FirmAt; omega))
  low q h := by have := job_iff h; omega
  pool _ q h h' := by have := job_iff h; have := pool_bytes h'; omega
  vt := by rw [a_fixVt, l_fixTr]; w_at
  vtNw := by rw [a_fixVt]; unfold NoWrap; decide
  vtOff q h := by
    rw [a_fixVt] at h
    have := rg (a := 0x10928#64) (n := 8) h (by decide)
    simp only [BitVec.toNat_ofNat] at this
    exact ⟨still (.inl (by unfold FirmAt; omega)), fun h ↦ by have := pass_iff h; unfold PassAt at this; omega,
      fun h ↦ by have := scr_iff h; omega⟩

/-- The two outputs are one task. -/
theorem one_task : F.nT = 1 := by decide

/-- Worker `1` has started. -/
theorem started : WordAt mem (onceAddr F.wp 1) 4 0 := by w_at

/-- The machine at `L567`: `mem`, RSP the frame. -/
def m567 : MachineData where
  regs := { rsp := 0x20000 }
  dmem := mem

/-- **The premises of `first_pass` hold together**, but the code's placement and the pool's contract: two threads, worker `1` started, and two outputs,
each with one fixup that adds `3 + j` to the first count of its row. The labels are this witness's, not a linked program's. -/
theorem first_premises_hold : F.T = 2 ∧ WordAt F.d (onceAddr F.wp 1) 4 0 ∧ F.L = 2 ∧
    (∀ j < 2, F.fx j = [(BitVec.ofNat 64 (0x11708 + 0x40 * j), 3 + j)]) ∧ 208 ≤ F.Sd ∧ rt.budget ≤ F.Sd ∧ F.FinPre rt ∧ F.FixPre sb ∧
    reg m567 .rsp = F.R ∧ m567.df = false ∧ m567.dmem = F.d :=
  ⟨rfl, started, rfl, fun _ _ ↦ rfl, by decide, by decide, finPre, fixPre, rfl, rfl, rfl⟩

end

#guard_axioms first_premises_hold
#guard_axioms one_task

end ProverX64V3Clmul.Pool.FinishCall.WitnessTwo
